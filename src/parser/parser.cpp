#include "yugo/syntax.h"
#include <algorithm>

#include <limits>
#include <stdexcept>

namespace yugo {
std::vector<std::string_view> contextual_words() {
    return {
        "_",         "any",       "as",       "async",    "attribute", "await",       "borrowing",
        "consuming", "decreases", "effect",   "ensures",  "exists",    "forall",      "from",
        "ghost",     "invariant", "modifies", "module",   "mut",       "noncopyable", "proof",
        "provide",   "requires",  "safe",     "scoped",   "select",    "spec",        "union",
        "uses",      "yield",     "yields",   "Sized",    "Owned",     "model",       "refinement",
        "state",     "operation", "next",     "preserve", "bind",      "to",          "returns",
        "trace",     "predicate", "apply",    "asm",      "out",       "lateout",     "sym",
        "zeroed",    "immovable", "Movable",  "owned",    "handler",   "suspend",     "package",
        "region",    "Storable",  "extent",   "of",       "become",    "scratch"};
}
NodeId Ast::add(Node node) {
    if (nodes_.size() >= UINT32_MAX) {
        throw std::length_error("syntax tree exceeds its node limit");
    }
    NodeId id{static_cast<uint32_t>(nodes_.size())};
    nodes_.push_back(std::move(node));
    return id;
}
Slice Ast::list(const std::vector<NodeId>& children) {
    if (children.empty()) {
        return {};
    }
    if (child_count_ + children.size() >= UINT32_MAX || children_.size() >= UINT32_MAX) {
        throw std::length_error("syntax child pool exceeds its size limit");
    }
    Slice result{static_cast<uint32_t>(children_.size()), static_cast<uint32_t>(children.size())};
    auto* storage = static_cast<NodeId*>(
        child_storage_->allocate(children.size() * sizeof(NodeId), alignof(NodeId)));
    std::uninitialized_copy(children.begin(), children.end(), storage);
    children_.emplace_back(storage, children.size());
    child_count_ += children.size();
    return result;
}
NodeId Ast::clone(NodeId root, size_t& remaining, unsigned depth,
                  std::unordered_map<uint32_t, uint32_t>* map) {
    if (!root) {
        return {};
    }
    if (!remaining || depth >= 256) {
        throw std::length_error("static expansion exceeds its syntax work/depth limit");
    }
    --remaining;
    auto node = (*this)[root];
    node.first_ = clone(node.first_, remaining, depth + 1, map);
    node.second_ = clone(node.second_, remaining, depth + 1, map);
    node.third_ = clone(node.third_, remaining, depth + 1, map);
    auto copy = [&](Slice slice) {
        std::vector<NodeId> source(children(slice).begin(), children(slice).end()), result;
        for (auto child : source) {
            result.push_back(clone(child, remaining, depth + 1, map));
        }
        return list(result);
    };
    node.children = copy(node.children);
    node.generics = copy(node.generics);
    node.attributes = copy(node.attributes);
    node.constraints = copy(node.constraints);
    node.contracts = copy(node.contracts);
    node.borrow_sources_ = copy(node.borrow_sources_);
    node.captures_ = copy(node.captures_);
    auto result = add(std::move(node));
    if (map) {
        map->emplace(root.value, result.value);
    }
    return result;
}
namespace {
struct ParseFailure {};
class Parser {
    std::vector<Token> tokens_;
    const Sources& sources_;
    Atoms& atoms_;
    Ast& ast_;
    Diagnostics& diagnostics_;
    ParseLayout* layout_ = nullptr;
    size_t position_ = 0;
    unsigned depth_ = 0;
    // Parse errors reported so far (including suppressed ones): a node whose parse saw
    // the count change is marked Recovered.
    size_t errors_ = 0;
    // Offset of the last reported error; a second error at the same token is noise.
    uint32_t last_error_ = UINT32_MAX;
    bool logical_ = false;
    // Inside a generator body (not a nested closure), where `yield` starts a statement.
    bool generator_ = false;
    bool no_trailing_ = false;
    NodeId layout_region(NodeId node, size_t start, bool boundary) {
        if (layout_) {
            auto end = position_;
            while (end > start && (tokens_[end - 1].kind == TokenKind::Newline ||
                                   tokens_[end - 1].kind == TokenKind::Semicolon)) {
                --end;
            }
            if (end > start) {
                auto span = joined(tokens_[start].span, tokens_[end - 1].span);
                // Prefix &* splits its token in place. The node still retains
                // the original start, before the token advances to its * half.
                if (node) {
                    span.begin = std::min(span.begin, ast_[node].span.begin);
                }
                layout_->regions.push_back({node, span, boundary});
            }
        }
        return node;
    }
    struct LogicalContext {
        bool& flag;
        bool previous;
        LogicalContext(bool& flag, bool value) : flag(flag), previous(flag) {
            flag = value;
        }
        ~LogicalContext() {
            flag = previous;
        }
    };

    struct Depth {
        Parser& parser;
        explicit Depth(Parser& parser) : parser(parser) {
            if (parser.depth_ >= 256) {
                parser.fail(parser.current(), "syntax nesting exceeds the limit of 256");
            }
            ++parser.depth_;
        }
        ~Depth() {
            --parser.depth_;
        }
    };
    const Token& current(size_t ahead = 0) const {
        return tokens_[std::min(position_ + ahead, tokens_.size() - 1)];
    }
    bool at(TokenKind kind) const {
        return current().kind == kind;
    }
    bool word(std::string_view text) const {
        return at(TokenKind::Identifier) && atoms_.get(current().atom) == text;
    }
    bool package_modifier() const {
        if (!word("package")) {
            return false;
        }
        const auto& next = current(1);
        switch (next.kind) {
        case TokenKind::Func:
        case TokenKind::Struct:
        case TokenKind::Enum:
        case TokenKind::Protocol:
        case TokenKind::Let:
        case TokenKind::Var:
        case TokenKind::Static:
        case TokenKind::Mutating:
        case TokenKind::Unsafe:
        case TokenKind::Const:
        case TokenKind::Typealias:
        case TokenKind::Public:
        case TokenKind::Private:
        case TokenKind::Internal:
            return true;
        case TokenKind::Identifier: {
            auto spelling = atoms_.get(next.atom);
            return spelling == "safe" || spelling == "async" || spelling == "noncopyable" ||
                   spelling == "immovable" || spelling == "scoped" || spelling == "union" ||
                   spelling == "effect" || spelling == "attribute" || spelling == "consuming" ||
                   spelling == "suspend" || spelling == "spec" || spelling == "proof" ||
                   (spelling == "asm" && current(2).kind == TokenKind::Func);
        }
        default:
            return false;
        }
    }
    Token take() {
        Token result = current();
        if (!at(TokenKind::End)) {
            ++position_;
        }
        return result;
    }
    bool accept(TokenKind kind) {
        if (!at(kind)) {
            return false;
        }
        take();
        return true;
    }
    // The lexer leaves `16b` after a dot for a structured asm block. Where a tuple index
    // or field is expected instead, it is the malformed integer it always was.
    void index_token() {
        if (!at(TokenKind::AsmWord)) {
            return;
        }
        auto span = current().span;
        auto text = sources_.text(span);
        span.begin += static_cast<uint32_t>(text.find_first_not_of("0123456789"));
        span.end = span.begin + 1;
        diagnostics_.error(
            "E0109", span,
            "invalid digit in integer literal; use digits valid for its base (no suffixes)");
        ++errors_;
        tokens_[position_].kind = TokenKind::Integer;
    }
    void report(SourceSpan span, std::string message, std::string code = "E0101",
                std::vector<Label> labels = {}, std::vector<FixIt> fixes = {}) {
        ++errors_;
        if (span.begin == last_error_) {
            return;
        }
        last_error_ = span.begin;
        diagnostics_.emit({Severity::Error,
                           std::move(code),
                           std::move(message),
                           span,
                           std::move(labels),
                           {},
                           std::move(fixes)});
    }
    [[noreturn]] void fail(Token token, std::string message, std::string code = "E0101") {
        report(token.span, std::move(message), std::move(code));
        throw ParseFailure{};
    }
    void mark(Node& node, size_t errors) const {
        if (errors_ != errors) {
            node.marks |= Recovered;
        }
    }
    // Keywords that only start statements: an expression or list never contains them,
    // so recovery inside one stops there.
    bool statement_keyword() const {
        switch (current().kind) {
        case TokenKind::Let:
        case TokenKind::Var:
        case TokenKind::Return:
        case TokenKind::If:
        case TokenKind::While:
        case TokenKind::For:
        case TokenKind::Guard:
        case TokenKind::Switch:
        case TokenKind::Defer:
        case TokenKind::Break:
        case TokenKind::Continue:
            return true;
        default:
            return false;
        }
    }
    // Stop recovery at a declaration so an unclosed construct cannot swallow the
    // next function.
    bool declaration_follows() const {
        // `@name` starts an attribute; a spaced `@ b` is a misplaced matrix product.
        if (at(TokenKind::At)) {
            return current(1).kind == TokenKind::Identifier &&
                   current(1).span.begin == current().span.end;
        }
        for (size_t ahead = 0; ahead < 8; ++ahead) {
            const auto& token = current(ahead);
            switch (token.kind) {
            case TokenKind::Func:
            case TokenKind::Struct:
            case TokenKind::Enum:
            case TokenKind::Protocol:
            case TokenKind::Import:
            case TokenKind::Extension:
            case TokenKind::Typealias:
            case TokenKind::Associatedtype:
                return true;
            case TokenKind::Public:
            case TokenKind::Private:
            case TokenKind::Internal:
            case TokenKind::Static:
            case TokenKind::Mutating:
            case TokenKind::Unsafe:
            case TokenKind::Const:
                continue;
            case TokenKind::Identifier: {
                auto spelling = atoms_.get(token.atom);
                if ((spelling == "union" || spelling == "attribute" || spelling == "effect") &&
                    current(ahead + 1).kind == TokenKind::Identifier) {
                    return true;
                }
                if (spelling == "asm" && current(ahead + 1).kind == TokenKind::Func) {
                    return true;
                }
                if (spelling == "package" || spelling == "safe" || spelling == "async" ||
                    spelling == "spec" || spelling == "proof" || spelling == "consuming" ||
                    spelling == "noncopyable" || spelling == "immovable" || spelling == "scoped" ||
                    spelling == "borrowing") {
                    continue;
                }
                return false;
            }
            default:
                return false;
            }
        }
        return false;
    }
    bool type_declaration_at_line_start() const {
        const auto& token = current();
        const auto& text = sources_.file(token.span.file).text;
        if (token.span.begin != 0 && text[token.span.begin - 1] != '\n' &&
            text[token.span.begin - 1] != '\r') {
            return false;
        }
        for (size_t ahead = 0; ahead < 8; ++ahead) {
            switch (current(ahead).kind) {
            case TokenKind::Struct:
            case TokenKind::Enum:
            case TokenKind::Protocol:
            case TokenKind::Import:
            case TokenKind::Extension:
                return true;
            case TokenKind::Public:
            case TokenKind::Private:
            case TokenKind::Internal:
            case TokenKind::Unsafe:
                continue;
            case TokenKind::Identifier: {
                auto spelling = atoms_.get(current(ahead).atom);
                auto after = current(ahead + 2).kind;
                if ((spelling == "union" || spelling == "effect") &&
                    current(ahead + 1).kind == TokenKind::Identifier &&
                    (spelling == "union" || after == TokenKind::LBrace ||
                     after == TokenKind::Colon || after == TokenKind::Less)) {
                    return true;
                }
                if (spelling == "package" || spelling == "safe" || spelling == "noncopyable" ||
                    spelling == "immovable" || spelling == "scoped") {
                    continue;
                }
                return false;
            }
            default:
                return false;
            }
        }
        return false;
    }
    enum class Skip { Statement, Item, Parameter, Arm };
    void skip(Skip mode) {
        unsigned depth = 0;
        while (!at(TokenKind::End) && !declaration_follows()) {
            auto kind = current().kind;
            bool closer = kind == TokenKind::RBrace || kind == TokenKind::RParen ||
                          kind == TokenKind::RBracket;
            // Statements, members and arms live in braces: a stray ')' or ']' is skipped.
            bool enclosing = kind == TokenKind::RBrace ||
                             (closer && (mode == Skip::Item || mode == Skip::Parameter));
            if (depth == 0) {
                if (enclosing ||
                    (mode == Skip::Statement &&
                     (kind == TokenKind::Newline || kind == TokenKind::Semicolon)) ||
                    ((mode == Skip::Item || mode == Skip::Parameter) &&
                     (kind == TokenKind::Comma || statement_keyword())) ||
                    (mode == Skip::Parameter &&
                     (kind == TokenKind::LBrace || kind == TokenKind::Arrow)) ||
                    (mode == Skip::Arm &&
                     (kind == TokenKind::Case || kind == TokenKind::Default))) {
                    return;
                }
            }
            if (kind == TokenKind::LBrace || kind == TokenKind::LParen ||
                kind == TokenKind::LBracket) {
                ++depth;
            } else if (closer && depth) {
                --depth;
            }
            take();
        }
    }
    // Give back newlines consumed while seeking a missing closer so the enclosing
    // statement still ends at them.
    SourceSpan expect_close(TokenKind closer, SourceSpan opener) {
        if (at(closer)) {
            return take().span;
        }
        report(current().span,
               "expected " + std::string(spelling(closer)) + ", found " +
                   std::string(spelling(current().kind)),
               "E0101",
               {{opener, "this '" + std::string(spelling(opening(closer))) + "' is not closed"}});
        while (position_ > 0 && tokens_[position_ - 1].kind == TokenKind::Newline &&
               !at(TokenKind::RBrace)) {
            --position_;
        }
        return position_ ? tokens_[position_ - 1].span : opener;
    }
    static TokenKind opening(TokenKind closer) {
        switch (closer) {
        case TokenKind::RBrace:
            return TokenKind::LBrace;
        case TokenKind::RBracket:
            return TokenKind::LBracket;
        default:
            return TokenKind::LParen;
        }
    }
    template <class Stop> std::vector<NodeId> statement_list(Stop stop, bool values = false) {
        LogicalContext trailing(no_trailing_, false);
        std::vector<NodeId> statements;
        separators();
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !stop() && !declaration_follows() &&
               !diagnostics_.full()) {
            auto before = position_;
            try {
                if (values && (at(TokenKind::If) || at(TokenKind::Switch))) {
                    auto value = expression();
                    Node wrapper{NodeKind::ExpressionStatement, ast_[value].span};
                    wrapper.set_operand(value);
                    statements.push_back(ast_.add(wrapper));
                    end_statement();
                } else {
                    statements.push_back(statement());
                }
            } catch (ParseFailure&) {
                skip(Skip::Statement);
            }
            if (position_ == before && !at(TokenKind::End) && !at(TokenKind::RBrace) &&
                !declaration_follows()) {
                take();
            }
            separators();
        }
        return statements;
    }
    Token expect(TokenKind kind) {
        if (!at(kind)) {
            fail(current(), "expected " + std::string(spelling(kind)) + ", found " +
                                std::string(spelling(current().kind)));
        }
        return take();
    }
    void separators() {
        while (at(TokenKind::Newline) || at(TokenKind::Semicolon)) {
            if (layout_ && at(TokenKind::Semicolon)) {
                layout_->separators.push_back(current().span);
            }
            take();
        }
    }
    void newlines() {
        while (accept(TokenKind::Newline)) {
        }
        if (layout_) {
            layout_->break_before.push_back(current().span.begin);
        }
    }
    // Whether a statement may begin at `kind`: a `;` inserted before it then separates two
    // statements instead of splitting an operator off one (`x ^ = y` is not `x; ^ = y`).
    static bool begins_statement(TokenKind kind) {
        if (kind >= TokenKind::Identifier && kind <= TokenKind::Type) {
            return kind != TokenKind::StringMiddle && kind != TokenKind::StringTail &&
                   kind != TokenKind::Else && kind != TokenKind::In && kind != TokenKind::Where;
        }
        switch (kind) {
        case TokenKind::LParen:
        case TokenKind::LBracket:
        case TokenKind::At:
        case TokenKind::Hash:
        case TokenKind::Dot:
        case TokenKind::Minus:
        case TokenKind::Bang:
        case TokenKind::Tilde:
        case TokenKind::Amp:
            return true;
        default:
            return false;
        }
    }
    void end_statement() {
        if (at(TokenKind::RBrace) || at(TokenKind::End) || at(TokenKind::Case) ||
            at(TokenKind::Default)) {
            return;
        }
        if (!at(TokenKind::Newline) && !at(TokenKind::Semicolon)) {
            auto insertion = current().span;
            insertion.end = insertion.begin;
            report(current().span, "expected a newline or ';' after the statement", "E0101", {},
                   {{insertion, "; ", begins_statement(current().kind)}});
            skip(Skip::Statement);
        }
        separators();
    }
    // Comparisons and shifts cannot be size operators because > and >> close generic lists.
    // A leading parenthesis is a size only when an integer or following operator proves it.
    NodeId generic_argument() {
        if (word("_")) {
            return ast_.add(Node{NodeKind::InferredArgument, take().span});
        }
        if (at(TokenKind::True) || at(TokenKind::False)) {
            auto flag = take();
            Node node{NodeKind::Boolean, flag.span};
            node.op = flag.kind;
            return ast_.add(node);
        }
        auto first = at(TokenKind::Integer) || grouped_size() ? size_operand() : type();
        return size_arithmetic(first, precedence(TokenKind::Plus));
    }
    bool grouped_size() const {
        if (!at(TokenKind::LParen)) {
            return false;
        }
        if (current(1).kind == TokenKind::Integer) {
            return true;
        }
        unsigned open = 0;
        for (size_t i = position_; i < tokens_.size() && i < position_ + 256; ++i) {
            auto kind = tokens_[i].kind;
            if (kind == TokenKind::LParen) {
                ++open;
            } else if (kind == TokenKind::RParen && !--open) {
                return i + 1 < tokens_.size() && size_operator(tokens_[i + 1].kind);
            } else if (kind == TokenKind::End || kind == TokenKind::Newline) {
                return false;
            }
        }
        return false;
    }
    static bool size_operator(TokenKind kind) {
        return kind == TokenKind::Plus || kind == TokenKind::Minus || kind == TokenKind::Star ||
               kind == TokenKind::Slash || kind == TokenKind::Percent;
    }
    NodeId size_arithmetic(NodeId lhs, int minimum) {
        Depth depth(*this);
        while (size_operator(current().kind) && precedence(current().kind) >= minimum) {
            auto op = take();
            auto rhs = size_operand();
            while (size_operator(current().kind) &&
                   precedence(current().kind) > precedence(op.kind)) {
                rhs = size_arithmetic(rhs, precedence(op.kind) + 1);
            }
            Node binary{NodeKind::Binary, joined(ast_[lhs].span, ast_[rhs].span)};
            binary.op = op.kind;
            binary.set_lhs(lhs);
            binary.set_rhs(rhs);
            lhs = ast_.add(binary);
        }
        return lhs;
    }
    NodeId size_operand() {
        if (at(TokenKind::Integer)) {
            return ast_.add(Node{NodeKind::Integer, take().span});
        }
        if (at(TokenKind::LParen)) {
            auto open = take();
            auto inner = size_arithmetic(size_operand(), precedence(TokenKind::Plus));
            expect_close(TokenKind::RParen, open.span);
            return inner;
        }
        return type();
    }
    bool close_angle() {
        if (accept(TokenKind::Greater)) {
            return true;
        }
        if (at(TokenKind::ShiftRight)) {
            // The first '>' ends this type; leave the second for its enclosing type.
            tokens_[position_].kind = TokenKind::Greater;
            ++tokens_[position_].span.begin;
            return true;
        }
        return false;
    }
    std::vector<NodeId> generic_parameters() {
        std::vector<NodeId> result;
        if (!accept(TokenKind::Less)) {
            return result;
        }
        do {
            newlines();
            Node parameter{NodeKind::GenericParameter, current().span};
            if (accept(TokenKind::Const)) {
                parameter.marks |= ValueParameter;
            } else if (word("effect") && current(1).kind == TokenKind::Identifier) {
                take();
                parameter.set_effect_parameter();
            } else if (word("extent") && current(1).kind == TokenKind::Identifier) {
                take();
                parameter.set_extent_parameter();
            }
            auto name = expect(TokenKind::Identifier);
            parameter.name = name.atom;
            parameter.name_offset = name.span.begin;
            parameter.span = name.span;
            if (accept(TokenKind::Colon)) {
                auto bound = [&]() {
                    if (accept(TokenKind::Question)) {
                        auto token = expect(TokenKind::Identifier);
                        auto spelling = atoms_.get(token.atom);
                        if (spelling != "Sized" && spelling != "Owned" && spelling != "Movable" &&
                            spelling != "Storable") {
                            fail(token, "use '?Sized', '?Owned', '?Storable' or '?Movable' to "
                                        "relax a generic type requirement");
                        }
                        Node result{NodeKind::Type, token.span};
                        result.name = token.atom;
                        result.op = TokenKind::Question;
                        result.marks = spelling == "Owned"   ? MaybeScoped
                                       : spelling == "Sized" ? Unsized
                                                             : NodeMark{};
                        return ast_.add(result);
                    }
                    return type();
                };
                std::vector<NodeId> constraints{bound()};
                while (accept(TokenKind::Amp)) {
                    constraints.push_back(bound());
                }
                Node annotation{NodeKind::Type, ast_[constraints[0]].span};
                annotation.name = atoms_.intern("Constraints");
                annotation.children = ast_.list(constraints);
                parameter.set_annotation(ast_.add(annotation));
            }
            result.push_back(ast_.add(parameter));
        } while (accept(TokenKind::Comma));
        if (!close_angle()) {
            fail(current(), "expected '>' after generic parameters");
        }
        return result;
    }
    // A pointer operand includes postfix '?' but needs grouping around a function type.
    NodeId type(bool allow_function = true) {
        Depth depth(*this);
        Token start = current();
        if (at(TokenKind::Hash)) {
            return directive();
        }
        Node node{NodeKind::Type, start.span};
        if (accept(TokenKind::Unsafe)) {
            node.modifiers |= Unsafe;
        }
        if (word("stdcall") && current(1).kind == TokenKind::LParen) {
            take();
            node.modifiers |= Stdcall;
        }
        // Keep a type named 'some' usable before a body, a clause or a delimiter.
        bool opaque = word("some") && current(1).kind == TokenKind::Identifier;
        if (opaque) {
            auto next = atoms_.get(current(1).atom);
            opaque = next != "from" && next != "uses" && next != "where" && next != "requires" &&
                     next != "ensures" && next != "decreases" && next != "modifies";
        }
        if (word("any") || opaque) {
            take();
            node.kind = opaque ? NodeKind::OpaqueResult : NodeKind::DynamicType;
            auto token = expect(TokenKind::Identifier);
            Node protocol{NodeKind::Type, token.span};
            protocol.name_offset = token.span.begin;
            std::string qualified(atoms_.get(token.atom));
            while (accept(TokenKind::Dot)) {
                auto component = expect(TokenKind::Identifier);
                qualified += "." + std::string(atoms_.get(component.atom));
                protocol.span = joined(protocol.span, component.span);
            }
            protocol.name = atoms_.intern(qualified);
            node.set_dynamic_protocol(ast_.add(protocol));
            node.span = joined(start.span, protocol.span);
            std::vector<NodeId> bindings;
            if (accept(TokenKind::Less)) {
                do {
                    newlines();
                    if (qualified == "Call" || qualified == "CallMut" || qualified == "CallOnce") {
                        bindings.push_back(type());
                        break;
                    }
                    auto member = expect(TokenKind::Identifier);
                    Node binding{NodeKind::DynamicBinding, member.span};
                    binding.name = member.atom;
                    binding.name_offset = member.span.begin;
                    expect(TokenKind::Equal);
                    auto value = type();
                    binding.set_annotation(value);
                    binding.span = joined(member.span, ast_[value].span);
                    bindings.push_back(ast_.add(binding));
                } while (accept(TokenKind::Comma));
                newlines();
                auto close = current().span;
                if (!close_angle()) {
                    fail(current(), "expected '>' after associated bindings");
                }
                close.end = close.begin + 1;
                node.span = joined(start.span, close);
            }
            node.children = ast_.list(bindings);
            std::vector<NodeId> capabilities;
            while (accept(TokenKind::Amp)) {
                bool maybe = opaque && accept(TokenKind::Question);
                auto capability = expect(TokenKind::Identifier);
                Node bound{NodeKind::Type, capability.span};
                if (maybe) {
                    bound.marks |= MaybeScoped;
                }
                bound.name = capability.atom;
                bound.name_offset = capability.span.begin;
                capabilities.push_back(ast_.add(bound));
                node.span = joined(start.span, capability.span);
            }
            node.constraints = ast_.list(capabilities);
        } else if (accept(TokenKind::Star)) {
            bool writable = word("mut");
            if (writable) {
                take();
            }
            node.name = atoms_.intern(writable ? "UnsafeMutablePointer" : "UnsafePointer");
            auto element = type(false);
            node.children = ast_.list({element});
            node.span = joined(start.span, ast_[element].span);
            return ast_.add(node);
        } else if (accept(TokenKind::LBracket)) {
            node.name = atoms_.intern("Array");
            node.children = ast_.list({type()});
            if (at(TokenKind::Semicolon)) {
                auto separator = take();
                node.name = atoms_.intern("FixedArray");
                if (at(TokenKind::RBracket)) {
                    node.set_extent(ast_.add(Node{NodeKind::InferredArgument, separator.span}));
                } else {
                    node.set_extent(expression(2));
                }
            }
            node.span = joined(start.span, expect(TokenKind::RBracket).span);
        } else if (accept(TokenKind::LParen)) {
            node.name = atoms_.intern("Tuple");
            std::vector<NodeId> parts;
            bool comma = false;
            newlines();
            while (!at(TokenKind::RParen)) {
                if (accept(TokenKind::RangeClosed)) {
                    node.marks |= CVariadic;
                    break;
                }
                Node parameter{NodeKind::Parameter, current().span};
                bool named = at(TokenKind::Identifier) && current(1).kind == TokenKind::Colon;
                if (named) {
                    parameter.name = take().atom;
                    take();
                }
                if (accept(TokenKind::Inout)) {
                    parameter.modifiers |= Inout;
                } else if (out_mode()) {
                    take();
                    parameter.modifiers |= Out;
                } else if (word("borrowing")) {
                    take();
                    parameter.modifiers |= Borrowing;
                }
                auto annotation = type();
                if (named || parameter.modifiers) {
                    parameter.set_annotation(annotation);
                    parameter.span = joined(parameter.span, ast_[annotation].span);
                    parts.push_back(ast_.add(parameter));
                } else {
                    parts.push_back(annotation);
                }
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                comma = true;
                newlines();
            }
            node.span = joined(start.span, expect(TokenKind::RParen).span);
            if (!allow_function && at(TokenKind::Arrow)) {
                fail(current(), "a function type used as a raw pointee requires grouping; "
                                "write '*((A) -> B)' for a pointer to a function-pointer value, "
                                "or '(A) -> *B' for a function returning a pointer");
            }
            if (accept(TokenKind::Arrow)) {
                node.name = atoms_.intern("Function");
                node.children = ast_.list(parts);
                node.set_annotation(type());
                node.set_borrow_sources(dependencies(node.marks));
                node.span = joined(node.span, ast_[node.annotation()].span);
                if (auto effects = uses_clause(true)) {
                    node.set_effects(effects);
                    node.span = joined(node.span, ast_[effects].span);
                }
            } else if (node.modifiers & Stdcall) {
                fail(start, "stdcall requires a function signature");
            } else if (node.marks & CVariadic) {
                fail(start, "C variadics require a function signature");
            } else if (std::any_of(parts.begin(), parts.end(), [&](NodeId id) {
                           return ast_[id].kind == NodeKind::Parameter;
                       })) {
                fail(start, "parameter names and conventions require a function type");
            } else if (parts.size() == 1 && !comma) {
                node.name = {};
                node.marks |= Grouped;
                node.set_grouped_type(parts.front());
            } else {
                node.children = ast_.list(parts);
            }
        } else {
            auto name = at(TokenKind::Type) ? take() : expect(TokenKind::Identifier);
            node.name = name.atom;
            node.name_offset = name.span.begin;
            node.span = joined(start.span, name.span);
            std::string qualified(atoms_.get(name.atom));
            while (accept(TokenKind::Dot)) {
                auto component = expect(TokenKind::Identifier);
                qualified += "." + std::string(atoms_.get(component.atom));
                node.span = joined(start.span, component.span);
            }
            node.name = atoms_.intern(qualified);
            if (accept(TokenKind::Less)) {
                std::vector<NodeId> arguments;
                do {
                    newlines();
                    arguments.push_back(generic_argument());
                } while (accept(TokenKind::Comma));
                node.children = ast_.list(arguments);
                auto close = current().span;
                if (!close_angle()) {
                    fail(current(), "expected '>' after type arguments");
                }
                close.end = close.begin + 1;
                node.span = joined(start.span, close);
            }
        }
        if (at(TokenKind::LParen)) {
            auto open = take();
            auto errors = errors_;
            node.kind = NodeKind::Name;
            node.generics = node.children;
            node.children = {};
            Node call{NodeKind::Call, node.span};
            call.set_callee(ast_.add(node));
            call.children = arguments(open.span);
            call.span = joined(start.span, tokens_[position_ - 1].span);
            mark(call, errors);
            node = call;
        }
        while (accept(TokenKind::Dot)) {
            auto component = expect(TokenKind::Identifier);
            Node projection{NodeKind::TypeMember, joined(node.span, component.span)};
            projection.name = component.atom;
            projection.name_offset = component.span.begin;
            projection.set_projected_base(ast_.add(node));
            node = projection;
        }
        if (at(TokenKind::Question)) {
            node.span = joined(node.span, take().span);
            node.marks |= Optional;
        }
        return ast_.add(node);
    }
    Slice where_clause() {
        std::vector<NodeId> constraints;
        if (!accept(TokenKind::Where)) {
            return ast_.list(constraints);
        }
        do {
            newlines();
            Node constraint{NodeKind::TypeConstraint, current().span};
            if (accept(TokenKind::Const)) {
                LogicalContext trailing(no_trailing_, true);
                constraint.modifiers |= CompileTime;
                constraint.set_lhs(expression());
                constraint.span = joined(constraint.span, ast_[constraint.lhs()].span);
                constraints.push_back(ast_.add(constraint));
                newlines();
                continue;
            }
            constraint.set_lhs(type());
            if (accept(TokenKind::Colon)) {
                constraint.op = TokenKind::Colon;
                std::vector<NodeId> bounds{type()};
                while (accept(TokenKind::Amp)) {
                    bounds.push_back(type());
                }
                constraint.children = ast_.list(bounds);
                constraint.span = joined(constraint.span, ast_[bounds.back()].span);
            } else {
                expect(TokenKind::EqualEqual);
                constraint.op = TokenKind::EqualEqual;
                constraint.set_rhs(type());
                constraint.span = joined(constraint.span, ast_[constraint.rhs()].span);
            }
            constraints.push_back(ast_.add(constraint));
            newlines();
        } while (accept(TokenKind::Comma));
        return ast_.list(constraints);
    }
    Slice attributes() {
        std::vector<NodeId> result;
        while (accept(TokenKind::At)) {
            auto name = expect(TokenKind::Identifier);
            Node attribute{NodeKind::Attribute, name.span};
            attribute.name_offset = name.span.begin;
            std::string qualified(atoms_.get(name.atom));
            while (accept(TokenKind::Dot)) {
                qualified += "." + std::string(atoms_.get(expect(TokenKind::Identifier).atom));
            }
            attribute.name = atoms_.intern(qualified);
            if (atoms_.get(name.atom) == "verify") {
                ast_.has_verification = true;
            }
            if (at(TokenKind::LParen)) {
                auto open = take();
                auto errors = errors_;
                attribute.children = arguments(open.span);
                mark(attribute, errors);
            }
            result.push_back(ast_.add(attribute));
            newlines();
        }
        return ast_.list(result);
    }
    NodeModifier modifiers() {
        NodeModifier written{};
        for (;;) {
            if (accept(TokenKind::Public)) {
                written |= Public;
            } else if (accept(TokenKind::Private)) {
                written |= Private;
            } else if (accept(TokenKind::Internal)) {
                written |= Internal;
            } else if (package_modifier()) {
                take();
                written |= Package;
            } else if (accept(TokenKind::Unsafe)) {
                written |= Unsafe;
            } else if (word("safe")) {
                take();
                written |= Safe;
            } else if (accept(TokenKind::Static)) {
                written |= Static;
            } else if (at(TokenKind::Const) && current(1).kind == TokenKind::Func) {
                take();
                written |= CompileTime;
            } else if (accept(TokenKind::Mutating)) {
                written |= Mutating;
            } else if (word("consuming") && (current(1).kind == TokenKind::Func ||
                                             current(1).kind == TokenKind::Mutating ||
                                             current(1).kind == TokenKind::Static)) {
                take();
                written |= Consuming;
            } else if (word("noncopyable")) {
                take();
                written |= Noncopyable;
            } else if (word("immovable")) {
                take();
                written |= Immovable;
            } else if (word("scoped")) {
                take();
                written |= Scoped;
            } else if (word("borrowing")) {
                take();
                written |= Borrowing;
            } else if (word("async") && current(1).kind == TokenKind::Func) {
                take();
                written |= Async;
            } else if (word("suspend") && current(1).kind == TokenKind::Func) {
                take();
                written |= Suspend;
            } else if (word("spec") && current(1).kind == TokenKind::Func) {
                take();
                written |= Specification;
                ast_.has_verification = true;
            } else if (word("proof") && current(1).kind == TokenKind::Func) {
                take();
                written |= Proof;
                ast_.has_verification = true;
            } else {
                return written;
            }
        }
    }
    Slice contracts(bool loop = false) {
        LogicalContext context(logical_, true);
        LogicalContext trailing(no_trailing_, true);
        std::vector<NodeId> clauses;
        newlines();
        while (
            word("decreases") ||
            (loop ? word("invariant") : word("requires") || word("ensures") || word("modifies"))) {
            auto start = take();
            Node clause{NodeKind::Contract, start.span};
            ast_.has_verification = true;
            clause.name = start.atom;
            std::vector<NodeId> expressions;
            do {
                newlines();
                expressions.push_back(expression());
            } while (accept(TokenKind::Comma));
            clause.children = ast_.list(expressions);
            clause.span = joined(start.span, ast_[expressions.back()].span);
            clauses.push_back(ast_.add(clause));
            newlines();
        }
        return ast_.list(clauses);
    }
    void raw_value(Node& item) {
        if (accept(TokenKind::Equal)) {
            item.set_initializer(expression());
            item.span = joined(item.span, ast_[item.initializer()].span);
        }
    }
    NodeId parameter() {
        auto first = expect(TokenKind::Identifier);
        Node parameter{NodeKind::Parameter, first.span};
        parameter.name = first.atom;
        parameter.label = first.atom;
        parameter.name_offset = first.span.begin;
        if (at(TokenKind::Identifier)) {
            auto second = take();
            parameter.name = second.atom;
            parameter.name_offset = second.span.begin;
        }
        expect(TokenKind::Colon);
        if (accept(TokenKind::Inout)) {
            parameter.modifiers |= Inout;
        } else if (out_mode()) {
            take();
            parameter.modifiers |= Out;
        } else if (word("borrowing")) {
            take();
            parameter.modifiers |= Borrowing;
        }
        parameter.set_annotation(type());
        if (accept(TokenKind::Equal)) {
            parameter.set_initializer(expression());
        }
        return ast_.add(parameter);
    }
    std::vector<NodeId> parameter_list(SourceSpan open, NodeMark* marks = nullptr) {
        std::vector<NodeId> parameters;
        newlines();
        while (!at(TokenKind::RParen) && !at(TokenKind::End) && !at(TokenKind::LBrace) &&
               !at(TokenKind::Arrow) && !at(TokenKind::RBrace) && !statement_keyword() &&
               !declaration_follows()) {
            if (marks && accept(TokenKind::RangeClosed)) {
                *marks |= CVariadic;
                break;
            }
            try {
                parameters.push_back(parameter());
            } catch (ParseFailure&) {
                skip(Skip::Parameter);
            }
            newlines();
            if (!accept(TokenKind::Comma)) {
                break;
            }
            newlines();
        }
        expect_close(TokenKind::RParen, open);
        return parameters;
    }
    NodeId function(NodeModifier written) {
        LogicalContext context(logical_, written & (Specification | Proof));
        auto errors = errors_;
        auto start = expect(TokenKind::Func);
        auto name = expect(TokenKind::Identifier);
        Node node{NodeKind::Function, start.span};
        node.name = name.atom;
        node.name_offset = name.span.begin;
        node.modifiers = written;
        node.generics = ast_.list(generic_parameters());
        auto open = expect(TokenKind::LParen);
        auto parameters = parameter_list(open.span, &node.marks);
        node.children = ast_.list(parameters);
        for (auto parameter : parameters) {
            auto value = ast_[parameter].initializer();
            if (value && (written & (Specification | Proof))) {
                diagnostics_.error("E0239", ast_[value].span,
                                   "specification and proof functions take every argument "
                                   "explicitly");
            }
        }
        newlines();
        if (accept(TokenKind::Arrow)) {
            newlines();
            // `-> yields T`: contextual, so a type named `yields` still parses.
            auto after = current(1).kind;
            if (word("yields") && (after == TokenKind::Identifier || after == TokenKind::LParen ||
                                   after == TokenKind::LBracket)) {
                take();
                node.marks |= Generator;
            }
            node.set_return_type(type());
        }
        newlines();
        node.set_borrow_sources(dependencies(node.marks));
        newlines();
        node.set_effects(uses_clause(false));
        newlines();
        node.constraints = where_clause();
        node.contracts = contracts();
        if (at(TokenKind::LBrace)) {
            bool yielding = node.marks & Generator;
            if (node.effects()) {
                for (auto entry : ast_.children(node.effects())) {
                    yielding |=
                        ast_[entry].children.count && atoms_.get(ast_[entry].name) == "Yield";
                }
            }
            LogicalContext generator(generator_, yielding);
            auto body = block();
            node.set_body(body);
            node.span = joined(start.span, ast_[body].span);
        }
        mark(node, errors);
        return ast_.add(node);
    }
    NodeId enum_payload() {
        Token label;
        bool labeled = at(TokenKind::Identifier) && current(1).kind == TokenKind::Colon;
        if (labeled) {
            label = take();
            take();
        }
        auto result = type();
        if (labeled) {
            Node payload{NodeKind::Field, joined(label.span, ast_[result].span)};
            payload.name = label.atom;
            payload.name_offset = label.span.begin;
            payload.set_annotation(result);
            return ast_.add(payload);
        }
        return result;
    }
    NodeId model_block() {
        Depth depth(*this);
        auto open = expect(TokenKind::LBrace);
        Node result{NodeKind::Block, open.span};
        std::vector<NodeId> items;
        separators();
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !diagnostics_.full()) {
            auto position = position_;
            try {
                items.push_back(model_statement());
            } catch (ParseFailure&) {
                skip(Skip::Statement);
            }
            if (position_ == position && !at(TokenKind::RBrace) && !at(TokenKind::End)) {
                take();
            }
            separators();
        }
        result.children = ast_.list(items);
        result.span = joined(open.span, expect_close(TokenKind::RBrace, open.span));
        return ast_.add(result);
    }
    NodeId model_statement() {
        auto start = position_;
        return layout_region(model_statement_impl(), start, true);
    }
    NodeId model_statement_impl() {
        Depth depth(*this);
        if (at(TokenKind::Switch)) {
            auto start = take();
            Node result{NodeKind::Switch, start.span};
            {
                LogicalContext trailing(no_trailing_, true);
                result.set_operand(expression());
            }
            newlines();
            auto open = expect(TokenKind::LBrace);
            separators();
            std::vector<NodeId> arms;
            while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !diagnostics_.full()) {
                auto keyword = expect(TokenKind::Case);
                Node arm{NodeKind::SwitchArm, keyword.span};
                arm.children = ast_.list({pattern(false)});
                expect(TokenKind::Colon);
                separators();
                std::vector<NodeId> statements;
                while (!at(TokenKind::Case) && !at(TokenKind::RBrace) && !at(TokenKind::End) &&
                       !diagnostics_.full()) {
                    statements.push_back(model_statement());
                    separators();
                }
                Node body{NodeKind::Block, keyword.span};
                body.children = ast_.list(statements);
                if (!statements.empty()) {
                    body.span = joined(keyword.span, ast_[statements.back()].span);
                }
                arm.set_body(ast_.add(body));
                arms.push_back(ast_.add(arm));
            }
            result.children = ast_.list(arms);
            result.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
            return ast_.add(result);
        }
        if (word("next")) {
            auto start = take();
            auto field = expect(TokenKind::Identifier);
            Node result{NodeKind::ModelNext, start.span};
            result.name = field.atom;
            result.name_offset = field.span.begin;
            result.op = at(TokenKind::Where) ? take().kind : expect(TokenKind::Equal).kind;
            result.set_initializer(expression());
            result.span = joined(start.span, ast_[result.initializer()].span);
            end_statement();
            return ast_.add(result);
        }
        if (word("preserve")) {
            auto start = take();
            Node result{NodeKind::ModelPreserve, start.span};
            std::vector<NodeId> fields;
            do {
                auto field = expect(TokenKind::Identifier);
                Node reference{NodeKind::Name, field.span};
                reference.name = field.atom;
                reference.name_offset = field.span.begin;
                fields.push_back(ast_.add(reference));
            } while (accept(TokenKind::Comma));
            result.children = ast_.list(fields);
            result.span = joined(start.span, ast_[fields.back()].span);
            end_statement();
            return ast_.add(result);
        }
        if (at(TokenKind::Case)) {
            auto start = take();
            Node result{NodeKind::ModelOutcome, start.span};
            result.children = ast_.list({pattern(false)});
            if (accept(TokenKind::Where)) {
                LogicalContext trailing(no_trailing_, true);
                result.set_condition(expression());
            }
            newlines();
            result.set_body(model_block());
            result.span = joined(start.span, ast_[result.body()].span);
            return ast_.add(result);
        }
        if (at(TokenKind::If)) {
            auto start = take();
            Node result{NodeKind::If, start.span};
            {
                LogicalContext trailing(no_trailing_, true);
                result.set_condition(expression());
            }
            newlines();
            result.set_body(model_block());
            newlines();
            if (accept(TokenKind::Else)) {
                newlines();
                result.set_else_body(at(TokenKind::If) ? model_statement() : model_block());
            }
            result.span = joined(start.span, tokens_[position_ - 1].span);
            return ast_.add(result);
        }
        if (word("ensures") || word("requires")) {
            auto clauses = contracts();
            Node block{NodeKind::Block, ast_[ast_.children(clauses).front()].span};
            block.children = clauses;
            block.span = joined(block.span, ast_[ast_.children(clauses).back()].span);
            return ast_.add(block);
        }
        if (word("apply")) {
            auto start = take();
            Node result{NodeKind::ModelBinding, start.span};
            result.set_body(expression());
            result.span = joined(start.span, ast_[result.body()].span);
            end_statement();
            return ast_.add(result);
        }
        if (at(TokenKind::Return) && current(1).kind == TokenKind::Where) {
            auto start = take();
            Node result{NodeKind::Return, start.span};
            result.op = take().kind;
            result.set_operand(expression());
            result.span = joined(start.span, ast_[result.operand()].span);
            end_statement();
            return ast_.add(result);
        }
        return statement();
    }
    NodeId model_state(bool projection) {
        auto start = take();
        Node result{NodeKind::ModelState, start.span};
        if (projection) {
            auto open = expect(TokenKind::LParen);
            result.generics = ast_.list(parameter_list(open.span));
        }
        newlines();
        auto open = expect(TokenKind::LBrace);
        std::vector<NodeId> fields;
        separators();
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !diagnostics_.full()) {
            auto field = expect(TokenKind::Identifier);
            Node item{projection ? NodeKind::ModelProjection : NodeKind::Field, field.span};
            item.name = field.atom;
            item.name_offset = field.span.begin;
            if (projection) {
                expect(TokenKind::Equal);
                item.set_initializer(expression());
                item.span = joined(field.span, ast_[item.initializer()].span);
            } else {
                expect(TokenKind::Colon);
                item.set_annotation(type());
                item.span = joined(field.span, ast_[item.annotation()].span);
            }
            fields.push_back(ast_.add(item));
            end_statement();
            separators();
        }
        result.children = ast_.list(fields);
        result.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
        return ast_.add(result);
    }
    NodeId model_member(bool refinement) {
        auto start = position_;
        return layout_region(model_member_impl(refinement), start, true);
    }
    NodeId model_member_impl(bool refinement) {
        if (word("state")) {
            return model_state(refinement);
        }
        if (!refinement && word("predicate")) {
            auto start = take();
            auto identifier = expect(TokenKind::Identifier);
            Node predicate{NodeKind::ModelPredicate, start.span};
            predicate.name = identifier.atom;
            predicate.name_offset = identifier.span.begin;
            auto open = expect(TokenKind::LParen);
            predicate.children = ast_.list(parameter_list(open.span));
            predicate.contracts = contracts();
            predicate.set_body(block());
            predicate.span = joined(start.span, ast_[predicate.body()].span);
            return ast_.add(predicate);
        }
        if (!refinement && word("operation")) {
            auto start = take();
            auto identifier = expect(TokenKind::Identifier);
            Node operation{NodeKind::ModelOperation, start.span};
            operation.name = identifier.atom;
            operation.name_offset = identifier.span.begin;
            auto open = expect(TokenKind::LParen);
            operation.children = ast_.list(parameter_list(open.span));
            newlines();
            if (accept(TokenKind::Arrow)) {
                operation.set_return_type(type());
            }
            operation.contracts = contracts();
            operation.set_body(model_block());
            operation.span = joined(start.span, ast_[operation.body()].span);
            return ast_.add(operation);
        }
        if (!refinement && word("invariant")) {
            auto start = take();
            Node clause{NodeKind::Contract, start.span};
            clause.name = start.atom;
            clause.children = ast_.list({expression()});
            clause.span = joined(start.span, tokens_[position_ - 1].span);
            end_statement();
            return ast_.add(clause);
        }
        if (refinement && word("bind")) {
            auto start = take();
            Node binding{NodeKind::ModelBinding, start.span};
            binding.set_annotation(type());
            if (!word("to")) {
                fail(current(), "a model binding requires 'to Operation(arguments)'", "E0417");
            }
            take();
            {
                LogicalContext trailing(no_trailing_, true);
                binding.set_body(expression());
            }
            if (word("state")) {
                take();
                binding.set_else_body(expression());
            }
            newlines();
            std::vector<NodeId> clauses;
            if (word("returns")) {
                auto returns = take();
                Node clause{NodeKind::Contract, returns.span};
                clause.name = returns.atom;
                clause.children = ast_.list({expression()});
                clause.span = joined(returns.span, tokens_[position_ - 1].span);
                clauses.push_back(ast_.add(clause));
                newlines();
            }
            auto footprint = contracts();
            for (auto clause : ast_.children(footprint)) {
                clauses.push_back(clause);
            }
            binding.contracts = ast_.list(clauses);
            binding.span = joined(start.span, tokens_[position_ - 1].span);
            return ast_.add(binding);
        }
        if (refinement && word("trace")) {
            auto start = take();
            Node trace{NodeKind::ModelTrace, start.span};
            trace.set_annotation(type());
            trace.span = joined(start.span, ast_[trace.annotation()].span);
            end_statement();
            return ast_.add(trace);
        }
        return declaration(true);
    }
    NodeId model_declaration(NodeModifier written) {
        LogicalContext logical(logical_, true);
        auto start = take();
        bool refinement = word("refinement");
        if (!refinement && !word("model")) {
            fail(current(), "expected 'model' or 'refinement' after 'spec'", "E0416");
        }
        take();
        auto identifier = expect(TokenKind::Identifier);
        Node result{refinement ? NodeKind::SpecRefinement : NodeKind::SpecModel, start.span};
        result.modifiers = written | Specification;
        result.name = identifier.atom;
        result.name_offset = identifier.span.begin;
        result.generics = ast_.list(generic_parameters());
        if (refinement) {
            expect(TokenKind::Colon);
            result.set_annotation(type());
        }
        newlines();
        auto open = expect(TokenKind::LBrace);
        std::vector<NodeId> members;
        separators();
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !diagnostics_.full()) {
            auto position = position_;
            try {
                members.push_back(model_member(refinement));
            } catch (ParseFailure&) {
                skip(Skip::Statement);
            }
            if (position_ == position && !at(TokenKind::RBrace) && !at(TokenKind::End)) {
                take();
            }
            separators();
        }
        result.children = ast_.list(members);
        result.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
        ast_.has_models = ast_.has_verification = true;
        return ast_.add(result);
    }
    void declaration_list(std::vector<NodeId>& declarations, bool in_branch) {
        separators();
        while (!at(TokenKind::End) && !(in_branch && at(TokenKind::RBrace)) &&
               !diagnostics_.full()) {
            auto before = position_;
            try {
                auto id = declaration();
                auto kind = ast_[id].kind;
                if (in_branch && (kind == NodeKind::Import || kind == NodeKind::ModuleSafety)) {
                    report(
                        joined(tokens_[before].span, ast_[id].span),
                        kind == NodeKind::Import
                            ? "move this import outside 'const if' or into a target-specific file"
                            : "place the module safety directive at the start of the file",
                        "E0366");
                }
                declarations.push_back(id);
            } catch (ParseFailure&) {
                skip(Skip::Statement);
            }
            if (before == position_ && !at(TokenKind::End)) {
                take();
            }
            separators();
        }
    }
    NodeId declaration_block() {
        auto errors = errors_;
        auto open = expect(TokenKind::LBrace);
        std::vector<NodeId> declarations;
        declaration_list(declarations, true);
        Node block{NodeKind::DeclarationBlock,
                   joined(open.span, expect_close(TokenKind::RBrace, open.span))};
        block.children = ast_.list(declarations);
        mark(block, errors);
        return ast_.add(block);
    }
    NodeId conditional_declaration() {
        Depth depth(*this);
        auto errors = errors_;
        auto start = current();
        if (!accept(TokenKind::Const)) {
            auto insertion = start.span;
            insertion.end = insertion.begin;
            report(start.span, "write 'else const if' for conditional declarations", "E0366", {},
                   {{insertion, "const ", true}});
        }
        expect(TokenKind::If);
        Node node{NodeKind::ConditionalDeclaration, start.span};
        node.set_condition(conditions());
        newlines();
        node.set_body(declaration_block());
        auto saved = position_;
        newlines();
        if (accept(TokenKind::Else)) {
            newlines();
            node.set_else_body(at(TokenKind::Const) || at(TokenKind::If) ? conditional_declaration()
                                                                         : declaration_block());
        } else {
            position_ = saved;
        }
        auto end = node.else_body() ? node.else_body() : node.body();
        node.span = joined(start.span, ast_[end].span);
        mark(node, errors);
        return ast_.add(node);
    }
    NodeId declaration(bool member = false, bool protocol_member = false) {
        auto start = position_;
        return layout_region(declaration_impl(member, protocol_member), start, true);
    }
    NodeId declaration_impl(bool member = false, bool protocol_member = false) {
        auto attrs = attributes();
        auto written = modifiers();
        NodeId result;
        if (at(TokenKind::Const) && current(1).kind == TokenKind::If) {
            if (member) {
                report(current().span, "conditional declarations belong at file scope", "E0366");
            }
            if (attrs.count || written) {
                report(current().span,
                       "put attributes and modifiers on declarations inside "
                       "'const if'",
                       "E0366");
            }
            return conditional_declaration();
        } else if (!member && word("spec")) {
            result = model_declaration(written);
        } else if (!member && word("asm") && current(1).kind == TokenKind::Func) {
            result = asm_fragment(written);
        } else if (!member && word("attribute")) {
            auto errors = errors_;
            auto start = take();
            auto name = expect(TokenKind::Identifier);
            Node schema{NodeKind::AttributeDeclaration, start.span};
            schema.name = name.atom;
            schema.name_offset = name.span.begin;
            schema.modifiers = written;
            auto open = expect(TokenKind::LParen);
            auto parameters = parameter_list(open.span);
            for (auto parameter : parameters) {
                if (ast_[parameter].modifiers & (Inout | Borrowing)) {
                    report(ast_[parameter].span, "attribute parameters take no convention");
                }
                if (auto value = ast_[parameter].initializer()) {
                    diagnostics_.error("E0239", ast_[value].span,
                                       "attribute parameters take no default value");
                }
            }
            schema.span = joined(start.span, tokens_[position_ - 1].span);
            schema.children = ast_.list(parameters);
            mark(schema, errors);
            result = ast_.add(schema);
            end_statement();
        } else if (member && at(TokenKind::Case)) {
            auto start = take();
            auto name = expect(TokenKind::Identifier);
            Node item{NodeKind::EnumCase, start.span};
            item.name = name.atom;
            item.name_offset = name.span.begin;
            std::vector<NodeId> payload;
            if (accept(TokenKind::LParen)) {
                if (!at(TokenKind::RParen)) {
                    do {
                        payload.push_back(enum_payload());
                    } while (accept(TokenKind::Comma));
                }
                item.span = joined(start.span, expect(TokenKind::RParen).span);
            }
            if (word("from")) {
                item.marks |= Conversion;
                item.span = joined(item.span, take().span);
            }
            raw_value(item);
            item.children = ast_.list(payload);
            result = ast_.add(item);
            end_statement();
        } else if (!member && word("module") && (written & (Safe | Unsafe))) {
            auto token = take();
            Node declaration{NodeKind::ModuleSafety, token.span};
            declaration.modifiers = written;
            result = ast_.add(declaration);
            end_statement();
        } else if (at(TokenKind::Func)) {
            result = function(written);
        } else if (member && word("effect") && current(1).kind == TokenKind::Identifier &&
                   current(2).kind != TokenKind::LBrace && current(2).kind != TokenKind::Colon &&
                   current(2).kind != TokenKind::Less) {
            auto start = take();
            auto identifier = expect(TokenKind::Identifier);
            bool binding = accept(TokenKind::Equal);
            Node effect{binding ? NodeKind::AssociatedBinding : NodeKind::AssociatedType,
                        joined(start.span, identifier.span)};
            effect.name = identifier.atom;
            effect.name_offset = identifier.span.begin;
            effect.modifiers = written;
            effect.set_associated_effect();
            if (binding) {
                Node list{NodeKind::Tuple, current().span};
                std::vector<NodeId> effects;
                if (accept(TokenKind::LParen)) {
                    if (!at(TokenKind::RParen)) {
                        do {
                            newlines();
                            effects.push_back(effect_path());
                            newlines();
                        } while (accept(TokenKind::Comma));
                    }
                    list.span = joined(list.span, expect(TokenKind::RParen).span);
                } else {
                    do {
                        effects.push_back(effect_path());
                    } while (accept(TokenKind::Comma));
                    list.span = joined(list.span, ast_[effects.back()].span);
                }
                list.children = ast_.list(effects);
                effect.set_annotation(ast_.add(list));
                effect.span = joined(start.span, list.span);
            } else if (!protocol_member) {
                fail(identifier, "a conformance binds an associated effect: effect " +
                                     std::string(atoms_.get(identifier.atom)) + " = ...");
            }
            result = ast_.add(effect);
            end_statement();
        } else if (at(TokenKind::Struct) || word("union") || at(TokenKind::Enum) ||
                   at(TokenKind::Protocol) ||
                   (word("effect") && current(1).kind == TokenKind::Identifier)) {
            auto errors = errors_;
            auto start = take();
            auto name = expect(TokenKind::Identifier);
            bool effect = start.kind == TokenKind::Identifier && atoms_.get(start.atom) == "effect";
            bool union_layout = start.kind == TokenKind::Identifier && !effect;
            NodeKind kind = start.kind == TokenKind::Struct || union_layout ? NodeKind::Struct
                            : start.kind == TokenKind::Enum                 ? NodeKind::Enum
                                                                            : NodeKind::Protocol;
            Node node{kind, start.span};
            if (effect) {
                node.set_effect_declaration();
            }
            node.name = name.atom;
            node.name_offset = name.span.begin;
            node.modifiers = written;
            node.marks = union_layout ? UnionLayout : NodeMark{};
            node.generics = ast_.list(generic_parameters());
            std::vector<NodeId> conformances;
            if (accept(TokenKind::Colon)) {
                do {
                    if (kind == NodeKind::Protocol && at(TokenKind::Question)) {
                        auto marker = take().span;
                        auto token = expect(TokenKind::Identifier);
                        auto spelling = atoms_.get(token.atom);
                        if (spelling != "Owned" && spelling != "Movable") {
                            fail(token, "use '?Owned' to admit scoped protocol implementations, "
                                        "or '?Movable' to admit immovable ones");
                        }
                        Node bound{NodeKind::Type, joined(marker, token.span)};
                        bound.name = token.atom;
                        bound.op = TokenKind::Question;
                        bound.marks = spelling == "Owned" ? MaybeScoped : NodeMark{};
                        conformances.push_back(ast_.add(bound));
                    } else {
                        conformances.push_back(type());
                    }
                } while (accept(TokenKind::Comma));
            }
            if (!conformances.empty()) {
                Node bases{NodeKind::Tuple, name.span};
                bases.children = ast_.list(conformances);
                node.set_annotation(ast_.add(bases));
            }
            newlines();
            if (member && effect && !conformances.empty() && !at(TokenKind::LBrace) &&
                !at(TokenKind::Where)) {
                fail(name, "associated effects have no bounds; an effect declared inside a type "
                           "needs a body");
            }
            node.constraints = where_clause();
            auto open = expect(TokenKind::LBrace);
            auto members = member_list(kind == NodeKind::Protocol);
            node.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
            node.children = ast_.list(members);
            mark(node, errors);
            result = ast_.add(node);
        } else if (at(TokenKind::Associatedtype) || at(TokenKind::Typealias)) {
            auto start = take();
            auto identifier = expect(TokenKind::Identifier);
            Node binding{start.kind == TokenKind::Associatedtype ? NodeKind::AssociatedType
                                                                 : NodeKind::AssociatedBinding,
                         joined(start.span, identifier.span)};
            binding.name = identifier.atom;
            binding.name_offset = identifier.span.begin;
            binding.modifiers = written;
            if (binding.kind == NodeKind::AssociatedBinding) {
                binding.generics = ast_.list(generic_parameters());
                expect(TokenKind::Equal);
                binding.set_annotation(type());
                binding.span = joined(start.span, ast_[binding.annotation()].span);
            } else if (accept(TokenKind::Colon)) {
                auto bound = [&]() {
                    if (!accept(TokenKind::Question)) {
                        return type();
                    }
                    auto token = expect(TokenKind::Identifier);
                    auto spelling = atoms_.get(token.atom);
                    if (spelling != "Owned" && spelling != "Movable") {
                        fail(token, "use '?Owned' to admit a scoped associated type, or "
                                    "'?Movable' to admit an immovable one");
                    }
                    Node result{NodeKind::Type, token.span};
                    result.name = token.atom;
                    result.op = TokenKind::Question;
                    result.marks = spelling == "Owned" ? MaybeScoped : NodeMark{};
                    return ast_.add(result);
                };
                std::vector<NodeId> bounds{bound()};
                while (accept(TokenKind::Amp)) {
                    bounds.push_back(bound());
                }
                binding.children = ast_.list(bounds);
                binding.span = joined(start.span, ast_[bounds.back()].span);
            }
            result = ast_.add(binding);
            end_statement();
        } else if (at(TokenKind::Const)) {
            result = constant_declaration(written, protocol_member);
        } else if (!member && (at(TokenKind::Let) || at(TokenKind::Var))) {
            auto start = take();
            auto name = expect(TokenKind::Identifier);
            Node global{NodeKind::Global, joined(start.span, name.span)};
            global.name = name.atom;
            global.name_offset = name.span.begin;
            global.modifiers = written;
            global.marks = start.kind == TokenKind::Var ? Mutable : NodeMark{};
            if (!accept(TokenKind::Colon)) {
                fail(current(), "a top-level variable requires an explicit type annotation",
                     "E0290");
            }
            global.set_annotation(type());
            if (accept(TokenKind::Equal)) {
                // `static ... = zeroed`: contextual, so a value named `zeroed` stays reachable
                // as `(zeroed)` and in every other position.
                auto after = current(1).kind;
                if ((written & Static) && word("zeroed") &&
                    (after == TokenKind::Newline || after == TokenKind::Semicolon ||
                     after == TokenKind::End || after == TokenKind::RBrace)) {
                    global.span = joined(start.span, take().span);
                    global.marks |= Zeroed;
                } else {
                    global.set_initializer(expression());
                    global.span = joined(start.span, ast_[global.initializer()].span);
                }
            } else {
                global.span = joined(start.span, ast_[global.annotation()].span);
            }
            result = ast_.add(global);
            end_statement();
        } else if (member && (at(TokenKind::Let) || at(TokenKind::Var))) {
            auto start = take();
            auto name = expect(TokenKind::Identifier);
            Node field{NodeKind::Field, joined(start.span, name.span)};
            field.name = name.atom;
            field.name_offset = name.span.begin;
            field.modifiers = written;
            field.marks = start.kind == TokenKind::Var ? Mutable : NodeMark{};
            expect(TokenKind::Colon);
            field.set_annotation(type());
            if (accept(TokenKind::Equal)) {
                field.set_initializer(expression());
                field.span = joined(start.span, ast_[field.initializer()].span);
            }
            result = ast_.add(field);
            end_statement();
        } else if (member && accept(TokenKind::Deinit)) {
            Node destructor{NodeKind::Deinit, current().span};
            destructor.modifiers = written;
            destructor.set_body(block());
            result = ast_.add(destructor);
        } else if (!member && accept(TokenKind::Import)) {
            // Disallow spaces so the source slice is the complete dotted module name.
            auto name = expect(TokenKind::Identifier);
            auto last = name;
            std::string path(atoms_.get(name.atom));
            bool spaced = false;
            while (at(TokenKind::Dot)) {
                auto dot = take();
                if (!at(TokenKind::Identifier)) {
                    fail(current(), "expected a module name after '.', found " +
                                        std::string(spelling(current().kind)));
                }
                auto part = take();
                spaced =
                    spaced || dot.span.begin != last.span.end || part.span.begin != dot.span.end;
                path += '.';
                path += atoms_.get(part.atom);
                last = part;
            }
            Node import{NodeKind::Import, joined(name.span, last.span)};
            import.name = last.span.begin == name.span.begin ? name.atom : atoms_.intern(path);
            import.name_offset = name.span.begin;
            if (spaced) {
                report(import.span, "write the module path '" + path + "' without spaces", "E0240",
                       {}, {{import.span, path, true}});
            }
            import.modifiers = NodeModifier(written & Public);
            if (word("as")) {
                take();
                import.label = expect(TokenKind::Identifier).atom;
            }
            result = ast_.add(import);
            end_statement();
        } else if (at(TokenKind::Extension)) {
            auto errors = errors_;
            auto start = take();
            if (member) {
                report(start.span, "an extension is declared at the top level of a file", "E0247");
            }
            Node node{NodeKind::Extension, start.span};
            node.modifiers = written;
            auto extended = type();
            node.set_extended_type(extended);
            node.name = ast_[extended].name;
            node.name_offset = ast_[extended].span.begin;
            std::vector<NodeId> conformances;
            if (accept(TokenKind::Colon)) {
                do {
                    bool negated = at(TokenKind::Bang);
                    auto bang = negated ? take().span : SourceSpan{};
                    auto conformance = type();
                    if (negated) {
                        ast_[conformance].marks = ast_[conformance].marks | Negated;
                        ast_[conformance].span = joined(bang, ast_[conformance].span);
                    }
                    conformances.push_back(conformance);
                } while (accept(TokenKind::Comma));
            }
            if (!conformances.empty()) {
                Node bases{NodeKind::Tuple, ast_[extended].span};
                bases.children = ast_.list(conformances);
                node.set_annotation(ast_.add(bases));
            }
            newlines();
            node.constraints = where_clause();
            auto open = expect(TokenKind::LBrace);
            auto members = member_list();
            node.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
            node.children = ast_.list(members);
            mark(node, errors);
            result = ast_.add(node);
        } else {
            fail(current(), "expected a declaration; this construct is not part of Yugo's core",
                 "E0102");
        }
        ast_[result].attributes = attrs;
        return result;
    }
    NodeId dependency_name() {
        auto token = expect(TokenKind::Identifier);
        Node source{NodeKind::Name, token.span};
        source.name = token.atom;
        std::vector<NodeId> path;
        while (accept(TokenKind::Dot)) {
            index_token();
            auto part = take();
            if (part.kind != TokenKind::Identifier && part.kind != TokenKind::Integer) {
                fail(part, "expected an input field name or tuple element index");
            }
            Node segment{NodeKind::Name, part.span};
            segment.name = part.atom ? part.atom : atoms_.intern(sources_.text(part.span));
            path.push_back(ast_.add(segment));
            source.span = joined(source.span, part.span);
        }
        source.set_dependency_path(ast_.list(path));
        return ast_.add(source);
    }
    bool at_dependency_component() {
        // Both input and result paths may be dotted; only ':' makes a result label.
        size_t offset = at(TokenKind::Dot) ? 1 : 0;
        while (current(offset).kind == TokenKind::Identifier ||
               current(offset).kind == TokenKind::Integer) {
            ++offset;
            if (current(offset).kind != TokenKind::Dot) {
                return current(offset).kind == TokenKind::Colon;
            }
            ++offset;
        }
        return false;
    }
    NodeId dependency_component() {
        auto start = current();
        Node node{NodeKind::BorrowComponent, start.span};
        std::vector<NodeId> segments;
        accept(TokenKind::Dot);
        do {
            index_token();
            auto token = take();
            if (token.kind != TokenKind::Identifier && token.kind != TokenKind::Integer) {
                fail(token, "expected a result field name or tuple element index");
            }
            Node segment{NodeKind::Name, token.span};
            segment.name = token.atom ? token.atom : atoms_.intern(sources_.text(token.span));
            segments.push_back(ast_.add(segment));
        } while (accept(TokenKind::Dot));
        expect(TokenKind::Colon);
        newlines();
        std::vector<NodeId> sources;
        if (accept(TokenKind::LParen)) {
            do {
                newlines();
                sources.push_back(dependency_name());
                newlines();
            } while (accept(TokenKind::Comma));
            expect(TokenKind::RParen);
        } else {
            sources.push_back(dependency_name());
        }
        node.children = ast_.list(segments);
        node.set_borrow_sources(ast_.list(sources));
        node.span = joined(start.span, tokens_[position_ - 1].span);
        return ast_.add(node);
    }
    Slice dependencies(NodeMark& marks) {
        std::vector<NodeId> entries;
        if (!word("from")) {
            return ast_.list(entries);
        }
        take();
        if (!accept(TokenKind::LParen)) {
            entries.push_back(dependency_name());
            return ast_.list(entries);
        }
        newlines();
        if (accept(TokenKind::RParen)) {
            marks |= EmptyDependencies;
            return ast_.list(entries);
        }
        bool labelled = at_dependency_component();
        do {
            newlines();
            if (at_dependency_component() != labelled) {
                fail(current(), "use either labelled result components or plain input names in "
                                "one 'from' list");
            }
            entries.push_back(labelled ? dependency_component() : dependency_name());
            newlines();
        } while (accept(TokenKind::Comma));
        expect(TokenKind::RParen);
        return ast_.list(entries);
    }
    NodeId effect_path() {
        auto token = expect(TokenKind::Identifier);
        Node effect{NodeKind::Type, token.span};
        effect.name_offset = token.span.begin;
        std::string qualified(atoms_.get(token.atom));
        while (accept(TokenKind::Dot)) {
            auto component = expect(TokenKind::Identifier);
            qualified += "." + std::string(atoms_.get(component.atom));
            effect.span = joined(effect.span, component.span);
        }
        effect.name = atoms_.intern(qualified);
        if (accept(TokenKind::Less)) {
            std::vector<NodeId> arguments;
            do {
                newlines();
                arguments.push_back(type());
            } while (accept(TokenKind::Comma));
            effect.children = ast_.list(arguments);
            auto close = current().span;
            if (!close_angle()) {
                fail(current(), "expected '>' after the effect's type arguments");
            }
            close.end = close.begin + 1;
            effect.span = joined(effect.span, close);
        }
        return ast_.add(effect);
    }
    NodeId uses_clause(bool in_type) {
        bool listed =
            current(1).kind == TokenKind::Identifier || current(1).kind == TokenKind::LParen;
        // After a signature, `uses` can only start the clause; in a type it needs an effect.
        if (!word("uses") || (in_type && !listed)) {
            return {};
        }
        auto start = take();
        Node list{NodeKind::Tuple, start.span};
        std::vector<NodeId> effects;
        if (!listed) {
            report(current().span, "expected an effect name after 'uses'");
            list.marks |= Recovered;
        } else if (accept(TokenKind::LParen)) {
            do {
                newlines();
                effects.push_back(effect_path());
                newlines();
            } while (accept(TokenKind::Comma));
            list.span = joined(start.span, expect(TokenKind::RParen).span);
        } else {
            do {
                newlines();
                bool owned = !in_type && word("owned") && current(1).kind == TokenKind::Identifier;
                auto owned_span = current().span;
                if (owned) {
                    take();
                }
                effects.push_back(effect_path());
                if (owned) {
                    ast_[effects.back()].set_owned_effect();
                    ast_[effects.back()].span = joined(owned_span, ast_[effects.back()].span);
                }
            } while (!in_type && accept(TokenKind::Comma));
            list.span = joined(start.span, ast_[effects.back()].span);
        }
        list.children = ast_.list(effects);
        return ast_.add(list);
    }
    Slice capture_list() {
        expect(TokenKind::LBracket);
        std::vector<NodeId> captures;
        newlines();
        while (!at(TokenKind::RBracket)) {
            Node capture{NodeKind::Capture, current().span};
            if (at(TokenKind::Identifier) && current(1).kind == TokenKind::Dot) {
                capture.set_annotation(effect_path());
                capture.span = ast_[capture.annotation()].span;
                captures.push_back(ast_.add(capture));
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                newlines();
                continue;
            }
            if (accept(TokenKind::Var)) {
                capture.marks |= Mutable;
            }
            Token mode{};
            if (at(TokenKind::Borrow) || at(TokenKind::Inout) || at(TokenKind::Consume)) {
                mode = take();
            }
            auto captured = expect(TokenKind::Identifier);
            capture.name = captured.atom;
            capture.name_offset = captured.span.begin;
            if (mode.kind != TokenKind::End || !at(TokenKind::Equal)) {
                Node source{NodeKind::Name, captured.span};
                source.name = captured.atom;
                auto initializer = ast_.add(source);
                if (mode.kind != TokenKind::End) {
                    Node unary{NodeKind::Unary, joined(mode.span, captured.span)};
                    unary.op = mode.kind;
                    unary.set_operand(initializer);
                    initializer = ast_.add(unary);
                }
                capture.op = TokenKind::Identifier;
                capture.set_initializer(initializer);
            } else {
                expect(TokenKind::Equal);
                capture.set_initializer(expression());
            }
            capture.span = joined(capture.span, ast_[capture.initializer()].span);
            captures.push_back(ast_.add(capture));
            newlines();
            if (!accept(TokenKind::Comma)) {
                break;
            }
            newlines();
        }
        expect(TokenKind::RBracket);
        return ast_.list(captures);
    }
    bool handler_expression_follows() const {
        size_t ahead = 1;
        if (current(ahead).kind != TokenKind::Identifier) {
            return false;
        }
        while (current(ahead + 1).kind == TokenKind::Dot &&
               current(ahead + 2).kind == TokenKind::Identifier) {
            ahead += 2;
        }
        if (current(ahead + 1).kind == TokenKind::Less) {
            int depth = 0;
            for (++ahead; ahead < 256; ++ahead) {
                auto kind = current(ahead).kind;
                depth += kind == TokenKind::Less         ? 1
                         : kind == TokenKind::Greater    ? -1
                         : kind == TokenKind::ShiftRight ? -2
                                                         : 0;
                if (kind == TokenKind::Newline || kind == TokenKind::LBrace ||
                    kind == TokenKind::End || depth < 0) {
                    return false;
                }
                if (depth == 0) {
                    break;
                }
            }
        }
        return current(ahead + 1).kind == TokenKind::LBracket;
    }
    NodeId handler_expression() {
        LogicalContext trailing(no_trailing_, false);
        auto errors = errors_;
        auto start = take();
        Node literal{NodeKind::Handler, start.span};
        literal.set_annotation(effect_path());
        literal.set_captures(capture_list());
        auto open = expect(TokenKind::LBrace);
        auto members = member_list(false);
        literal.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
        literal.children = ast_.list(members);
        mark(literal, errors);
        return ast_.add(literal);
    }
    NodeId closure(Token start) {
        LogicalContext trailing(no_trailing_, false);
        auto errors = errors_;
        Node literal{NodeKind::Closure, start.span};
        literal.set_captures(capture_list());
        newlines();
        // `safe`, `consuming` and `async` are markers unless they name the only or first
        // parameter (`{ [] consuming in ... }`, `{ [] safe, b in ... }`).
        auto marker = [&](std::string_view spelling) {
            auto next = current(1).kind;
            return word(spelling) && next != TokenKind::Comma && next != TokenKind::In;
        };
        if (accept(TokenKind::Unsafe)) {
            literal.modifiers |= Unsafe;
        } else if (marker("safe")) {
            take();
            literal.modifiers |= Safe;
        }
        if (accept(TokenKind::Mutating)) {
            literal.modifiers |= Mutating;
        } else if (marker("consuming")) {
            take();
            literal.modifiers |= Consuming;
        }
        if (marker("async")) {
            take();
            literal.modifiers |= Async;
        }
        std::vector<NodeId> parameters;
        auto parameter_name = [&] {
            auto name = expect(TokenKind::Identifier);
            Node parameter{NodeKind::Parameter, name.span};
            parameter.name = name.atom;
            parameter.name_offset = name.span.begin;
            parameter.label = atoms_.intern("_");
            return parameter;
        };
        if (accept(TokenKind::LParen)) {
            newlines();
            while (!at(TokenKind::RParen)) {
                auto parameter = parameter_name();
                if (accept(TokenKind::Colon)) {
                    if (accept(TokenKind::Inout)) {
                        parameter.modifiers |= Inout;
                    } else if (out_mode()) {
                        take();
                        parameter.modifiers |= Out;
                    } else if (word("borrowing")) {
                        take();
                        parameter.modifiers |= Borrowing;
                    }
                    parameter.set_annotation(type());
                    parameter.span = joined(parameter.span, ast_[parameter.annotation()].span);
                }
                parameters.push_back(ast_.add(parameter));
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                newlines();
            }
            expect(TokenKind::RParen);
            auto after = position_;
            while (after < tokens_.size() && tokens_[after].kind == TokenKind::Newline) {
                ++after;
            }
            if (after < tokens_.size() && tokens_[after].kind == TokenKind::Arrow) {
                newlines();
            }
            if (accept(TokenKind::Arrow)) {
                literal.set_return_type(type());
            }
            newlines();
            literal.set_borrow_sources(dependencies(literal.marks));
            newlines();
            literal.set_effects(uses_clause(false));
            newlines();
            literal.contracts = contracts();
        } else if (at(TokenKind::Identifier)) {
            do {
                newlines();
                parameters.push_back(ast_.add(parameter_name()));
            } while (accept(TokenKind::Comma));
        }
        literal.children = ast_.list(parameters);
        newlines();
        // The `in` keyword anchors diagnostics and editor hints about the header.
        literal.name_offset = current().span.begin;
        expect(TokenKind::In);
        LogicalContext generator(generator_, false);
        auto body_errors = errors_;
        auto statements = statement_list([] { return false; });
        literal.span = joined(start.span, expect_close(TokenKind::RBrace, start.span));
        Node body{NodeKind::Block, literal.span};
        body.children = ast_.list(statements);
        mark(body, body_errors);
        literal.set_body(ast_.add(body));
        mark(literal, errors);
        return ast_.add(literal);
    }
    NodeId block(bool values = false) {
        Depth depth(*this);
        auto errors = errors_;
        auto start = expect(TokenKind::LBrace);
        auto statements = statement_list([] { return false; }, values);
        Node node{NodeKind::Block, joined(start.span, expect_close(TokenKind::RBrace, start.span))};
        node.children = ast_.list(statements);
        mark(node, errors);
        return ast_.add(node);
    }
    NodeId constant_declaration(NodeModifier written = {}, bool requirement = false) {
        auto start = expect(TokenKind::Const);
        Node value{NodeKind::Constant, start.span};
        auto name = expect(TokenKind::Identifier);
        value.name = name.atom;
        value.name_offset = name.span.begin;
        value.modifiers = written;
        if (accept(TokenKind::Colon)) {
            value.set_annotation(type());
        }
        if (requirement && !at(TokenKind::Equal)) {
            if (!value.annotation()) {
                fail(current(), "an associated constant requires a type annotation", "E0253");
            }
            value.span = joined(start.span, ast_[value.annotation()].span);
        } else {
            expect(TokenKind::Equal);
            value.set_initializer(expression());
            value.span = joined(start.span, ast_[value.initializer()].span);
        }
        end_statement();
        return ast_.add(value);
    }
    NodeId select_statement() {
        auto errors = errors_;
        auto start = take();
        Node node{NodeKind::Select, start.span};
        auto open = expect(TokenKind::LBrace);
        separators();
        std::vector<NodeId> arms;
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !declaration_follows() &&
               !diagnostics_.full()) {
            auto before = position_;
            Node arm{NodeKind::SelectArm, current().span};
            try {
                expect(TokenKind::Case);
                if (accept(TokenKind::Let)) {
                    auto name = expect(TokenKind::Identifier);
                    arm.name = name.atom;
                    arm.name_offset = name.span.begin;
                    expect(TokenKind::Equal);
                }
                if (!word("await")) {
                    fail(current(), "expected 'await' before a select arm's future");
                } else {
                    take();
                }
                arm.set_operand(expression());
                expect(TokenKind::Colon);
            } catch (ParseFailure&) {
                skip(Skip::Arm);
                if (position_ == before && !at(TokenKind::RBrace) && !at(TokenKind::End)) {
                    take();
                }
                if (at(TokenKind::Default)) {
                    take();
                }
                continue;
            }
            auto statements = statement_list([&] { return at(TokenKind::Case); });
            Node body{NodeKind::Block, statements.empty()
                                           ? arm.span
                                           : joined(arm.span, ast_[statements.back()].span)};
            body.children = ast_.list(statements);
            arm.set_body(ast_.add(body));
            arms.push_back(ast_.add(arm));
        }
        node.span = joined(start.span, expect_close(TokenKind::RBrace, open.span));
        node.children = ast_.list(arms);
        mark(node, errors);
        return ast_.add(node);
    }
    NodeId conditions() {
        LogicalContext trailing(no_trailing_, true);
        auto start = current().span;
        std::vector<NodeId> items;
        bool list = false;
        do {
            newlines();
            if (at(TokenKind::Let) || at(TokenKind::Var) || at(TokenKind::Case)) {
                list = true;
                auto keyword = take();
                Node test{NodeKind::PatternTest, keyword.span};
                if (keyword.kind == TokenKind::Case) {
                    test.set_lhs(pattern(false));
                } else {
                    auto name = expect(TokenKind::Identifier);
                    Node binding{NodeKind::PatternBinding, joined(keyword.span, name.span)};
                    binding.name = name.atom;
                    binding.name_offset = name.span.begin;
                    binding.op = keyword.kind;
                    binding.marks = keyword.kind == TokenKind::Var ? Mutable : NodeMark{};
                    Node some{NodeKind::PatternConstructor, binding.span};
                    some.name = atoms_.intern("some");
                    some.marks = Grouped;
                    some.op = TokenKind::Let;
                    some.children = ast_.list({ast_.add(binding)});
                    test.set_lhs(ast_.add(some));
                }
                if (keyword.kind != TokenKind::Case && !at(TokenKind::Equal)) {
                    auto binding = ast_[ast_.children(test.lhs()).front()];
                    Node reference{NodeKind::Name,
                                   {binding.span.file, binding.name_offset, binding.span.end}};
                    reference.name = binding.name;
                    reference.name_offset = binding.name_offset;
                    test.set_rhs(ast_.add(reference));
                    test.op = TokenKind::Let; // two bindings share this shorthand token
                } else {
                    expect(TokenKind::Equal);
                    test.set_rhs(expression());
                }
                test.span = joined(test.span, ast_[test.rhs()].span);
                items.push_back(ast_.add(test));
            } else {
                items.push_back(expression());
            }
        } while (accept(TokenKind::Comma) && (list = true));
        if (!list) {
            return items.front();
        }
        Node node{NodeKind::ConditionList, joined(start, ast_[items.back()].span)};
        node.children = ast_.list(items);
        return ast_.add(node);
    }
    NodeId loop_pattern(TokenKind convention) {
        auto id = pattern(false, convention);
        if (ast_[id].kind == NodeKind::PatternWildcard) {
            // Simple discards retain the ordinary binding/range induction path.
            auto& binding = ast_[id];
            binding.kind = NodeKind::PatternBinding;
            binding.name = atoms_.intern("_");
            binding.name_offset = binding.span.begin;
            binding.op = convention;
            binding.marks = convention == TokenKind::Var ? Mutable : NodeMark{};
        }
        return id;
    }
    NodeId pattern_type() {
        auto first = expect(TokenKind::Identifier);
        Node path{NodeKind::Type, first.span};
        path.name = first.atom;
        path.name_offset = first.span.begin;
        std::string spelling(atoms_.get(first.atom));
        while (at(TokenKind::Dot)) {
            take();
            auto part = expect(TokenKind::Identifier);
            spelling += "." + std::string(atoms_.get(part.atom));
            path.span = joined(path.span, part.span);
        }
        path.name = atoms_.intern(spelling);
        if (accept(TokenKind::Less)) {
            std::vector<NodeId> arguments;
            do {
                newlines();
                arguments.push_back(generic_argument());
            } while (accept(TokenKind::Comma));
            auto close = current().span;
            if (!close_angle()) {
                fail(current(), "expected '>' after pattern type arguments");
            }
            close.end = close.begin + 1;
            path.children = ast_.list(arguments);
            path.span = joined(path.span, close);
        }
        while (accept(TokenKind::Dot)) {
            auto part = expect(TokenKind::Identifier);
            Node projected{NodeKind::TypeMember, joined(path.span, part.span)};
            projected.name = part.atom;
            projected.name_offset = part.span.begin;
            projected.set_projected_base(ast_.add(path));
            path = projected;
        }
        return ast_.add(path);
    }
    NodeId pattern_literal() {
        if (at(TokenKind::Minus)) {
            auto minus = take();
            auto operand = ast_.add(Node{NodeKind::Integer, current().span});
            auto token = expect(TokenKind::Integer);
            ast_[operand].name = token.atom;
            Node negated{NodeKind::Unary, joined(minus.span, token.span)};
            negated.op = TokenKind::Minus;
            negated.set_operand(operand);
            return ast_.add(negated);
        }
        return primary();
    }
    NodeId pattern(bool payload, TokenKind convention = TokenKind::End) {
        Depth depth(*this);
        auto start = current();
        if (word("_")) {
            take();
            return ast_.add(Node{NodeKind::PatternWildcard, start.span});
        }
        if (at(TokenKind::Let) || at(TokenKind::Var)) {
            if (convention != TokenKind::End) {
                fail(current(), "the outer let/var controls every binding in this pattern",
                     "E0223");
            }
            take();
            auto name = expect(TokenKind::Identifier);
            Node binding{NodeKind::PatternBinding, joined(start.span, name.span)};
            binding.name = name.atom;
            binding.name_offset = name.span.begin;
            binding.op = start.kind;
            binding.marks = start.kind == TokenKind::Var ? Mutable : NodeMark{};
            return ast_.add(binding);
        }
        if (at(TokenKind::Dot) ||
            (at(TokenKind::Identifier) &&
             (current(1).kind == TokenKind::Dot || current(1).kind == TokenKind::LParen ||
              current(1).kind == TokenKind::Less))) {
            Node item{NodeKind::PatternConstructor, start.span};
            if (accept(TokenKind::Dot)) {
                auto name = expect(TokenKind::Identifier);
                item.name = name.atom;
                item.name_offset = name.span.begin;
                item.span = joined(start.span, name.span);
            } else {
                auto path = pattern_type();
                item.set_annotation(path);
                item.op = TokenKind::Identifier;
                item.span = ast_[path].span;
                auto spelling = atoms_.get(ast_[path].name);
                auto dot = spelling.rfind('.');
                item.name =
                    atoms_.intern(spelling.substr(dot == std::string_view::npos ? 0 : dot + 1));
                item.name_offset =
                    ast_[path].name_offset + (dot == std::string_view::npos ? 0 : dot + 1);
            }
            if (accept(TokenKind::LParen)) {
                item.marks |= Grouped;
                std::vector<NodeId> parts;
                newlines();
                if (!at(TokenKind::RParen)) {
                    do {
                        newlines();
                        if (at(TokenKind::RangeClosed)) {
                            auto rest = take();
                            parts.push_back(ast_.add(Node{NodeKind::PatternRest, rest.span}));
                            newlines();
                            accept(TokenKind::Comma);
                            newlines();
                            if (!at(TokenKind::RParen)) {
                                fail(current(), "'...' must be the last pattern field", "E0279");
                            }
                            break;
                        }
                        Node field{NodeKind::PatternField, current().span};
                        if (at(TokenKind::Identifier) && current(1).kind == TokenKind::Colon) {
                            auto label = take();
                            take();
                            field.name = label.atom;
                            field.name_offset = label.span.begin;
                        }
                        field.set_operand(pattern(true, convention));
                        // Grouping parentheses do not get their own pattern node.
                        // Keep them in the field range for diagnostics and rest fixes.
                        field.span = joined(field.span, tokens_[position_ - 1].span);
                        parts.push_back(ast_.add(field));
                        newlines();
                    } while (accept(TokenKind::Comma) && !at(TokenKind::RParen));
                }
                item.span = joined(item.span, expect(TokenKind::RParen).span);
                item.children = ast_.list(parts);
            }
            return ast_.add(item);
        }
        if (at(TokenKind::Identifier)) {
            auto name = take();
            if (!payload && convention == TokenKind::End) {
                Node value{NodeKind::Name, name.span};
                value.name = name.atom;
                value.name_offset = name.span.begin;
                Node constant{NodeKind::PatternLiteral, name.span};
                constant.set_operand(ast_.add(value));
                return ast_.add(constant);
            }
            Node binding{NodeKind::PatternBinding, name.span};
            binding.name = name.atom;
            binding.name_offset = name.span.begin;
            binding.op = convention == TokenKind::End ? TokenKind::Identifier : convention;
            binding.marks = convention == TokenKind::Var ? Mutable : NodeMark{};
            return ast_.add(binding);
        }
        if (at(TokenKind::LParen)) {
            take();
            std::vector<NodeId> parts;
            bool tuple = false;
            newlines();
            while (!at(TokenKind::RParen) && !at(TokenKind::End)) {
                parts.push_back(pattern(false, convention));
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                tuple = true;
                newlines();
            }
            auto close = expect(TokenKind::RParen);
            if (!tuple && parts.size() == 1) {
                return parts.front();
            }
            Node item{NodeKind::PatternTuple, joined(start.span, close.span)};
            item.children = ast_.list(parts);
            return ast_.add(item);
        }
        auto lower = pattern_literal();
        if (at(TokenKind::RangeClosed) || at(TokenKind::RangeOpen)) {
            Node range{NodeKind::PatternRange, start.span};
            range.op = take().kind;
            range.set_lhs(lower);
            range.set_rhs(pattern_literal());
            range.span = joined(ast_[lower].span, ast_[range.rhs()].span);
            return ast_.add(range);
        }
        Node literal{NodeKind::PatternLiteral, ast_[lower].span};
        literal.set_operand(lower);
        return ast_.add(literal);
    }
    NodeId subscript() {
        auto start = current();
        NodeId lower;
        if (!at(TokenKind::RangeOpen) && !at(TokenKind::RangeClosed)) {
            lower = expression(2);
            if (!at(TokenKind::RangeOpen) && !at(TokenKind::RangeClosed)) {
                return lower;
            }
        }
        auto op = take();
        Node range{NodeKind::Binary, joined(start.span, op.span)};
        range.op = op.kind;
        range.set_lhs(lower);
        if (!(at(TokenKind::RBracket) && lower && op.kind == TokenKind::RangeClosed)) {
            range.set_rhs(expression(2));
            range.span = joined(range.span, ast_[range.rhs()].span);
        }
        return ast_.add(range);
    }
    NodeId subscript_list(Node& index) {
        auto first = subscript();
        if (!at(TokenKind::Comma)) {
            return first;
        }
        std::vector<NodeId> parts{first};
        while (accept(TokenKind::Comma)) {
            newlines();
            parts.push_back(subscript());
        }
        for (auto part : parts) {
            if (part && ast_[part].kind == NodeKind::Binary &&
                (ast_[part].op == TokenKind::RangeOpen ||
                 ast_[part].op == TokenKind::RangeClosed)) {
                report(ast_[part].span, "a range must be the only index of a subscript");
                index.marks |= Recovered;
            }
        }
        Node tuple{NodeKind::Tuple, joined(ast_[parts.front()].span, ast_[parts.back()].span)};
        tuple.children = ast_.list(parts);
        return ast_.add(tuple);
    }
    std::vector<NodeId> member_list(bool protocol = false) {
        separators();
        std::vector<NodeId> members;
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !diagnostics_.full() &&
               !type_declaration_at_line_start()) {
            auto before = position_;
            try {
                if (accept(TokenKind::Case)) {
                    do {
                        auto tag = expect(TokenKind::Identifier);
                        Node item{NodeKind::EnumCase, tag.span};
                        item.name = tag.atom;
                        item.name_offset = tag.span.begin;
                        std::vector<NodeId> payload;
                        if (at(TokenKind::LParen)) {
                            auto payload_open = take();
                            if (!at(TokenKind::RParen)) {
                                do {
                                    payload.push_back(enum_payload());
                                } while (accept(TokenKind::Comma));
                            }
                            item.span = joined(item.span,
                                               expect_close(TokenKind::RParen, payload_open.span));
                        }
                        if (word("from")) {
                            item.marks |= Conversion;
                            item.span = joined(item.span, take().span);
                        }
                        raw_value(item);
                        item.children = ast_.list(payload);
                        members.push_back(ast_.add(item));
                    } while (accept(TokenKind::Comma));
                    end_statement();
                } else if (!protocol && word("invariant")) {
                    LogicalContext context(logical_, true);
                    LogicalContext trailing(no_trailing_, true);
                    auto start = take();
                    Node clause{NodeKind::Contract, start.span};
                    ast_.has_verification = true;
                    clause.name = start.atom;
                    std::vector<NodeId> expressions;
                    do {
                        newlines();
                        expressions.push_back(expression());
                    } while (accept(TokenKind::Comma));
                    clause.children = ast_.list(expressions);
                    clause.span = joined(start.span, ast_[expressions.back()].span);
                    members.push_back(ast_.add(clause));
                    end_statement();
                } else {
                    auto member = declaration(true, protocol);
                    if (ast_[member].kind != NodeKind::ConditionalDeclaration) {
                        members.push_back(member);
                    }
                }
            } catch (ParseFailure&) {
                skip(Skip::Statement);
            }
            if (layout_ && !members.empty()) {
                layout_region(members.back(), before, true);
            }
            if (position_ == before && !at(TokenKind::RBrace) && !at(TokenKind::End)) {
                take();
            }
            separators();
        }
        return members;
    }
    NodeId as_value(NodeId id) {
        if (ast_[id].marks & Recovered) {
            ast_[id].kind =
                ast_[id].kind == NodeKind::If ? NodeKind::IfExpression : NodeKind::SwitchExpression;
            return id;
        }
        if (ast_[id].kind == NodeKind::If) {
            ast_[id].kind = NodeKind::IfExpression;
            auto body = ast_[id].body(), otherwise = ast_[id].else_body();
            branch_value(body);
            if (!otherwise) {
                report(ast_[id].span, "an 'if' used as a value needs an 'else' branch", "E0237");
            } else if (ast_[otherwise].kind == NodeKind::IfExpression) {
            } else if (ast_[otherwise].kind == NodeKind::Block) {
                branch_value(otherwise);
            } else {
                report(ast_[otherwise].span, "a 'const if' cannot be a branch of a value", "E0237");
            }
        } else if (ast_[id].kind == NodeKind::Switch) {
            ast_[id].kind = NodeKind::SwitchExpression;
            auto arms = ast_.children(id);
            for (auto arm : std::vector<NodeId>(arms.begin(), arms.end())) {
                branch_value(ast_[arm].body());
            }
        }
        return id;
    }
    void branch_value(NodeId block) {
        auto statements = ast_.children(ast_[block].children);
        if (statements.size() != 1) {
            report(ast_[block].span,
                   "a branch of an 'if' or 'switch' value holds exactly one expression", "E0237");
            return;
        }
        auto statement = statements[0];
        auto kind = ast_[statement].kind;
        if ((kind == NodeKind::If || kind == NodeKind::Switch) &&
            !(ast_[statement].modifiers & CompileTime)) {
            auto nested = as_value(statement);
            Node wrapper{NodeKind::ExpressionStatement, ast_[nested].span};
            wrapper.set_operand(nested);
            auto wrapped = ast_.add(wrapper);
            ast_[block].children = ast_.list({wrapped});
        } else if (!(kind == NodeKind::ExpressionStatement &&
                     !(ast_[statement].marks & Discarded)) &&
                   kind != NodeKind::Return && kind != NodeKind::Break &&
                   kind != NodeKind::Continue) {
            report(ast_[statement].span,
                   "a branch of an 'if' or 'switch' value is one expression, or 'return', "
                   "'break', 'continue' or a trap",
                   "E0237");
        }
    }
    NodeId statement(bool value_form = false) {
        auto start = position_;
        return layout_region(statement_impl(value_form), start, !value_form);
    }
    NodeId statement_impl(bool value_form = false) {
        Depth depth(*this);
        Token start = current();
        Node node{NodeKind::Error, start.span};
        if (at(TokenKind::Identifier) && current(1).kind == TokenKind::Colon &&
            (current(2).kind == TokenKind::While || current(2).kind == TokenKind::For ||
             (current(2).kind == TokenKind::Const && current(3).kind == TokenKind::For))) {
            take();
            take();
            auto loop = statement();
            ast_[loop].label = start.atom;
            ast_[loop].span = joined(start.span, ast_[loop].span);
            return loop;
        }
        if (at(TokenKind::Const)) {
            if (current(1).kind == TokenKind::If || current(1).kind == TokenKind::For) {
                take();
                auto region = statement();
                ast_[region].modifiers |= CompileTime;
                ast_[region].span = joined(start.span, ast_[region].span);
                return region;
            }
            return constant_declaration();
        }
        if (word("proof") && current(1).kind == TokenKind::LBrace) {
            LogicalContext context(logical_, true);
            take();
            node.kind = NodeKind::ProofBlock;
            ast_.has_verification = true;
            node.set_body(block());
            node.span = joined(start.span, ast_[node.body()].span);
            return ast_.add(node);
        }
        if (word("ghost") &&
            (current(1).kind == TokenKind::Let || current(1).kind == TokenKind::Var)) {
            LogicalContext context(logical_, true);
            take();
            auto binding = statement();
            ast_[binding].modifiers |= Ghost;
            ast_.has_verification = true;
            return binding;
        }
        if (at(TokenKind::LBrace)) {
            if (current(1).kind == TokenKind::LBracket && closure_header_follows()) {
                // A closure on the line after a call: a trailing closure starts on the
                // call's line. Keep the literal as a statement to recover.
                std::vector<FixIt> fixes;
                for (auto i = position_; i-- > 0;) {
                    if (tokens_[i].kind != TokenKind::Newline) {
                        fixes.push_back({{start.span.file, tokens_[i].span.end, start.span.begin},
                                         " ",
                                         false,
                                         0});
                        break;
                    }
                }
                report(start.span,
                       "a trailing closure starts on the line of its call; join the lines", "E0112",
                       {}, std::move(fixes));
                auto literal = closure(take());
                node.kind = NodeKind::ExpressionStatement;
                node.set_operand(literal);
                node.span = ast_[literal].span;
                end_statement();
                return ast_.add(node);
            }
            return block();
        }
        if (word("select") && current(1).kind == TokenKind::LBrace) {
            return select_statement();
        }
        if (word("extent") && current(1).kind == TokenKind::Identifier &&
            (current(2).kind == TokenKind::LParen ||
             (current(2).kind == TokenKind::Identifier && atoms_.get(current(2).atom) == "of" &&
              current(3).kind == TokenKind::LParen))) {
            auto errors = errors_;
            auto keyword = take();
            auto name = take();
            node.kind = NodeKind::ExtentBlock;
            node.name = name.atom;
            node.name_offset = name.span.begin;
            if (word("of")) {
                take();
                auto open = expect(TokenKind::LParen);
                std::vector<NodeId> operands;
                do {
                    newlines();
                    if (at(TokenKind::RParen)) {
                        break;
                    }
                    auto mode = current();
                    bool exclusive = accept(TokenKind::Inout);
                    auto token = expect(TokenKind::Identifier);
                    Node operand{NodeKind::Name, token.span};
                    operand.name = token.atom;
                    operand.name_offset = token.span.begin;
                    auto value = ast_.add(operand);
                    auto end = token.span;
                    while (at(TokenKind::Dot)) {
                        take();
                        auto field = expect(TokenKind::Identifier);
                        Node member{NodeKind::Member, joined(token.span, field.span)};
                        member.name = field.atom;
                        member.name_offset = field.span.begin;
                        member.set_base(value);
                        value = ast_.add(member);
                        end = field.span;
                    }
                    if (exclusive) {
                        Node unary{NodeKind::Unary, joined(mode.span, end)};
                        unary.op = TokenKind::Inout;
                        unary.set_operand(value);
                        value = ast_.add(unary);
                    }
                    operands.push_back(value);
                } while (accept(TokenKind::Comma));
                newlines();
                expect(TokenKind::RParen);
                if (operands.empty()) {
                    fail(open, "an extent needs at least one operand");
                }
                node.children = ast_.list(operands);
            } else {
                expect(TokenKind::LParen);
                newlines();
                auto label = expect(TokenKind::Identifier);
                if (atoms_.get(label.atom) != "count") {
                    fail(label, "write 'extent n(count: c)' or 'extent n of (a, b)'");
                }
                expect(TokenKind::Colon);
                {
                    LogicalContext trailing(no_trailing_, true);
                    node.set_operand(expression());
                }
                newlines();
                expect(TokenKind::RParen);
            }
            node.set_body(block());
            node.span = joined(keyword.span, ast_[node.body()].span);
            mark(node, errors);
            return ast_.add(node);
        }
        if (word("region") && current(1).kind == TokenKind::Identifier &&
            (current(2).kind == TokenKind::LBrace || current(2).kind == TokenKind::LParen)) {
            auto errors = errors_;
            auto keyword = take();
            auto name = take();
            Node module{NodeKind::Name, keyword.span};
            module.name = atoms_.intern("core");
            module.name_offset = keyword.span.begin;
            Node callee{NodeKind::Member, keyword.span};
            bool fixed =
                current().kind == TokenKind::LParen && current(1).kind == TokenKind::Identifier &&
                atoms_.get(current(1).atom) == "over" && current(2).kind == TokenKind::Colon;
            bool within =
                current().kind == TokenKind::LParen && current(1).kind == TokenKind::Identifier &&
                atoms_.get(current(1).atom) == "within" && current(2).kind == TokenKind::Colon;
            callee.name = atoms_.intern(fixed ? "fixed_region" : "region");
            callee.name_offset = keyword.span.begin;
            callee.set_base(ast_.add(module));
            Node call{NodeKind::Call, keyword.span};
            call.set_callee(ast_.add(callee));
            if (within) {
                take();
                take();
                take();
                auto parent = expression();
                expect(TokenKind::RParen);
                Node opened{NodeKind::Member, ast_[parent].span};
                opened.name = atoms_.intern("sub_region");
                opened.name_offset = keyword.span.begin;
                opened.set_base(parent);
                call.set_callee(ast_.add(opened));
                call.span = joined(call.span, tokens_[position_ - 1].span);
            } else if (at(TokenKind::LParen)) {
                auto open = take();
                call.children = arguments(open.span);
                call.span = joined(call.span, tokens_[position_ - 1].span);
            }
            Node binding{NodeKind::Binding, joined(keyword.span, name.span)};
            binding.name = name.atom;
            binding.name_offset = name.span.begin;
            binding.marks = Mutable;
            binding.set_initializer(ast_.add(call));
            auto bound = ast_.add(binding);
            auto body = block();
            Node effect{NodeKind::Type, keyword.span};
            effect.name = atoms_.intern("region");
            effect.name_offset = keyword.span.begin;
            Node named{NodeKind::Name, name.span};
            named.name = name.atom;
            named.name_offset = name.span.begin;
            Node provided{NodeKind::ProvideBinding, keyword.span};
            provided.set_annotation(ast_.add(effect));
            provided.set_initializer(ast_.add(named));
            Node provide{NodeKind::Provide, ast_[body].span};
            provide.children = ast_.list({ast_.add(provided)});
            provide.set_body(body);
            node.kind = NodeKind::Block;
            node.children = ast_.list({bound, ast_.add(provide)});
            node.span = joined(keyword.span, ast_[body].span);
            mark(node, errors);
            return ast_.add(node);
        }
        // scratch followed by a closure capture list remains a call with a trailing closure.
        if (word("scratch") &&
            ((current(1).kind == TokenKind::LBrace && current(2).kind != TokenKind::LBracket) ||
             (current(1).kind == TokenKind::Identifier && current(2).kind == TokenKind::LBrace))) {
            auto errors = errors_;
            auto keyword = take();
            node.kind = NodeKind::Scratch;
            if (at(TokenKind::Identifier)) {
                auto name = take();
                node.name = name.atom;
                node.name_offset = name.span.begin;
            }
            node.set_body(block());
            node.span = joined(keyword.span, ast_[node.body()].span);
            mark(node, errors);
            return ast_.add(node);
        }
        if (word("provide") && current(1).kind == TokenKind::Identifier) {
            auto errors = errors_;
            take();
            node.kind = NodeKind::Provide;
            std::vector<NodeId> bindings;
            do {
                newlines();
                auto effect = effect_path();
                Node binding{NodeKind::ProvideBinding, ast_[effect].span};
                binding.set_annotation(effect);
                expect(TokenKind::Equal);
                {
                    LogicalContext trailing(no_trailing_, true);
                    binding.set_initializer(expression());
                }
                binding.span = joined(binding.span, ast_[binding.initializer()].span);
                bindings.push_back(ast_.add(binding));
            } while (accept(TokenKind::Comma));
            node.children = ast_.list(bindings);
            node.span = joined(start.span, ast_[bindings.back()].span);
            node.set_body(block());
            mark(node, errors);
            return ast_.add(node);
        }
        if (yield_follows()) {
            take();
            node.kind = NodeKind::Yield;
            node.set_operand(expression());
            node.span = joined(start.span, ast_[node.operand()].span);
            end_statement();
            return ast_.add(node);
        }
        if (at(TokenKind::Let) || at(TokenKind::Var)) {
            node.kind = NodeKind::Binding;
            node.marks = take().kind == TokenKind::Var ? Mutable : NodeMark{};
            auto binding = loop_pattern(node.marks & Mutable ? TokenKind::Var : TokenKind::Let);
            if (ast_[binding].kind == NodeKind::PatternBinding) {
                node.name = ast_[binding].name;
                node.name_offset = ast_[binding].name_offset;
            } else {
                node.set_binding_pattern(binding);
            }
            if (accept(TokenKind::Colon)) {
                node.set_annotation(type());
            }
            if (!at(TokenKind::Equal) && (node.annotation() || at(TokenKind::Newline) ||
                                          at(TokenKind::Semicolon) || at(TokenKind::RBrace))) {
            } else {
                expect(TokenKind::Equal);
                node.set_initializer(expression());
            }
        } else if (accept(TokenKind::Return)) {
            node.kind = NodeKind::Return;
            if (!at(TokenKind::Newline) && !at(TokenKind::Semicolon) && !at(TokenKind::RBrace)) {
                node.set_operand(expression());
            }
        } else if (become_follows()) {
            take();
            node.kind = NodeKind::Return;
            node.modifiers |= Become;
            node.set_operand(expression());
        } else if (accept(TokenKind::If)) {
            node.kind = NodeKind::If;
            node.set_condition(conditions());
            node.set_body(block(value_form));
            size_t saved = position_;
            newlines();
            if (accept(TokenKind::Else)) {
                node.set_else_body((at(TokenKind::If) || at(TokenKind::Const))
                                       ? statement(value_form)
                                       : block(value_form));
            } else {
                position_ = saved;
            }
            auto id = ast_.add(node);
            return value_form ? as_value(id) : id;
        } else if (accept(TokenKind::Guard)) {
            node.kind = NodeKind::Guard;
            node.set_condition(conditions());
            newlines();
            expect(TokenKind::Else);
            node.set_else_body(block());
            node.span = joined(start.span, ast_[node.else_body()].span);
            return ast_.add(node);
        } else if (accept(TokenKind::While)) {
            node.kind = NodeKind::While;
            node.set_condition(conditions());
            node.contracts = contracts(true);
            node.set_body(block());
            return ast_.add(node);
        } else if (accept(TokenKind::For)) {
            node.kind = NodeKind::For;
            // A loop variable named await is followed directly by in.
            if (word("await") && current(1).kind != TokenKind::In) {
                take();
                node.modifiers |= Async;
            }
            auto convention = TokenKind::Let;
            auto binding_start = current().span.begin;
            if (at(TokenKind::Let) || at(TokenKind::Var)) {
                auto keyword = take();
                convention = keyword.kind;
                node.op = convention;
                node.marks |= convention == TokenKind::Var ? Mutable : NodeMark{};
            }
            auto binding = loop_pattern(convention);
            ast_[binding].span.begin = binding_start;
            node.set_loop_pattern(binding);
            if (ast_[binding].kind == NodeKind::PatternBinding) {
                node.name = ast_[binding].name;
                node.name_offset = ast_[binding].name_offset;
            }
            expect(TokenKind::In);
            {
                LogicalContext trailing(no_trailing_, true);
                node.set_condition(expression());
            }
            node.contracts = contracts(true);
            node.set_body(block());
            return ast_.add(node);
        } else if (at(TokenKind::Break) || at(TokenKind::Continue)) {
            node.kind = take().kind == TokenKind::Break ? NodeKind::Break : NodeKind::Continue;
            // `break outer` names the loop's label; a newline ends a bare `break`.
            if (at(TokenKind::Identifier)) {
                auto target = take();
                node.name = target.atom;
                node.name_offset = target.span.begin;
            }
        } else if (accept(TokenKind::Defer)) {
            node.kind = NodeKind::Defer;
            node.set_body(block());
            return ast_.add(node);
        } else if (accept(TokenKind::Unsafe)) {
            node.kind = NodeKind::Unsafe;
            node.set_body(block());
            return ast_.add(node);
        } else if (accept(TokenKind::Switch)) {
            auto errors = errors_;
            node.kind = NodeKind::Switch;
            {
                LogicalContext trailing(no_trailing_, true);
                node.set_operand(expression());
            }
            auto open = expect(TokenKind::LBrace);
            separators();
            std::vector<NodeId> arms;
            while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !declaration_follows() &&
                   !diagnostics_.full()) {
                auto before = position_;
                Node arm{NodeKind::SwitchArm, current().span};
                try {
                    if (accept(TokenKind::Case)) {
                        std::vector<NodeId> alternatives;
                        do {
                            newlines();
                            alternatives.push_back(pattern(false));
                        } while (accept(TokenKind::Comma));
                        arm.children = ast_.list(alternatives);
                        if (accept(TokenKind::Where)) {
                            arm.set_pattern_guard(expression());
                        }
                    } else {
                        expect(TokenKind::Default);
                    }
                    expect(TokenKind::Colon);
                } catch (ParseFailure&) {
                    skip(Skip::Arm);
                    if (position_ == before && !at(TokenKind::RBrace) && !at(TokenKind::End)) {
                        take();
                    }
                    continue;
                }
                auto statements = statement_list(
                    [&] { return at(TokenKind::Case) || at(TokenKind::Default); }, value_form);
                Node body{NodeKind::Block, statements.empty()
                                               ? arm.span
                                               : joined(arm.span, ast_[statements.back()].span)};
                body.children = ast_.list(statements);
                arm.set_body(ast_.add(body));
                arms.push_back(ast_.add(arm));
            }
            expect_close(TokenKind::RBrace, open.span);
            node.children = ast_.list(arms);
            mark(node, errors);
            auto id = ast_.add(node);
            return value_form ? as_value(id) : id;
        } else if (word("_") && current(1).kind == TokenKind::Equal) {
            take();
            take();
            node.kind = NodeKind::ExpressionStatement;
            node.marks |= Discarded;
            node.set_operand(expression());
        } else {
            auto lhs = expression();
            if (at(TokenKind::Equal) || compound_operator(current().kind) != current().kind) {
                node.kind = NodeKind::Assign;
                node.op = take().kind;
                node.set_lhs(lhs);
                node.set_rhs(expression());
            } else {
                node.kind = NodeKind::ExpressionStatement;
                node.set_operand(lhs);
            }
        }
        if (position_) {
            node.span = joined(start.span, tokens_[position_ - 1].span);
        }
        end_statement();
        return ast_.add(node);
    }
    static int precedence(TokenKind kind) {
        switch (kind) {
        case TokenKind::Implies:
            return 1;
        case TokenKind::RangeOpen:
        case TokenKind::RangeClosed:
            return 1;
        case TokenKind::OrOr:
            return 2;
        case TokenKind::AndAnd:
            return 3;
        case TokenKind::EqualEqual:
        case TokenKind::BangEqual:
        case TokenKind::Less:
        case TokenKind::Greater:
        case TokenKind::LessEqual:
        case TokenKind::GreaterEqual:
            return 4;
        case TokenKind::QuestionQuestion:
            return 5;
        case TokenKind::Pipe:
            return 6;
        case TokenKind::Caret:
            return 7;
        case TokenKind::Amp:
            return 8;
        case TokenKind::ShiftLeft:
        case TokenKind::ShiftRight:
            return 9;
        case TokenKind::Plus:
        case TokenKind::Minus:
        case TokenKind::WrapAdd:
        case TokenKind::WrapSub:
            return 10;
        case TokenKind::Star:
        case TokenKind::Slash:
        case TokenKind::Percent:
        case TokenKind::WrapMul:
        // After an operand on the same line, @ is a product operator, never an attribute.
        case TokenKind::At:
            return 11;
        default:
            return 0;
        }
    }
    Slice arguments(SourceSpan open) {
        LogicalContext trailing(no_trailing_, false);
        std::vector<NodeId> arguments;
        newlines();
        while (!at(TokenKind::RParen) && !at(TokenKind::End) && !at(TokenKind::RBrace) &&
               (!statement_keyword() || at(TokenKind::If) || at(TokenKind::Switch)) &&
               !declaration_follows()) {
            try {
                Node argument{NodeKind::Argument, current().span};
                // `where:` labels the test condition of `@reference`.
                if ((at(TokenKind::Identifier) || at(TokenKind::Where)) &&
                    current(1).kind == TokenKind::Colon) {
                    auto label = take();
                    argument.name =
                        label.kind == TokenKind::Where ? atoms_.intern("where") : label.atom;
                    argument.name_offset = label.span.begin;
                    take();
                }
                argument.set_operand(expression());
                argument.span = joined(argument.span, ast_[argument.operand()].span);
                arguments.push_back(ast_.add(argument));
            } catch (ParseFailure&) {
                skip(Skip::Item);
            }
            newlines();
            if (!accept(TokenKind::Comma)) {
                break;
            }
            newlines();
        }
        expect_close(TokenKind::RParen, open);
        return ast_.list(arguments);
    }
    NodeId expression(int minimum = 1) {
        auto start = position_;
        return layout_region(expression_impl(minimum), start, false);
    }
    NodeId expression_impl(int minimum = 1) {
        Depth depth(*this);
        auto lhs = unary();
        for (;;) {
            int power = precedence(current().kind);
            if (power < minimum) {
                return lhs;
            }
            auto op = take();
            if (layout_) {
                layout_->operators.push_back({op.span, true});
            }
            newlines();
            // `==>` and `??` group to the right: `a ?? b ?? 67` is `a ?? (b ?? 67)`.
            bool right = op.kind == TokenKind::Implies || op.kind == TokenKind::QuestionQuestion;
            auto rhs = expression(power + (right ? 0 : 1));
            Node binary{NodeKind::Binary, joined(ast_[lhs].span, ast_[rhs].span)};
            binary.op = op.kind;
            binary.set_lhs(lhs);
            binary.set_rhs(rhs);
            lhs = ast_.add(binary);
        }
    }
    // become remains an identifier unless a callee name follows on the same line.
    bool become_follows() {
        return word("become") && current(1).kind == TokenKind::Identifier;
    }
    bool yield_follows() {
        if (!word("yield")) {
            return false;
        }
        switch (current(1).kind) {
        case TokenKind::LParen:
            return generator_;
        case TokenKind::Minus:
        case TokenKind::Bang:
        case TokenKind::Byte:
        case TokenKind::Character:
        case TokenKind::StringHead:
        case TokenKind::True:
        case TokenKind::False:
            return true;
        default:
            return await_operand_follows();
        }
    }
    bool out_mode() {
        if (!word("out")) {
            return false;
        }
        auto next = current(1).kind;
        return next == TokenKind::Identifier || next == TokenKind::Type ||
               next == TokenKind::LParen || next == TokenKind::LBracket ||
               next == TokenKind::Star || next == TokenKind::Unsafe;
    }
    bool await_operand_follows() {
        auto next = current(1);
        switch (next.kind) {
        case TokenKind::If:
        case TokenKind::Switch:
        case TokenKind::Identifier:
        case TokenKind::Integer:
        case TokenKind::Floating:
        case TokenKind::Byte:
        case TokenKind::String:
        case TokenKind::LParen:
        case TokenKind::LBracket:
        case TokenKind::Consume:
        case TokenKind::Borrow:
        case TokenKind::Dot:
        case TokenKind::Type:
            return true;
        default:
            return false;
        }
    }
    NodeId unary() {
        auto start = position_;
        return layout_region(unary_impl(), start, false);
    }
    NodeId unary_impl() {
        Depth depth(*this);
        if (logical_ && (word("forall") || word("exists")) &&
            current(1).kind == TokenKind::LParen) {
            auto start = take();
            Node quantifier{NodeKind::Quantifier, start.span};
            quantifier.name = start.atom;
            expect(TokenKind::LParen);
            std::vector<NodeId> variables;
            do {
                newlines();
                auto name = expect(TokenKind::Identifier);
                Node variable{NodeKind::Parameter, name.span};
                variable.name = name.atom;
                variable.name_offset = name.span.begin;
                expect(TokenKind::Colon);
                variable.set_annotation(type());
                variables.push_back(ast_.add(variable));
            } while (accept(TokenKind::Comma));
            expect(TokenKind::RParen);
            expect(TokenKind::LBrace);
            newlines();
            quantifier.set_operand(expression());
            newlines();
            quantifier.span = joined(start.span, expect(TokenKind::RBrace).span);
            quantifier.children = ast_.list(variables);
            return ast_.add(quantifier);
        }
        if (word("await") && await_operand_follows()) {
            auto start = take();
            Node node{NodeKind::Await, start.span};
            node.set_operand(unary());
            node.span = joined(start.span, ast_[node.operand()].span);
            return ast_.add(node);
        }
        if (word("out") && current(1).kind == TokenKind::Identifier) {
            auto start = take();
            Node node{NodeKind::Unary, start.span};
            node.op = TokenKind::Out;
            node.set_operand(unary());
            node.span = joined(start.span, ast_[node.operand()].span);
            return ast_.add(node);
        }
        if (at(TokenKind::Minus) || at(TokenKind::Plus) || at(TokenKind::Bang) ||
            at(TokenKind::Tilde) || at(TokenKind::Amp) || at(TokenKind::Star) ||
            at(TokenKind::WrapMul) || at(TokenKind::Borrow) || at(TokenKind::Inout) ||
            at(TokenKind::Consume)) {
            auto start = current();
            if (at(TokenKind::WrapMul)) {
                // In prefix position '&*p' is address-of-dereference. Leave '*'
                // for the recursive unary parse; infix wrapping multiply stays intact.
                start.kind = TokenKind::Amp;
                start.span.end = start.span.begin + 1;
                tokens_[position_].kind = TokenKind::Star;
                ++tokens_[position_].span.begin;
            } else {
                take();
            }
            if (layout_) {
                layout_->operators.push_back({start.span, false});
            }
            Node node{NodeKind::Unary, start.span};
            node.op = start.kind;
            node.set_operand(unary());
            node.span = joined(start.span, ast_[node.operand()].span);
            return ast_.add(node);
        }
        auto result = primary();
        for (;;) {
            if (at(TokenKind::Less) && generic_argument_list_follows(result)) {
                take();
                std::vector<NodeId> arguments;
                do {
                    newlines();
                    arguments.push_back(generic_argument());
                } while (accept(TokenKind::Comma));
                if (!close_angle()) {
                    fail(current(), "expected '>' after generic arguments");
                }
                ast_[result].generics = ast_.list(arguments);
            } else if (at(TokenKind::LParen)) {
                auto open = take();
                auto errors = errors_;
                Node call{NodeKind::Call, ast_[result].span};
                call.set_callee(result);
                call.children = arguments(open.span);
                call.span = joined(call.span, tokens_[position_ - 1].span);
                mark(call, errors);
                result = ast_.add(call);
            } else if (at(TokenKind::Dot)) {
                auto dot = take();
                index_token();
                auto member = current();
                if (member.kind != TokenKind::Identifier && member.kind != TokenKind::Integer &&
                    member.kind != TokenKind::Type) {
                    // `base.` while typing: keep the member, with no name, for completion.
                    report(member.span, "expected a field or method name after '.'");
                    Node node{NodeKind::Member, joined(ast_[result].span, dot.span)};
                    node.marks |= Recovered;
                    node.set_base(result);
                    result = ast_.add(node);
                    continue;
                }
                take();
                Node node{NodeKind::Member, joined(ast_[result].span, member.span)};
                node.name = member.atom ? member.atom : atoms_.intern(sources_.text(member.span));
                node.name_offset = member.span.begin;
                node.set_base(result);
                result = ast_.add(node);
            } else if (at(TokenKind::LBracket)) {
                auto open = take();
                Node node{NodeKind::Index, ast_[result].span};
                node.set_base(result);
                LogicalContext trailing(no_trailing_, false);
                node.set_rhs(subscript_list(node));
                node.span = joined(node.span, expect_close(TokenKind::RBracket, open.span));
                result = ast_.add(node);
            } else if (at(TokenKind::Question)) {
                Node node{NodeKind::Unary, joined(ast_[result].span, take().span)};
                node.op = TokenKind::Question;
                node.set_operand(result);
                result = ast_.add(node);
            } else if (trailing_closure_follows(result)) {
                result = trailing_closure(result);
            } else if (continuation_follows()) {
                newlines();
            } else {
                return result;
            }
        }
    }
    bool continuation_follows() const {
        size_t ahead = 0;
        while (current(ahead).kind == TokenKind::Newline) {
            ++ahead;
        }
        return ahead > 0 && current(ahead).kind == TokenKind::Dot &&
               current(ahead + 1).kind == TokenKind::Identifier;
    }
    bool trailing_closure_follows(NodeId callee) const {
        const auto& syntax = ast_[callee];
        if (!at(TokenKind::LBrace) || current(1).kind != TokenKind::LBracket ||
            (syntax.kind != NodeKind::Call && syntax.kind != NodeKind::Name &&
             syntax.kind != NodeKind::Member)) {
            return false;
        }
        return !no_trailing_ || closure_header_follows();
    }
    bool closure_header_follows() const {
        unsigned depth = 0;
        size_t i = position_ + 1;
        for (; i < tokens_.size() && i < position_ + 1024; ++i) {
            auto kind = tokens_[i].kind;
            if (kind == TokenKind::LBracket || kind == TokenKind::LParen) {
                ++depth;
            } else if (kind == TokenKind::RBracket || kind == TokenKind::RParen) {
                if (depth == 0 || --depth == 0) {
                    break;
                }
            } else if (kind == TokenKind::Newline || kind == TokenKind::LBrace ||
                       kind == TokenKind::RBrace || kind == TokenKind::End) {
                return false;
            }
        }
        // `in` at parenthesis depth zero: an asm operand's `in` sits inside `asm(...)`.
        unsigned nested = 0;
        for (++i; i < tokens_.size() && i < position_ + 1024; ++i) {
            auto kind = tokens_[i].kind;
            if (kind == TokenKind::LParen) {
                ++nested;
            } else if (kind == TokenKind::RParen && nested) {
                --nested;
            }
            if (kind == TokenKind::In && !nested) {
                return true;
            }
            if (kind == TokenKind::Newline || kind == TokenKind::LBrace ||
                kind == TokenKind::RBrace || kind == TokenKind::End ||
                kind == TokenKind::Semicolon || kind == TokenKind::Equal) {
                return false;
            }
        }
        return false;
    }
    NodeId trailing_closure(NodeId callee) {
        bool forbidden = no_trailing_;
        auto open = take();
        auto literal = closure(open);
        Node argument{NodeKind::Argument, ast_[literal].span};
        argument.op = TokenKind::LBrace;
        argument.set_operand(literal);
        auto trailing = ast_.add(argument);
        auto& call = ast_[callee];
        auto existing =
            call.kind == NodeKind::Call ? ast_.children(callee) : std::span<const NodeId>{};
        if (!existing.empty() && ast_[existing.back()].op == TokenKind::LBrace) {
            report(ast_[literal].span,
                   "a call takes one trailing closure; pass this one inside "
                   "the parentheses",
                   "E0112");
            return callee;
        }
        if (forbidden) {
            // `if ready() { [] in ... } {`: the condition's call must be parenthesized.
            auto begin = call.span, end = ast_[literal].span;
            begin.end = begin.begin;
            end.begin = end.end;
            report(joined(call.span, ast_[literal].span),
                   "a trailing closure here would be read as the block; parenthesize the call",
                   "E0112", {}, {{begin, "(", true, 0}, {end, ")", true, 0}});
        }
        if (call.kind == NodeKind::Call) {
            std::vector<NodeId> arguments(existing.begin(), existing.end());
            arguments.push_back(trailing);
            call.children = ast_.list(arguments);
            call.span = joined(call.span, ast_[literal].span);
            return callee;
        }
        Node wrapped{NodeKind::Call, joined(call.span, ast_[literal].span)};
        wrapped.set_callee(callee);
        wrapped.children = ast_.list({trailing});
        return ast_.add(wrapped);
    }
    bool generic_argument_list_follows(NodeId base) const {
        if ((ast_[base].kind != NodeKind::Name && ast_[base].kind != NodeKind::Member) ||
            ast_[base].generics.count) {
            return false;
        }
        // Reject logical/comparison operators and unmatched closing groups during
        // lookahead so (a < 0) || b > (c) cannot become a generic application.
        unsigned angles = 0;
        unsigned groups = 0;
        bool dynamic = false;
        for (size_t i = position_; i < tokens_.size() && i < position_ + 1024; ++i) {
            auto kind = tokens_[i].kind;
            dynamic |= kind == TokenKind::Identifier && atoms_.get(tokens_[i].atom) == "any";
            if (kind == TokenKind::LParen || kind == TokenKind::LBracket) {
                ++groups;
            } else if (kind == TokenKind::RParen || kind == TokenKind::RBracket) {
                if (!groups) {
                    return false;
                }
                --groups;
            } else if (kind == TokenKind::AndAnd || kind == TokenKind::OrOr ||
                       kind == TokenKind::EqualEqual || kind == TokenKind::BangEqual ||
                       kind == TokenKind::LessEqual || kind == TokenKind::GreaterEqual ||
                       kind == TokenKind::IdentityEqual || kind == TokenKind::IdentityNotEqual ||
                       kind == TokenKind::QuestionQuestion || kind == TokenKind::Implies) {
                return false;
            } else if (kind == TokenKind::Less) {
                ++angles;
            } else if (kind == TokenKind::Greater || kind == TokenKind::ShiftRight) {
                unsigned close = kind == TokenKind::ShiftRight ? 2 : 1;
                if (close > angles) {
                    return false;
                }
                angles -= close;
                if (!angles) {
                    if (i + 1 >= tokens_.size()) {
                        return false;
                    }
                    auto next = tokens_[i + 1].kind;
                    if (next == TokenKind::LBrace) {
                        return i + 2 < tokens_.size() && tokens_[i + 2].kind == TokenKind::LBracket;
                    }
                    return next == TokenKind::LParen || next == TokenKind::Dot ||
                           next == TokenKind::Comma || next == TokenKind::RParen ||
                           next == TokenKind::RBrace || next == TokenKind::Semicolon ||
                           next == TokenKind::Newline || next == TokenKind::End;
                }
            } else if (kind == TokenKind::End || kind == TokenKind::LBrace ||
                       kind == TokenKind::RBrace ||
                       (kind == TokenKind::Equal && (!dynamic || angles < 2))) {
                return false;
            }
        }
        return false;
    }
    NodeId directive() {
        auto start = expect(TokenKind::Hash);
        auto name = at(TokenKind::Case) ? take() : expect(TokenKind::Identifier);
        Node query{NodeKind::Directive, start.span};
        query.name = name.atom;
        auto spelling = atoms_.get(name.atom);
        ast_.has_resources |= spelling == "embed_bytes" || spelling == "embed_string";
        auto open = expect(TokenKind::LParen);
        std::vector<NodeId> values;
        newlines();
        while (!at(TokenKind::RParen) && !at(TokenKind::End)) {
            Node argument{NodeKind::Argument, current().span};
            if (at(TokenKind::Identifier) && current(1).kind == TokenKind::Colon) {
                argument.name = take().atom;
                take();
            }
            bool type_argument =
                values.empty() && !argument.name && spelling != "field" && spelling != "finish" &&
                spelling != "error" && spelling != "embed_bytes" && spelling != "embed_string" &&
                spelling != "has_attribute" && spelling != "attribute" && spelling != "attributes";
            type_argument |= spelling == "conforms" && values.size() == 1;
            argument.set_operand(type_argument ? type() : expression());
            argument.span = joined(argument.span, ast_[argument.operand()].span);
            values.push_back(ast_.add(argument));
            newlines();
            if (!accept(TokenKind::Comma)) {
                break;
            }
            newlines();
        }
        query.span = joined(start.span, expect_close(TokenKind::RParen, open.span));
        query.children = ast_.list(values);
        if (spelling == "field" && values.size() == 2) {
            query.kind = NodeKind::Member;
            query.marks |= Reflected;
            query.set_base(ast_[values[0]].operand());
            query.set_rhs(ast_[values[1]].operand());
            query.children = {};
        }
        return ast_.add(query);
    }
    // A structured block shares the word `asm` with the template form `asm("...", ...)`.
    bool asm_block_follows() const {
        if (!word("asm")) {
            return false;
        }
        switch (current(1).kind) {
        case TokenKind::Arrow:
            return true;
        case TokenKind::LBrace:
            return !no_trailing_;
        case TokenKind::LParen:
            return current(2).kind == TokenKind::Dot ||
                   (current(2).kind == TokenKind::RParen &&
                    (current(3).kind == TokenKind::Arrow || current(3).kind == TokenKind::LBrace));
        default:
            return false;
        }
    }
    bool asm_line_ends() const {
        return at(TokenKind::Newline) || at(TokenKind::Semicolon) || at(TokenKind::RBrace) ||
               at(TokenKind::End);
    }
    bool adjacent() const {
        return position_ > 0 && tokens_[position_ - 1].span.end == current().span.begin;
    }
    NodeId asm_block() {
        Depth depth(*this);
        auto errors = errors_;
        auto keyword = take();
        Node node{NodeKind::AsmBlock, keyword.span};
        if (at(TokenKind::LParen)) {
            auto open = take();
            std::vector<NodeId> options;
            newlines();
            while (!at(TokenKind::RParen) && !at(TokenKind::End)) {
                options.push_back(expression());
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                newlines();
            }
            expect_close(TokenKind::RParen, open.span);
            node.set_asm_options(ast_.list(options));
        }
        if (accept(TokenKind::Arrow)) {
            auto open = expect(TokenKind::LParen);
            std::vector<NodeId> results;
            newlines();
            while (!at(TokenKind::RParen) && !at(TokenKind::End)) {
                auto name = expect(TokenKind::Identifier);
                expect(TokenKind::Colon);
                Node result{NodeKind::AsmRegister, name.span};
                result.op = TokenKind::Arrow;
                result.marks |= Mutable;
                result.name = name.atom;
                result.name_offset = name.span.begin;
                result.set_annotation(type());
                result.span = joined(name.span, ast_[result.annotation()].span);
                results.push_back(ast_.add(result));
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                newlines();
            }
            expect_close(TokenKind::RParen, open.span);
            node.set_asm_results(ast_.list(results));
        }
        node.set_body(asm_body());
        node.span = joined(keyword.span, ast_[node.body()].span);
        mark(node, errors);
        return ast_.add(node);
    }
    // Assembly is line-oriented: recovery drops the rest of the line, keeping braces paired.
    void asm_skip_line() {
        unsigned braces = 0;
        while (!at(TokenKind::End)) {
            if (at(TokenKind::Newline) && braces == 0) {
                return;
            }
            if (at(TokenKind::LBrace)) {
                ++braces;
            } else if (at(TokenKind::RBrace)) {
                if (braces == 0) {
                    return;
                }
                --braces;
            }
            take();
        }
    }
    void asm_end_line() {
        if (!asm_line_ends()) {
            report(current().span, "expected the end of the line after this asm statement",
                   "E0860");
            asm_skip_line();
        }
    }
    NodeId asm_body() {
        Depth depth(*this);
        auto errors = errors_;
        auto open = expect(TokenKind::LBrace);
        std::vector<NodeId> statements;
        separators();
        while (!at(TokenKind::RBrace) && !at(TokenKind::End) && !declaration_follows() &&
               !diagnostics_.full()) {
            auto before = position_;
            try {
                asm_statement(statements);
            } catch (ParseFailure&) {
                asm_skip_line();
            }
            if (position_ == before && !at(TokenKind::End) && !at(TokenKind::RBrace)) {
                take();
            }
            separators();
        }
        Node node{NodeKind::AsmBody, joined(open.span, expect_close(TokenKind::RBrace, open.span))};
        node.children = ast_.list(statements);
        mark(node, errors);
        return ast_.add(node);
    }
    // One line may declare several registers, so a statement appends to the list.
    void asm_statement(std::vector<NodeId>& statements) {
        Depth depth(*this);
        auto start = current();
        if (at(TokenKind::Const) &&
            (current(1).kind == TokenKind::If || current(1).kind == TokenKind::For)) {
            statements.push_back(asm_region());
            return;
        }
        if (at(TokenKind::Let) || at(TokenKind::Var)) {
            asm_registers(statements);
            asm_end_line();
            return;
        }
        if (!at(TokenKind::Identifier)) {
            fail(current(),
                 "expected an instruction, a register declaration, a label or a const region "
                 "in an asm block, found " +
                     std::string(spelling(current().kind)),
                 "E0860");
        }
        if (current(1).kind == TokenKind::Colon) {
            take();
            take();
            Node label{NodeKind::AsmLabel, start.span};
            label.name = start.atom;
            label.name_offset = start.span.begin;
            // `again: unroll 16` bounds the loop that branches back to the label;
            // `invariant` and `decreases` clauses state an inductive proof of it.
            if (word("unroll")) {
                take();
                label.set_operand(expression());
                label.span = joined(label.span, ast_[label.operand()].span);
            }
            // Clauses may follow on their own lines; reading them consumes the line ends.
            label.contracts = contracts(true);
            statements.push_back(ast_.add(label));
            return; // An instruction may share the label's line.
        }
        if (current(1).kind == TokenKind::LParen ||
            (current(1).kind == TokenKind::Dot && current(2).kind == TokenKind::Identifier &&
             current(3).kind == TokenKind::LParen)) {
            statements.push_back(asm_call());
        } else {
            statements.push_back(asm_instruction());
        }
        asm_end_line();
    }
    void asm_registers(std::vector<NodeId>& statements) {
        auto keyword = take();
        std::vector<Token> names;
        do {
            names.push_back(expect(TokenKind::Identifier));
        } while (accept(TokenKind::Comma));
        expect(TokenKind::Colon);
        if (!at(TokenKind::Identifier)) {
            fail(current(), "expected a register class after ':', such as `x`", "E0860");
        }
        auto register_class = take();
        NodeId pin, value;
        if (at(TokenKind::LParen) && current(1).kind == TokenKind::String &&
            current(2).kind == TokenKind::RParen) {
            take();
            pin = primary();
            take();
        }
        if (accept(TokenKind::Equal)) {
            value = expression();
        }
        if (names.size() > 1 && (pin || value)) {
            report(names[1].span,
                   "a register with a pin or an initial value is declared on its own line",
                   "E0860");
        }
        auto last = tokens_[position_ - 1].span;
        for (size_t i = 0; i < names.size(); ++i) {
            Node reg{NodeKind::AsmRegister,
                     names.size() == 1 ? joined(keyword.span, last) : names[i].span};
            reg.op = keyword.kind;
            reg.marks |= keyword.kind == TokenKind::Var ? Mutable : NodeMark{};
            reg.name = names[i].atom;
            reg.name_offset = names[i].span.begin;
            reg.label = register_class.atom;
            if (i == 0) {
                reg.set_initializer(value);
                reg.set_asm_pin(pin);
            }
            statements.push_back(ast_.add(reg));
        }
    }
    // `const if` and `const for` are the ordinary static regions with asm bodies.
    NodeId asm_region() {
        auto start = take();
        Node node{NodeKind::If, start.span};
        node.modifiers |= CompileTime;
        if (accept(TokenKind::If)) {
            node.set_condition(conditions());
            node.set_body(asm_body());
            size_t saved = position_;
            newlines();
            if (accept(TokenKind::Else)) {
                node.set_else_body(at(TokenKind::Const) && current(1).kind == TokenKind::If
                                       ? asm_region()
                                       : asm_body());
            } else {
                position_ = saved;
            }
        } else {
            expect(TokenKind::For);
            node.kind = NodeKind::For;
            auto binding = expect(TokenKind::Identifier);
            node.name = binding.atom;
            node.name_offset = binding.span.begin;
            expect(TokenKind::In);
            {
                LogicalContext trailing(no_trailing_, true);
                node.set_condition(expression());
            }
            node.set_body(asm_body());
        }
        node.span = joined(start.span, tokens_[position_ - 1].span);
        return ast_.add(node);
    }
    NodeId asm_instruction() {
        auto errors = errors_;
        auto mnemonic = take();
        Node node{NodeKind::AsmInstruction, mnemonic.span};
        node.name = mnemonic.atom;
        node.name_offset = mnemonic.span.begin;
        if (at(TokenKind::Dot) && adjacent() && current(1).kind == TokenKind::Identifier) {
            take();
            node.label = take().atom;
        }
        std::vector<NodeId> operands;
        if (!asm_line_ends()) {
            do {
                operands.push_back(asm_operand());
            } while (accept(TokenKind::Comma));
        }
        node.children = ast_.list(operands);
        node.span = joined(mnemonic.span, tokens_[position_ - 1].span);
        mark(node, errors);
        return ast_.add(node);
    }
    NodeId asm_immediate(Token hash) {
        LogicalContext trailing(no_trailing_, true);
        Node immediate{NodeKind::AsmImmediate, hash.span};
        immediate.set_operand(expression());
        immediate.span = joined(hash.span, ast_[immediate.operand()].span);
        return ast_.add(immediate);
    }
    NodeId asm_reference() {
        if (!at(TokenKind::Identifier)) {
            fail(current(),
                 "expected a register name, found " + std::string(spelling(current().kind)),
                 "E0860");
        }
        auto name = take();
        Node reference{NodeKind::AsmReference, name.span};
        reference.name = name.atom;
        reference.name_offset = name.span.begin;
        Node value{NodeKind::Name, name.span};
        value.name = name.atom;
        value.name_offset = name.span.begin;
        reference.set_operand(ast_.add(value));
        if (at(TokenKind::Dot) && adjacent()) {
            take();
            if (!at(TokenKind::Identifier) && !at(TokenKind::AsmWord)) {
                fail(current(), "expected a register view after '.'", "E0860");
            }
            auto view = take();
            reference.label = view.atom ? view.atom : atoms_.intern(sources_.text(view.span));
        }
        if (at(TokenKind::LBracket) && adjacent()) {
            auto open = take();
            LogicalContext trailing(no_trailing_, true);
            reference.set_asm_lane(expression());
            expect_close(TokenKind::RBracket, open.span);
        }
        // A shift or extension amount follows its word without a comma: `lsl #2`.
        if (at(TokenKind::Hash)) {
            reference.set_asm_shift(asm_immediate(take()));
        }
        reference.span = joined(name.span, tokens_[position_ - 1].span);
        return ast_.add(reference);
    }
    NodeId asm_operand() {
        Depth depth(*this);
        auto start = current();
        if (at(TokenKind::Hash)) {
            return asm_immediate(take());
        }
        if (at(TokenKind::LBracket)) {
            take();
            std::vector<NodeId> parts;
            parts.push_back(asm_operand());
            // Parse both architectures even in inactive bodies. A scaled address
            // has named children in order: base, optional index, scale, displacement.
            bool intel = at(TokenKind::Plus) || at(TokenKind::Minus);
            if (intel) {
                auto term = [&](TokenKind op) {
                    auto token = current();
                    if (at(TokenKind::Hash)) {
                        take();
                    } else if (!at(TokenKind::Integer)) {
                        fail(current(), "expected an integer or #constant in an address", "E0860");
                    }
                    Node part{NodeKind::AsmImmediate, token.span};
                    part.op = op;
                    part.set_operand(primary());
                    part.span = joined(token.span, ast_[part.operand()].span);
                    parts.push_back(ast_.add(part));
                };
                if (at(TokenKind::Plus) && current(1).kind == TokenKind::Identifier) {
                    take();
                    parts.push_back(asm_reference());
                    if (accept(TokenKind::Star)) {
                        term(TokenKind::Star);
                    }
                }
                if (at(TokenKind::Plus) || at(TokenKind::Minus)) {
                    term(take().kind);
                }
            } else {
                while (accept(TokenKind::Comma)) {
                    parts.push_back(asm_operand());
                }
            }
            Node memory{NodeKind::AsmMemory,
                        joined(start.span, expect_close(TokenKind::RBracket, start.span))};
            if (intel) {
                memory.op = TokenKind::Plus;
            }
            if (at(TokenKind::Bang) && adjacent()) {
                memory.op = TokenKind::Bang;
                memory.span = joined(memory.span, take().span);
            }
            if (at(TokenKind::Dot) && adjacent()) {
                take();
                auto width = expect(TokenKind::Identifier);
                memory.label = width.atom;
                memory.span = joined(memory.span, width.span);
            }
            memory.children = ast_.list(parts);
            return ast_.add(memory);
        }
        if (at(TokenKind::LBrace)) {
            take();
            std::vector<NodeId> registers;
            do {
                registers.push_back(asm_reference());
            } while (accept(TokenKind::Comma));
            Node list{NodeKind::AsmList,
                      joined(start.span, expect_close(TokenKind::RBrace, start.span))};
            if (at(TokenKind::LBracket) && adjacent()) {
                auto open = take();
                LogicalContext trailing(no_trailing_, true);
                list.set_asm_lane(expression());
                list.span = joined(list.span, expect_close(TokenKind::RBracket, open.span));
            }
            list.children = ast_.list(registers);
            return ast_.add(list);
        }
        if (at(TokenKind::Identifier)) {
            return asm_reference();
        }
        fail(current(),
             "expected an asm operand: a register, `#constant`, `[memory]` or `{register list}`, "
             "found " +
                 std::string(spelling(current().kind)),
             "E0860");
    }
    // A fragment argument is an operand, or a bare constant expression such as `r + 1`.
    NodeId asm_call_argument() {
        auto saved = position_;
        auto closes = [&] {
            return at(TokenKind::Comma) || at(TokenKind::RParen) || at(TokenKind::Newline);
        };
        if (at(TokenKind::Identifier) || at(TokenKind::LBracket) || at(TokenKind::LBrace) ||
            at(TokenKind::Hash)) {
            auto errors = errors_;
            auto last = last_error_;
            auto reported = diagnostics_.all().size();
            try {
                auto operand = asm_operand();
                if (closes() && errors_ == errors) {
                    return operand;
                }
            } catch (ParseFailure&) {
            }
            if (diagnostics_.all().size() != reported) {
                throw ParseFailure{};
            }
            position_ = saved;
            errors_ = errors;
            last_error_ = last;
        }
        LogicalContext trailing(no_trailing_, true);
        Node immediate{NodeKind::AsmImmediate, current().span};
        immediate.set_operand(expression());
        immediate.span = ast_[immediate.operand()].span;
        return ast_.add(immediate);
    }
    NodeId asm_call() {
        auto errors = errors_;
        auto name = take();
        Node callee{NodeKind::Name, name.span};
        callee.name = name.atom;
        callee.name_offset = name.span.begin;
        auto target = ast_.add(callee);
        if (accept(TokenKind::Dot)) {
            auto member = expect(TokenKind::Identifier);
            Node qualified{NodeKind::Member, joined(name.span, member.span)};
            qualified.name = member.atom;
            qualified.name_offset = member.span.begin;
            qualified.set_base(target);
            target = ast_.add(qualified);
            name = member;
        }
        Node call{NodeKind::AsmCall, ast_[target].span};
        call.name = name.atom;
        call.name_offset = name.span.begin;
        call.set_callee(target);
        auto open = expect(TokenKind::LParen);
        std::vector<NodeId> arguments;
        newlines();
        while (!at(TokenKind::RParen) && !at(TokenKind::End)) {
            arguments.push_back(asm_call_argument());
            newlines();
            if (!accept(TokenKind::Comma)) {
                break;
            }
            newlines();
        }
        call.span = joined(call.span, expect_close(TokenKind::RParen, open.span));
        call.children = ast_.list(arguments);
        mark(call, errors);
        return ast_.add(call);
    }
    NodeId asm_fragment(NodeModifier written) {
        auto errors = errors_;
        auto start = take();
        expect(TokenKind::Func);
        auto name = expect(TokenKind::Identifier);
        Node node{NodeKind::AsmFragment, start.span};
        node.name = name.atom;
        node.name_offset = name.span.begin;
        node.modifiers = written;
        auto open = expect(TokenKind::LParen);
        std::vector<NodeId> parameters;
        newlines();
        while (!at(TokenKind::RParen) && !at(TokenKind::End)) {
            Node parameter{NodeKind::AsmRegister, current().span};
            bool constant = accept(TokenKind::Const);
            auto written_name = expect(TokenKind::Identifier);
            parameter.name = written_name.atom;
            parameter.name_offset = written_name.span.begin;
            expect(TokenKind::Colon);
            if (constant) {
                parameter.op = TokenKind::Const;
                parameter.set_annotation(type());
            } else {
                if (!at(TokenKind::Identifier)) {
                    fail(current(),
                         "expected a fragment parameter kind: a register class, `label`, or a "
                         "`const name: Type` parameter",
                         "E0860");
                }
                parameter.op = TokenKind::Colon;
                parameter.label = take().atom;
            }
            parameter.span = joined(parameter.span, tokens_[position_ - 1].span);
            parameters.push_back(ast_.add(parameter));
            newlines();
            if (!accept(TokenKind::Comma)) {
                break;
            }
            newlines();
        }
        expect_close(TokenKind::RParen, open.span);
        node.children = ast_.list(parameters);
        node.set_body(asm_body());
        node.span = joined(start.span, ast_[node.body()].span);
        mark(node, errors);
        auto result = ast_.add(node);
        end_statement();
        return result;
    }
    NodeId gpu_native_expression() {
        auto start = take();
        take(); // .
        take(); // native
        auto open = expect(TokenKind::LParen);
        auto errors = errors_;
        Node call{NodeKind::GpuNative, start.span};
        call.name = start.atom;
        newlines();
        call.set_gpu_dialect(expression());
        expect(TokenKind::Comma);
        newlines();
        call.set_gpu_template(expression());
        newlines();
        std::vector<NodeId> operands;
        while (accept(TokenKind::Comma)) {
            newlines();
            if (at(TokenKind::RParen)) {
                break;
            }
            if (word("participation") && current(1).kind == TokenKind::Colon) {
                if (call.gpu_participation()) {
                    fail(current(), "duplicate GPU participation", "E0617");
                }
                take();
                take();
                call.set_gpu_participation(expression());
            } else {
                operands.push_back(asm_argument(true));
            }
            newlines();
        }
        expect_close(TokenKind::RParen, open.span);
        call.children = ast_.list(operands);
        call.span = joined(start.span, tokens_[position_ - 1].span);
        mark(call, errors);
        return ast_.add(call);
    }
    NodeId asm_expression() {
        auto keyword = take();
        auto open = expect(TokenKind::LParen);
        auto errors = errors_;
        Node node{NodeKind::Asm, keyword.span};
        newlines();
        node.set_asm_template(expression());
        std::vector<NodeId> arguments;
        newlines();
        while (accept(TokenKind::Comma)) {
            newlines();
            if (at(TokenKind::RParen)) {
                break;
            }
            try {
                arguments.push_back(asm_argument());
            } catch (ParseFailure&) {
                skip(Skip::Item);
            }
            newlines();
        }
        expect_close(TokenKind::RParen, open.span);
        node.children = ast_.list(arguments);
        node.span = joined(keyword.span, tokens_[position_ - 1].span);
        mark(node, errors);
        return ast_.add(node);
    }
    NodeId asm_argument(bool gpu = false) {
        if (gpu &&
            (!at(TokenKind::Identifier) || current(1).kind != TokenKind::Colon ||
             (current(2).kind != TokenKind::In && !(current(2).kind == TokenKind::Identifier &&
                                                    atoms_.get(current(2).atom) == "out")))) {
            fail(current(), "expected a GPU operand such as 'x: in value' or 'r: out u32'",
                 "E0616");
        }
        if (!at(TokenKind::Identifier) || current(1).kind != TokenKind::Colon) {
            fail(current(),
                 "expected an asm operand such as `value: in x`, or options:, clobbers: or "
                 "clobber_abi:",
                 "E0820");
        }
        auto label = take();
        take();
        auto spelled = atoms_.get(label.atom);
        if (!gpu && (spelled == "options" || spelled == "clobbers" || spelled == "clobber_abi")) {
            Node argument{NodeKind::Argument, label.span};
            argument.name = label.atom;
            argument.name_offset = label.span.begin;
            argument.set_operand(expression());
            argument.span = joined(label.span, ast_[argument.operand()].span);
            return ast_.add(argument);
        }
        Node operand{NodeKind::AsmOperand, label.span};
        operand.name = label.atom;
        operand.name_offset = label.span.begin;
        std::string_view direction = at(TokenKind::In)      ? "in"
                                     : at(TokenKind::Inout) ? "inout"
                                     : word("out")          ? "out"
                                     : word("lateout")      ? "lateout"
                                     : word("sym")          ? "sym"
                                                            : "";
        if (direction.empty()) {
            fail(current(), "expected an asm operand direction: in, out, lateout, inout or sym",
                 "E0820");
        }
        take();
        operand.label = atoms_.intern(direction);
        if (direction != "sym" && at(TokenKind::LParen) && current(1).kind == TokenKind::String &&
            current(2).kind == TokenKind::RParen) {
            take();
            operand.set_asm_register(primary());
            take();
        }
        operand.set_operand(direction == "out" || direction == "lateout" ? type() : expression());
        operand.span = joined(label.span, ast_[operand.operand()].span);
        return ast_.add(operand);
    }
    NodeId primary() {
        if (at(TokenKind::If) || at(TokenKind::Switch)) {
            return statement(true);
        }
        if (at(TokenKind::Hash)) {
            return directive();
        }
        if (word("gpu") && current(1).kind == TokenKind::Dot &&
            current(2).kind == TokenKind::Identifier && atoms_.get(current(2).atom) == "native" &&
            current(3).kind == TokenKind::LParen) {
            size_t ahead = 4;
            while (current(ahead).kind == TokenKind::Newline) {
                ++ahead;
            }
            if (current(ahead).kind == TokenKind::Dot) {
                return gpu_native_expression();
            }
        }
        if (asm_block_follows()) {
            return asm_block();
        }
        if (word("asm") && current(1).kind == TokenKind::LParen) {
            return asm_expression();
        }
        if (word("handler") && handler_expression_follows()) {
            return handler_expression();
        }
        switch (current().kind) {
        case TokenKind::Comma:
        case TokenKind::RParen:
        case TokenKind::RBracket:
        case TokenKind::RBrace:
        case TokenKind::Newline:
        case TokenKind::Semicolon:
        case TokenKind::End:
            // Leave the delimiter for the enclosing list or statement to recover at.
            fail(current(),
                 "expected an expression, found " + std::string(spelling(current().kind)));
        default:
            break;
        }
        Token token = take();
        Node node{NodeKind::Error, token.span};
        node.name = token.atom;
        switch (token.kind) {
        case TokenKind::Identifier:
            node.kind = NodeKind::Name;
            node.name_offset = token.span.begin;
            break;
        case TokenKind::Integer:
            node.kind = NodeKind::Integer;
            break;
        case TokenKind::Floating:
            node.kind = NodeKind::Floating;
            break;
        case TokenKind::Byte:
            node.kind = NodeKind::Byte;
            break;
        case TokenKind::Character:
            node.kind = NodeKind::Character;
            break;
        case TokenKind::Bytes:
        case TokenKind::String:
            node.kind = token.kind == TokenKind::Bytes ? NodeKind::Bytes : NodeKind::String;
            break;
        case TokenKind::StringHead: {
            node.kind = NodeKind::Interpolation;
            auto segment = [&](const Token& piece) {
                Node text{NodeKind::String, piece.span};
                text.name = piece.atom;
                return ast_.add(text);
            };
            std::vector<NodeId> parts{segment(token)};
            while (true) {
                parts.push_back(expression());
                if (at(TokenKind::StringMiddle)) {
                    parts.push_back(segment(take()));
                    continue;
                }
                auto tail = expect(TokenKind::StringTail);
                parts.push_back(segment(tail));
                node.span = joined(token.span, tail.span);
                break;
            }
            node.children = ast_.list(parts);
            return ast_.add(node);
        }
        case TokenKind::True:
        case TokenKind::False:
            node.kind = NodeKind::Boolean;
            node.op = token.kind;
            break;
        case TokenKind::Nil:
            node.kind = NodeKind::Nil;
            break;
        case TokenKind::Dot:
            // `.case`: the span stays the '.'; a missing name keeps the node for completion.
            node.kind = NodeKind::Member;
            if (at(TokenKind::Identifier)) {
                auto name = take();
                node.name = name.atom;
                node.name_offset = name.span.begin;
            } else {
                report(current().span,
                       "expected identifier, found " + std::string(spelling(current().kind)));
                node.marks |= Recovered;
            }
            break;
        case TokenKind::LBrace:
            return closure(token);
        case TokenKind::LParen: {
            LogicalContext trailing(no_trailing_, false);
            newlines();
            if (accept(TokenKind::RParen)) {
                node.kind = NodeKind::Tuple;
                return ast_.add(node);
            }
            auto first = expression();
            newlines();
            if (!accept(TokenKind::Comma)) {
                expect_close(TokenKind::RParen, token.span);
                return first;
            }
            node.kind = NodeKind::Tuple;
            std::vector<NodeId> parts{first};
            newlines();
            while (!at(TokenKind::RParen)) {
                parts.push_back(expression());
                newlines();
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                newlines();
            }
            node.children = ast_.list(parts);
            node.span = joined(token.span, expect_close(TokenKind::RParen, token.span));
            break;
        }
        case TokenKind::LBracket: {
            LogicalContext trailing(no_trailing_, false);
            node.kind = NodeKind::Array;
            std::vector<NodeId> parts;
            newlines();
            while (!at(TokenKind::RBracket)) {
                parts.push_back(expression());
                newlines();
                if (parts.size() == 1 && accept(TokenKind::Semicolon)) {
                    node.kind = NodeKind::ArrayRepeat;
                    node.set_repeat_value(parts.front());
                    newlines();
                    node.set_extent(expression());
                    newlines();
                    break;
                }
                if (!accept(TokenKind::Comma)) {
                    break;
                }
                newlines();
            }
            if (node.kind == NodeKind::Array) {
                node.children = ast_.list(parts);
            }
            node.span = joined(token.span, expect_close(TokenKind::RBracket, token.span));
            break;
        }
        case TokenKind::At:
            fail(token, "expected an expression, found '@'; the matrix product continues the "
                        "line of its left operand, so end the previous line with '@'");
        default:
            fail(token, "expected an expression, found " + std::string(spelling(token.kind)));
        }
        return ast_.add(node);
    }

  public:
    Parser(const std::vector<Token>& tokens, const Sources& sources, Atoms& atoms, Ast& ast,
           Diagnostics& diagnostics, ParseLayout* layout)
        : tokens_(tokens), sources_(sources), atoms_(atoms), ast_(ast), diagnostics_(diagnostics),
          layout_(layout) {}
    void run() {
        declaration_list(ast_.declarations, false);
    }
};
} // namespace
void parse(const std::vector<Token>& tokens, const Sources& sources, Atoms& atoms, Ast& ast,
           Diagnostics& diagnostics, ParseLayout* layout) {
    Parser(tokens, sources, atoms, ast, diagnostics, layout).run();
}
} // namespace yugo
