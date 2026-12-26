#include "internal.h"

#include <algorithm>
#include <charconv>
#include <set>

namespace yugo::rewrite::detail {
namespace {
// A same-width spelling lets the normal lexer handle comments, strings and newlines.
// Only identifier tokens in expression-name position can become captures. All ranges
// and literal comparisons use the unmodified rule text.
std::vector<Token> rule_tokens(const Sources& sources, FileId file, Atoms& atoms,
                               Diagnostics& diagnostics) {
    Sources temporary;
    auto text = sources.file(file).text;
    std::replace(text.begin(), text.end(), '$', '_');
    auto id = temporary.add(sources.file(file).name, std::move(text));
    Diagnostics local;
    auto tokens = lex(id, temporary, atoms, local);
    for (auto diagnostic : local.all()) {
        diagnostic.span.file = file;
        for (auto& label : diagnostic.labels) {
            label.span.file = file;
        }
        for (auto& fix : diagnostic.fixes) {
            fix.span.file = file;
        }
        diagnostics.emit(std::move(diagnostic));
    }
    for (auto& token : tokens) {
        token.span.file = file;
    }
    return tokens;
}

class Reader {
  public:
    Reader(const Sources& sources, FileId file, Atoms& atoms, Patterns& patterns,
           Diagnostics& diagnostics)
        : sources_(sources), atoms_(atoms), patterns_(patterns), diagnostics_(diagnostics),
          tokens_(rule_tokens(sources, file, atoms, diagnostics)) {}

    bool read() {
        lines();
        while (current().kind != TokenKind::End) {
            if (patterns_.rules.size() >= 128) {
                return fail(current().span, "at most 128 rewrite rules are allowed");
            }
            Rule rule;
            rule.span = current().span;
            if (!take("rewrite")) {
                return fail(current().span, "expected 'rewrite { pattern } into { replacement }'");
            }
            if (!expression(rule, false)) {
                return false;
            }
            if (!take("into")) {
                return fail(current().span, "expected 'into' after the pattern");
            }
            if (!expression(rule, true)) {
                return false;
            }
            if (take("where")) {
                do {
                    if (!constraint(rule)) {
                        return false;
                    }
                } while (take(","));
            }
            if (take("expect")) {
                if (!take("matches")) {
                    return fail(current().span, "expected 'expect matches COUNT'");
                }
                auto text = sources_.text(current().span);
                uint32_t n = 0;
                auto result = std::from_chars(text.data(), text.data() + text.size(), n);
                if (current().kind != TokenKind::Integer || result.ec != std::errc{} ||
                    result.ptr != text.data() + text.size() || n > max_matches) {
                    return fail(current().span, "expected a match count between 0 and 2048");
                }
                rule.expected = n;
                rule.span.end = current().span.end;
                ++at_;
                lines();
            }
            patterns_.rules.push_back(std::move(rule));
        }
        return !patterns_.rules.empty() ||
               fail(current().span, "expected at least one rewrite rule");
    }

  private:
    const Sources& sources_;
    Atoms& atoms_;
    Patterns& patterns_;
    Diagnostics& diagnostics_;
    std::vector<Token> tokens_;
    size_t at_ = 0;

    const Token& current() const {
        return tokens_[at_];
    }

    void lines() {
        while (current().kind == TokenKind::Newline) {
            ++at_;
        }
    }

    bool take(std::string_view word) {
        if (current().kind == TokenKind::End || sources_.text(current().span) != word) {
            return false;
        }
        ++at_;
        lines();
        return true;
    }

    bool fail(SourceSpan span, std::string message) {
        diagnostics_.error("E0580", span, std::move(message));
        return false;
    }

    bool constraint(Rule& rule) {
        auto invalid = [&](SourceSpan span, std::string message) {
            diagnostics_.error("E0586", span, std::move(message));
            return false;
        };
        Constraint condition;
        auto start = current().span;
        auto name = sources_.text(start);
        if (take("callee")) {
            if (patterns_.ast[rule.pattern].kind != NodeKind::Call) {
                return invalid(start, "'callee' requires a call pattern");
            }
        } else {
            if (!name.starts_with('$')) {
                return invalid(start, "expected '$capture: Type' or 'callee function'");
            }
            for (size_t i = 0; i < rule.slots.size(); ++i) {
                if (rule.slots[i].name == name.substr(1)) {
                    condition.capture = CaptureId{uint32_t(i + 1)};
                }
            }
            if (!condition.capture) {
                return invalid(start, "constraint refers to an unknown capture");
            }
            ++at_;
            lines();
            if (!take(":")) {
                return invalid(current().span, "expected ':' before the capture type");
            }
        }
        for (const auto& other : rule.constraints) {
            if (other.capture == condition.capture) {
                return invalid(start, "duplicate rewrite constraint");
            }
        }
        condition.span = current().span;
        do {
            auto part = sources_.text(current().span);
            if (current().kind != TokenKind::Identifier || part.find('$') != part.npos) {
                return invalid(current().span, "expected a declaration name");
            }
            if (!condition.name.empty()) {
                condition.name += '.';
            }
            condition.name += part;
            if (condition.name.size() > 512) {
                return invalid(current().span, "constraint name exceeds 512 bytes");
            }
            condition.span.end = current().span.end;
            ++at_;
            lines();
        } while (take("."));
        auto next = sources_.text(current().span);
        if ((condition.name == "expect" && next == "matches") ||
            (condition.name == "rewrite" && next == "{")) {
            return invalid(condition.span,
                           "expected a declaration name before '" + condition.name + "'");
        }
        if (current().kind != TokenKind::End && next != "," && next != "expect" &&
            next != "rewrite") {
            return invalid(current().span, "expected ',' or the end of the constraint list");
        }
        rule.span.end = condition.span.end;
        rule.constraints.push_back(std::move(condition));
        return true;
    }

    bool expression(Rule& rule, bool replacement) {
        if (!take("{")) {
            return fail(current().span, "expected an expression in braces");
        }
        size_t first = at_;
        unsigned depth = 1;
        while (current().kind != TokenKind::End) {
            if (current().kind == TokenKind::LBrace) {
                ++depth;
            } else if (current().kind == TokenKind::RBrace && --depth == 0) {
                break;
            }
            ++at_;
        }
        if (depth) {
            return fail(current().span, "expected '}' to close the expression");
        }
        size_t last = at_;
        while (last > first && tokens_[last - 1].kind == TokenKind::Newline) {
            --last;
        }
        if (last == first) {
            return fail(current().span, "empty rewrite expression");
        }
        auto range = joined(tokens_[first].span, tokens_[last - 1].span);
        rule.span.end = current().span.end;
        ++at_;
        lines();

        // Parse an initializer using the public declaration parser. Only the prefix
        // and EOF are synthetic. No directive tokens enter an ordinary Yugo parse.
        SourceSpan start{range.file, range.begin, range.begin};
        std::vector<Token> fragment{{TokenKind::Let, start, {}},
                                    {TokenKind::Identifier, start, atoms_.intern("pattern")},
                                    {TokenKind::Colon, start, {}},
                                    {TokenKind::Identifier, start, atoms_.intern("Int")},
                                    {TokenKind::Equal, start, {}}};
        for (size_t i = first; i < last; ++i) {
            if (tokens_[i].kind == TokenKind::Semicolon) {
                return fail(tokens_[i].span,
                            "expected one expression without a statement separator");
            }
            fragment.push_back(tokens_[i]);
        }
        fragment.push_back({TokenKind::End, {range.file, range.end, range.end}, {}});
        auto& ast = patterns_.ast;
        auto before = ast.declarations.size();
        parse(fragment, sources_, atoms_, ast, diagnostics_);
        if (diagnostics_.has_errors()) {
            return false;
        }
        if (ast.declarations.size() != before + 1 || !ast[ast.declarations.back()].initializer()) {
            return fail(range, "expected one expression");
        }
        auto root = ast[ast.declarations.back()].initializer();
        if (replacement) {
            rule.replacement = range;
        } else {
            rule.pattern = root;
        }
        return captures(rule, root, first, last, replacement);
    }

    bool captures(Rule& rule, NodeId root, size_t first, size_t last, bool replacement) {
        auto& ast = patterns_.ast;
        struct Use {
            NodeId id;
            bool group;
        };
        std::unordered_map<uint32_t, Use> names;
        std::vector<Use> work{{root, false}};
        while (!work.empty()) {
            auto use = work.back();
            work.pop_back();
            const auto& node = ast[use.id];
            if (!supported(node.kind) || node.generics.count) {
                return fail(node.span, "unsupported expression in rewrite rule");
            }
            if (node.kind == NodeKind::Name) {
                names.emplace(node.name_offset, use);
            }
            bool group = node.kind == NodeKind::Unary || node.kind == NodeKind::Binary ||
                         node.kind == NodeKind::Member || node.kind == NodeKind::Call ||
                         node.kind == NodeKind::Index;
            ast.for_each_child(use.id, [&](NodeId child) { work.push_back({child, group}); });
        }
        // Read in source order, independent of AST child storage order.
        size_t next = 0;
        std::set<std::string_view> seen;
        for (size_t i = first; i < last; ++i) {
            auto span = tokens_[i].span;
            auto name = sources_.text(span);
            if (tokens_[i].kind != TokenKind::Identifier || name.find('$') == name.npos) {
                continue;
            }
            auto found = names.find(span.begin);
            if (found == names.end() || !name.starts_with('$') || name.size() == 1 ||
                name.find('$', 1) != name.npos || (name[1] >= '0' && name[1] <= '9')) {
                return fail(span, "use $name in place of a complete expression");
            }
            name.remove_prefix(1);
            if (replacement) {
                if (next >= rule.slots.size() || rule.slots[next].name != name) {
                    diagnostics_.error("E0581", span,
                                       "use each capture exactly once in its original order");
                    return false;
                }
                auto& slot = rule.slots[next++];
                slot.replacement = span;
                slot.group = found->second.group;
            } else {
                if (found->second.id == root) {
                    return fail(span, "a capture alone cannot be a search pattern");
                }
                if (!seen.insert(name).second) {
                    diagnostics_.error("E0581", span, "duplicate capture in the pattern");
                    return false;
                }
                if (rule.slots.size() >= 64) {
                    diagnostics_.error("E0584", span, "at most 64 captures per rule are allowed");
                    return false;
                }
                rule.slots.push_back({std::string(name), span, {}, false});
                patterns_.captures.emplace(found->second.id.value,
                                           CaptureId{uint32_t(rule.slots.size())});
            }
        }
        if (replacement && next < rule.slots.size()) {
            auto& missing = rule.slots[next];
            diagnostics_.emit({Severity::Error,
                               "E0581",
                               "missing capture $" + missing.name,
                               rule.replacement,
                               {{missing.pattern, "captured here"}},
                               {},
                               {}});
            return false;
        }
        return true;
    }
};
} // namespace

bool read_rules(const Sources& sources, FileId file, Atoms& atoms, Patterns& patterns,
                Diagnostics& diagnostics) {
    Reader reader(sources, file, atoms, patterns, diagnostics);
    return !diagnostics.has_errors() && reader.read();
}
} // namespace yugo::rewrite::detail
