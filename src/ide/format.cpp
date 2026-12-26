#include "yugo/format.h"
#include "yugo/syntax.h"
#include "yugo/token.h"
#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace yugo::format {
namespace {
struct Item {
    uint32_t begin = 0, end = 0;
    TokenKind kind = TokenKind::End;
    bool comment = false;
    bool line_comment = false;
};
bool is_opener(TokenKind kind) {
    return kind == TokenKind::LParen || kind == TokenKind::LBracket || kind == TokenKind::LBrace;
}
bool is_closer(TokenKind kind) {
    return kind == TokenKind::RParen || kind == TokenKind::RBracket || kind == TokenKind::RBrace;
}
bool binary(TokenKind kind) {
    switch (kind) {
    case TokenKind::Equal:
    case TokenKind::EqualEqual:
    case TokenKind::BangEqual:
    case TokenKind::IdentityEqual:
    case TokenKind::IdentityNotEqual:
    case TokenKind::LessEqual:
    case TokenKind::GreaterEqual:
    case TokenKind::AndAnd:
    case TokenKind::OrOr:
    case TokenKind::QuestionQuestion:
    case TokenKind::Implies:
    case TokenKind::Arrow:
    case TokenKind::Slash:
    case TokenKind::Percent:
    case TokenKind::Caret:
    case TokenKind::Pipe:
    case TokenKind::ShiftLeft:
    case TokenKind::AddAssign:
    case TokenKind::SubAssign:
    case TokenKind::MulAssign:
    case TokenKind::DivAssign:
    case TokenKind::RemAssign:
    case TokenKind::AndAssign:
    case TokenKind::OrAssign:
    case TokenKind::XorAssign:
    case TokenKind::ShlAssign:
    case TokenKind::ShrAssign:
    case TokenKind::WrapAddAssign:
    case TokenKind::WrapSubAssign:
    case TokenKind::WrapMulAssign:
        return true;
    default:
        return false;
    }
}
// Tokens whose role depends on context: generic brackets or comparisons, prefix or
// infix operators, ranges. Their spacing is the author's, normalized to zero or one.
bool ambiguous(TokenKind kind) {
    switch (kind) {
    case TokenKind::Less:
    case TokenKind::Greater:
    case TokenKind::ShiftRight:
    case TokenKind::Star:
    case TokenKind::Amp:
    case TokenKind::Minus:
    case TokenKind::Plus:
    case TokenKind::RangeOpen:
    case TokenKind::RangeClosed:
    case TokenKind::Question:
    // `&*` also lexes the prefix pair in `&*pointer`.
    case TokenKind::WrapAdd:
    case TokenKind::WrapSub:
    case TokenKind::WrapMul:
        return true;
    default:
        return false;
    }
}
std::string normalized_comment(std::string_view source) {
    std::string result;
    for (size_t begin = 0; begin < source.size();) {
        auto end = source.find_first_of("\r\n", begin);
        auto finish = end == std::string_view::npos ? source.size() : end;
        auto trimmed = finish;
        while (trimmed > begin && (source[trimmed - 1] == ' ' || source[trimmed - 1] == '\t' ||
                                   source[trimmed - 1] == '\v' || source[trimmed - 1] == '\f')) {
            --trimmed;
        }
        result.append(source.substr(begin, trimmed - begin));
        if (end == std::string_view::npos) {
            break;
        }
        result += '\n';
        begin = end + 1;
        if (source[end] == '\r' && begin < source.size() && source[begin] == '\n') {
            ++begin;
        }
    }
    return result;
}

class Printer {
  public:
    Printer(std::string_view text, std::vector<Item> items, const FormatOptions& options,
            const Ast& ast, const ParseLayout& layout)
        : text_(text), items_(std::move(items)), options_(options), ast_(ast), layout_(layout) {
        for (const auto& item : items_) {
            if (item.comment) {
                auto original = text_.substr(item.begin, item.end - item.begin);
                auto normalized = normalized_comment(original);
                if (original != normalized) {
                    comments_.emplace(item.begin, std::move(normalized));
                }
            }
        }
        for (auto word : contextual_words()) {
            contextual_.insert(word);
        }
    }
    bool run(FormatResult& result) {
        classify();
        return emit(result);
    }
    bool continuation(size_t i) const {
        auto next = i;
        while (next < items_.size() && items_[next].comment) {
            ++next;
        }
        if (next + 1 >= items_.size() || items_[next].kind != TokenKind::Dot ||
            items_[next + 1].kind != TokenKind::Identifier) {
            return false;
        }
        auto previous = i;
        while (previous > 0 && items_[previous - 1].comment) {
            --previous;
        }
        if (previous == 0 || infix_[previous - 1] || prefix_[previous - 1]) {
            return false;
        }
        switch (items_[previous - 1].kind) {
        case TokenKind::Identifier:
        case TokenKind::Type:
        case TokenKind::Integer:
        case TokenKind::Floating:
        case TokenKind::String:
        case TokenKind::StringTail:
        case TokenKind::True:
        case TokenKind::False:
        case TokenKind::RParen:
        case TokenKind::RBracket:
        case TokenKind::RBrace:
        case TokenKind::Question:
            return true;
        default:
            return false;
        }
    }

  private:
    enum class Break { None, Space, Soft, Hard };
    struct Gap {
        Break kind = Break::None;
        bool boundary = false;
        bool flow = false;
        uint32_t blank = 0;
    };
    struct Group {
        size_t close = 0;
        size_t parent = none;
        size_t width = 0;
        size_t layout_end = 0;
        bool compact = false;
        bool broken = false;
        uint32_t base = 0;
        bool arm = false;
    };
    static constexpr size_t none = SIZE_MAX;
    std::string_view text_;
    std::vector<Item> items_;
    FormatOptions options_;
    const Ast& ast_;
    const ParseLayout& layout_;
    std::unordered_set<std::string_view> contextual_;
    std::unordered_map<uint32_t, std::string> comments_;
    std::vector<Group> groups_;
    std::vector<size_t> parent_, matching_;
    std::vector<Gap> gaps_;
    std::vector<bool> infix_, prefix_, arm_, arm_colon_, protected_, clause_;
    std::vector<size_t> suffix_;

    std::string_view spelling(const Item& item) const {
        if (item.comment) {
            auto found = comments_.find(item.begin);
            if (found != comments_.end()) {
                return found->second;
            }
        }
        return text_.substr(item.begin, item.end - item.begin);
    }
    size_t at(uint32_t offset) const {
        return static_cast<size_t>(
            std::lower_bound(items_.begin(), items_.end(), offset,
                             [](const Item& item, uint32_t value) { return item.begin < value; }) -
            items_.begin());
    }
    static size_t columns(std::string_view value) {
        size_t result = 0;
        for (unsigned char byte : value) {
            result += (byte & 0xc0) != 0x80;
        }
        return result;
    }
    void classify() {
        const auto count = items_.size();
        groups_.resize(count);
        parent_.assign(count, none);
        matching_.assign(count, none);
        infix_.assign(count, false);
        prefix_.assign(count, false);
        arm_.assign(count, false);
        arm_colon_.assign(count, false);
        protected_.assign(count, false);
        clause_.assign(count, false);
        gaps_.resize(count + 1);
        std::vector<size_t> stack;
        for (size_t i = 0; i < count; ++i) {
            parent_[i] = stack.empty() ? none : stack.back();
            if (items_[i].comment) {
                continue;
            }
            if (is_opener(items_[i].kind)) {
                groups_[i].parent = parent_[i];
                groups_[i].compact = items_[i].kind != TokenKind::LBrace;
                stack.push_back(i);
            } else if (is_closer(items_[i].kind) && !stack.empty()) {
                auto open = stack.back();
                stack.pop_back();
                matching_[open] = i;
                matching_[i] = open;
                groups_[open].close = i;
            }
        }
        for (const auto& op : layout_.operators) {
            auto i = at(op.span.begin);
            if (i < count && items_[i].begin == op.span.begin) {
                (op.binary ? infix_ : prefix_)[i] = true;
            }
        }
        auto compact_block = [&](NodeId block) {
            if (!block) {
                return;
            }
            auto i = at(ast_[block].span.begin);
            if (i < count && items_[i].kind == TokenKind::LBrace) {
                groups_[i].compact = true;
            }
        };
        for (uint32_t n = 1; n < ast_.size(); ++n) {
            const auto& node = ast_[NodeId{n}];
            for (auto contract : ast_.children(node.contracts)) {
                auto i = at(ast_[contract].span.begin);
                if (i < count) {
                    clause_[i] = true;
                }
            }
            if (node.kind == NodeKind::Closure) {
                if (ast_.children(node.body()).size() <= 1) {
                    compact_block(node.body());
                }
                auto begin = at(node.span.begin);
                // The parser recognizes a closure by adjacent { [ tokens. Capture
                // and parameter lists can otherwise wrap at grammar-approved gaps.
                if (begin + 1 < count) {
                    protected_[begin + 1] = true;
                }
            } else if (node.kind == NodeKind::IfExpression) {
                compact_block(node.body());
                if (node.else_body() && ast_[node.else_body()].kind == NodeKind::Block) {
                    compact_block(node.else_body());
                }
            } else if (node.kind == NodeKind::Quantifier) {
                auto begin = at(node.span.begin), end = at(node.span.end);
                if (end && items_[end - 1].kind == TokenKind::RBrace) {
                    auto open = matching_[end - 1];
                    if (open != none && open >= begin) {
                        groups_[open].compact = true;
                    }
                }
            }
            if (node.kind == NodeKind::SwitchArm || node.kind == NodeKind::SelectArm) {
                auto i = at(node.span.begin);
                if (i < count && items_[i].begin == node.span.begin) {
                    arm_[i] = true;
                    const auto owner = parent_[i];
                    for (++i; i < count && parent_[i] == owner; ++i) {
                        if (items_[i].kind == TokenKind::Colon) {
                            arm_colon_[i] = true;
                            break;
                        }
                        if (is_opener(items_[i].kind) && matching_[i] != none) {
                            i = matching_[i];
                        }
                    }
                }
            }
        }
        for (const auto& region : layout_.regions) {
            auto begin = at(region.span.begin), end = at(region.span.end);
            if (begin >= count || items_[begin].begin != region.span.begin) {
                continue;
            }
            if (ast_[region.node].kind == NodeKind::IfExpression && end) {
                auto open = at(ast_[ast_[region.node].body()].span.begin);
                if (open < count && items_[open].kind == TokenKind::LBrace) {
                    groups_[open].layout_end = std::max(groups_[open].layout_end, end - 1);
                }
            }
            if (ast_[region.node].kind == NodeKind::SwitchExpression && end &&
                items_[end - 1].kind == TokenKind::RBrace) {
                auto open = matching_[end - 1];
                if (open != none) {
                    groups_[open].compact = true;
                }
            }
            if (region.boundary) {
                gaps_[begin].boundary = true;
                gaps_[end].boundary = true;
            }
        }
        for (auto separator : layout_.separators) {
            auto index = at(separator.begin);
            if (index < count && items_[index].begin == separator.begin) {
                // An explicit separator retained before a leading dot ends the previous line.
                gaps_[index].boundary = false;
                ++index;
            }
            gaps_[index].boundary = true;
        }
        std::unordered_set<uint32_t> break_before(layout_.break_before.begin(),
                                                  layout_.break_before.end());
        unsigned angle_depth = 0;
        for (size_t i = 0; i < count; ++i) {
            auto& gap = gaps_[i];
            auto previous_end = i ? items_[i - 1].end : 0;
            auto original = text_.substr(previous_end, items_[i].begin - previous_end);
            auto lines = static_cast<uint32_t>(std::count(original.begin(), original.end(), '\n'));
            gap.blank = lines > 1 ? std::min(options_.max_blank_lines, lines - 1) : 0;
            if (!i) {
                continue;
            }
            const auto a = items_[i - 1].kind, b = items_[i].kind;
            gap.kind = space(i, i < 2) ? Break::Space : Break::None;
            if (a == TokenKind::At && !infix_[i - 1]) {
                gap.kind = Break::None;
            }
            if (prefix_[i - 1]) {
                gap.kind =
                    a == TokenKind::Borrow || a == TokenKind::Inout || a == TokenKind::Consume
                        ? Break::Space
                        : Break::None;
            }
            if (a == TokenKind::Less && !infix_[i - 1]) {
                ++angle_depth;
            } else if (a == TokenKind::Greater && angle_depth && !infix_[i - 1]) {
                --angle_depth;
            } else if (a == TokenKind::ShiftRight && angle_depth && !infix_[i - 1]) {
                angle_depth -= std::min(angle_depth, 2u);
            }
            if (infix_[i - 1] || infix_[i]) {
                auto op = infix_[i] ? b : a;
                gap.kind = op == TokenKind::RangeOpen || op == TokenKind::RangeClosed
                               ? Break::None
                               : Break::Space;
            }
            auto owner = parent_[i];
            if (is_opener(a)) {
                owner = i - 1;
            }
            bool compact = owner != none && groups_[owner].compact;
            if (lines) {
                gap.kind = Break::Hard;
            }
            if (gap.boundary || arm_[i]) {
                gap.kind = compact ? Break::Soft : Break::Hard;
            }
            if (a == TokenKind::Const ||
                (items_[i - 1].kind == TokenKind::Identifier &&
                 spelling(items_[i - 1]) == "ghost") ||
                (a == TokenKind::Colon && !arm_colon_[i - 1] &&
                 (b == TokenKind::While || b == TokenKind::For || b == TokenKind::Const))) {
                gap.kind = Break::Space;
            }
            // Else belongs to the preceding conditional, not a new statement.
            if (b == TokenKind::Else ||
                (a == TokenKind::Else && (b == TokenKind::If || b == TokenKind::Const))) {
                gap.kind = Break::Space;
            }
            if (b == TokenKind::LBrace && !gap.boundary) {
                gap.kind = Break::Space;
            }
            if (owner != none && (is_opener(a) || is_closer(b))) {
                if (items_[owner].kind == TokenKind::LBrace ||
                    break_before.contains(items_[i].begin)) {
                    gap.kind = compact ? Break::Soft : Break::Hard;
                }
                gap.blank = 0;
            } else if (!gap.boundary && !arm_[i] &&
                       ((a == TokenKind::Comma && break_before.contains(items_[i].begin)) ||
                        infix_[i - 1] || arm_colon_[i - 1])) {
                gap.kind = Break::Soft;
                gap.flow = infix_[i - 1] ||
                           (a == TokenKind::Comma && (angle_depth || owner == none ||
                                                      items_[owner].kind == TokenKind::LBrace));
                if (arm_colon_[i - 1] && !compact) {
                    gap.kind = Break::Hard;
                }
            }
            if (!gap.boundary && break_before.contains(items_[i].begin) &&
                (b == TokenKind::Arrow ||
                 (b == TokenKind::Identifier &&
                  (spelling(items_[i]) == "uses" || spelling(items_[i]) == "from")))) {
                gap.kind = Break::Soft;
                gap.flow = true;
            }
            if (clause_[i]) {
                gap.kind = Break::Hard;
                gap.flow = true;
            }
            // A line that starts with `.name` after an operand continues its expression (the
            // parser's rule): the break stays, with a continuation indent, as do comment lines
            // inside such a chain.
            if (lines && continuation(i)) {
                gap.kind = Break::Hard;
                gap.flow = true;
            }
            // A newly inserted newline after > or >> can make the parser's
            // generic-argument lookahead reinterpret an earlier comparison as
            // a type application (for example a < b > &*c). Retain this gap.
            if (!lines && infix_[i - 1] &&
                (a == TokenKind::Greater || a == TokenKind::ShiftRight)) {
                gap.kind = Break::Space;
                gap.flow = false;
            }
            // Never put a newline in a literal or move a token through a comment.
            if (items_[i - 1].line_comment ||
                ((items_[i].comment || items_[i - 1].comment) && lines)) {
                gap.kind = Break::Hard;
            } else if (items_[i].comment || items_[i - 1].comment) {
                gap.kind = Break::Space;
            }
            if (protected_[i] && !items_[i].comment && !items_[i - 1].comment) {
                gap.kind = space(i, i < 2) ? Break::Space : Break::None;
                gap.blank = 0;
            }
            if (gap.blank && gap.kind == Break::Soft) {
                gap.kind = Break::Hard;
            }
        }
        // Prefix sums make each group's flat width and hard-break test O(1).
        std::vector<size_t> widths(count + 1), hard(count + 1);
        for (size_t i = 0; i < count; ++i) {
            widths[i + 1] =
                widths[i] + columns(spelling(items_[i])) + (gaps_[i].kind != Break::None);
            hard[i + 1] = hard[i] + (gaps_[i].kind == Break::Hard) +
                          (spelling(items_[i]).find('\n') != std::string_view::npos);
        }
        for (size_t i = 0; i < count; ++i) {
            if (matching_[i] > i && matching_[i] != none) {
                auto end = std::max(matching_[i], groups_[i].layout_end);
                groups_[i].width =
                    hard[end + 1] != hard[i + 1]
                        ? SIZE_MAX
                        : widths[end + 1] - widths[i] - (gaps_[i].kind != Break::None);
            }
        }
        suffix_.assign(count + 1, 0);
        for (size_t i = count; i-- > 0;) {
            suffix_[i] = columns(spelling(items_[i]));
            if (i + 1 < count && gaps_[i + 1].kind != Break::Hard &&
                !(gaps_[i + 1].kind == Break::Soft && gaps_[i + 1].flow)) {
                suffix_[i] += suffix_[i + 1] + (gaps_[i + 1].kind != Break::None);
            }
        }
    }

    bool emit(FormatResult& result) {
        size_t column = 0;
        uint32_t current_indent = 0;
        size_t limit = 2 * text_.size() + (1u << 20);
        auto replace = [&](uint32_t begin, uint32_t end, std::string_view value) {
            if (result.text.size() + value.size() > limit) {
                return false;
            }
            if (text_.substr(begin, end - begin) != value) {
                if (!result.edits.empty() && result.edits.back().end == begin) {
                    result.edits.back().end = end;
                    result.edits.back().text += value;
                } else {
                    result.edits.push_back({begin, end, std::string(value)});
                }
            }
            result.text += value;
            return true;
        };
        for (size_t i = 0; i < items_.size(); ++i) {
            const auto& item = items_[i];
            auto owner = parent_[i];
            auto indent = owner == none ? 0 : groups_[owner].base + 1;
            if (owner != none && groups_[owner].arm) {
                ++indent;
            }
            if (arm_[i] && owner != none) {
                indent = groups_[owner].base + 1;
                groups_[owner].arm = false;
            }
            if (is_closer(item.kind) && matching_[i] != none) {
                indent = groups_[matching_[i]].base;
            }
            auto kind = gaps_[i].kind;
            bool broken = kind == Break::Hard;
            if (kind == Break::Soft) {
                auto group = owner;
                if (i && is_opener(items_[i - 1].kind)) {
                    group = i - 1;
                }
                broken = group != none && groups_[group].broken && !gaps_[i].flow;
                if (!broken && gaps_[i].flow && column + 1 + suffix_[i] > options_.column_limit) {
                    broken = true;
                }
            }
            if (broken && gaps_[i].flow) {
                ++indent;
            }
            std::string gap;
            if (i && broken) {
                gap.assign(1 + gaps_[i].blank, '\n');
                gap.append(static_cast<size_t>(indent) * options_.indent, ' ');
                column = static_cast<size_t>(indent) * options_.indent;
                current_indent = indent;
            } else if (i && kind != Break::None) {
                bool tight =
                    (is_opener(items_[i - 1].kind) && items_[i - 1].kind != TokenKind::LBrace) ||
                    (is_closer(item.kind) && item.kind != TokenKind::RBrace) ||
                    (item.kind == TokenKind::RBrace && items_[i - 1].kind == TokenKind::LBrace) ||
                    (infix_[i - 1] && (items_[i - 1].kind == TokenKind::RangeOpen ||
                                       items_[i - 1].kind == TokenKind::RangeClosed));
                if (!tight) {
                    gap = " ";
                    ++column;
                }
            }
            auto begin = i ? items_[i - 1].end : 0;
            if (!replace(begin, item.begin, gap)) {
                return false;
            }
            if (is_opener(item.kind) && matching_[i] != none) {
                auto& group = groups_[i];
                group.base = current_indent;
                if (item.kind == TokenKind::LBrace) {
                    if (owner == none) {
                        group.base = 0;
                    } else if (items_[owner].kind == TokenKind::LBrace) {
                        group.base = groups_[owner].base + 1 + unsigned(groups_[owner].arm);
                    }
                }
                group.broken = (!group.compact || group.width > options_.column_limit ||
                                column > options_.column_limit -
                                             std::min<size_t>(group.width, options_.column_limit));
            }
            auto value = spelling(item);
            if (!replace(item.begin, item.end, value)) {
                return false;
            }
            auto last_line = value.rfind('\n');
            column = last_line == std::string_view::npos ? column + columns(value)
                                                         : columns(value.substr(last_line + 1));
            if (arm_colon_[i] && owner != none) {
                groups_[owner].arm = true;
            }
        }
        return replace(items_.empty() ? 0 : items_.back().end, static_cast<uint32_t>(text_.size()),
                       items_.empty() ? "" : "\n");
    }
    bool space(size_t index, bool previous_starts_row) const {
        const auto& before = items_[index - 1];
        const auto& after = items_[index];
        bool had = after.begin > before.end;
        if (after.line_comment) {
            return true;
        }
        if (before.comment || after.comment) {
            return had;
        }
        auto a = before.kind, b = after.kind;
        if (a == TokenKind::LParen || a == TokenKind::LBracket) {
            return false;
        }
        if (b == TokenKind::RParen || b == TokenKind::RBracket) {
            return false;
        }
        if (a == TokenKind::LBrace) {
            return b != TokenKind::RBrace;
        }
        if (b == TokenKind::RBrace) {
            return true;
        }
        if (b == TokenKind::Comma || b == TokenKind::Semicolon) {
            return false;
        }
        if (a == TokenKind::Comma || a == TokenKind::Semicolon) {
            return true;
        }
        if (a == TokenKind::StringHead || a == TokenKind::StringMiddle ||
            b == TokenKind::StringMiddle || b == TokenKind::StringTail) {
            return false;
        }
        // `2386. 67` is a member access; joined it would read as the float 2386.67.
        if ((a == TokenKind::Integer && b == TokenKind::Dot) ||
            (a == TokenKind::Dot && b == TokenKind::Integer && !previous_starts_row &&
             items_[index - 2].kind == TokenKind::Integer)) {
            return had;
        }
        // `a @ b` (the matrix product) after an operand; elsewhere `@` starts an attribute.
        if (b == TokenKind::At && attaches(before)) {
            return true;
        }
        if (a == TokenKind::At && !previous_starts_row && attaches(items_[index - 2])) {
            return true;
        }
        if (a == TokenKind::Dot || a == TokenKind::At || a == TokenKind::Hash ||
            a == TokenKind::Bang || a == TokenKind::Tilde) {
            return false;
        }
        if (b == TokenKind::Colon) {
            return false;
        }
        if (a == TokenKind::Colon) {
            return true;
        }
        // `#case(...)` and `@attribute(...)` attach like names.
        bool attached = attaches(before) ||
                        (!previous_starts_row && (items_[index - 2].kind == TokenKind::Hash ||
                                                  (items_[index - 2].kind == TokenKind::At &&
                                                   (index < 3 || !attaches(items_[index - 3])))));
        if (b == TokenKind::Dot) {
            // Member access; otherwise an implicit member such as `.none`.
            if (attached || a == TokenKind::Question) {
                return false;
            }
            if (contextual(before)) {
                return had;
            }
        }
        if (b == TokenKind::Question && (attached || a == TokenKind::Greater)) {
            return false;
        }
        if (b == TokenKind::LBracket && handler_effect(index - 1)) {
            return true;
        }
        // `extent n of (a, b)` keeps the space a call would not have.
        if (b == TokenKind::LParen && extent_operands(index - 1)) {
            return true;
        }
        if (b == TokenKind::LParen || b == TokenKind::LBracket) {
            // `[captures] (parameters)` of a closure keeps its space.
            if (attached && !(a == TokenKind::RBracket && b == TokenKind::LParen)) {
                return false;
            }
            if (a == TokenKind::RBracket) {
                return had;
            }
            // `in("x8")` of an asm operand and `for x in (a..<b)` keep their written spacing.
            if (contextual(before) || a == TokenKind::RBrace || a == TokenKind::Greater ||
                a == TokenKind::ShiftRight || a == TokenKind::Question || a == TokenKind::In ||
                a == TokenKind::Inout) {
                return had;
            }
        }
        if (b == TokenKind::LBrace || a == TokenKind::RBrace) {
            return true;
        }
        if (binary(a) || binary(b)) {
            return true;
        }
        if (ambiguous(a) || ambiguous(b)) {
            return had;
        }
        return true;
    }
    bool contextual(const Item& item) const {
        return item.kind == TokenKind::Identifier && contextual_.contains(spelling(item));
    }
    bool extent_operands(size_t index) const {
        return index >= 2 && items_[index].kind == TokenKind::Identifier &&
               spelling(items_[index]) == "of" && items_[index - 1].kind == TokenKind::Identifier &&
               items_[index - 2].kind == TokenKind::Identifier &&
               spelling(items_[index - 2]) == "extent";
    }
    bool handler_effect(size_t index) const {
        while (index >= 2 && items_[index].kind == TokenKind::Identifier &&
               items_[index - 1].kind == TokenKind::Dot) {
            index -= 2;
        }
        return index >= 1 && items_[index].kind == TokenKind::Identifier &&
               items_[index - 1].kind == TokenKind::Identifier &&
               spelling(items_[index - 1]) == "handler";
    }
    bool attaches(const Item& item) const {
        switch (item.kind) {
        case TokenKind::Identifier:
            return !contextual(item);
        case TokenKind::Integer:
        case TokenKind::Floating:
        case TokenKind::String:
        case TokenKind::StringTail:
        case TokenKind::Bytes:
        case TokenKind::Byte:
        case TokenKind::Character:
        case TokenKind::True:
        case TokenKind::False:
        case TokenKind::Nil:
        case TokenKind::Init:
        case TokenKind::Subscript:
        case TokenKind::Type:
        case TokenKind::RParen:
        case TokenKind::RBracket:
            return true;
        default:
            return false;
        }
    }
};

// Compare original token spellings, excluding newline tokens and exactly those
// semicolons that the parser consumed as statement separators. Array semicolons
// and every other token remain part of the preservation contract.
struct Shape {
    std::vector<std::pair<TokenKind, std::string>> tokens;
    std::vector<std::string> comments;
};
Shape shape(std::string_view text, const std::vector<Token>& tokens,
            const std::vector<SourceSpan>& comments, const ParseLayout& layout) {
    Shape result;
    std::unordered_set<uint32_t> separators;
    for (auto span : layout.separators) {
        separators.insert(span.begin);
    }
    for (const auto& token : tokens) {
        if (separators.contains(token.span.begin)) {
            continue;
        }
        if (token.kind == TokenKind::Newline) {
            continue;
        }
        if (token.kind == TokenKind::End) {
            break;
        }
        result.tokens.emplace_back(
            token.kind,
            std::string(text.substr(token.span.begin, token.span.end - token.span.begin)));
    }
    for (auto span : comments) {
        result.comments.push_back(
            normalized_comment(text.substr(span.begin, span.end - span.begin)));
    }
    return result;
}
bool same_tree(const Ast& a, const Ast& b) {
    if (a.declarations.size() != b.declarations.size()) {
        return false;
    }
    std::vector<std::pair<NodeId, NodeId>> work;
    for (size_t i = 0; i < a.declarations.size(); ++i) {
        work.emplace_back(a.declarations[i], b.declarations[i]);
    }
    std::vector<NodeId> left, right;
    while (!work.empty()) {
        auto [x, y] = work.back();
        work.pop_back();
        const auto &p = a[x], &q = b[y];
        if (p.kind != q.kind || p.op != q.op || p.modifiers != q.modifiers || p.marks != q.marks ||
            p.name != q.name || p.label != q.label) {
            return false;
        }
        // Preserve null child slots and list boundaries, not just their flattened
        // traversal: otherwise moving a child between roles could compare equal.
        if (bool(p.annotation()) != bool(q.annotation()) ||
            bool(p.initializer()) != bool(q.initializer()) ||
            bool(p.else_body()) != bool(q.else_body()) || p.children.count != q.children.count ||
            p.generics.count != q.generics.count || p.attributes.count != q.attributes.count ||
            p.constraints.count != q.constraints.count || p.contracts.count != q.contracts.count ||
            p.borrow_sources().count != q.borrow_sources().count ||
            ((p.kind == NodeKind::Closure || p.kind == NodeKind::Handler) &&
             p.captures().count != q.captures().count)) {
            return false;
        }
        left.clear();
        right.clear();
        a.for_each_child(x, [&](NodeId child) { left.push_back(child); });
        b.for_each_child(y, [&](NodeId child) { right.push_back(child); });
        if (left.size() != right.size()) {
            return false;
        }
        for (size_t i = 0; i < left.size(); ++i) {
            work.emplace_back(left[i], right[i]);
        }
    }
    return true;
}
}

std::unique_ptr<FormatResult> format_source(std::string name, std::string text,
                                            const FormatOptions& requested) {
    auto result = std::make_unique<FormatResult>();
    FormatOptions options = requested;
    options.indent = std::clamp<uint32_t>(options.indent, 1, 16);
    options.column_limit = std::clamp<uint32_t>(options.column_limit, 20, 1000);
    options.max_blank_lines = std::min<uint32_t>(options.max_blank_lines, 16);
    auto file = result->sources.add(std::move(name), std::move(text));
    std::string_view source = result->sources.file(file).text;
    Atoms atoms;
    std::vector<SourceSpan> comments;
    auto tokens = lex(file, result->sources, atoms, result->diagnostics, &comments);
    Ast ast;
    ParseLayout layout;
    if (!result->diagnostics.has_errors()) {
        parse(tokens, result->sources, atoms, ast, result->diagnostics, &layout);
    }
    if (result->diagnostics.has_errors()) {
        return result;
    }
    std::vector<Item> items;
    items.reserve(tokens.size() + comments.size());
    for (const auto& token : tokens) {
        if (token.kind != TokenKind::Newline && token.kind != TokenKind::End) {
            items.push_back({token.span.begin, token.span.end, token.kind, false, false});
        }
    }
    for (auto span : comments) {
        bool line = source.substr(span.begin, 2) == "//";
        items.push_back({span.begin, span.end, TokenKind::End, true, line});
    }
    std::sort(items.begin(), items.end(),
              [](const Item& a, const Item& b) { return a.begin < b.begin; });
    // Preserve interpolated literals as complete source leaves. Their embedded
    // expressions can have newline-sensitive literal delimiters.
    std::vector<SourceSpan> literals;
    for (uint32_t n = 1; n < ast.size(); ++n) {
        const auto& node = ast[NodeId{n}];
        if (node.kind == NodeKind::Interpolation) {
            literals.push_back(node.span);
        }
        // Assembly is line-oriented and column-aligned by hand: keep a body as written.
        if (node.kind == NodeKind::AsmBody && node.span.end > node.span.begin + 1) {
            auto blank = [](char c) { return c == ' ' || c == '\t' || c == '\r' || c == '\n'; };
            auto begin = node.span.begin + 1, end = node.span.end - 1;
            while (begin < end && blank(source[begin])) {
                ++begin;
            }
            while (end > begin && blank(source[end - 1])) {
                --end;
            }
            if (begin < end) {
                literals.push_back({node.span.file, begin, end});
            }
        }
    }
    std::sort(literals.begin(), literals.end(), [](auto a, auto b) {
        return a.begin < b.begin || (a.begin == b.begin && a.end > b.end);
    });
    std::unordered_set<uint32_t> separators;
    for (auto span : layout.separators) {
        separators.insert(span.begin);
    }
    std::vector<Item> retained;
    size_t literal = 0;
    uint32_t protected_end = 0;
    for (size_t i = 0; i < items.size(); ++i) {
        auto item = items[i];
        if (item.begin < protected_end) {
            continue;
        }
        while (literal < literals.size() && literals[literal].begin < item.begin) {
            ++literal;
        }
        if (literal < literals.size() && literals[literal].begin == item.begin) {
            protected_end = literals[literal++].end;
            item.end = protected_end;
            item.kind = TokenKind::String;
        }
        if (separators.contains(item.begin)) {
            // A newline alone would parse a following .name as member access.
            size_t next = i + 1;
            while (next < items.size() && items[next].comment) {
                ++next;
            }
            if (next == items.size() || items[next].kind != TokenKind::Dot) {
                continue;
            }
        }
        retained.push_back(item);
    }
    bool within_limit = Printer(source, std::move(retained), options, ast, layout).run(*result);

    // Fail closed: the output must lex and parse to the same tokens, comments and tree.
    auto refuse = [&](std::string reason) {
        result->diagnostics.error("E0110", SourceSpan{file, 0, 0},
                                  "the formatter could not preserve this source: " + reason);
        result->text.clear();
        result->edits.clear();
        return std::move(result);
    };
    if (!within_limit) {
        return refuse("the output exceeds its size limit");
    }
    if (options.range) {
        auto requested = *options.range;
        if (requested.begin > requested.end || requested.end > source.size()) {
            return refuse("the requested range is outside the source");
        }
        auto whitespace = [](char c) { return c == ' ' || c == '\t' || c == '\r' || c == '\n'; };
        while (requested.begin < requested.end && whitespace(source[requested.begin])) {
            ++requested.begin;
        }
        while (requested.end > requested.begin && whitespace(source[requested.end - 1])) {
            --requested.end;
        }
        FormatRange chosen{0, static_cast<uint32_t>(source.size())};
        for (auto region : layout.regions) {
            if (region.boundary && region.span.begin <= requested.begin &&
                region.span.end >= requested.end &&
                region.span.end - region.span.begin < chosen.end - chosen.begin) {
                chosen = {region.span.begin, region.span.end};
            }
        }
        while (chosen.begin &&
               (source[chosen.begin - 1] == ' ' || source[chosen.begin - 1] == '\t')) {
            --chosen.begin;
        }
        while (chosen.end < source.size() &&
               (source[chosen.end] == ' ' || source[chosen.end] == '\t' ||
                source[chosen.end] == '\r')) {
            ++chosen.end;
        }
        if (chosen.end < source.size() && source[chosen.end] == '\n') {
            ++chosen.end;
        }
        // A changed gap can include the line break immediately preceding the unit.
        if (chosen.begin && source[chosen.begin - 1] == '\n') {
            --chosen.begin;
            if (chosen.begin && source[chosen.begin - 1] == '\r') {
                --chosen.begin;
            }
        }
        result->range = chosen;
        std::erase_if(result->edits, [&](const FormatEdit& edit) {
            return edit.begin < chosen.begin || edit.end > chosen.end;
        });
        result->text.clear();
        uint32_t position = 0;
        for (const auto& edit : result->edits) {
            result->text.append(source.substr(position, edit.begin - position));
            result->text += edit.text;
            position = edit.end;
        }
        result->text.append(source.substr(position));
    }
    Sources scratch;
    Diagnostics check(1);
    std::vector<SourceSpan> output_comments;
    auto output = scratch.add("formatted", result->text);
    auto output_tokens = lex(output, scratch, atoms, check, &output_comments);
    Ast output_ast;
    ParseLayout output_layout;
    if (!check.has_errors()) {
        parse(output_tokens, scratch, atoms, output_ast, check, &output_layout);
    }
    if (check.has_errors()) {
        return refuse("the output does not parse (" + check.all().front().message + ")");
    }
    auto before = shape(source, tokens, comments, layout);
    auto after = shape(scratch.file(output).text, output_tokens, output_comments, output_layout);
    if (before.tokens != after.tokens) {
        return refuse("the output has different tokens");
    }
    if (before.comments != after.comments) {
        return refuse("the output has different comments");
    }
    if (!same_tree(ast, output_ast)) {
        return refuse("the output has a different syntax tree");
    }
    result->changed = result->text != source;
    return result;
}
}
