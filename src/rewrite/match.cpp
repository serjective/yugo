#include "internal.h"
#include <algorithm>
#include <map>

namespace yugo::rewrite {
namespace {
using namespace detail;

// The parser's layout records retain parentheses that are absent from abstract
// node spans. Include intermediate receivers and LHS nodes of chained operations,
// but never declaration names, argument labels or interpolation text segments.
struct Target {
    Ast ast;
    std::vector<SourceSpan> ranges;
    std::vector<bool> expressions;

    bool read(const Sources& sources, FileId file, Atoms& atoms, Diagnostics& diagnostics) {
        auto tokens = lex(file, sources, atoms, diagnostics);
        if (diagnostics.has_errors()) {
            return false;
        }
        ParseLayout layout;
        parse(tokens, sources, atoms, ast, diagnostics, &layout);
        if (diagnostics.has_errors()) {
            return false;
        }
        ranges.resize(ast.size());
        expressions.resize(ast.size());
        for (auto region : layout.regions) {
            if (!region.boundary && region.node) {
                expressions[region.node.value] = true;
                ranges[region.node.value] = joined(ranges[region.node.value], region.span);
            }
        }
        for (uint32_t i = uint32_t(ast.size()); i-- > 1;) {
            const auto& node = ast[NodeId{i}];
            if (expressions[i] && supported(node.kind) && !node.generics.count) {
                ast.for_each_child(NodeId{i},
                                   [&](NodeId child) { expressions[child.value] = true; });
            }
        }
        for (uint32_t i = 1; i < ast.size(); ++i) {
            if (expressions[i]) {
                ranges[i] = joined(ranges[i], inner_range(NodeId{i}, atoms));
            }
        }
        return true;
    }

    // A match leaves surrounding parentheses in the destination. Captures retain their
    // parentheses, including those required to evaluate a nested receiver or operand.
    SourceSpan inner_range(NodeId id, const Atoms& atoms) const {
        const auto& node = ast[id];
        auto range = node.span;
        if (node.kind == NodeKind::Member && node.name_offset) {
            range.end =
                std::max(range.end, node.name_offset + uint32_t(atoms.get(node.name).size()));
        }
        if (supported(node.kind)) {
            ast.for_each_child(id,
                               [&](NodeId child) { range = joined(range, ranges[child.value]); });
        }
        return range;
    }
};

struct Matcher {
    const Sources& sources;
    Diagnostics& diagnostics;
    const Patterns& patterns;
    // Two reusable stacks keep matching iterative even for deep member chains.
    std::vector<NodeId> left, right, bindings;
    size_t comparisons = 0, output_bytes = 0;

    bool matches(const Rule& rule, const Target& target, NodeId id) {
        left.assign(1, rule.pattern);
        right.assign(1, id);
        bindings.resize(rule.slots.size());
        while (!left.empty()) {
            if (++comparisons > 8000000) {
                diagnostics.error("E0584", rule.span, "rewrite comparison limit reached");
                return false;
            }
            auto p = left.back(), t = right.back();
            left.pop_back();
            right.pop_back();
            const auto& a = patterns.ast[p];
            const auto& b = target.ast[t];
            if (auto found = patterns.captures.find(p.value); found != patterns.captures.end()) {
                if (b.generics.count || b.kind == NodeKind::Argument) {
                    return false;
                }
                bindings[found->second.value - 1] = t;
                continue;
            }
            if (a.kind != b.kind || a.op != b.op || a.marks != b.marks ||
                a.modifiers != b.modifiers || a.children.count != b.children.count ||
                b.generics.count || a.label != b.label) {
                return false;
            }
            if (literal(a.kind)) {
                if (sources.text(a.span) != sources.text(b.span)) {
                    return false;
                }
            } else if (a.name != b.name) {
                return false;
            }
            patterns.ast.for_each_child(p, [&](NodeId child) { left.push_back(child); });
            target.ast.for_each_child(t, [&](NodeId child) { right.push_back(child); });
            if (left.size() != right.size()) {
                return false;
            }
        }
        return true;
    }

    bool append(const Rule& rule, const Target& target, SourceSpan original,
                std::vector<Match>& results) {
        output_bytes += original.end - original.begin;
        output_bytes += rule.replacement.end - rule.replacement.begin;
        if (results.size() >= max_matches || output_bytes > (4u << 20)) {
            diagnostics.error("E0584", original, "too many matches or too much preview text");
            return false;
        }
        auto& result = results.emplace_back();
        result.rule = rule.span;
        result.expression = original;
        auto tail = rule.replacement;
        for (size_t i = 0; i < bindings.size(); ++i) {
            const auto& slot = rule.slots[i];
            auto span = target.ranges[bindings[i].value];
            result.captures.push_back({slot.name, span});
            result.replacement += sources.text({tail.file, tail.begin, slot.replacement.begin});
            auto kind = target.ast[bindings[i]].kind;
            bool group = slot.group && (kind == NodeKind::Binary || kind == NodeKind::Unary ||
                                        kind == NodeKind::Await || kind == NodeKind::IfExpression);
            if (group) {
                result.replacement += '(';
            }
            result.replacement += sources.text(span);
            if (group) {
                result.replacement += ')';
            }
            tail.begin = slot.replacement.end;
        }
        result.replacement += sources.text(tail);
        return true;
    }
};
} // namespace

std::vector<Match> preview(const Sources& sources, FileId rules, std::span<const FileId> inputs,
                           Diagnostics& diagnostics, const Configure& configure) {
    if (!rules || rules.value > sources.size() || inputs.empty()) {
        diagnostics.error("E0580", {}, "expected rewrite rules and input sources");
        return {};
    }
    if (inputs.size() > 10000) {
        diagnostics.error("E0584", {}, "at most 10000 input files are allowed");
        return {};
    }
    if (sources.file(rules).text.size() > (1u << 20)) {
        diagnostics.error("E0584", {rules, 0, 0}, "rewrite rules exceed 1 MiB");
        return {};
    }
    Atoms atoms;
    Patterns patterns;
    if (!read_rules(sources, rules, atoms, patterns, diagnostics)) {
        return {};
    }
    std::map<NodeKind, std::vector<size_t>> by_kind;
    for (size_t i = 0; i < patterns.rules.size(); ++i) {
        by_kind[patterns.ast[patterns.rules[i].pattern].kind].push_back(i);
    }
    std::vector<Match> results;
    std::vector<size_t> counts(patterns.rules.size());
    Matcher matcher{sources, diagnostics, patterns, {}, {}, {}};
    size_t total = 0;
    for (auto file : inputs) {
        if (!file || file.value > sources.size()) {
            diagnostics.error("E0580", {}, "unknown rewrite input file");
            return {};
        }
        auto size = sources.file(file).text.size();
        if (size > (16u << 20) || (total += size) > (64u << 20)) {
            diagnostics.error("E0584", {file, 0, 0}, "rewrite inputs exceed source limits");
            return {};
        }
    }
    Analysis analysis;
    if (!analysis.check(sources, inputs, patterns, diagnostics, configure)) {
        return {};
    }
    for (auto file : inputs) {
        if (analysis.skipped.contains(file.value)) {
            continue;
        }
        Target target;
        if (!target.read(sources, file, atoms, diagnostics)) {
            return {};
        }
        for (uint32_t n = 1; n < target.ast.size(); ++n) {
            if (!target.expressions[n]) {
                continue;
            }
            auto it = by_kind.find(target.ast[NodeId{n}].kind);
            if (it == by_kind.end()) {
                continue;
            }
            for (auto i : it->second) {
                const auto& rule = patterns.rules[i];
                if (matcher.matches(rule, target, NodeId{n}) &&
                    (rule.constraints.empty() ||
                     analysis.accepts(rule, target.ast, NodeId{n}, matcher.bindings))) {
                    if (!matcher.append(rule, target, target.inner_range(NodeId{n}, atoms),
                                        results)) {
                        return {};
                    }
                    ++counts[i];
                } else if (diagnostics.has_errors()) {
                    return {};
                }
            }
        }
    }
    for (size_t i = 0; i < patterns.rules.size(); ++i) {
        const auto& rule = patterns.rules[i];
        if (rule.expected && *rule.expected != counts[i]) {
            diagnostics.error("E0582", rule.span,
                              "expected " + std::to_string(*rule.expected) + " matches, found " +
                                  std::to_string(counts[i]));
        }
    }
    std::sort(results.begin(), results.end(),
              [](const Match& a, const Match& b) { return a.expression < b.expression; });
    for (size_t i = 1; i < results.size(); ++i) {
        const auto& a = results[i - 1];
        const auto& b = results[i];
        if (a.expression.file == b.expression.file && a.expression.end > b.expression.begin) {
            diagnostics.emit(
                {Severity::Error,
                 "E0583",
                 "overlapping rewrite matches",
                 b.expression,
                 {{a.expression, "other match"}, {a.rule, "first rule"}, {b.rule, "second rule"}},
                 {},
                 {}});
            return {};
        }
    }
    if (diagnostics.has_errors()) {
        return {};
    }
    return results;
}
} // namespace yugo::rewrite
