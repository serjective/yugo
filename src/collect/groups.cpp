#include "collect.h"
#include <algorithm>
#include <functional>
#include <map>
#include <tuple>

// Abstract group values have no runtime layout. Check the written body, expand a cloned
// AST to concrete per-thread representations, then analyze and lower only the expansion.
namespace yugo::detail {
bool Collector::group_program(sem::FunctionId function) const {
    return group_programs_.contains(function.value);
}
namespace {
enum class GroupCall {
    Plain,
    Reduce,
    SpanLoad,
    MatrixRow,
    StoreRow,
    BlockMake,
    BlockRows,
    BlockMask,
    BlockConvert,
    BlockLoad,
    Transpose,
    BlockStore,
    Unsupported,
};
GroupCall group_call(std::string_view name) {
    if (name == "tile.Row.max" || name == "tile.Row.sum" || name == "tile.Row.min") {
        return GroupCall::Reduce;
    }
    if (name == "tile.Row.load") {
        return GroupCall::SpanLoad;
    }
    if (name == "tile.Matrix.row") {
        return GroupCall::MatrixRow;
    }
    if (name == "tile.MatrixWrite.store_row") {
        return GroupCall::StoreRow;
    }
    if (name == "tile.Block.filled" || name == "tile.Block.zeros") {
        return GroupCall::BlockMake;
    }
    if (name == "tile.Block.row_sum" || name == "tile.Block.row_max" ||
        name == "tile.Block.row_min" || name == "tile.Block.subtract_rows" ||
        name == "tile.Block.multiply_rows" || name == "tile.Block.divide_rows") {
        return GroupCall::BlockRows;
    }
    if (name == "tile.Block.mask_outside" || name == "tile.Block.mask_causal") {
        return GroupCall::BlockMask;
    }
    if (name == "tile.Block.convert") {
        return GroupCall::BlockConvert;
    }
    if (name == "tile.Matrix.block") {
        return GroupCall::BlockLoad;
    }
    if (name == "tile.Block.transposed") {
        return GroupCall::Transpose;
    }
    if (name == "tile.MatrixWrite.store") {
        return GroupCall::BlockStore;
    }
    if (name.starts_with("tile.Row.") || name.starts_with("tile.MatrixRow.") ||
        name.starts_with("tile.Block.")) {
        return GroupCall::Plain;
    }
    return GroupCall::Unsupported;
}
// A union-find over a program's block values: written nodes, and locals (keyed apart).
struct BlockSets {
    std::unordered_map<uint64_t, uint64_t> parent;
    uint64_t find(uint64_t key) {
        auto [it, inserted] = parent.emplace(key, key);
        if (inserted || it->second == key) {
            return key;
        }
        auto root = find(it->second);
        parent[key] = root;
        return root;
    }
    void unite(uint64_t a, uint64_t b) {
        auto x = find(a), y = find(b);
        if (x != y) {
            parent[x] = y;
        }
    }
};
constexpr uint64_t local_key(uint32_t local) {
    return (uint64_t(1) << 32) | local;
}

// A computed left operand has no matrix load and already lives in registers.
struct MatrixLoad {
    NodeId block;
    bool transposed = false;
};

struct PanelLoop {
    NodeId counter, accumulator, a, b, row, column;
};

// Match only the two statements of a dense reduction, optionally with a local
// left panel. Nothing else may execute on an iteration skipped by the fast path.
std::optional<PanelLoop> panel_loop(const Compilation& c, const sem::Function& written, NodeId loop,
                                    NodeId product, MatrixLoad left, MatrixLoad right,
                                    uint64_t depth) {
    const auto& ast = c.ast;
    const auto& sem = c.semantics;
    auto local = [&](NodeId id) -> uint32_t {
        const auto& value = sem.info[id.value];
        return ast[id].kind == NodeKind::Name && value.resolution == sem::Resolution::Local
                   ? value.target
                   : 0;
    };
    auto calls = [&](NodeId id, std::string_view target) {
        return ast[id].kind == NodeKind::Call && ast[ast[id].callee()].kind == NodeKind::Member &&
               sem.info[id.value].target &&
               sem.functions[sem.info[id.value].target].qualified_name == target;
    };
    if (!loop || ast[loop].kind != NodeKind::While || ast[loop].contracts.count) {
        return {};
    }
    const auto& test = ast[ast[loop].condition()];
    // K runs down the physical rows of A when the left load is transposed.
    auto bound = left.transposed ? "tile.Matrix.rows" : "tile.Matrix.column_count";
    if (test.kind != NodeKind::Binary || test.op != TokenKind::Less || !calls(test.rhs(), bound) ||
        !ast.children(test.rhs()).empty()) {
        return {};
    }
    auto counter = local(test.lhs());
    auto body = ast.children(ast[loop].body());
    if (!counter || written.locals[counter].type != sem::builtin(mir::Builtin::I64) ||
        (body.size() != 2 && body.size() != 3)) {
        return {};
    }
    const auto& step = ast[body.back()];
    const auto& update = ast[body[body.size() - 2]];
    if (step.kind != NodeKind::Assign || step.op != TokenKind::AddAssign ||
        local(step.lhs()) != counter || ast[step.rhs()].kind != NodeKind::Integer ||
        sem.info[step.rhs().value].integer != depth || update.kind != NodeKind::Assign ||
        update.op != TokenKind::AddAssign || update.rhs() != product || !local(update.lhs())) {
        return {};
    }
    if (body.size() == 3) {
        const auto& binding = ast[body.front()];
        auto value = local(ast[product].lhs());
        if (binding.kind != NodeKind::Binding || !binding.initializer() || !value ||
            value != sem.info[body.front().value].target ||
            !calls(binding.initializer(), "tile.Matrix.block")) {
            return {};
        }
        left.block = binding.initializer();
    }
    if (!left.block || !right.block) {
        return {};
    }
    auto receiver = [&](NodeId call) { return ast[ast[call].callee()].base(); };
    auto a = receiver(left.block), b = receiver(right.block);
    if (!local(a) || !local(b) || !written.locals[local(a)].parameter ||
        !written.locals[local(b)].parameter || local(receiver(test.rhs())) != local(a)) {
        return {};
    }
    auto x = ast.children(left.block), y = ast.children(right.block);
    if (x.size() != 2 || y.size() != 2 ||
        local(ast[x[left.transposed ? 0 : 1]].operand()) != counter ||
        local(ast[y[right.transposed ? 1 : 0]].operand()) != counter) {
        return {};
    }
    auto row = ast[x[left.transposed ? 1 : 0]].operand();
    auto column = ast[y[right.transposed ? 0 : 1]].operand();
    auto invariant = [&](NodeId id) {
        return ast[id].kind == NodeKind::Integer || (local(id) && local(id) != counter);
    };
    if (!invariant(row) || !invariant(column)) {
        return {};
    }
    return PanelLoop{test.lhs(), update.lhs(), a, b, row, column};
}
}

bool Collector::holds_group_block(sem::TypeId type, unsigned depth) {
    if (!type || depth > 16) {
        return false;
    }
    const auto& t = sem_.types[type];
    auto definition = t.definition ? t.definition : type;
    if (sem_.types[definition].kind == sem::TypeKind::Record &&
        std::get<sem::RecordType>(sem_.types[definition].data).group_block) {
        return true;
    }
    for (const auto& argument : t.arguments) {
        if (argument.type && holds_group_block(argument.type, depth + 1)) {
            return true;
        }
    }
    if (t.kind == sem::TypeKind::Tuple) {
        for (const auto& field : sem_.types.record(type).fields) {
            if (holds_group_block(field.type, depth + 1)) {
                return true;
            }
        }
    }
    if (t.kind == sem::TypeKind::Array) {
        return holds_group_block(sem_.types.array(type).element, depth + 1);
    }
    return false;
}

void Collector::expand_group_programs() {
    if (!group_blocks_) {
        return;
    }
    for (uint32_t i = 1; i < sem_.functions.size(); ++i) {
        const auto& function = sem_.functions[i];
        if (group_program(sem::FunctionId{i}) || !function.syntax || function.body_errors ||
            c_.source_modules[source_module(function.syntax).value].name == "tile") {
            continue;
        }
        for (const auto& local : function.locals) {
            if (local.type && holds_group_block(local.type)) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0614",
                     "'" + type_name(local.type) + "' holds a block value of a group program",
                     local.span,
                     {},
                     {"block values exist only in the body of a @kernel(.group) program"},
                     {}});
                break;
            }
        }
    }
    for (auto& entry : sem_.entries) {
        if (entry.group_threads && !sem_.functions[entry.function.value].body_errors) {
            expand_group_program(entry);
        }
    }
}

void Collector::expand_group_program(sem::Entry& entry) {
    const auto source = entry.function;
    const auto written = sem_.functions[source.value];
    const auto body = node(written.syntax).body();
    if (!body) {
        return;
    }
    std::vector<NodeId> nodes{body};
    std::unordered_map<uint32_t, NodeId> parents;
    for (size_t i = 0; i < nodes.size() && nodes.size() < 1 << 20; ++i) {
        auto at = nodes[i];
        c_.ast.for_each_child(at, [&](NodeId child) {
            parents[child.value] = at;
            nodes.push_back(child);
        });
    }
    auto parent = [&](NodeId id) {
        auto found = parents.find(id.value);
        return found == parents.end() ? NodeId{} : found->second;
    };
    bool blocks = false;
    for (auto id : nodes) {
        auto type = info(id).type;
        blocks |= type && holds_group_block(type);
        if (auto found = group_type_nodes_.find(id.value); found != group_type_nodes_.end()) {
            blocks |= holds_group_block(found->second);
        }
    }
    auto matrix_write = sem_.types.named("tile.MatrixWrite");
    auto never_stored = [&](const std::vector<int>& stored) {
        for (size_t p = 1; p < written.parameters.size(); ++p) {
            auto type = written.parameters[p].type;
            if (matrix_write && sem_.types[type].definition == matrix_write &&
                std::find(stored.begin(), stored.end(), int(p)) == stored.end()) {
                auto parameters = c_.ast.children(written.syntax);
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0614",
                     "group program parameter '" + written.parameters[p].name +
                         "' is never stored to",
                     node(p < parameters.size() ? parameters[p] : written.syntax).span,
                     {{entry.span, "group program declared here"}},
                     {"store rows with `" + written.parameters[p].name +
                      ".store_row(values, at: column)` or a block with `" +
                      written.parameters[p].name + ".store(block)`, or remove the parameter"},
                     {}});
                return true;
            }
        }
        return false;
    };
    if (!blocks) {
        never_stored({});
        return;
    }
    auto parameter_of = [&](NodeId expression) -> int {
        if (!expression || node(expression).kind != NodeKind::Name) {
            return -1;
        }
        auto spelled = name(node(expression).name);
        for (size_t p = 1; p < written.parameters.size(); ++p) {
            if (written.parameters[p].name == spelled) {
                return static_cast<int>(p);
            }
        }
        return -1;
    };
    const auto& caps = c_.module.device_capabilities();
    const uint64_t side = caps.matrix.side;
    const uint64_t subgroups = caps.simd_width ? entry.group_threads / caps.simd_width : 0;
    auto block_type = sem_.types.named("tile.Block");
    auto is_block = [&](sem::TypeId type) {
        return type && block_type && sem_.types[type].definition == block_type;
    };
    struct Rewrite {
        NodeId call;
        GroupCall kind;
        int parameter = -1;
    };
    std::vector<Rewrite> rewrites;
    std::vector<int> stored, spans, matrices;
    std::map<int, NodeId> block_stores;
    std::vector<sem::TypeId> reduced;
    struct Staged {
        NodeId load;
        int matrix;
        size_t slot;
    };
    struct Product {
        NodeId id;
        MatrixLoad left, right;
        std::vector<Staged> operands; // Empty for direct loads, otherwise left (if staged), right.
        uint64_t panel_depth = 0;     // Nonzero if a matched reduction can bypass the loop.
    };
    std::vector<Product> products;
    bool valid = true;
    auto reject = [&](NodeId at, std::string message, std::string note) {
        c_.diagnostics.emit({Severity::Error,
                             "E0614",
                             std::move(message),
                             node(at).span,
                             {{entry.span, "group program declared here"}},
                             {std::move(note)},
                             {}});
        valid = false;
    };
    auto element = [&](sem::TypeId block) {
        const auto& arguments = sem_.types[block].arguments;
        return arguments.empty() ? sem::TypeId{} : arguments.front().type;
    };
    auto add_matrix = [&](int parameter) {
        if (std::find(matrices.begin(), matrices.end(), parameter) == matrices.end()) {
            matrices.push_back(parameter);
        }
    };
    BlockSets sets;
    std::unordered_set<uint64_t> whole_rows, left_values;
    auto key_of = [&](NodeId id) -> uint64_t {
        if (node(id).kind == NodeKind::Name && info(id).resolution == sem::Resolution::Local) {
            return local_key(info(id).target);
        }
        return id.value;
    };
    auto matrix_load = [&](NodeId operand) -> MatrixLoad {
        auto kind = [&](NodeId id) {
            return id && node(id).kind == NodeKind::Call && info(id).target
                       ? group_call(sem_.functions[info(id).target].qualified_name)
                       : GroupCall::Unsupported;
        };
        auto operation = kind(operand);
        if (operation == GroupCall::Transpose) {
            auto base = node(node(operand).callee()).base();
            return {kind(base) == GroupCall::BlockLoad ? base : NodeId{}, true};
        }
        return {operation == GroupCall::BlockLoad ? operand : NodeId{}, false};
    };
    for (auto id : nodes) {
        const auto& syntax = node(id);
        if (syntax.kind == NodeKind::Tuple || syntax.kind == NodeKind::Array ||
            syntax.kind == NodeKind::ArrayRepeat) {
            for (auto part : c_.ast.children(id)) {
                if (info(part).type && holds_group_block(info(part).type)) {
                    reject(part, "a block value cannot be stored in a tuple or array",
                           "block values stay in the group program's own variables");
                }
            }
            continue;
        }
        if (syntax.kind == NodeKind::Closure || syntax.kind == NodeKind::Handler) {
            reject(id, "a group program cannot hold a closure or inline handler",
                   "write the block operations in the program's body");
            continue;
        }
        if (syntax.kind == NodeKind::Name && is_block(info(id).type) &&
            info(id).resolution == sem::Resolution::Local) {
            sets.unite(id.value, local_key(info(id).target));
        }
        if (syntax.kind == NodeKind::Binding && syntax.initializer() &&
            is_block(info(syntax.initializer()).type)) {
            sets.unite(local_key(info(id).target), key_of(syntax.initializer()));
        }
        if (syntax.kind == NodeKind::Assign && is_block(info(syntax.lhs()).type)) {
            sets.unite(key_of(syntax.lhs()), key_of(syntax.rhs()));
        }
        if (syntax.kind == NodeKind::Binary && syntax.op != TokenKind::At &&
            is_block(info(id).type)) {
            sets.unite(id.value, key_of(syntax.lhs()));
            if (is_block(info(syntax.rhs()).type)) {
                sets.unite(id.value, key_of(syntax.rhs()));
            }
        }
        if (syntax.kind == NodeKind::Binary && syntax.op == TokenKind::At &&
            is_block(info(id).type)) {
            auto left = matrix_load(syntax.lhs());
            auto right = matrix_load(syntax.rhs());
            products.push_back({id, left, right, {}});
            if (!right.block) {
                reject(syntax.rhs(), "the right operand of '@' is a block loaded from a matrix",
                       "write `m.block<K, N>(row, column)` (or its `.transposed()`) as the "
                       "right operand");
            }
            if (left.transposed && !left.block) {
                reject(syntax.lhs(), "a transposed left operand of '@' must load a matrix block",
                       "write `a.block<K, M>(k, row).transposed() @ b.block<K, N>(k, column)`");
            } else if (!left.block) {
                sets.unite(id.value, key_of(syntax.lhs()));
                left_values.insert(key_of(syntax.lhs()));
                whole_rows.insert(id.value);
            }
            continue;
        }
        if (syntax.kind != NodeKind::Call || !info(id).target) {
            continue;
        }
        const auto& target = sem_.functions[info(id).target];
        auto kind = group_call(target.qualified_name);
        if (kind == GroupCall::Unsupported) {
            for (auto argument : c_.ast.children(id)) {
                auto value = node(argument).operand();
                if (value && info(value).type && holds_group_block(info(value).type)) {
                    reject(value, "a block value cannot be passed to '" + target.qualified_name + "'",
                           "block values stay in the group program; only their own operations "
                           "take them");
                }
            }
            if (info(id).type && holds_group_block(info(id).type)) {
                reject(id, "'" + target.qualified_name + "' cannot make a block value",
                       "make blocks with the tile module's block operations");
            }
            continue;
        }
        Rewrite rewrite{id, kind};
        auto callee = syntax.callee();
        auto receiver = node(callee).kind == NodeKind::Member ? node(callee).base() : NodeId{};
        switch (kind) {
        case GroupCall::Reduce: {
            auto type = element(info(receiver).type);
            if (std::find(reduced.begin(), reduced.end(), type) == reduced.end()) {
                reduced.push_back(type);
            }
            break;
        }
        case GroupCall::StoreRow:
            rewrite.parameter = parameter_of(receiver);
            if (rewrite.parameter < 0) {
                reject(receiver, "rows are stored through a tile.MatrixWrite parameter",
                       "name the program's parameter: `y.store_row(values, at: column)`");
                continue;
            }
            if (std::find(stored.begin(), stored.end(), rewrite.parameter) == stored.end()) {
                stored.push_back(rewrite.parameter);
            }
            break;
        case GroupCall::SpanLoad: {
            auto first = c_.ast.children(id);
            rewrite.parameter = first.empty() ? -1 : parameter_of(node(first.front()).operand());
            if (rewrite.parameter >= 0 &&
                std::find(spans.begin(), spans.end(), rewrite.parameter) == spans.end()) {
                spans.push_back(rewrite.parameter);
            }
            break;
        }
        case GroupCall::BlockRows:
        case GroupCall::BlockMask:
        case GroupCall::BlockConvert:
        case GroupCall::Plain:
            if (receiver && is_block(info(receiver).type)) {
                sets.unite(id.value, key_of(receiver));
                for (auto argument : c_.ast.children(id)) {
                    auto value = node(argument).operand();
                    if (value && is_block(info(value).type)) {
                        sets.unite(id.value, key_of(value));
                    }
                }
                if (kind == GroupCall::BlockRows) {
                    whole_rows.insert(id.value);
                }
            }
            break;
        case GroupCall::BlockLoad:
            rewrite.parameter = parameter_of(receiver);
            if (rewrite.parameter < 0) {
                reject(receiver, "blocks are loaded from a tile.Matrix parameter",
                       "name the program's parameter: `a.block<R, C>(row, column)`");
                continue;
            }
            add_matrix(rewrite.parameter);
            break;
        case GroupCall::BlockStore: {
            rewrite.parameter = parameter_of(receiver);
            auto arguments = c_.ast.children(id);
            if (rewrite.parameter < 0 || arguments.empty()) {
                reject(receiver, "blocks are stored through a tile.MatrixWrite parameter",
                       "name the program's parameter: `c.store(block)`");
                continue;
            }
            auto value = node(arguments.front()).operand();
            auto [found, inserted] = block_stores.emplace(rewrite.parameter, value);
            if (!inserted) {
                const auto& earlier = sem_.types[info(found->second).type].arguments;
                const auto& now = sem_.types[info(value).type].arguments;
                if (earlier[1].size != now[1].size || earlier[2].size != now[2].size) {
                    reject(value, "a tile.MatrixWrite stores blocks of one shape",
                           "the group's own block is the stored shape; store the same shape "
                           "everywhere");
                }
            }
            if (std::find(stored.begin(), stored.end(), rewrite.parameter) == stored.end()) {
                stored.push_back(rewrite.parameter);
            }
            break;
        }
        default:
            break;
        }
        rewrites.push_back(rewrite);
    }
    // Staging points merge forward, so products are planned in source order (`nodes` is
    // outermost first).
    std::stable_sort(products.begin(), products.end(), [&](const Product& x, const Product& y) {
        return node(x.id).span.begin < node(y.id).span.begin;
    });
    for (const auto& rewrite : rewrites) {
        if (rewrite.kind != GroupCall::Transpose) {
            continue;
        }
        auto above = parent(rewrite.call);
        if (!above || node(above).kind != NodeKind::Binary || node(above).op != TokenKind::At) {
            reject(rewrite.call, "a transposed matrix block must be a direct operand of '@'",
                   "apply `.transposed()` to a matrix block on either side of `@`");
        }
    }
    if (!valid || never_stored(stored)) {
        return;
    }
    // Row operations need whole rows per subgroup. Otherwise choose the squarest
    // subgroup grid to minimize fragment loads.
    struct Arrangement {
        uint64_t rows = 0, columns = 0;
    };
    std::unordered_map<uint64_t, std::vector<std::pair<uint64_t, uint64_t>>> shapes;
    std::unordered_set<uint64_t> rows_first;
    auto shape_of = [&](sem::TypeId type) {
        const auto& arguments = sem_.types[type].arguments;
        return std::pair{arguments[1].size.value, arguments[2].size.value};
    };
    for (auto id : nodes) {
        if (!is_block(info(id).type)) {
            continue;
        }
        shapes[sets.find(key_of(id))].push_back(shape_of(info(id).type));
    }
    for (auto key : whole_rows) {
        rows_first.insert(sets.find(key));
    }
    for (auto key : left_values) {
        rows_first.insert(sets.find(key));
    }
    std::unordered_map<uint64_t, Arrangement> arrangements;
    for (auto& [root, list] : shapes) {
        std::vector<Arrangement> candidates;
        if (rows_first.contains(root)) {
            candidates.push_back({subgroups, 1});
        } else {
            auto largest = *std::max_element(list.begin(), list.end(), [](auto x, auto y) {
                return x.first * x.second < y.first * y.second;
            });
            for (uint64_t r = subgroups; r >= 1; --r) {
                if (subgroups % r == 0) {
                    candidates.push_back({r, subgroups / r});
                }
            }
            auto cost = [&](Arrangement a) {
                return largest.first / a.rows + largest.second / a.columns;
            };
            std::stable_sort(candidates.begin(), candidates.end(),
                             [&](auto x, auto y) { return cost(x) < cost(y); });
        }
        bool chosen = false;
        for (auto candidate : candidates) {
            bool divides = side && candidate.rows && candidate.columns;
            for (auto [r, c] : list) {
                divides = divides && r % (candidate.rows * side) == 0 &&
                          (c == 1 ? candidate.columns == 1 : c % (candidate.columns * side) == 0);
            }
            if (divides) {
                arrangements[root] = candidate;
                chosen = true;
                break;
            }
        }
        if (!chosen) {
            auto [r, c] = list.front();
            for (auto id : nodes) {
                if (is_block(info(id).type) && sets.find(key_of(id)) == root) {
                    reject(id,
                           "a " + std::to_string(r) + " x " + std::to_string(c) +
                               " block does not split over the group's " +
                               std::to_string(subgroups) + " subgroups",
                           "a block's rows (and, unless its rows must stay whole, its columns) "
                           "split into the subgroups' tiles of " +
                               std::to_string(side) + " x " + std::to_string(side) +
                               " fragments");
                    break;
                }
            }
        }
    }
    if (!valid) {
        return;
    }
    std::unordered_set<uint64_t> left_keys(left_values.begin(), left_values.end());
    for (auto id : nodes) {
        const auto& syntax = node(id);
        if (syntax.kind == NodeKind::Binding && syntax.initializer() &&
            left_keys.contains(local_key(info(id).target))) {
            left_keys.insert(key_of(syntax.initializer()));
        }
        if (syntax.kind == NodeKind::Assign && left_keys.contains(key_of(syntax.lhs()))) {
            left_keys.insert(key_of(syntax.rhs()));
        }
    }
    struct Tile {
        bool left = false;
        uint64_t rows = 0, columns = 0;
        uint64_t grid_rows = 1, grid_columns = 1;
    };
    auto tile_of = [&](uint64_t key, sem::TypeId type) {
        Tile tile;
        auto arrangement = arrangements[sets.find(key)];
        auto [r, c] = shape_of(type);
        tile.left = left_keys.contains(key);
        tile.grid_rows = arrangement.rows;
        tile.grid_columns = arrangement.columns;
        tile.rows = r / (arrangement.rows * side);
        tile.columns = c == 1 ? 1 : c / (arrangement.columns * side);
        return tile;
    };
    struct SlotShape {
        sem::TypeId element;
        uint64_t rows, columns;
    };
    std::vector<SlotShape> slots;
    auto slot_for = [&](NodeId load) {
        auto type = info(load).type;
        auto [r, c] = shape_of(type);
        slots.push_back({element(type), r, c});
        return slots.size() - 1;
    };
    // A panel spans K. The left panel is repeated across each output row,
    // the right panel down each output column. Edge loads can share a slot.
    struct Panel {
        bool left;
        uint64_t rows, columns, repeat_columns;
        bool transposed = false;
    };
    std::unordered_map<uint32_t, Panel> panels;
    const auto* device = c_.module.device_target();
    constexpr uint64_t max_panel_side = 4;
    for (auto& product : products) {
        auto id = product.id;
        auto left = product.left, right = product.right;
        // Bound each operand to 4 x 4 fragments per subgroup. Use the logical
        // reduction dimension regardless of either block's physical layout.
        const auto result = tile_of(id.value, info(id).type);
        const auto inner = shape_of(info(node(id).rhs()).type).first;
        auto input = element(info(right.block).type);
        if (device && device->api == DeviceApi::Metal &&
            (input == sem::builtin(mir::Builtin::F32) || input == sem::builtin(mir::Builtin::F16) ||
             input == sem::builtin(mir::Builtin::BF16)) &&
            element(info(id).type) == sem::builtin(mir::Builtin::F32) &&
            inner <= max_panel_side * side && result.rows <= max_panel_side &&
            result.columns <= max_panel_side) {
            // Only a matched loop may skip staging for 16-bit inputs or a
            // transposed right block. Preserve their original fallback.
            product.panel_depth = inner;
            if (input == sem::builtin(mir::Builtin::F32) && !right.transposed) {
                if (left.block) {
                    panels[left.block.value] = {true, result.rows, inner / side,
                                                result.grid_columns, left.transposed};
                }
                panels[right.block.value] = {false, inner / side, result.columns, 1};
                continue;
            }
        }
        auto stage = [&](NodeId load) {
            auto matrix = parameter_of(node(node(load).callee()).base());
            product.operands.push_back({load, matrix, slot_for(load)});
        };
        if (left.block) {
            stage(left.block);
        }
        stage(right.block);
    }
    std::unordered_set<uint32_t> staged_loads;
    for (const auto& product : products) {
        for (const auto& operand : product.operands) {
            staged_loads.insert(operand.load.value);
        }
    }
    auto statement_of = [&](NodeId id) {
        while (id && parent(id) && node(parent(id)).kind != NodeKind::Block) {
            id = parent(id);
        }
        return id;
    };
    auto index_in = [&](NodeId block, NodeId statement) -> size_t {
        auto children = c_.ast.children(block);
        return std::find(children.begin(), children.end(), statement) - children.begin();
    };
    std::function<bool(NodeId, std::vector<Atom>&)> simple = [&](NodeId id,
                                                                 std::vector<Atom>& names) {
        const auto& syntax = node(id);
        switch (syntax.kind) {
        case NodeKind::Integer:
            return true;
        case NodeKind::Name:
            names.push_back(syntax.name);
            return true;
        case NodeKind::Binary:
            return simple(syntax.lhs(), names) && simple(syntax.rhs(), names);
        default:
            return false;
        }
    };
    auto writes = [&](NodeId block, size_t from, size_t to, const std::vector<Atom>& names) {
        auto children = c_.ast.children(block);
        auto named = [&](Atom atom) {
            return std::find(names.begin(), names.end(), atom) != names.end();
        };
        for (size_t s = from; s < to && s < children.size(); ++s) {
            std::vector<NodeId> stack{children[s]};
            while (!stack.empty()) {
                auto at = stack.back();
                stack.pop_back();
                const auto& syntax = node(at);
                NodeId target;
                if (syntax.kind == NodeKind::Assign) {
                    target = syntax.lhs();
                } else if (syntax.kind == NodeKind::Unary && syntax.op == TokenKind::Amp) {
                    target = syntax.operand();
                } else if (syntax.kind == NodeKind::Binding && named(syntax.name)) {
                    return true;
                }
                if (target && node(target).kind == NodeKind::Name && named(node(target).name)) {
                    return true;
                }
                c_.ast.for_each_child(at, [&](NodeId child) { stack.push_back(child); });
            }
        }
        return false;
    };
    struct Point {
        NodeId block, statement;
        std::vector<Staged> operands;
        size_t first = 0, last = 0;
    };
    std::vector<Point> points;
    for (const auto& product : products) {
        if (product.operands.empty()) {
            continue;
        }
        auto statement = statement_of(product.id);
        auto block = parent(statement);
        auto index = index_in(block, statement);
        bool merged = false;
        for (auto& point : points) {
            if (point.block != block || point.operands.size() + product.operands.size() > 2) {
                continue;
            }
            std::vector<Atom> names;
            bool movable = true;
            for (const auto& operand : product.operands) {
                for (auto argument : c_.ast.children(operand.load)) {
                    movable = movable && simple(node(argument).operand(), names);
                }
            }
            if (movable && !writes(block, point.first, index, names)) {
                point.operands.insert(point.operands.end(), product.operands.begin(),
                                      product.operands.end());
                point.last = std::max(point.last, index);
                merged = true;
                break;
            }
        }
        if (!merged) {
            points.push_back({block, statement, product.operands, index, index});
        }
    }
    // Kept loads may share scratch only outside the live range from staging a block
    // to its last product; edge loads read their scratch immediately.
    auto statement_in = [&](NodeId block, NodeId id) {
        while (id && parent(id) != block) {
            id = parent(id);
        }
        return id;
    };
    auto busy = [&](size_t slot, NodeId load) {
        for (const auto& point : points) {
            auto statement = statement_in(point.block, load);
            if (!statement) {
                continue;
            }
            auto index = index_in(point.block, statement);
            for (const auto& operand : point.operands) {
                if (operand.slot == slot && index >= point.first && index <= point.last) {
                    return true;
                }
            }
        }
        return false;
    };
    std::unordered_map<uint32_t, size_t> kept_slots;
    for (const auto& rewrite : rewrites) {
        if (rewrite.kind != GroupCall::BlockLoad || staged_loads.contains(rewrite.call.value)) {
            continue;
        }
        auto type = info(rewrite.call).type;
        auto [r, c] = shape_of(type);
        size_t chosen = slots.size();
        for (size_t k = 0; k < slots.size() && chosen == slots.size(); ++k) {
            if (slots[k].element == element(type) && slots[k].rows >= r &&
                slots[k].columns >= c && !busy(k, rewrite.call)) {
                chosen = k;
            }
        }
        kept_slots[rewrite.call.value] = chosen < slots.size() ? chosen : slot_for(rewrite.call);
    }
    std::unordered_map<uint32_t, uint32_t> map;
    size_t remaining = 1 << 20;
    auto clone = c_.ast.clone(written.syntax, remaining, 0, &map);
    sem_.info.resize(c_.ast.size());
    auto copied = [&](NodeId original) { return NodeId{map.at(original.value)}; };
    auto span = node(written.syntax).span;
    auto add = [&](Node n) {
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    auto name_node = [&](std::string_view spelling) {
        Node n{NodeKind::Name, span};
        n.name = c_.atoms.intern(spelling);
        return add(std::move(n));
    };
    auto type_node = [&](std::string_view spelling) {
        Node n{NodeKind::Type, span};
        n.name = c_.atoms.intern(spelling);
        return add(std::move(n));
    };
    auto member = [&](NodeId base, std::string_view spelling) {
        Node n{NodeKind::Member, span};
        n.name = c_.atoms.intern(spelling);
        n.set_base(base);
        return add(std::move(n));
    };
    auto integer = [&](uint64_t value) {
        auto result = add(Node{NodeKind::Integer, span});
        synthesized_literals_[result.value] = value;
        return result;
    };
    auto boolean = [&](bool value) {
        Node n{NodeKind::Boolean, span};
        n.op = value ? TokenKind::True : TokenKind::False;
        return add(std::move(n));
    };
    auto inferred = [&] { return add(Node{NodeKind::InferredArgument, span}); };
    auto argument = [&](NodeId value, std::string_view label = {}) {
        Node n{NodeKind::Argument, span};
        n.set_operand(value);
        if (!label.empty()) {
            n.name = c_.atoms.intern(label);
        }
        return add(std::move(n));
    };
    auto call_node = [&](NodeId callee, const std::vector<NodeId>& values) {
        std::vector<NodeId> arguments;
        for (auto value : values) {
            arguments.push_back(node(value).kind == NodeKind::Argument ? value : argument(value));
        }
        Node n{NodeKind::Call, span};
        n.set_callee(callee);
        n.children = c_.ast.list(arguments);
        return n;
    };
    auto call = [&](NodeId callee, const std::vector<NodeId>& values) {
        return add(call_node(callee, values));
    };
    auto unary = [&](TokenKind op, NodeId operand) {
        Node n{NodeKind::Unary, span};
        n.op = op;
        n.set_operand(operand);
        return add(std::move(n));
    };
    auto binary = [&](TokenKind op, NodeId lhs, NodeId rhs) {
        Node n{NodeKind::Binary, span};
        n.op = op;
        n.set_lhs(lhs);
        n.set_rhs(rhs);
        return add(std::move(n));
    };
    auto binding = [&](std::string_view spelling, NodeId value, bool mutable_value) {
        Node n{NodeKind::Binding, span};
        n.name = c_.atoms.intern(spelling);
        n.marks = mutable_value ? Mutable : NodeMark{};
        n.set_initializer(value);
        return add(std::move(n));
    };
    auto append = [&](Slice slice, std::vector<NodeId> extra, bool front) {
        std::vector<NodeId> list(c_.ast.children(slice).begin(), c_.ast.children(slice).end());
        list.insert(front ? list.begin() : list.end(), extra.begin(), extra.end());
        return c_.ast.list(list);
    };
    auto function = [&](std::string_view module, std::string_view spelling,
                        const std::vector<NodeId>& generics = {}) {
        auto callee = member(name_node(module), spelling);
        if (!generics.empty()) {
            c_.ast[callee].generics = c_.ast.list(generics);
        }
        return callee;
    };
    const auto threads = entry.group_threads;
    auto thread = [&] { return name_node("$t"); };
    auto view = [&](int parameter) {
        return "$view_" + std::to_string(parameter);
    };
    auto out = [&](int parameter) {
        return "$out_" + std::to_string(parameter);
    };
    auto rows_name = [&](int parameter) {
        return "$rows_" + std::to_string(parameter);
    };
    auto slot_name = [&](size_t slot) {
        return "$slot_" + std::to_string(slot);
    };
    auto scratch = [&](sem::TypeId type) {
        auto index = std::find(reduced.begin(), reduced.end(), type) - reduced.begin();
        return "$scratch_" + std::to_string(index);
    };
    auto role = [&](const Tile& tile) {
        return type_node(tile.left ? "tile.Left" : "tile.Accumulator");
    };
    auto represent = [&](NodeId original, sem::TypeId type, uint64_t key) {
        auto definition = sem_.types[type].definition;
        if (!definition) {
            return;
        }
        auto spelled = type_name(definition);
        auto id = copied(original);
        bool member_form = node(id).kind == NodeKind::Member || node(id).kind == NodeKind::Name;
        if (node(id).kind != NodeKind::Type && !member_form) {
            return;
        }
        if (spelled == "tile.Block") {
            auto written_arguments = c_.ast.children(member_form ? node(id).generics
                                                                 : node(id).children);
            if (written_arguments.empty()) {
                return;
            }
            auto tile = tile_of(key, type);
            auto list = c_.ast.list({written_arguments.front(), role(tile), integer(tile.rows),
                                     integer(tile.columns)});
            auto& rewritten = c_.ast[id];
            rewritten.name = c_.atoms.intern(member_form ? "RegisterTile" : "tile.RegisterTile");
            (member_form ? rewritten.generics : rewritten.children) = list;
            return;
        }
        std::string replacement = spelled == "tile.Row"         ? "Strided"
                                  : spelled == "tile.MatrixRow" ? "RowRead"
                                                                : "";
        if (replacement.empty()) {
            return;
        }
        auto threads_node = integer(threads);
        auto& n = c_.ast[id];
        if (n.kind == NodeKind::Type) {
            n.name = c_.atoms.intern("tile." + replacement);
            n.children = append(n.children, {threads_node}, false);
        } else {
            n.name = c_.atoms.intern(replacement);
            n.generics = append(n.generics, {threads_node}, false);
        }
    };
    auto described = [&](NodeId type_node_id) -> uint64_t {
        auto above = parent(type_node_id);
        if (above && node(above).kind == NodeKind::Binding) {
            return local_key(info(above).target);
        }
        if (above && node(above).kind == NodeKind::Member && parent(above) &&
            node(parent(above)).kind == NodeKind::Call) {
            return parent(above).value;
        }
        return type_node_id.value;
    };
    for (auto id : nodes) {
        if (auto found = group_type_nodes_.find(id.value);
            found != group_type_nodes_.end() && holds_group_block(found->second)) {
            represent(id, found->second, described(id));
        }
    }
    std::map<std::tuple<bool, uint64_t, uint64_t>, std::string> origins;
    auto sub_origin = [&](bool rows, uint64_t grid_columns, uint64_t extent) {
        auto& spelled = origins[{rows, grid_columns, extent}];
        if (spelled.empty()) {
            spelled = std::string(rows ? "$row_" : "$column_") + std::to_string(grid_columns) +
                      "_" + std::to_string(extent);
        }
        return name_node(spelled);
    };
    auto origin = [&](NodeId value, const Tile& tile, bool rows) {
        auto [r, c] = shape_of(info(value).type);
        return sub_origin(rows, tile.grid_columns,
                          rows ? r / tile.grid_rows : c / tile.grid_columns);
    };
    for (const auto& rewrite : rewrites) {
        auto id = copied(rewrite.call);
        auto callee = node(id).callee();
        const auto& target = sem_.functions[info(rewrite.call).target];
        if (target.syntax && (node(target.syntax).modifiers & Static) && node(callee).base() &&
            info(rewrite.call).type) {
            represent(node(node(rewrite.call).callee()).base(), info(rewrite.call).type,
                      rewrite.call.value);
        }
        switch (rewrite.kind) {
        case GroupCall::Plain:
        case GroupCall::BlockRows:
        case GroupCall::BlockMake:
        case GroupCall::Transpose:
        case GroupCall::Unsupported:
            break;
        case GroupCall::Reduce: {
            auto type = element(info(node(node(rewrite.call).callee()).base()).type);
            auto values = {argument(thread()),
                           argument(unary(TokenKind::Amp, name_node(scratch(type))))};
            c_.ast[id].children = append(c_.ast[id].children, values, false);
            break;
        }
        case GroupCall::SpanLoad: {
            auto type = info(rewrite.call).type;
            const auto& arguments = sem_.types[type].arguments;
            if (rewrite.parameter >= 0) {
                auto rest = c_.ast.children(c_.ast[id].children);
                std::vector<NodeId> values(rest.begin() + 1, rest.end());
                auto load = member(name_node(view(rewrite.parameter)), "load");
                c_.ast[load].generics = c_.ast.list({integer(arguments.at(1).size.value)});
                c_.ast[id].set_callee(load);
                c_.ast[id].children = c_.ast.list(values);
            } else {
                c_.ast[id].children = append(c_.ast[id].children, {argument(thread())}, false);
            }
            break;
        }
        case GroupCall::MatrixRow: {
            auto generics = c_.ast.list({integer(threads)});
            c_.ast[callee].name = c_.atoms.intern("row_view");
            c_.ast[callee].generics = generics;
            c_.ast[id].children = append(c_.ast[id].children, {argument(thread())}, true);
            break;
        }
        case GroupCall::StoreRow: {
            auto base = name_node(out(rewrite.parameter));
            c_.ast[callee].name = c_.atoms.intern("store");
            c_.ast[callee].set_base(base);
            break;
        }
        case GroupCall::BlockConvert: {
            auto made = role(tile_of(rewrite.call.value, info(rewrite.call).type));
            c_.ast[callee].generics = append(c_.ast[callee].generics, {made}, false);
            break;
        }
        case GroupCall::BlockMask: {
            // The written block's (row, column) is element (0, 0) of the whole block; the
            // subgroup's tile starts at its origin.
            auto receiver = node(node(rewrite.call).callee()).base();
            auto tile = tile_of(key_of(receiver), info(receiver).type);
            auto arguments = c_.ast.children(c_.ast[id].children);
            bool causal = target.qualified_name == "tile.Block.mask_causal";
            size_t row = causal ? 0 : 2, column = causal ? 1 : 3;
            if (arguments.size() > column) {
                auto row_value = binary(TokenKind::Plus, node(arguments[row]).operand(),
                                        origin(receiver, tile, true));
                c_.ast[arguments[row]].set_operand(row_value);
                auto column_value = binary(TokenKind::Plus, node(arguments[column]).operand(),
                                           origin(receiver, tile, false));
                c_.ast[arguments[column]].set_operand(column_value);
            }
            break;
        }
        case GroupCall::BlockLoad: {
            auto found = kept_slots.find(rewrite.call.value);
            if (found == kept_slots.end()) {
                break;
            }
            auto tile = tile_of(rewrite.call.value, info(rewrite.call).type);
            auto [r, c] = shape_of(info(rewrite.call).type);
            auto values = c_.ast.children(c_.ast[id].children);
            std::vector<NodeId> arguments{name_node(slot_name(found->second)),
                                          name_node(written.parameters[rewrite.parameter].name),
                                          name_node(rows_name(rewrite.parameter))};
            arguments.insert(arguments.end(), values.begin(), values.end());
            arguments.push_back(thread());
            NodeId tile_role;
            bool transposed = false;
            if (auto it = panels.find(rewrite.call.value); it != panels.end()) {
                const auto& panel = it->second;
                tile_role = type_node(panel.left ? "tile.Left" : "tile.Right");
                transposed = panel.transposed;
                tile.rows = panel.rows;
                tile.columns = panel.columns;
                if (panel.repeat_columns > 1) {
                    arguments.push_back(argument(integer(panel.repeat_columns), "repeat_columns"));
                }
            } else {
                tile_role = role(tile);
            }
            auto callee_node = function("tile", "kept_load_panel",
                                        {tile_role, integer(tile.rows), integer(tile.columns),
                                         integer(r), integer(c), boolean(transposed), inferred(),
                                         inferred(), inferred(), inferred()});
            auto made = call_node(callee_node, arguments);
            c_.ast[id] = made;
            break;
        }
        case GroupCall::BlockStore: {
            auto local = argument(member(thread(), "local_index"), "local");
            auto group = argument(member(thread(), "group_index"), "group");
            c_.ast[callee].name = c_.atoms.intern("store_tile");
            c_.ast[id].children = append(c_.ast[id].children, {local, group}, false);
            break;
        }
        }
    }
    // Passing accumulators through a helper inhibits optimization; expand products in place.
    std::map<uint32_t, std::vector<NodeId>> before;
    std::unordered_set<uint32_t> replaced;
    auto statement_node = [&](NodeId value) {
        Node n{NodeKind::ExpressionStatement, span};
        n.set_operand(value);
        return add(std::move(n));
    };
    auto tile_type = [&](sem::TypeId element_type, const char* role_name, uint64_t rows,
                         uint64_t columns) {
        auto base = member(name_node("tile"), "RegisterTile");
        c_.ast[base].generics = c_.ast.list({type_node(type_name(element_type)),
                                             type_node(role_name), integer(rows),
                                             integer(columns)});
        return base;
    };
    auto load = [&](NodeId tile_base, NodeId read, NodeId row, NodeId column, bool transposed) {
        // The slot holds the physical matrix block. Swap both the fragment
        // origin and the elements inside each fragment when reading it.
        if (transposed) {
            std::swap(row, column);
        }
        std::vector<NodeId> values{read, argument(row, "row"), argument(column, "column")};
        if (transposed) {
            values.push_back(argument(boolean(true), "transposed"));
        }
        return call(member(tile_base, "load"), values);
    };
    for (size_t k = 0; k < products.size(); ++k) {
        const auto& product = products[k];
        auto id = product.id;
        auto statement = statement_of(id);
        auto result = tile_of(id.value, info(id).type);
        auto accumulator = element(info(id).type);
        auto& list = before[statement.value];
        const auto assign = node(statement);
        bool accumulate = assign.kind == NodeKind::Assign && assign.op == TokenKind::AddAssign &&
                          assign.rhs() == id;
        NodeId target;
        auto product_name = "$product_" + std::to_string(k);
        if (accumulate) {
            target = copied(assign.lhs());
            replaced.insert(statement.value);
        } else {
            list.push_back(binding(
                product_name,
                call(member(tile_type(accumulator, "tile.Accumulator", result.rows, result.columns),
                            "zeros"),
                     {}),
                true));
            target = name_node(product_name);
            c_.ast[copied(id)] = node(name_node(product_name));
        }
        if (product.panel_depth) {
            // Advance the original counter to the exact loop exit on success.
            // Otherwise the unchanged loop still handles edges and K tails.
            auto loop = parent(parent(statement));
            auto depth = product.panel_depth;
            if (auto match = panel_loop(c_, written, loop, id, product.left, product.right, depth);
                match && parent(loop) && node(parent(loop)).kind == NodeKind::Block) {
                auto value = [&](NodeId part) {
                    return node(part).kind == NodeKind::Integer ? integer(info(part).integer)
                                                                : name_node(name(node(part).name));
                };
                auto fast = function("tile", "accumulate_dense",
                                     {integer(result.grid_rows), integer(result.grid_columns),
                                      integer(depth / side), boolean(product.left.transposed),
                                      boolean(product.right.transposed), inferred(), inferred(),
                                      inferred()});
                Node advance{NodeKind::Assign, node(loop).span};
                advance.op = TokenKind::Equal;
                advance.set_lhs(value(match->counter));
                advance.set_rhs(call(fast, {value(match->a), value(match->b), value(match->row),
                                            value(match->column), value(match->counter), thread(),
                                            unary(TokenKind::Amp, value(match->accumulator))}));
                before[loop.value].push_back(add(std::move(advance)));
            }
        }
        if (product.operands.empty()) {
            // The kept load already applied any transpose to the left panel.
            auto left = product.left.block ? product.left.block : node(id).lhs();
            list.push_back(statement_node(
                call(function("tile", "mma"),
                     {copied(left), copied(product.right.block), unary(TokenKind::Amp, target)})));
            continue;
        }
        const auto& right = product.operands.back();
        auto element_type = element(info(right.load).type);
        auto inner = shape_of(info(node(id).rhs()).type).first;
        auto down = [&] { return sub_origin(true, result.grid_columns, result.rows * side); };
        auto across_origin = [&] {
            return sub_origin(false, result.grid_columns, result.columns * side);
        };
        auto rb = call(function("tile", "slot_read"), {name_node(slot_name(right.slot))});
        if (product.operands.size() == 2) {
            const auto& left = product.operands.front();
            auto read_a = "$a_" + std::to_string(k);
            auto read_b = "$b_" + std::to_string(k);
            list.push_back(binding(
                read_a, call(function("tile", "slot_read"), {name_node(slot_name(left.slot))}),
                false));
            list.push_back(binding(read_b, rb, false));
            auto step = "$step_" + std::to_string(k);
            auto along = [&] { return binary(TokenKind::Star, name_node(step), integer(side)); };
            auto x = load(tile_type(element_type, "tile.Left", result.rows, 1), name_node(read_a),
                          down(), along(), product.left.transposed);
            auto y = load(tile_type(element_type, "tile.Right", 1, result.columns),
                          name_node(read_b), along(), across_origin(), product.right.transposed);
            auto x_name = "$x_" + std::to_string(k), y_name = "$y_" + std::to_string(k);
            auto mma = call(function("tile", "mma"),
                            {name_node(x_name), name_node(y_name),
                             unary(TokenKind::Amp, target)});
            Node body{NodeKind::Block, span};
            body.children = c_.ast.list(
                {binding(x_name, x, false), binding(y_name, y, false), statement_node(mma)});
            Node loop{NodeKind::For, span};
            loop.name = c_.atoms.intern(step);
            loop.modifiers = CompileTime;
            loop.set_condition(binary(TokenKind::RangeOpen, integer(0), integer(inner / side)));
            loop.set_body(add(std::move(body)));
            list.push_back(add(std::move(loop)));
        } else {
            auto b_name = "$b_" + std::to_string(k);
            auto b = load(tile_type(element_type, "tile.Right", inner / side, result.columns), rb,
                          integer(0), across_origin(), product.right.transposed);
            list.push_back(binding(b_name, b, false));
            list.push_back(statement_node(call(
                function("tile", "mma"),
                {copied(node(id).lhs()), name_node(b_name), unary(TokenKind::Amp, target)})));
        }
    }
    for (const auto& point : points) {
        std::vector<NodeId> arguments;
        for (const auto& operand : point.operands) {
            arguments.push_back(name_node(slot_name(operand.slot)));
            arguments.push_back(name_node(written.parameters[operand.matrix].name));
            arguments.push_back(name_node(rows_name(operand.matrix)));
            for (auto value : c_.ast.children(c_.ast[copied(operand.load)].children)) {
                arguments.push_back(node(value).operand());
            }
        }
        arguments.push_back(thread());
        auto made =
            call(function("tile", point.operands.size() == 2 ? "stage_pair" : "stage"), arguments);
        auto& list = before[point.statement.value];
        list.insert(list.begin(), statement_node(made));
    }
    std::unordered_set<uint32_t> blocks_with_insertions;
    for (const auto& [statement, _] : before) {
        blocks_with_insertions.insert(parent(NodeId{statement}).value);
    }
    for (auto block_id : blocks_with_insertions) {
        std::vector<NodeId> list;
        for (auto statement : c_.ast.children(NodeId{block_id})) {
            if (auto found = before.find(statement.value); found != before.end()) {
                list.insert(list.end(), found->second.begin(), found->second.end());
            }
            if (!replaced.contains(statement.value)) {
                list.push_back(copied(statement));
            }
        }
        auto children = c_.ast.list(list);
        c_.ast[copied(NodeId{block_id})].children = children;
    }
    auto concrete = written;
    auto thread_type = sem_.kernel_thread;
    auto info_name = concrete.parameters[0].name;
    concrete.parameters[0].name = "$t";
    concrete.parameters[0].type = thread_type;
    auto row_write = sem_.types.named("tile.RowWrite");
    auto block_write = sem_.types.named("tile.BlockWrite");
    auto group_write = sem_.types.named("gpu.GroupWrite");
    auto group_tile = sem_.types.named("tile.GroupTile");
    if (!row_write || !block_write || !group_write || !group_tile || !thread_type) {
        error(written.syntax, "E0614", "group programs with blocks need the tile module");
        return;
    }
    for (auto parameter : stored) {
        auto type = concrete.parameters[parameter].type;
        auto value = element(type);
        if (auto found = block_stores.find(parameter); found != block_stores.end()) {
            auto stored_value = found->second;
            auto tile = tile_of(key_of(stored_value), info(stored_value).type);
            concrete.parameters[parameter].type =
                sem_.types.apply(block_write, {{value, {}},
                                               {{}, {tile.grid_rows, {}}},
                                               {{}, {tile.grid_columns, {}}},
                                               {{}, {tile.rows, {}}},
                                               {{}, {tile.columns, {}}}});
        } else {
            concrete.parameters[parameter].type = sem_.types.apply(row_write, {{value, {}}});
        }
    }
    std::vector<NodeId> hidden;
    auto hide = [&](std::string spelled, sem::TypeId type) {
        Node parameter{NodeKind::Parameter, span};
        parameter.name = c_.atoms.intern(spelled);
        hidden.push_back(add(std::move(parameter)));
        concrete.parameters.push_back({std::move(spelled), "", type, mir::Convention::Owned});
    };
    for (size_t k = 0; k < reduced.size(); ++k) {
        hide("$scratch_" + std::to_string(k) + "_memory",
             sem_.types.apply(group_write, {{reduced[k], {}}, {{}, {threads, {}}}}));
    }
    for (size_t k = 0; k < slots.size(); ++k) {
        // Eight padding elements per row spread a column over memory banks.
        hide(slot_name(k) + "_memory",
             sem_.types.apply(group_tile, {{slots[k].element, {}},
                                           {{}, {slots[k].rows, {}}},
                                           {{}, {slots[k].columns, {}}},
                                           {{}, {slots[k].columns + 8, {}}}}));
    }
    auto parameters = append(c_.ast[clone].children, hidden, false);
    c_.ast[clone].children = parameters;
    std::vector<NodeId> prologue;
    prologue.push_back(
        binding(info_name, call(member(name_node("gpu"), "group_of"), {thread()}), false));
    if (!origins.empty()) {
        prologue.push_back(
            binding("$sub", call(name_node("Int"), {member(thread(), "subgroup_index")}), false));
    }
    for (const auto& [shape, spelled] : origins) {
        auto [rows, grid_columns, extent] = shape;
        auto index = binary(rows ? TokenKind::Slash : TokenKind::Percent, name_node("$sub"),
                            integer(grid_columns));
        prologue.push_back(
            binding(spelled, binary(TokenKind::Star, index, integer(extent)), false));
    }
    for (size_t k = 0; k < reduced.size(); ++k) {
        auto spelled = "$scratch_" + std::to_string(k);
        prologue.push_back(
            binding(spelled, unary(TokenKind::Consume, name_node(spelled + "_memory")), true));
    }
    for (size_t k = 0; k < slots.size(); ++k) {
        auto memory = unary(TokenKind::Consume, name_node(slot_name(k) + "_memory"));
        prologue.push_back(
            binding(slot_name(k), call(function("tile", "slot_of"), {memory}), false));
    }
    for (auto parameter : matrices) {
        auto rows = call(member(name_node(written.parameters[parameter].name), "rows"), {});
        prologue.push_back(binding(rows_name(parameter), rows, false));
    }
    for (auto parameter : spans) {
        auto made = call(function("tile", "span_view", {inferred(), integer(threads)}),
                         {name_node(written.parameters[parameter].name), thread()});
        prologue.push_back(binding(view(parameter), made, false));
    }
    for (auto parameter : stored) {
        if (block_stores.contains(parameter)) {
            continue;
        }
        auto rows = member(name_node(written.parameters[parameter].name), "row_out");
        c_.ast[rows].generics = c_.ast.list({integer(threads)});
        prologue.push_back(binding(out(parameter), call(rows, {thread()}), false));
    }
    auto block = node(clone).body();
    auto statements = append(c_.ast[block].children, prologue, true);
    c_.ast[block].children = statements;
    concrete.syntax = clone;
    concrete.locals = {sem::Local{}};
    concrete.bindings.clear();
    concrete.calls.clear();
    concrete.dynamic_conversions.clear();
    concrete.callable_calls.clear();
    concrete.body_checked = false;
    concrete.body_errors = false;
    concrete.expansion_origin = source;
    concrete.symbol += "_group";
    sem::FunctionId expansion{static_cast<uint32_t>(sem_.functions.size())};
    sem_.functions.push_back(std::move(concrete));
    auto errors = c_.diagnostics.error_count();
    auto labels = c_.diagnostics.context_labels.size();
    c_.diagnostics.context_labels.push_back(
        {entry.span, "in the code this group program expands into"});
    ensure_body(expansion);
    c_.diagnostics.context_labels.resize(labels);
    if (c_.diagnostics.error_count() != errors) {
        return;
    }
    std::vector<sem::EntryParameter> mapped;
    const auto& expanded = sem_.functions[expansion.value];
    Label marked{entry.span, "group program declared here"};
    for (size_t p = 1; p < expanded.parameters.size(); ++p) {
        sem::EntryParameter parameter;
        if (!kernel_parameter(expanded.parameters[p].type, entry.span, marked, false, parameter)) {
            return;
        }
        if (p < written.parameters.size()) {
            parameter.argument = entry.parameters[p - 1].argument;
        }
        mapped.push_back(parameter);
    }
    entry.parameters = std::move(mapped);
    entry.info = thread_type;
    entry.function = expansion;
    sem_.functions[source.value].group_expansion = expansion;
}
}
