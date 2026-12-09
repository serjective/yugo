#include "agreement.h"
#include "asm_dialect.h"
#include <random>

// Agreement tests are generated as source, from syntax alone: the generated file is parsed
// and collected like any test file, so everything it claims is checked by the compiler.
namespace yugo::detail {
namespace {
struct Scalar {
    std::string_view name;
    unsigned bits;
    bool is_signed;
};
constexpr Scalar scalars[] = {{"u8", 8, false},   {"u16", 16, false},  {"u32", 32, false},
                              {"u64", 64, false}, {"UInt", 64, false}, {"i8", 8, true},
                              {"i16", 16, true},  {"i32", 32, true},   {"i64", 64, true},
                              {"Int", 64, true}};
constexpr unsigned samples = 64;
bool holds_asm_block(const Ast& ast, NodeId id, unsigned depth = 0) {
    if (!id || depth > 256) {
        return false;
    }
    if (ast[id].kind == NodeKind::AsmBlock) {
        return true;
    }
    bool found = false;
    ast.for_each_child(
        id, [&](NodeId child) { found = found || holds_asm_block(ast, child, depth + 1); });
    return found;
}
std::string literal(const Scalar& scalar, uint64_t bits) {
    auto mask = scalar.bits == 64 ? ~uint64_t{0} : (uint64_t{1} << scalar.bits) - 1;
    bits &= mask;
    if (!scalar.is_signed || !((bits >> (scalar.bits - 1)) & 1)) {
        return std::to_string(bits);
    }
    // The most negative value has no positive literal to negate.
    auto magnitude = (~bits & mask) + 1;
    return magnitude == uint64_t{1} << (scalar.bits - 1)
               ? "(-" + std::to_string(magnitude - 1) + " - 1)"
               : "(-" + std::to_string(magnitude) + ")";
}
std::string escaped(std::string_view text) {
    std::string result;
    for (char ch : text) {
        result += ch == '"' || ch == '\\' ? std::string("\\") + ch : std::string(1, ch);
    }
    return result;
}
}

std::string agreement_tests(const Compilation& c, size_t first_declaration) {
    std::string source;
    for (size_t at = first_declaration; at < c.ast.declarations.size(); ++at) {
        auto id = c.ast.declarations[at];
        const auto& function = c.ast[id];
        if (function.kind != NodeKind::Function) {
            continue;
        }
        NodeId attribute;
        for (auto candidate : c.ast.children(function.attributes)) {
            if (c.atoms.get(c.ast[candidate].name) == "reference") {
                attribute = candidate;
            }
        }
        auto arguments = attribute ? c.ast.children(attribute) : std::span<const NodeId>{};
        if (arguments.size() != 1 || !c.ast[arguments[0]].operand()) {
            continue; // No pair, or a malformed one that Collect reports.
        }
        auto name = std::string(c.atoms.get(function.name));
        auto reference = std::string(c.sources.text(c.ast[c.ast[arguments[0]].operand()].span));
        std::string skip;
        if (c.options.asm_references || (!asm_dialect(c.module.target.architecture) &&
                                         holds_asm_block(c.ast, function.body()))) {
            skip = "the asm of '" + name + "' is not built here: this build uses its reference";
        } else if (function.modifiers & Private) {
            skip = "'" + name + "' is private to its file";
        } else if (function.generics.count) {
            skip = "'" + name + "' is generic";
        }
        struct Input {
            std::string label;
            const Scalar* scalar = nullptr; // null for Bool
        };
        std::vector<Input> inputs;
        for (auto parameter_id : c.ast.children(id)) {
            const auto& parameter = c.ast[parameter_id];
            auto type = parameter.annotation() ? c.sources.text(c.ast[parameter.annotation()].span)
                                               : std::string_view{};
            Input input;
            auto label = c.atoms.get(parameter.label);
            input.label = label == "_" ? "" : std::string(label) + ": ";
            bool known = type == "Bool" && !(parameter.modifiers & (Inout | Out | Borrowing));
            for (const auto& scalar : scalars) {
                if (type == scalar.name && !(parameter.modifiers & (Inout | Out | Borrowing))) {
                    input.scalar = &scalar;
                    known = true;
                }
            }
            if (!known && skip.empty()) {
                skip = "parameter '" + std::string(c.atoms.get(parameter.name)) + "' of '" + name +
                       "' has type '" + std::string(type) +
                       "', which the sampler does not generate; write a @test, or state a "
                       "contract and use yugoc verify --verify-runs";
            }
            inputs.push_back(std::move(input));
        }
        auto result = function.return_type() ? c.sources.text(c.ast[function.return_type()].span)
                                             : std::string_view{};
        bool comparable = result == "Bool";
        for (const auto& scalar : scalars) {
            comparable = comparable || result == scalar.name;
        }
        if (!comparable && skip.empty()) {
            skip = "'" + name + "' returns " +
                   (result.empty() ? std::string("nothing") : "'" + std::string(result) + "'") +
                   ", which the generated test cannot compare";
        }
        if (source.empty()) {
            source = "import test\n";
        }
        if (!skip.empty()) {
            source +=
                "@test(skip: \"" + escaped(skip) + "\") func agreement_of_" + name + "() {}\n";
            continue;
        }
        source += "@test func agreement_of_" + name + "() {\n";
        bool wrapped = function.modifiers & Unsafe;
        // The same inputs every run: edge values in every position, then seeded values.
        std::mt19937_64 morava(67);
        const uint64_t edges[] = {0,
                                  1,
                                  2,
                                  0x7f,
                                  0x80,
                                  0xff,
                                  0x7fff,
                                  0x8000,
                                  0xffff,
                                  0x7fffffff,
                                  0x80000000,
                                  0xffffffff,
                                  0x7fffffffffffffff,
                                  0x8000000000000000,
                                  0xffffffffffffffff};
        for (unsigned sample = 0; sample < samples; ++sample) {
            std::string call = "(";
            for (size_t i = 0; i < inputs.size(); ++i) {
                uint64_t bits = sample < std::size(edges) * 2
                                    ? edges[(sample / (i % 2 + 1) + i * 5) % std::size(edges)]
                                    : morava();
                call += (i ? ", " : "") + inputs[i].label +
                        (inputs[i].scalar ? literal(*inputs[i].scalar, bits)
                                          : (bits & 1 ? "true" : "false"));
            }
            call += ")";
            source += std::string("    ") + (wrapped ? "unsafe { " : "") + "test.expect_equal(" +
                      name + call + ", " + reference + call + ")" + (wrapped ? " }" : "") + "\n";
        }
        source += "}\n";
    }
    return source;
}
}
