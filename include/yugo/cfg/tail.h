#ifndef YUGO_CFG_TAIL_H
#define YUGO_CFG_TAIL_H
#include "yugo/cfg.h"
#include <string>
#include <vector>
namespace yugo::cfg {
// A tail call replaces its caller frame: cleanup must already have run, and addressed
// operands must outlive that frame. Concrete signatures must match for storage reuse.
// Structural/root checks are mandatory; loans inside owned views remain borrow checks.
enum class TailViolation : uint8_t { Op, Shape, Frame, Signature, Root };
struct TailProblem {
    TailViolation kind = TailViolation::Op;
    SourceSpan span;
    std::string message;
    LocalId local;
};

template <class Program>
std::vector<TailProblem> tail_call_problems(const Program& module,
                                            const typename Program::Function& function,
                                            bool concrete) {
    std::vector<TailProblem> problems;
    std::vector<const Instruction*> addresses;
    auto address_of = [&](LocalId local) -> const Instruction* {
        if (addresses.empty()) {
            addresses.assign(function.locals.size(), nullptr);
            for (const auto& block : function.blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op == Op::Address && in.result.value < addresses.size()) {
                        addresses[in.result.value] = &in;
                    }
                }
            }
        }
        return local.value < addresses.size() ? addresses[local.value] : nullptr;
    };
    for (const auto& block : function.blocks) {
        for (size_t i = 0; i < block.instructions.size(); ++i) {
            const auto& in = block.instructions[i];
            if (!in.tail) {
                continue;
            }
            if (in.op != Op::Call && in.op != Op::IndirectCall) {
                problems.push_back({TailViolation::Op,
                                    in.span,
                                    "only Call and IndirectCall can be tail calls",
                                    {}});
                continue;
            }
            const auto& term = block.terminator;
            bool returns = term.kind == TermKind::Return && term.value == in.result &&
                           !term.first.value && !term.second.value;
            bool never = term.kind == TermKind::Unreachable && !in.result;
            if (i + 1 != block.instructions.size() || !(returns || never)) {
                problems.push_back({TailViolation::Shape,
                                    in.span,
                                    "a tail call must end its block, which returns its result",
                                    {}});
            }
            if (function.coroutine || function.naked) {
                problems.push_back({TailViolation::Frame,
                                    in.span,
                                    "a coroutine or naked function cannot make a tail call",
                                    {}});
            }
            std::vector<typename Program::TypeId> parameter_types;
            std::vector<Convention> conventions;
            typename Program::TypeId result{};
            bool known = false;
            if (in.op == Op::Call) {
                if (!in.callee.value || in.callee.value >= module.functions.size()) {
                    continue;
                }
                const auto& callee = module.functions[in.callee.value];
                if (callee.coroutine || callee.naked || (callee.external && callee.variadic) ||
                    callee.dynamic_interface.value) {
                    problems.push_back({TailViolation::Frame,
                                        in.span,
                                        "a tail call cannot enter a coroutine, a naked or "
                                        "variadic function, or a dynamic entry",
                                        {}});
                }
                for (const auto& parameter : callee.parameters) {
                    parameter_types.push_back(parameter.type);
                    conventions.push_back(parameter.convention);
                }
                result = callee.result;
                known = true;
            } else if (!in.operands.empty() && in.operands[0].value < function.locals.size()) {
                const auto& signature =
                    module.types.function(function.locals[in.operands[0].value].type);
                if (signature.variadic) {
                    problems.push_back({TailViolation::Frame,
                                        in.span,
                                        "a tail call cannot enter a variadic function",
                                        {}});
                }
                for (size_t p = 0; p < signature.parameters.size(); ++p) {
                    parameter_types.push_back(signature.parameters[p]);
                    conventions.push_back(signature.convention(p));
                }
                result = signature.result;
                known = true;
            }
            if (concrete && known) {
                bool same = parameter_types.size() == function.parameters.size() &&
                            result == function.result;
                for (size_t p = 0; same && p < parameter_types.size(); ++p) {
                    same = parameter_types[p] == function.parameters[p].type &&
                           conventions[p] == function.parameters[p].convention;
                }
                if (!same) {
                    problems.push_back({TailViolation::Signature,
                                        in.span,
                                        "a tail call's callee must have its caller's signature",
                                        {}});
                }
            }
            // Operands passed by reference: the Address results. IndirectCall's first operand
            // is the function pointer.
            for (size_t k = in.op == Op::IndirectCall ? 1 : 0; k < in.operands.size(); ++k) {
                const auto* address = address_of(in.operands[k]);
                if (!address) {
                    continue;
                }
                const auto& root = address->place.base;
                if (root.is_global()) {
                    continue;
                }
                auto local = root.local();
                bool outlives = local.value < function.locals.size() &&
                                function.locals[local.value].parameter &&
                                function.locals[local.value].convention != Convention::Owned;
                if (!outlives) {
                    problems.push_back({TailViolation::Root, address->span,
                                        "a tail call argument names storage of the departing "
                                        "frame",
                                        local});
                }
            }
        }
    }
    return problems;
}
}
#endif
