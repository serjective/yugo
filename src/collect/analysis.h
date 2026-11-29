#ifndef YUGO_ANALYSIS_INTERNAL_H
#define YUGO_ANALYSIS_INTERNAL_H
#include "instances.h"

namespace yugo::detail {
cfg::Function<sem::TypeId>
lower_constant_body(Compilation& compilation, sem::FunctionId function,
                    const std::unordered_map<uint32_t, sem::FunctionId>& calls);
struct ConcreteContext {
    using Program = mir::Module;
    static constexpr bool symbolic = false;
    Compilation& compilation;
    Instances& instances;
    const Instance& instance;
    Program& program() {
        return compilation.module;
    }
    mir::Function& function() {
        return program().functions[instance.function.value];
    }
    const sem::Function& semantic() {
        return compilation.semantics.functions[instance.declaration.value];
    }
    mir::TypeId type(sem::TypeId type) {
        return instances.type(type, instance.substitutions);
    }
    cfg::FunctionId callee(NodeId node) const {
        return instance.calls.at(node.value);
    }
    cfg::WitnessId witness(NodeId node) const {
        return instance.witnesses.at(node.value);
    }
    uint64_t size_value(uint32_t parameter) const {
        return compilation.semantics.types
            .substitute(sem::Argument{{}, sem::Size{0, sem::ParameterId{parameter}}},
                        instance.substitutions)
            .size.value;
    }
};
struct AnalysisProgram {
    using TypeId = sem::TypeId;
    using TypeKind = sem::TypeKind;
    using Function = cfg::Function<TypeId>;
    sem::Types& types;
    std::deque<Function>& functions;
    const std::vector<cfg::FunctionId>& definitions;
    const std::vector<std::vector<std::pair<cfg::LocalId, sem::ParameterId>>>& scalar_inputs;
    const std::vector<cfg::Global<TypeId>>& globals;
    std::unordered_map<uint32_t, SourceSpan> borrow_refinements = {};
};
struct AnalysisContext {
    using Program = AnalysisProgram;
    static constexpr bool symbolic = true;
    AnalysisProgram& graph;
    sem::Module& semantics;
    sem::FunctionId declaration;
    std::unordered_map<uint32_t, cfg::FunctionId> calls;
    std::vector<cfg::LocalId> symbolic_inputs;
    std::vector<std::pair<cfg::LocalId, sem::ParameterId>> scalar_inputs = {};
    Program& program() {
        return graph;
    }
    Program::Function& function() {
        return graph.functions[declaration.value];
    }
    const sem::Function& semantic() {
        return semantics.functions[declaration.value];
    }
    sem::TypeId type(sem::TypeId type) const {
        return type;
    }
    cfg::FunctionId callee(NodeId node) const {
        return calls.at(node.value);
    }
};
}
#endif
