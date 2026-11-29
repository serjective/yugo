#ifndef YUGO_MODELS_H
#define YUGO_MODELS_H

#include "yugo/proof.h"
#include <map>

namespace yugo::proof {
using ModelId = Id<struct ModelTag>;
using OperationId = Id<struct OperationTag>;
using RefinementId = Id<struct RefinementTag>;

struct ModelField {
    std::string name;
    TypeId type;
    SourceSpan span;
    NodeId declaration;
};
struct ModelOperation {
    std::string name;
    SourceSpan span;
    NodeId declaration;
    ModelId model;
    FunctionId relation;
    std::vector<VariableId> parameters;
    TypeId result;
    VariableId before, after, returned;
    std::vector<ExprId> preconditions, postconditions, updates;
};
struct Model {
    std::string name;
    SourceSpan span;
    NodeId declaration;
    TypeId state;
    std::vector<ModelField> fields;
    std::vector<OperationId> operations;
    std::vector<FunctionId> predicates;
    FunctionId invariant;
    std::vector<sem::ParameterId> generics;
    NodeId invariant_syntax;
};
struct ModelBinding {
    SourceSpan span;
    NodeId declaration;
    OperationId operation;
    FunctionId executable;
    std::vector<ExprId> after, arguments;
    ExprId result;
    std::vector<ExprId> handwritten_postconditions;
};
struct Refinement {
    std::string name;
    SourceSpan span;
    NodeId declaration;
    ModelId model;
    std::vector<ModelBinding> bindings;
    FunctionId trace;
};
// Source-facing model metadata, allocated only when model syntax is present. Expressions
// and generated contracts live in Program; no source is replayed during elaboration.
struct ModelProgram {
    std::vector<Model> models{Model{}};
    std::vector<ModelOperation> operations{ModelOperation{}};
    std::vector<Refinement> refinements{Refinement{}};
    std::map<std::string, ModelId> names;
    std::map<std::string, RefinementId> refinement_names;
    std::map<uint32_t, NodeId> references;
};
std::vector<FunctionId> verification_roots(const Compilation& compilation, std::string_view name);
}
#endif
