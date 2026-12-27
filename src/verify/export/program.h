#ifndef YUGO_VERIFY_EXPORT_PROGRAM_H
#define YUGO_VERIFY_EXPORT_PROGRAM_H
#include "yugo/frontend.h"
#include "yugo/proof_export.h"
#include <deque>
#include <map>
#include <set>

namespace yugo::proof::exec {
using TypeId = Id<struct TypeTag>;
enum class TypeKind {
    Void,
    Bool,
    Integer,
    Record,
    Enum,
    Array,
    ReadSpan,
    WriteSpan,
    SpanPair,
    FixedRegion,
    GrowableRegion,
    SubRegion,
    RegionLocal,
    Allocator,
    Option,
    Reference,
    Bytes
};
inline bool writable_view(TypeKind kind) {
    return kind == TypeKind::WriteSpan || kind == TypeKind::SpanPair;
}
struct Field {
    std::string name;
    TypeId type;
};
struct Variant {
    std::string name;
    TypeId payload;
};
struct Type {
    TypeKind kind = TypeKind::Void;
    std::string name, identity;
    unsigned bits = 0;
    bool is_signed = false;
    bool plain_value = true;
    bool region_bound = false;
    bool growable_bound = false;
    uint64_t count = 0;
    TypeId element;
    std::vector<Field> fields;
    std::vector<Variant> variants;
};
struct OutParameter {
    TypeId output;
    std::vector<uint32_t> slots;
};
struct OutArgument {
    cfg::Place place;
    uint32_t pending = 0;
};
enum class RegionOperation { Open, TryOpen, OpenSub, Remaining, TryNew, New };
struct RegionCall {
    RegionOperation op;
    uint64_t size = 0;
    uint64_t alignment = 0;
    uint32_t allocator = 0;
};
struct Function {
    cfg::Function<TypeId> body;
    std::string source_name, name, identity, interface_name;
    std::map<uint32_t, cfg::Place> addresses;
    std::vector<uint32_t> blocks, inputs, inouts;
    std::map<uint32_t, OutParameter> outs;
    std::map<uint32_t, OutArgument> out_addresses;
    std::set<uint32_t> empty_out_slots;
    bool fallible_out = false;
    std::map<uint32_t, RegionCall> region_calls;
    // A live scratch owner restores one statically known parent when it drops.
    std::vector<uint32_t> subregion_parents;
    std::set<uint32_t> region_defaults;
    std::map<uint32_t, uint32_t> span_inputs;
    std::vector<uint32_t> span_roots;
    uint32_t returned_span_input = 0;
    std::map<uint32_t, std::vector<uint32_t>> live;
    std::vector<cfg::FunctionId> dependencies;
    size_t component = 0;
    std::vector<uint32_t> loops;
    std::map<uint32_t, std::vector<uint32_t>> loop_parameters;
};
struct Kernel {
    uint32_t declaration;
    mir::FunctionId machine;
    cfg::FunctionId reference;
    bool blocks_only;
};
// References are statically resolved places, never prover values. Keep the
// extracted graph immutable so all backends share the same checked operations.
struct Program {
    std::vector<Kernel> kernels;
    std::vector<Type> types{Type{}};
    std::deque<Function> functions{Function{}};
    std::vector<cfg::FunctionId> roots;
    std::vector<std::vector<cfg::FunctionId>> components;
    const Type& type(TypeId id) const {
        return types.at(id.value);
    }
    cfg::Place resolve(const Function& function, cfg::Place place) const;
    TypeId place_type(const Function& function, const cfg::Place& place) const;
    uint32_t span_backing(const Function& function, uint32_t view) const;
};
class Failure : public std::runtime_error {
  public:
    SourceSpan span;
    std::string code;
    Failure(SourceSpan span, std::string text, std::string code = "E0408")
        : std::runtime_error(std::move(text)), span(span), code(std::move(code)) {}
};
std::string identifier(std::string_view name);
std::vector<uint32_t> successors(const cfg::Block& block);
Program extract(Compilation& compilation, const ProofExportOptions& options);
void emit(const Program& program, const ProofExportOptions& options, ProofExportReport& report);
void emit_machine(const Compilation& c, const Program& program, const ProofExportOptions& options,
                  ProofExportReport& report);
inline constexpr const char* arm8_include = "$(HOLDIR)/examples/l3-machine-code/arm8/step";
void check_project(const ProofProject& project, const ProofProjectOptions& options,
                   ProofProjectResult& result);
}
#endif
