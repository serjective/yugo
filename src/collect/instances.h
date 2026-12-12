#ifndef YUGO_INSTANCES_INTERNAL_H
#define YUGO_INSTANCES_INTERNAL_H
#include "identities.h"
#include "yugo/frontend.h"
#include <unordered_set>

namespace yugo::detail {
inline constexpr size_t specialization_limit = 65536;
struct Instance {
    sem::FunctionId declaration;
    std::vector<sem::Argument> arguments;
    sem::Substitution substitutions;
    mir::FunctionId function;
    SourceSpan requested_at;
    uint32_t parent = 0;
    unsigned depth = 0;
    bool device = false;
    std::unordered_map<uint32_t, mir::FunctionId> calls;
    std::unordered_map<uint32_t, mir::WitnessId> witnesses;
    std::unordered_map<uint32_t, std::vector<mir::FunctionId>> view_calls;
    std::unordered_map<uint32_t, mir::FunctionId> column_span_calls;
};
class Instances {
    Compilation& c_;
    std::unordered_map<uint32_t, mir::TypeId> types_;
    std::unordered_map<std::string, mir::FunctionId> functions_;
    std::unordered_map<uint32_t, mir::GlobalId> static_entries_;
    std::unordered_map<std::string, mir::GlobalId> static_backings_;
    std::unordered_map<std::string, uint32_t> static_strings_;
    size_t specialized_ = 0;
    TypeIdentities identities_{c_};
    std::unordered_set<std::string> symbols_;
    std::string unique_symbol(std::string symbol);
    void assign_unit(mir::Function& function, const sem::Function& semantic, bool shared);
    std::unordered_map<std::string, mir::WitnessId> witnesses_;
    std::vector<sem::TypeId> interface_types_{sem::TypeId{}};
    std::unordered_map<uint64_t, mir::FunctionId> dynamic_methods_;
    size_t dynamic_entries_ = 2;
    SourceSpan dynamic_origin_;
    SourceSpan local_origin_;
    uint32_t local_instance_ = 0;
    void dynamic_budget(size_t entries, unsigned depth = 0);
    void invalid_size(const std::string& problem, SourceSpan origin, uint32_t link);
    // Problems reported once: the locals and temporaries of the same type say no more.
    std::unordered_set<std::string> invalid_sizes_;
    mir::TypeId dynamic_type(sem::TypeId source, unsigned depth);
    mir::FunctionId callable_entry(sem::TypeId concrete, sem::TypeId contract, SourceSpan origin,
                                   uint32_t parent, bool boxed = false);
    mir::WitnessId witness(sem::TypeId concrete, sem::TypeId interface, SourceSpan origin,
                           uint32_t parent, unsigned depth = 0);
    mir::FunctionId request(sem::FunctionId function, std::vector<sem::Argument> arguments,
                            SourceSpan origin, uint32_t parent = 0);
    mir::FunctionId request_column_span(sem::FunctionId accessor, sem::TypeId row,
                                        sem::TypeId element, uint32_t field, SourceSpan origin,
                                        uint32_t parent);
    mir::TypeId coroutine_type(sem::TypeId semantic, unsigned depth);
    cfg::BorrowContract concrete_contract(mir::TypeId result, const cfg::BorrowContract& contract);
    void poll_entry(mir::Function& function);
    void next_entry(mir::Function& function);
    void kernel_instance(const sem::Entry& kernel, const std::vector<sem::Argument>& arguments,
                         mir::FunctionId function, SourceSpan origin);

  public:
    std::deque<Instance> instances;
    explicit Instances(Compilation& compilation) : c_(compilation) {}
    mir::TypeId type(sem::TypeId semantic, const sem::Substitution& substitutions = {},
                     unsigned depth = 0);
    mir::GlobalId static_map_storage(meta::ConstantId map);
    void prepare();
    void check_layouts(bool frames);
};
} // namespace yugo::detail
#endif
