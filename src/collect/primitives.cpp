#include "collect.h"
#include "yugo/cfg/raw.h"

namespace yugo::detail {
void Collector::check_primitive(const sem::Function& function) {
    using P = sem::Primitive;
    using O = sem::OwnerKind;
    if (function.primitive == P::None) {
        return;
    }
    auto& types = sem_.types;
    if (function.primitive == P::Raw) {
        const auto& contract = cfg::raw_contract(function.raw_primitive);
        bool valid = !contract.name.empty() && function.generics.size() == contract.generics &&
                     function.parameters.size() == contract.parameters.size() &&
                     function.unsafe == !contract.safe &&
                     function.borrow_contract == cfg::raw_borrow_contract(function.raw_primitive) &&
                     !function.external && !function.exported && !function.owner &&
                     !function.requirement;
        sem::TypeId t, u;
        for (size_t i = 0; valid && i < function.generics.size(); ++i) {
            const auto& generic = types.parameter(function.generics[i]);
            using C = cfg::RawConstraint;
            auto constraint = i == 0 ? contract.constraint : C::None;
            bool atomic = constraint == C::Atomic || constraint == C::AtomicInteger;
            bool copyable = constraint != C::None;
            bool bitwise = constraint == C::Bitwise || atomic || constraint == C::Integer ||
                           constraint == C::Floating;
            bool thin = cfg::raw_thin(function.raw_primitive);
            valid = !generic.size && generic.unsized == thin && generic.thin == thin &&
                    generic.copyable == copyable && generic.bitwise_copyable == bitwise &&
                    !generic.send && !generic.sync && generic.atomic_value == atomic &&
                    generic.atomic_integer == (constraint == C::AtomicInteger) &&
                    generic.integer_bits == (constraint == C::Integer) &&
                    generic.floating_bits == (constraint == C::Floating) &&
                    generic.protocols.empty();
            (i == 0 ? t : u) = generic.type;
        }
        valid = valid && cfg::raw_matches(types, function.result, contract.result, t, u);
        for (size_t i = 0; valid && i < function.parameters.size(); ++i) {
            const auto& parameter = function.parameters[i];
            valid = parameter.label == "_" &&
                    parameter.convention == cfg::raw_convention(contract.parameters[i]) &&
                    cfg::raw_matches(types, parameter.type, contract.parameters[i], t, u);
        }
        if (!valid) {
            error(function.syntax, "E0901", "raw primitive differs from its compiler contract");
        }
        return;
    }
    auto void_type = builtin(mir::Builtin::Void);
    auto allocator = types.owner(O::Allocator);
    auto raw = types.pointer(void_type, true);
    auto uint = sem_.types.named("UInt");
    bool storage =
        (function.primitive >= P::StorageAllocate && function.primitive <= P::StorageWrite) ||
        function.primitive == P::StorageExtendUninit;
    bool scoped = (function.primitive >= P::ReadSpan && function.primitive <= P::ReadOnly) ||
                  function.primitive == P::StorageRead || function.primitive == P::StorageWrite ||
                  (function.primitive >= P::TryReadKutu && function.primitive <= P::LockMutex);
    bool array_span = function.primitive == P::ReadSpan || function.primitive == P::WriteSpan;
    bool views = storage ||
                 (function.primitive >= P::ReadSpan && function.primitive <= P::ReadOnly) ||
                 function.primitive == P::TryShared || function.primitive == P::TryUnique ||
                 function.primitive == P::AtomicTryShared;
    bool scoped_spawn = function.primitive == P::ThreadSpawnScoped;
    bool spawning = function.primitive == P::ThreadSpawn || scoped_spawn;
    bool submit = function.primitive == P::GpuSubmit;
    bool generic =
        spawning || submit || function.primitive == P::ThreadJoin ||
        function.primitive == P::ThreadJoinScoped || storage || scoped ||
        function.primitive == P::TryKutu || function.primitive == P::TryMutex ||
        (function.primitive >= P::TryShared && function.primitive <= P::AtomicTakeUnique);
    bool valid = function.generics.size() == (scoped_spawn                       ? 3
                                              : array_span || spawning || submit ? 2
                                              : generic                          ? 1
                                                                                 : 0);
    sem::TypeId payload;
    if (generic && valid) {
        auto parameter = types.parameter(function.generics[0]);
        bool unsized = function.primitive >= P::Downgrade &&
                       function.primitive <= P::AtomicTakeUnique &&
                       function.primitive != P::AtomicTryShared;
        valid = parameter.unsized == unsized && !parameter.size && !parameter.copyable &&
                parameter.zero_valid == (function.primitive == P::StorageAllocateZeroed) &&
                !parameter.sync && parameter.send == spawning && parameter.protocols.empty() &&
                parameter.maybe_scoped == (scoped_spawn || submit || views) &&
                parameter.view_only == views &&
                bool(parameter.callable) == (scoped_spawn || submit);
        payload = parameter.type;
        if (array_span) {
            valid = valid && types.parameter(function.generics[1]).size;
        }
    }
    if (spawning && valid) {
        auto second = types.parameter(function.generics[1]);
        valid = !second.size && !second.copyable && !second.sync && second.send &&
                second.protocols.empty();
    }
    if (scoped_spawn && valid) {
        auto carried = types.parameter(function.generics[2]);
        valid = !carried.size && !carried.copyable && !carried.sync && carried.send &&
                carried.protocols.empty() && !carried.maybe_scoped;
    }
    if (submit && valid) {
        auto batch = types.parameter(function.generics[1]);
        valid = !batch.size && !batch.copyable && !batch.sync && !batch.send &&
                batch.protocols.empty() && batch.maybe_scoped && batch.view_only;
        gpu_submit_batch_ = function.generics[1];
    }
    if (!valid) {
        error(function.syntax, "E0901", "builtin primitive has an invalid generic contract");
        return;
    }
    std::vector<sem::TypeId> parameters;
    std::vector<mir::Convention> conventions;
    auto result = void_type;
    auto add = [&](sem::TypeId type, mir::Convention convention = mir::Convention::Owned) {
        parameters.push_back(type);
        conventions.push_back(convention);
    };
    auto borrowing = mir::Convention::Borrowing;
    switch (function.primitive) {
    case P::SystemAllocator:
        result = allocator;
        break;
    case P::AllocatorCreate:
        add(raw);
        add(types.function({{raw, uint, uint}, raw, true}));
        add(types.function({{raw, raw, uint, uint}, void_type, true}));
        add(types.function({{raw}, void_type, true}));
        result = types.optional(allocator);
        break;
    case P::TryShared:
    case P::TryUnique:
        add(payload);
        add(allocator, borrowing);
        result = types.result(
            types.owner(function.primitive == P::TryShared ? O::Shared : O::Unique, payload),
            payload);
        break;
    case P::TryKutu:
    case P::TryMutex:
        add(payload);
        add(allocator, borrowing);
        result = types.result(
            types.owner(function.primitive == P::TryKutu ? O::Kutu : O::Mutex, payload), payload);
        break;
    case P::TryReadKutu:
    case P::TryWriteKutu:
    case P::TryLockMutex:
    case P::LockMutex: {
        auto kind = function.primitive == P::TryReadKutu    ? sem::GuardKind::KutuRead
                    : function.primitive == P::TryWriteKutu ? sem::GuardKind::KutuWrite
                                                            : sem::GuardKind::Mutex;
        add(types.owner(cfg::guard_owner(kind), payload), borrowing);
        result = types.optional(types.guard(kind, payload));
        break;
    }
    case P::AtomicTryShared:
        add(payload);
        add(allocator, borrowing);
        result = types.result(types.owner(O::AtomicShared, payload), payload);
        break;
    case P::Downgrade:
    case P::AtomicDowngrade: {
        auto shared = function.primitive == P::Downgrade ? O::Shared : O::AtomicShared;
        add(types.owner(shared, payload), borrowing);
        result = types.owner(cfg::weak_of(shared), payload);
        break;
    }
    case P::Upgrade:
    case P::AtomicUpgrade: {
        auto shared = function.primitive == P::Upgrade ? O::Shared : O::AtomicShared;
        add(types.owner(cfg::weak_of(shared), payload), borrowing);
        result = types.optional(types.owner(shared, payload));
        break;
    }
    case P::ShareUnique:
    case P::AtomicShareUnique: {
        auto shared = function.primitive == P::ShareUnique ? O::Shared : O::AtomicShared;
        add(types.owner(O::Unique, payload));
        result = types.result(types.owner(shared, payload), types.owner(O::Unique, payload));
        break;
    }
    case P::TakeUnique:
    case P::AtomicTakeUnique: {
        auto shared = function.primitive == P::TakeUnique ? O::Shared : O::AtomicShared;
        add(types.owner(shared, payload));
        result = types.result(types.owner(O::Unique, payload), types.owner(shared, payload));
        break;
    }
    case P::Trap:
        result = builtin(mir::Builtin::Never);
        add(builtin(mir::Builtin::String));
        break;
    case P::TrapBytes:
        result = builtin(mir::Builtin::Never);
        add(types.span(builtin(mir::Builtin::U8), false));
        break;
    case P::ReadSpan:
    case P::WriteSpan: {
        bool writable = function.primitive == P::WriteSpan;
        add(types.array(payload, sem::Size{0, function.generics[1]}),
            writable ? mir::Convention::Inout : borrowing);
        result = types.span(payload, writable);
        break;
    }
    case P::SplitWrite:
        add(types.span(payload, true));
        add(sem_.types.named("Int"));
        result = types.tuple({types.span(payload, true), types.span(payload, true)});
        break;
    case P::ReadOnly:
        add(types.span(payload, true));
        result = types.span(payload, false);
        break;
    case P::StorageAllocate:
    case P::StorageAllocateZeroed:
        add(sem_.types.named("Int"));
        add(allocator, borrowing);
        result = types.optional(types.owner(O::Storage, payload));
        break;
    case P::StorageCount:
    case P::StorageCapacity:
        add(types.owner(O::Storage, payload), borrowing);
        result = sem_.types.named("Int");
        break;
    case P::StorageAllocator:
        add(types.owner(O::Storage, payload), borrowing);
        result = allocator;
        break;
    case P::StorageAppend:
        add(types.owner(O::Storage, payload), mir::Convention::Inout);
        add(payload);
        result = types.result(types.tuple({}), payload);
        break;
    case P::StoragePop:
    case P::StoragePopFront:
        add(types.owner(O::Storage, payload), mir::Convention::Inout);
        result = types.optional(payload);
        break;
    case P::StorageMove:
        add(types.owner(O::Storage, payload), mir::Convention::Inout);
        add(types.owner(O::Storage, payload), mir::Convention::Inout);
        result = builtin(mir::Builtin::Bool);
        break;
    case P::StorageTruncate:
        add(types.owner(O::Storage, payload), mir::Convention::Inout);
        add(sem_.types.named("Int"));
        result = builtin(mir::Builtin::Bool);
        break;
    case P::StorageExtendUninit:
        add(types.owner(O::Storage, types.manual_storage(payload, false)), mir::Convention::Inout);
        add(sem_.types.named("Int"));
        result = builtin(mir::Builtin::Bool);
        break;
    case P::StorageAppendBytes: {
        auto byte = builtin(mir::Builtin::U8);
        add(types.owner(O::Storage, byte), mir::Convention::Inout);
        add(types.span(byte, false));
        result = builtin(mir::Builtin::Bool);
        break;
    }
    case P::StorageRead:
    case P::StorageWrite: {
        bool writable = function.primitive == P::StorageWrite;
        add(types.owner(O::Storage, payload), writable ? mir::Convention::Inout : borrowing);
        result = types.span(payload, writable);
        break;
    }
    case P::ThreadSpawn: {
        auto output = types.parameter(function.generics[1]).type;
        add(types.function({{payload}, output, false}));
        add(payload);
        add(types.named("Int"));
        result = types.result(types.owner(O::Thread, output), payload);
        break;
    }
    case P::ThreadJoin:
        add(types.owner(O::Thread, payload));
        result = payload;
        break;
    case P::ThreadSpawnScoped: {
        // The worker consumes a scoped callable; the handle pins its captured loans.
        auto output = types.parameter(function.generics[1]).type;
        auto contract = types.parameter(function.generics[0]).callable;
        valid = types.valid(contract) && types[contract].kind == sem::TypeKind::Dynamic &&
                types.dynamic(contract).call_mode == cfg::CallMode::Consuming &&
                types.dynamic(contract).callable_signature == types.function({{}, output, false});
        auto job = types.tuple({types.parameter(function.generics[2]).type, payload});
        add(types.function({{job}, output, false}));
        add(job);
        result = types.result(types.guard(sem::GuardKind::ScopedThread, output), job);
        break;
    }
    case P::ThreadJoinScoped:
        add(types.guard(sem::GuardKind::ScopedThread, payload));
        result = payload;
        break;
    case P::GpuSubmit: {
        // The worker builds the batch over the handle and consumes the encoding closure; the
        // pending submission pins the closure's captured loans.
        auto batch = types.parameter(function.generics[1]).type;
        auto contract = types.parameter(function.generics[0]).callable;
        sem::FunctionType encoder{{batch}, void_type, false};
        encoder.conventions = {mir::Convention::Inout};
        valid = types.valid(contract) && types[contract].kind == sem::TypeKind::Dynamic &&
                types.dynamic(contract).call_mode == cfg::CallMode::Consuming &&
                types.dynamic(contract).callable_signature == types.function(std::move(encoder));
        add(types.function({{payload, uint}, void_type, false}));
        add(payload);
        add(uint);
        result = types.guard(sem::GuardKind::GpuPending, types.tuple({}));
        break;
    }
    case P::GpuPendingHandle:
        add(types.guard(sem::GuardKind::GpuPending, types.tuple({})), borrowing);
        result = uint;
        break;
    case P::Raw:
    case P::None:
        break;
    case P::ArenaCreate:
        add(sem_.types.named("Int"));
        result = types.optional(types.owner(O::Arena));
        break;
    case P::ArenaAllocator:
    case P::ArenaReset:
        add(types.owner(O::Arena), borrowing);
        result = function.primitive == P::ArenaReset ? builtin(mir::Builtin::Bool) : allocator;
        break;
    }
    auto sources = scoped                   ? std::vector<cfg::BorrowSource>{0}
                   : scoped_spawn || submit ? std::vector<cfg::BorrowSource>{1}
                                            : std::vector<cfg::BorrowSource>{};
    cfg::BorrowContract contract{sources};
    if (function.primitive == P::StorageAllocate ||
        function.primitive == P::StorageAllocateZeroed) {
        contract.independent = true;
    } else if (function.primitive == P::StorageAppend) {
        contract.sources = {1};
    } else if (function.primitive == P::StoragePop || function.primitive == P::StoragePopFront ||
               function.primitive == P::TryShared || function.primitive == P::TryUnique ||
               function.primitive == P::AtomicTryShared) {
        contract.sources = {0};
    }
    valid = valid && function.parameters.size() == parameters.size() && function.result == result &&
            function.unsafe == (function.primitive == P::AllocatorCreate || submit) &&
            function.borrow_contract == contract && !function.external && !function.exported &&
            !function.owner && !function.requirement;
    for (size_t i = 0; valid && i < parameters.size(); ++i) {
        valid = function.parameters[i].type == parameters[i] &&
                function.parameters[i].convention == conventions[i] &&
                function.parameters[i].label == "_";
    }
    if (!valid) {
        error(function.syntax, "E0901",
              "builtin primitive signature differs from its compiler contract");
    }
}
} // namespace yugo::detail
