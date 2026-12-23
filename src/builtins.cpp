#include "yugo/frontend.h"
#include <array>

namespace yugo {
ModuleLoadResult builtin_module() {
    return {{{"<Yugo/builtin.yugo>", R"(
public func system_allocator() -> Allocator
public unsafe func make_allocator(
    _ context: *mut Void,
    _ allocate: unsafe (*mut Void, UInt, UInt) -> *mut Void,
    _ deallocate: unsafe (*mut Void, *mut Void, UInt, UInt) -> Void,
    _ destroy: unsafe (*mut Void) -> Void
) -> Optional<Allocator>
public func try_shared<T: ?Owned>(_ value: T, _ allocator: borrowing Allocator) -> Result<Shared<T>, T> from value
public func try_unique<T: ?Owned>(_ value: T, _ allocator: borrowing Allocator) -> Result<Unique<T>, T> from value
public func downgrade<T: ?Sized>(_ owner: borrowing Shared<T>) -> Weak<T>
public func upgrade<T: ?Sized>(_ owner: borrowing Weak<T>) -> Optional<Shared<T>>
public func share_unique<T: ?Sized>(_ owner: Unique<T>) -> Result<Shared<T>, Unique<T>>
public func take_unique<T: ?Sized>(_ owner: Shared<T>) -> Result<Unique<T>, Shared<T>>
public func atomic_try_shared<T: ?Owned>(_ value: T, _ allocator: borrowing Allocator) -> Result<AtomicShared<T>, T> from value
public func atomic_downgrade<T: ?Sized>(_ owner: borrowing AtomicShared<T>) -> AtomicWeak<T>
public func atomic_upgrade<T: ?Sized>(_ owner: borrowing AtomicWeak<T>) -> Optional<AtomicShared<T>>
public func atomic_share_unique<T: ?Sized>(_ owner: Unique<T>) -> Result<AtomicShared<T>, Unique<T>>
public func atomic_take_unique<T: ?Sized>(_ owner: AtomicShared<T>) -> Result<Unique<T>, AtomicShared<T>>
public func trap(_ message: StaticString) -> Never
public func trap_bytes(_ message: ReadSpan<u8>) -> Never
public func read_span<T: ?Owned, const N: Int>(_ values: borrowing [T; N]) -> ReadSpan<T> from values
public func write_span<T: ?Owned, const N: Int>(_ values: inout [T; N]) -> WriteSpan<T> from values
public func split_write<T: ?Owned>(_ view: WriteSpan<T>, _ index: Int) -> (WriteSpan<T>, WriteSpan<T>) from view
public func read_only<T: ?Owned>(_ view: WriteSpan<T>) -> ReadSpan<T> from view
public func storage_allocate<T: ?Owned>(_ capacity: Int, _ allocator: borrowing Allocator) -> Optional<Storage<T>> from ()
public func storage_allocate_zeroed<T: ?Owned & ZeroValid>(_ count: Int, _ allocator: borrowing Allocator) -> Optional<Storage<T>> from ()
public func storage_count<T: ?Owned>(_ storage: borrowing Storage<T>) -> Int
public func storage_capacity<T: ?Owned>(_ storage: borrowing Storage<T>) -> Int
public func storage_allocator<T: ?Owned>(_ storage: borrowing Storage<T>) -> Allocator
public func storage_append<T: ?Owned>(_ storage: inout Storage<T>, _ value: T) -> Result<(), T> from value
public func storage_pop<T: ?Owned>(_ storage: inout Storage<T>) -> Optional<T> from storage
public func storage_pop_front<T: ?Owned>(_ storage: inout Storage<T>) -> Optional<T> from storage
public func storage_move<T: ?Owned>(_ source: inout Storage<T>, _ target: inout Storage<T>) -> Bool
public func storage_truncate<T: ?Owned>(_ storage: inout Storage<T>, _ count: Int) -> Bool
public func storage_read<T: ?Owned>(_ storage: borrowing Storage<T>) -> ReadSpan<T> from storage
public func storage_write<T: ?Owned>(_ storage: inout Storage<T>) -> WriteSpan<T> from storage
public func storage_append_bytes(_ storage: inout Storage<u8>, _ bytes: ReadSpan<u8>) -> Bool
public func storage_extend_uninit<T: ?Owned>(_ storage: inout Storage<Uninit<T>>, _ count: Int) -> Bool
public func arena_create(_ capacity: Int) -> Optional<Arena>
public func arena_allocator(_ arena: borrowing Arena) -> Allocator
public func arena_reset(_ arena: borrowing Arena) -> Bool
public func try_kutu<T>(_ value: T, _ allocator: borrowing Allocator) -> Result<Kutu<T>, T>
public func try_mutex<T>(_ value: T, _ allocator: borrowing Allocator) -> Result<Mutex<T>, T>
public func try_read_kutu<T>(_ value: borrowing Kutu<T>) -> Optional<KutuReadGuard<T>> from value
public func try_write_kutu<T>(_ value: borrowing Kutu<T>) -> Optional<KutuWriteGuard<T>> from value
public func try_lock_mutex<T>(_ value: borrowing Mutex<T>) -> Optional<MutexGuard<T>> from value
public func lock_mutex<T>(_ value: borrowing Mutex<T>) -> Optional<MutexGuard<T>> from value
public func thread_spawn<T: Send, R: Send>(_ worker: (T) -> R, _ value: T, _ stack_size: Int = 0) -> Result<Thread<R>, T>
public func thread_join<R>(_ thread: Thread<R>) -> R
public func thread_spawn_scoped<F: ?Owned & CallOnce<() -> R> & Send, R: Send, C: Send>(_ worker: ((C, F)) -> R, _ value: (C, F)) -> Result<ScopedThread<R>, (C, F)> from value
public func thread_join_scoped<R>(_ thread: ScopedThread<R>) -> R
public unsafe func gpu_submit<F: ?Owned & CallOnce<(inout B) -> Void>, B: ?Owned>(_ worker: (F, UInt) -> Void, _ value: F, _ queue: UInt) -> GpuPending from value
public func gpu_pending_handle(_ pending: borrowing GpuPending) -> UInt
)"
#define YUGO_RAW(op, name, decl, ...) decl "\n"
#include "yugo/raw.def"
#undef YUGO_RAW
            }},
            {}};
}
void register_primitives(Compilation& compilation, std::span<const NodeId> declarations) {
    using P = sem::Primitive;
    static constexpr std::array registry{
        std::pair{"system_allocator", P::SystemAllocator},
        std::pair{"make_allocator", P::AllocatorCreate},
        std::pair{"try_shared", P::TryShared},
        std::pair{"try_unique", P::TryUnique},
        std::pair{"downgrade", P::Downgrade},
        std::pair{"upgrade", P::Upgrade},
        std::pair{"share_unique", P::ShareUnique},
        std::pair{"take_unique", P::TakeUnique},
        std::pair{"atomic_try_shared", P::AtomicTryShared},
        std::pair{"atomic_downgrade", P::AtomicDowngrade},
        std::pair{"atomic_upgrade", P::AtomicUpgrade},
        std::pair{"atomic_share_unique", P::AtomicShareUnique},
        std::pair{"atomic_take_unique", P::AtomicTakeUnique},
        std::pair{"trap", P::Trap},
        std::pair{"trap_bytes", P::TrapBytes},
        std::pair{"read_span", P::ReadSpan},
        std::pair{"write_span", P::WriteSpan},
        std::pair{"split_write", P::SplitWrite},
        std::pair{"read_only", P::ReadOnly},
        std::pair{"storage_allocate", P::StorageAllocate},
        std::pair{"storage_allocate_zeroed", P::StorageAllocateZeroed},
        std::pair{"storage_count", P::StorageCount},
        std::pair{"storage_capacity", P::StorageCapacity},
        std::pair{"storage_allocator", P::StorageAllocator},
        std::pair{"storage_append", P::StorageAppend},
        std::pair{"storage_pop", P::StoragePop},
        std::pair{"storage_pop_front", P::StoragePopFront},
        std::pair{"storage_move", P::StorageMove},
        std::pair{"storage_truncate", P::StorageTruncate},
        std::pair{"storage_read", P::StorageRead},
        std::pair{"storage_write", P::StorageWrite},
        std::pair{"storage_append_bytes", P::StorageAppendBytes},
        std::pair{"storage_extend_uninit", P::StorageExtendUninit},
        std::pair{"arena_create", P::ArenaCreate},
        std::pair{"arena_allocator", P::ArenaAllocator},
        std::pair{"arena_reset", P::ArenaReset},
        std::pair{"try_kutu", P::TryKutu},
        std::pair{"try_mutex", P::TryMutex},
        std::pair{"try_read_kutu", P::TryReadKutu},
        std::pair{"try_write_kutu", P::TryWriteKutu},
        std::pair{"try_lock_mutex", P::TryLockMutex},
        std::pair{"lock_mutex", P::LockMutex},
        std::pair{"thread_spawn", P::ThreadSpawn},
        std::pair{"thread_join", P::ThreadJoin},
        std::pair{"thread_spawn_scoped", P::ThreadSpawnScoped},
        std::pair{"thread_join_scoped", P::ThreadJoinScoped},
        std::pair{"gpu_submit", P::GpuSubmit},
        std::pair{"gpu_pending_handle", P::GpuPendingHandle}};
    static constexpr std::array raw_registry{
#define YUGO_RAW(op, name, ...) std::pair{name, cfg::RawOp::op},
#include "yugo/raw.def"
#undef YUGO_RAW
    };
    if (declarations.size() != registry.size() + raw_registry.size()) {
        compilation.diagnostics.error("E0901", {},
                                      "builtin module does not match the primitive registry");
        return;
    }
    for (size_t i = 0; i < raw_registry.size(); ++i) {
        auto id = declarations[registry.size() + i];
        const auto& syntax = compilation.ast[id];
        if (syntax.kind != NodeKind::Function ||
            compilation.atoms.get(syntax.name) != raw_registry[i].first || syntax.body()) {
            compilation.diagnostics.error("E0901", syntax.span,
                                          "invalid raw primitive declaration");
        } else {
            compilation.primitives[id.value] = P::Raw;
            compilation.raw_primitives[id.value] = raw_registry[i].second;
        }
    }
    for (size_t i = 0; i < registry.size(); ++i) {
        auto id = declarations[i];
        const auto& syntax = compilation.ast[id];
        if (syntax.kind != NodeKind::Function ||
            compilation.atoms.get(syntax.name) != registry[i].first || syntax.body()) {
            compilation.diagnostics.error(
                "E0901", syntax.span, "builtin declaration does not match the primitive registry");
        } else {
            compilation.primitives[id.value] = registry[i].second;
        }
    }
}
} // namespace yugo
