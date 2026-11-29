#include "yugo/runtime.h"
#include <algorithm>
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <new>
#include <thread>
#include <unordered_map>

namespace {
struct Counts {
    std::mutex mutex;
    unsigned attempts = 0, fail_at = 0, context_drops = 0;
    std::atomic<unsigned> payload_drops{0};
    bool valid = true;
    bool dirty = false;
    std::unordered_map<void*, std::pair<uint64_t, uint64_t>> allocations;
};
void* counted_allocate(void* context, uint64_t size, uint64_t alignment) {
    auto& counts = *static_cast<Counts*>(context);
    std::lock_guard lock(counts.mutex);
    if (++counts.attempts == counts.fail_at) {
        return nullptr;
    }
    void* result = nullptr;
    if (posix_memalign(&result, std::max<uint64_t>(alignment, sizeof(void*)),
                       std::max<uint64_t>(size, 1))) {
        return nullptr;
    }
    counts.allocations[result] = {size, alignment};
    if (counts.dirty) {
        std::memset(result, 67, std::max<uint64_t>(size, 1));
    }
    return result;
}
void counted_free(void* context, void* value, uint64_t size, uint64_t alignment) {
    auto& counts = *static_cast<Counts*>(context);
    std::lock_guard lock(counts.mutex);
    auto found = counts.allocations.find(value);
    counts.valid &=
        found != counts.allocations.end() && found->second == std::pair{size, alignment};
    counts.allocations.erase(value);
    std::free(value);
}
void counted_destroy(void* context) {
    auto& counts = *static_cast<Counts*>(context);
    std::lock_guard lock(counts.mutex);
    ++counts.context_drops;
    counts.valid &= counts.allocations.empty();
}
struct Payload {
    Counts* counts;
    uint64_t value;
};
void destroy_payload(void* value) {
    auto payload = static_cast<Payload*>(value);
    ++payload->counts->payload_drops;
    payload->~Payload();
}
constexpr YugoOwnerType payload_type{sizeof(Payload), alignof(Payload), destroy_payload};
constexpr YugoOwnerType aligned_type{sizeof(Payload), 64, destroy_payload};
constexpr YugoOwnerType bytes_type{67, 64, nullptr};
YugoAllocator* allocator(Counts& counts) {
    return _yugo_rt_allocator_create(&counts, counted_allocate, counted_free, counted_destroy);
}
}
TEST_CASE("weak storage keeps its allocator alive through final reclamation", "[runtime][arc]") {
    Counts counts;
    auto alloc = allocator(counts);
    REQUIRE(alloc);
    auto shared = _yugo_rt_shared_allocate(alloc, &payload_type);
    REQUIRE(shared);
    new (yugo_owner_payload(shared, alignof(Payload))) Payload{&counts, 67};
    _yugo_rt_allocator_release(alloc);
    _yugo_rt_shared_retain(shared);
    _yugo_rt_weak_retain(shared);
    _yugo_rt_shared_release(shared, &payload_type);
    CHECK(counts.payload_drops == 0);
    auto upgraded = _yugo_rt_weak_upgrade(shared);
    REQUIRE(upgraded);
    CHECK(static_cast<Payload*>(yugo_owner_payload(upgraded, alignof(Payload)))->value == 67);
    _yugo_rt_shared_release(upgraded, &payload_type);
    _yugo_rt_shared_release(shared, &payload_type);
    CHECK(counts.payload_drops == 1);
    CHECK(counts.context_drops == 0);
    CHECK(counts.allocations.size() == 1);
    CHECK(_yugo_rt_weak_upgrade(shared) == nullptr);
    _yugo_rt_weak_release(shared, &payload_type);
    CHECK(counts.context_drops == 1);
    CHECK(counts.allocations.empty());
    CHECK(counts.valid);
}
TEST_CASE("owners are one allocation that fails as a whole", "[runtime][arc]") {
    {
        Counts counts;
        counts.fail_at = 1;
        auto alloc = allocator(counts);
        REQUIRE(alloc);
        CHECK(_yugo_rt_shared_allocate(alloc, &payload_type) == nullptr);
        CHECK(counts.payload_drops == 0);
        CHECK(counts.allocations.empty());
        _yugo_rt_allocator_release(alloc);
        CHECK(counts.context_drops == 1);
        CHECK(counts.valid);
    }
    {
        for (auto type :
             {bytes_type, YugoOwnerType{67, 8, nullptr}, YugoOwnerType{67, 1, nullptr}}) {
            Counts counts;
            auto alloc = allocator(counts);
            REQUIRE(alloc);
            auto unique = _yugo_rt_unique_allocate(alloc, &type);
            REQUIRE(unique);
            CHECK(counts.attempts == 1);
            REQUIRE(counts.allocations.size() == 1);
            auto [block, geometry] = *counts.allocations.begin();
            auto offset = std::max<uint64_t>(type.alignment, 16);
            CHECK(geometry == std::pair<uint64_t, uint64_t>{offset + 67,
                                                            std::max<uint64_t>(type.alignment, 8)});
            CHECK(yugo_owner_payload(unique, type.alignment) ==
                  static_cast<unsigned char*>(block) + offset);
            _yugo_rt_unique_release(unique, &type);
            _yugo_rt_allocator_release(alloc);
            CHECK(counts.allocations.empty());
            CHECK(counts.valid);
        }
    }
    Counts counts;
    auto alloc = allocator(counts);
    REQUIRE(alloc);
    YugoOwnerType misaligned{67, 3, nullptr}, huge{UINT64_MAX, 8, nullptr};
    CHECK(_yugo_rt_unique_allocate(alloc, &misaligned) == nullptr);
    CHECK(_yugo_rt_unique_allocate(alloc, &huge) == nullptr);
    CHECK(counts.attempts == 0);
    _yugo_rt_allocator_release(alloc);
    CHECK(counts.context_drops == 1);
}
TEST_CASE("unique shared transitions convert in place unless weak handles remain",
          "[runtime][arc]") {
    Counts counts;
    auto alloc = allocator(counts);
    REQUIRE(alloc);
    auto unique = _yugo_rt_unique_allocate(alloc, &aligned_type);
    REQUIRE(unique);
    void* address = yugo_owner_payload(unique, 64);
    CHECK(reinterpret_cast<uintptr_t>(address) % 64 == 0);
    new (address) Payload{&counts, 67};
    auto attempts = counts.attempts;
    auto shared = _yugo_rt_unique_share(unique);
    REQUIRE(shared);
    CHECK(yugo_owner_payload(shared, 64) == address);
    unique = _yugo_rt_shared_take_unique(shared, &aligned_type);
    REQUIRE(unique);
    CHECK(yugo_owner_payload(unique, 64) == address);
    CHECK(counts.attempts == attempts);
    shared = _yugo_rt_unique_share(unique);
    _yugo_rt_weak_retain(shared);
    _yugo_rt_shared_retain(shared);
    CHECK(_yugo_rt_shared_take_unique(shared, &aligned_type) == nullptr);
    _yugo_rt_shared_release(shared, &aligned_type);
    counts.fail_at = counts.attempts + 1;
    CHECK(_yugo_rt_shared_take_unique(shared, &aligned_type) == nullptr);
    counts.fail_at = 0;
    auto upgraded = _yugo_rt_weak_upgrade(shared);
    REQUIRE(upgraded);
    _yugo_rt_shared_release(upgraded, &aligned_type);
    unique = _yugo_rt_shared_take_unique(shared, &aligned_type);
    REQUIRE(unique);
    CHECK(yugo_owner_payload(unique, 64) != address);
    CHECK(static_cast<Payload*>(yugo_owner_payload(unique, 64))->value == 67);
    CHECK(reinterpret_cast<uintptr_t>(yugo_owner_payload(unique, 64)) % 64 == 0);
    CHECK(counts.allocations.size() == 2);
    CHECK(_yugo_rt_weak_upgrade(shared) == nullptr);
    _yugo_rt_allocator_release(alloc);
    _yugo_rt_unique_release(unique, &aligned_type);
    CHECK(counts.payload_drops == 1);
    CHECK(counts.context_drops == 0);
    _yugo_rt_weak_release(shared, &aligned_type);
    CHECK(counts.payload_drops == 1);
    CHECK(counts.context_drops == 1);
    CHECK(counts.allocations.empty());
    CHECK(counts.valid);
}
TEST_CASE("weak upgrades racing unique conversion preserve exactly one payload owner",
          "[runtime][arc][threads][hardening]") {
    for (unsigned iteration = 0; iteration < 200; ++iteration) {
        Counts counts;
        auto alloc = allocator(counts);
        REQUIRE(alloc);
        auto shared = _yugo_rt_shared_allocate(alloc, &payload_type);
        REQUIRE(shared);
        new (yugo_owner_payload(shared, alignof(Payload))) Payload{&counts, 67};
        _yugo_rt_weak_retain(shared);
        _yugo_rt_allocator_release(alloc);
        std::atomic<bool> ready{false}, start{false}, valid{true};
        std::thread upgrade([&] {
            ready.store(true, std::memory_order_release);
            while (!start.load(std::memory_order_acquire)) {
                std::this_thread::yield();
            }
            if (auto strong = _yugo_rt_weak_upgrade(shared)) {
                valid =
                    static_cast<Payload*>(yugo_owner_payload(strong, alignof(Payload)))->value ==
                    67;
                _yugo_rt_shared_release(strong, &payload_type);
            }
        });
        while (!ready.load(std::memory_order_acquire)) {
            std::this_thread::yield();
        }
        start.store(true, std::memory_order_release);
        bool payload_valid = true;
        if (auto unique = _yugo_rt_shared_take_unique(shared, &payload_type)) {
            payload_valid =
                static_cast<Payload*>(yugo_owner_payload(unique, alignof(Payload)))->value == 67;
            _yugo_rt_unique_release(unique, &payload_type);
        } else {
            _yugo_rt_shared_release(shared, &payload_type);
        }
        upgrade.join();
        CHECK(payload_valid);
        CHECK(valid);
        CHECK(counts.payload_drops == 1);
        CHECK(counts.context_drops == 0);
        CHECK_FALSE(_yugo_rt_weak_upgrade(shared));
        _yugo_rt_weak_release(shared, &payload_type);
        CHECK(counts.context_drops == 1);
        CHECK(counts.allocations.empty());
        CHECK(counts.valid);
    }
}
TEST_CASE("concurrent weak upgrade and final release destroy the payload once",
          "[runtime][arc][threads]") {
    Counts counts;
    auto alloc = allocator(counts);
    REQUIRE(alloc);
    auto shared = _yugo_rt_shared_allocate(alloc, &payload_type);
    REQUIRE(shared);
    new (yugo_owner_payload(shared, alignof(Payload))) Payload{&counts, 67};
    _yugo_rt_weak_retain(shared);
    _yugo_rt_allocator_release(alloc);
    std::atomic<bool> valid{true};
    std::vector<std::thread> workers;
    for (unsigned worker = 0; worker < 4; ++worker) {
        workers.emplace_back([&] {
            for (unsigned i = 0; i < 10000; ++i) {
                if (auto owner = _yugo_rt_weak_upgrade(shared)) {
                    if (static_cast<Payload*>(yugo_owner_payload(owner, alignof(Payload)))->value !=
                        67) {
                        valid = false;
                    }
                    _yugo_rt_shared_release(owner, &payload_type);
                }
            }
        });
    }
    _yugo_rt_shared_release(shared, &payload_type);
    for (auto& worker : workers) {
        worker.join();
    }
    CHECK(valid);
    CHECK(counts.payload_drops == 1);
    CHECK(counts.context_drops == 0);
    _yugo_rt_weak_release(shared, &payload_type);
    CHECK(counts.context_drops == 1);
    CHECK(counts.valid);
}
TEST_CASE("storage elements start on a 16-byte boundary", "[runtime][storage]") {
    // Vector loops over a Buffer read 16-byte words; the system allocator's blocks (malloc's,
    // 16-aligned on 64-bit hosts) and the control's padding keep them aligned.
    auto system = _yugo_rt_system_allocator();
    for (uint64_t stride : {1u, 4u, 8u, 16u, 32u, 64u, 128u, 4096u}) {
        const YugoOwnerType edirne_type{stride, stride, nullptr};
        for (uint64_t capacity : {0u, 1u, 3u, 67u, 4096u}) {
            auto storage = _yugo_rt_storage_allocate(system, capacity, &edirne_type);
            REQUIRE(storage);
            CHECK(reinterpret_cast<uintptr_t>(_yugo_rt_storage_data(storage, &edirne_type)) % 16 ==
                  0);
            CHECK(static_cast<unsigned char*>(_yugo_rt_storage_data(storage, &edirne_type)) ==
                  reinterpret_cast<unsigned char*>(storage) + yugo_storage_data_offset(stride));
            _yugo_rt_storage_release(storage, &edirne_type);
        }
    }
}
#if defined(__LP64__) && (defined(__APPLE__) || defined(__linux__))
namespace {
template <class T> T field(const unsigned char* control, uint64_t offset) {
    T value;
    std::memcpy(&value, control + offset, sizeof(T));
    return value;
}
template <class T> void set_field(unsigned char* control, uint64_t offset, T value) {
    std::memcpy(control + offset, &value, sizeof(T));
}
}
TEST_CASE("system-allocator owner blocks are malloc's, as generated code assumes",
          "[runtime][arc]") {
    auto system = _yugo_rt_system_allocator();
    CHECK(system == &_yugo_rt_system_allocator_record);
    auto offset = yugo_owner_payload_offset(alignof(Payload));
    CHECK(offset == YUGO_SHARED_CONTROL_SIZE);
    auto unique = _yugo_rt_unique_allocate(system, &payload_type);
    REQUIRE(unique);
    auto control = reinterpret_cast<unsigned char*>(unique);
    CHECK(field<uint32_t>(control, YUGO_SHARED_STRONG_OFFSET) == 1);
    CHECK(field<uint32_t>(control, YUGO_SHARED_WEAK_OFFSET) == 1);
    CHECK(field<YugoAllocator*>(control, YUGO_OWNER_ALLOCATOR_OFFSET) == system);
    CHECK(reinterpret_cast<uintptr_t>(yugo_owner_payload(unique, alignof(Payload))) % 16 == 0);
    std::free(unique);
    Counts counts;
    auto block = static_cast<unsigned char*>(std::malloc(offset + sizeof(Payload)));
    REQUIRE(block);
    set_field<uint32_t>(block, YUGO_SHARED_STRONG_OFFSET, 1);
    set_field<uint32_t>(block, YUGO_SHARED_WEAK_OFFSET, 1);
    set_field<YugoAllocator*>(block, YUGO_OWNER_ALLOCATOR_OFFSET, system);
    new (block + offset) Payload{&counts, 67};
    auto shared = _yugo_rt_unique_share(reinterpret_cast<YugoUnique*>(block));
    CHECK(reinterpret_cast<unsigned char*>(shared) == block);
    CHECK(field<uint32_t>(block, YUGO_SHARED_STRONG_OFFSET) == 1);
    CHECK(field<uint32_t>(block, YUGO_SHARED_WEAK_OFFSET) == 1);
    REQUIRE(static_cast<Payload*>(yugo_owner_payload(shared, alignof(Payload)))->value == 67);
    _yugo_rt_shared_retain(shared);
    CHECK(field<uint32_t>(block, YUGO_SHARED_STRONG_OFFSET) == 2);
    _yugo_rt_shared_release(shared, &payload_type);
    CHECK(counts.payload_drops == 0);
    _yugo_rt_shared_release(shared, &payload_type);
    CHECK(counts.payload_drops == 1);
}
#endif
TEST_CASE("dynamic storage transfers only initialized elements and preserves failures",
          "[runtime][storage]") {
    Counts counts;
    auto alloc = allocator(counts);
    REQUIRE(alloc);
    counts.fail_at = counts.attempts + 1;
    CHECK(_yugo_rt_storage_allocate(alloc, 4, &payload_type) == nullptr);
    CHECK(counts.allocations.empty());
    counts.fail_at = 0;
    const YugoOwnerType prazno_type{0, 1, nullptr};
    CHECK(_yugo_rt_storage_allocate(alloc, UINT64_MAX, &prazno_type) == nullptr);
    CHECK(_yugo_rt_storage_allocate(alloc, INT64_MAX, &payload_type) == nullptr);
    auto source = _yugo_rt_storage_allocate(alloc, 2, &payload_type);
    auto target = _yugo_rt_storage_allocate(alloc, 4, &payload_type);
    REQUIRE(source);
    REQUIRE(target);
    for (auto storage : {source, target}) {
        auto found = counts.allocations.find(storage);
        REQUIRE(found != counts.allocations.end());
        CHECK(found->second.second == 16);
        CHECK(found->second.first == 32 + _yugo_rt_storage_capacity(storage) * sizeof(Payload));
        CHECK(static_cast<unsigned char*>(_yugo_rt_storage_data(storage, &payload_type)) ==
              reinterpret_cast<unsigned char*>(storage) + 32);
    }
    CHECK(counts.allocations.size() == 2);
    Payload first{&counts, 60}, second{&counts, 7}, third{&counts, 67}, output{};
    CHECK(_yugo_rt_storage_append(source, &first, &payload_type));
    CHECK(_yugo_rt_storage_append(source, &second, &payload_type));
    CHECK_FALSE(_yugo_rt_storage_append(source, &third, &payload_type));
    CHECK(counts.payload_drops == 0);
    CHECK(_yugo_rt_storage_move_all(source, target, &payload_type));
    CHECK(_yugo_rt_storage_count(source) == 0);
    CHECK(_yugo_rt_storage_count(target) == 2);
    CHECK_FALSE(_yugo_rt_storage_move_all(source, target, &payload_type));
    CHECK(_yugo_rt_storage_pop(target, &output, &payload_type));
    CHECK(output.value == 7);
    destroy_payload(&output);
    CHECK(_yugo_rt_storage_count(target) == 1);
    auto saved_allocator = _yugo_rt_storage_allocator(target);
    _yugo_rt_allocator_release(alloc);
    _yugo_rt_storage_release(source, &payload_type);
    _yugo_rt_storage_release(target, &payload_type);
    CHECK(counts.payload_drops == 2);
    CHECK(counts.context_drops == 0);
    _yugo_rt_allocator_release(saved_allocator);
    CHECK(counts.context_drops == 1);
    CHECK(counts.allocations.empty());
    CHECK(counts.valid);
}
TEST_CASE("zeroed storage initializes every live byte even with a dirty custom allocator",
          "[runtime][storage][zeroed]") {
    Counts ohrid;
    ohrid.dirty = true;
    auto vardar = allocator(ohrid);
    REQUIRE(vardar);
    for (auto edirne : {vardar, _yugo_rt_system_allocator()}) {
        for (uint64_t bursa : {0, 1, 67}) {
            for (uint64_t skopje : {1, 16, 64, 4096}) {
                const YugoOwnerType skopje_type{skopje, skopje, nullptr};
                auto nis = _yugo_rt_storage_allocate_zeroed(edirne, bursa, &skopje_type);
                REQUIRE(nis);
                CHECK(_yugo_rt_storage_count(nis) == bursa);
                CHECK(_yugo_rt_storage_capacity(nis) == bursa);
                auto tirana = static_cast<unsigned char*>(_yugo_rt_storage_data(nis, &skopje_type));
                CHECK(reinterpret_cast<uintptr_t>(tirana) % skopje == 0);
                CHECK(std::all_of(tirana, tirana + bursa * skopje,
                                  [](unsigned char bitola) { return bitola == 0; }));
                _yugo_rt_storage_release(nis, &skopje_type);
            }
        }
        const YugoOwnerType prazno_type{0, 1, nullptr};
        const YugoOwnerType bitola_type{67, 1, nullptr};
        const YugoOwnerType invalid_type{8, 3, nullptr};
        auto prazno = _yugo_rt_storage_allocate_zeroed(edirne, 67, &prazno_type);
        REQUIRE(prazno);
        CHECK(_yugo_rt_storage_count(prazno) == 67);
        _yugo_rt_storage_release(prazno, &prazno_type);
        CHECK(_yugo_rt_storage_allocate_zeroed(edirne, INT64_MAX, &bitola_type) == nullptr);
        CHECK(_yugo_rt_storage_allocate_zeroed(edirne, UINT64_MAX, &prazno_type) == nullptr);
        CHECK(_yugo_rt_storage_allocate_zeroed(edirne, 67, &invalid_type) == nullptr);
    }
    ohrid.fail_at = ohrid.attempts + 1;
    const YugoOwnerType izmir_type{8, 8, nullptr};
    CHECK(_yugo_rt_storage_allocate_zeroed(vardar, 67, &izmir_type) == nullptr);
    CHECK(ohrid.allocations.empty());
    CHECK(ohrid.valid);
    _yugo_rt_allocator_release(vardar);
    CHECK(ohrid.context_drops == 1);
}

TEST_CASE("storage descriptors preserve exact custom allocator geometry",
          "[runtime][storage][storage-layout]") {
    Counts ohrid;
    auto ankara = allocator(ohrid);
    REQUIRE(ankara);
    for (uint64_t edirne : {1, 16, 32, 64, 128, 4096}) {
        for (uint64_t nis : {uint64_t{0}, edirne}) {
            const YugoOwnerType kotor{nis, edirne, nullptr};
            // An equal descriptor can come from another separately compiled module.
            const YugoOwnerType mostar = kotor;
            for (uint64_t bursa : {0, 1, 67}) {
                auto skopje = _yugo_rt_storage_allocate(ankara, bursa, &kotor);
                REQUIRE(skopje);
                auto tirana = ohrid.allocations.at(skopje);
                auto offset = std::max<uint64_t>(32, edirne);
                CHECK(tirana.first == offset + bursa * nis);
                CHECK(tirana.second == std::max<uint64_t>(16, edirne));
                CHECK(_yugo_rt_storage_data(skopje, &mostar) ==
                      reinterpret_cast<unsigned char*>(skopje) + offset);
                CHECK(reinterpret_cast<uintptr_t>(_yugo_rt_storage_data(skopje, &mostar)) %
                          std::max<uint64_t>(16, edirne) ==
                      0);
                _yugo_rt_storage_release(skopje, &mostar);
                CHECK(ohrid.allocations.empty());
            }
        }
    }
    for (auto kotor :
         {YugoOwnerType{1, 1, nullptr}, YugoOwnerType{8, 3, nullptr}, YugoOwnerType{7, 8, nullptr},
          YugoOwnerType{8, 0, nullptr}, YugoOwnerType{UINT64_MAX, 1, nullptr}}) {
        auto attempts = ohrid.attempts;
        CHECK_FALSE(_yugo_rt_storage_allocate(ankara, INT64_MAX, &kotor));
        CHECK(ohrid.attempts == attempts);
    }
    _yugo_rt_allocator_release(ankara);
    CHECK(ohrid.valid);
    CHECK(ohrid.context_drops == 1);
}

TEST_CASE("zero-sized storage elements keep their lifetime and range",
          "[runtime][storage][storage-layout]") {
    static thread_local unsigned prazno_drops;
    prazno_drops = 0;
    const YugoOwnerType kotor{0, 1, [](void*) { ++prazno_drops; }};
    Counts ohrid;
    auto ankara = allocator(ohrid);
    REQUIRE(ankara);
    auto skopje = _yugo_rt_storage_allocate(ankara, 3, &kotor);
    REQUIRE(skopje);
    unsigned char nis = 67;
    for (unsigned edirne = 0; edirne < 3; ++edirne) {
        REQUIRE(_yugo_rt_storage_append(skopje, &nis, &kotor));
    }
    CHECK_FALSE(_yugo_rt_storage_append(skopje, &nis, &kotor));
    REQUIRE(_yugo_rt_storage_pop_front(skopje, &nis, &kotor));
    CHECK(prazno_drops == 0);
    kotor.destroy(&nis);
    REQUIRE(_yugo_rt_storage_append(skopje, &nis, &kotor));
    CHECK_FALSE(_yugo_rt_storage_truncate(skopje, -1, &kotor));
    REQUIRE(_yugo_rt_storage_truncate(skopje, 1, &kotor));
    CHECK(prazno_drops == 3);
    CHECK(_yugo_rt_storage_count(skopje) == 1);
    _yugo_rt_storage_release(skopje, &kotor);
    CHECK(prazno_drops == 4);
    auto mostar = _yugo_rt_storage_allocate_zeroed(ankara, 67, &kotor);
    REQUIRE(mostar);
    _yugo_rt_storage_release(mostar, &kotor);
    CHECK(prazno_drops == 71);
    _yugo_rt_allocator_release(ankara);
    CHECK(ohrid.valid);
    CHECK(ohrid.context_drops == 1);
}
TEST_CASE("arena reset waits for final weak reclamation and preserves alignment",
          "[runtime][arena]") {
    CHECK(_yugo_rt_arena_create(UINT64_MAX) == nullptr);
    auto arena = _yugo_rt_arena_create(4096);
    REQUIRE(arena);
    Counts counts;
    auto shared = _yugo_rt_shared_allocate(arena, &aligned_type);
    REQUIRE(shared);
    auto address = yugo_owner_payload(shared, 64);
    CHECK(reinterpret_cast<uintptr_t>(address) % 64 == 0);
    new (address) Payload{&counts, 67};
    _yugo_rt_weak_retain(shared);
    CHECK_FALSE(_yugo_rt_arena_reset(arena));
    _yugo_rt_shared_release(shared, &aligned_type);
    CHECK(counts.payload_drops == 1);
    CHECK_FALSE(_yugo_rt_arena_reset(arena));
    _yugo_rt_weak_release(shared, &aligned_type);
    CHECK(_yugo_rt_arena_reset(arena));
    auto reused = _yugo_rt_shared_allocate(arena, &aligned_type);
    REQUIRE(reused);
    CHECK(yugo_owner_payload(reused, 64) == address);
    new (address) Payload{&counts, 7};
    _yugo_rt_shared_release(reused, &aligned_type);
    CHECK(_yugo_rt_arena_reset(arena));
    _yugo_rt_allocator_release(arena);
    CHECK(counts.payload_drops == 2);
    arena = _yugo_rt_arena_create(64);
    REQUIRE(arena);
    YugoOwnerType large{4096, 8, nullptr};
    CHECK(_yugo_rt_shared_allocate(arena, &large) == nullptr);
    CHECK(_yugo_rt_arena_reset(arena));
    _yugo_rt_allocator_release(arena);
}
TEST_CASE("concurrent arena allocation and checked reset preserve live payloads",
          "[runtime][arena][threads]") {
    auto arena = _yugo_rt_arena_create(1024 * 1024);
    REQUIRE(arena);
    Counts counts;
    std::atomic<unsigned> allocations{0};
    std::atomic<bool> valid{true};
    std::vector<std::thread> workers;
    for (unsigned worker = 0; worker < 4; ++worker) {
        workers.emplace_back([&] {
            for (unsigned i = 0; i < 1000; ++i) {
                auto owner = _yugo_rt_shared_allocate(arena, &aligned_type);
                if (!owner) {
                    continue;
                }
                auto payload = new (yugo_owner_payload(owner, 64)) Payload{&counts, 67};
                ++allocations;
                if (payload->value != 67) {
                    valid = false;
                }
                _yugo_rt_shared_release(owner, &aligned_type);
            }
        });
    }
    for (unsigned i = 0; i < 10000; ++i) {
        _yugo_rt_arena_reset(arena);
    }
    for (auto& worker : workers) {
        worker.join();
    }
    CHECK(valid);
    CHECK(counts.payload_drops == allocations);
    CHECK(_yugo_rt_arena_reset(arena));
    _yugo_rt_allocator_release(arena);
}
TEST_CASE("Kutu and Mutex guards synchronize and preserve allocation failure ownership",
          "[runtime][guards]") {
    for (bool mutex : {false, true}) {
        for (unsigned fail : {0u, 1u, 2u}) {
            Counts counts;
            counts.fail_at = fail;
            auto alloc = allocator(counts);
            REQUIRE(alloc);
            if (mutex) {
                auto owner = _yugo_rt_mutex_allocate(alloc, sizeof(Payload), alignof(Payload),
                                                     destroy_payload);
                if (!fail) {
                    REQUIRE(owner);
                    new (_yugo_rt_mutex_payload(owner)) Payload{&counts, 0};
                    std::vector<std::thread> workers;
                    std::atomic<bool> locked{true};
                    for (unsigned i = 0; i < 4; ++i) {
                        workers.emplace_back([&] {
                            for (unsigned j = 0; j < 1000; ++j) {
                                if (!_yugo_rt_mutex_acquire(owner, 1)) {
                                    locked = false;
                                    return;
                                }
                                ++static_cast<Payload*>(_yugo_rt_mutex_payload(owner))->value;
                                _yugo_rt_mutex_guard_release(owner);
                            }
                        });
                    }
                    for (auto& thread : workers) {
                        thread.join();
                    }
                    CHECK(locked);
                    CHECK(static_cast<Payload*>(_yugo_rt_mutex_payload(owner))->value == 4000);
                    REQUIRE(_yugo_rt_mutex_acquire(owner, 1));
                    CHECK_FALSE(_yugo_rt_mutex_acquire(owner, 0));
                    CHECK_FALSE(_yugo_rt_mutex_acquire(owner, 1));
                    _yugo_rt_mutex_guard_release(owner);
                    _yugo_rt_allocator_release(alloc);
                    CHECK(counts.context_drops == 0);
                    _yugo_rt_mutex_release(owner);
                } else {
                    CHECK_FALSE(owner);
                    _yugo_rt_allocator_release(alloc);
                }
            } else {
                auto owner = _yugo_rt_kutu_allocate(alloc, sizeof(Payload), alignof(Payload),
                                                    destroy_payload);
                if (!fail) {
                    REQUIRE(owner);
                    new (_yugo_rt_kutu_payload(owner)) Payload{&counts, 67};
                    CHECK(_yugo_rt_kutu_read_acquire(owner));
                    CHECK(_yugo_rt_kutu_read_acquire(owner));
                    CHECK_FALSE(_yugo_rt_kutu_write_acquire(owner));
                    _yugo_rt_kutu_read_release(owner);
                    CHECK_FALSE(_yugo_rt_kutu_write_acquire(owner));
                    _yugo_rt_kutu_read_release(owner);
                    CHECK(_yugo_rt_kutu_write_acquire(owner));
                    CHECK_FALSE(_yugo_rt_kutu_read_acquire(owner));
                    _yugo_rt_kutu_write_release(owner);
                    _yugo_rt_allocator_release(alloc);
                    CHECK(counts.context_drops == 0);
                    _yugo_rt_kutu_release(owner);
                } else {
                    CHECK_FALSE(owner);
                    _yugo_rt_allocator_release(alloc);
                }
            }
            CHECK(counts.payload_drops == (fail ? 0u : 1u));
            CHECK(counts.context_drops == 1);
            CHECK(counts.allocations.empty());
            CHECK(counts.valid);
        }
    }
}

TEST_CASE("storage front draining is allocation free and moves only its live range",
          "[runtime][storage][collections]") {
    Counts belgrade;
    auto ankara = allocator(belgrade);
    auto sarajevo = _yugo_rt_storage_allocate(ankara, 3, &payload_type);
    auto skopje = _yugo_rt_storage_allocate(ankara, 3, &payload_type);
    REQUIRE(sarajevo);
    REQUIRE(skopje);
    Payload nis{&belgrade, 67};
    for (unsigned i = 0; i < 3; ++i) {
        REQUIRE(_yugo_rt_storage_append(sarajevo, &nis, &payload_type));
    }
    const auto attempts = belgrade.attempts;
    Payload izmir{};
    REQUIRE(_yugo_rt_storage_pop_front(sarajevo, &izmir, &payload_type));
    CHECK(izmir.value == 67);
    destroy_payload(&izmir);
    REQUIRE(_yugo_rt_storage_move_all(sarajevo, skopje, &payload_type));
    CHECK(_yugo_rt_storage_count(sarajevo) == 0);
    CHECK(_yugo_rt_storage_count(skopje) == 2);
    CHECK(belgrade.attempts == attempts);
    REQUIRE(_yugo_rt_storage_pop_front(skopje, &izmir, &payload_type));
    destroy_payload(&izmir);
    _yugo_rt_storage_release(sarajevo, &payload_type);
    _yugo_rt_storage_release(skopje, &payload_type);
    _yugo_rt_allocator_release(ankara);
    CHECK(belgrade.payload_drops == 3);
    CHECK(belgrade.context_drops == 1);
    CHECK(belgrade.allocations.empty());
    CHECK(belgrade.valid);
}
