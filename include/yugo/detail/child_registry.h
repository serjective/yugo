#ifndef YUGO_DETAIL_CHILD_REGISTRY_H
#define YUGO_DETAIL_CHILD_REGISTRY_H
#include "yugo/system_process.h"

namespace yugo::system_detail {
// No allocation, C++ runtime, or platform types. Platform starts one detached
// worker before spawning can succeed, and supplies address-based wait/wake,
// waitpid(WNOHANG), kill, and the platform's resource-exhaustion error.
// All waitpid and kill calls hold the same lock: no signal can target a reused
// PID after this registry reaps it. Embedders must not reap these children or
// change SIGCHLD to SIG_IGN/SA_NOCLDWAIT while children are owned.
template <class Platform> class ChildRegistry {
    struct Slot {
        uint64_t generation = 0;
        int64_t pid = 0;
        int32_t state = 0; // 0 free, 1 reserved, 2 published
        int32_t error = 0;
        bool detached = false, done = false, new_process_group = false;
        YugoChildStatus status{};
    };
    Slot slots_[256]{};
    uint32_t lock_ = 0, changed_ = 0;
    bool worker_started_ = false;
    void lock() {
        while (__atomic_exchange_n(&lock_, 1, __ATOMIC_ACQUIRE)) {
            Platform::wait(&lock_, 1, -1);
        }
    }
    void unlock() {
        __atomic_store_n(&lock_, 0, __ATOMIC_RELEASE);
        Platform::wake(&lock_);
    }
    void notify() {
        __atomic_fetch_add(&changed_, 1, __ATOMIC_RELEASE);
        Platform::wake(&changed_);
    }
    Slot* find(int64_t handle) {
        if (handle < 256) {
            return nullptr;
        }
        auto& slot = slots_[static_cast<uint64_t>(handle) % 256];
        return slot.state && slot.generation == static_cast<uint64_t>(handle) / 256 ? &slot
                                                                                    : nullptr;
    }
    void refresh(Slot& slot) {
        if (slot.state != 2 || slot.done) {
            return;
        }
        auto result = Platform::reap(slot.pid, slot.status);
        if (result) {
            slot.error = result < 0 ? -result : 0;
            slot.done = true;
            slot.pid = 0;
            if (slot.detached) {
                slot.state = 0;
            }
            notify();
        }
    }
    static void worker(void* context) {
        auto& self = *static_cast<ChildRegistry*>(context);
        for (;;) {
            self.lock();
            bool pending = false;
            for (auto& slot : self.slots_) {
                self.refresh(slot);
                pending |= slot.state == 2 && !slot.done;
            }
            auto observed = __atomic_load_n(&self.changed_, __ATOMIC_ACQUIRE);
            self.unlock();
            Platform::wait(&self.changed_, observed, pending ? 10000000 : -1);
        }
    }

  public:
    int64_t reserve() {
        lock();
        if (!worker_started_) {
            auto error = Platform::start(worker, this);
            if (error) {
                unlock();
                return -error;
            }
            worker_started_ = true;
        }
        for (unsigned i = 0; i < 256; ++i) {
            auto& slot = slots_[i];
            if (!slot.state && slot.generation < static_cast<uint64_t>(INT64_MAX) / 256) {
                auto generation = slot.generation + 1;
                slot = {};
                slot.generation = generation;
                slot.state = 1;
                unlock();
                return static_cast<int64_t>(generation * 256 + i);
            }
        }
        unlock();
        return -Platform::exhausted();
    }
    // The caller exclusively owns a reserved handle until publish/cancel.
    void publish(int64_t handle, int64_t pid, bool new_process_group = false) {
        lock();
        auto slot = find(handle);
        if (slot && slot->state == 1) {
            slot->pid = pid;
            slot->new_process_group = new_process_group;
            slot->state = 2;
            notify();
        }
        unlock();
    }
    void cancel(int64_t handle) {
        lock();
        auto slot = find(handle);
        if (slot && slot->state == 1) {
            slot->state = 0;
        }
        unlock();
    }
    int32_t wait(int64_t handle, bool blocking, YugoChildStatus& output) {
        for (;;) {
            lock();
            auto slot = find(handle);
            if (!slot || slot->state != 2 || slot->detached) {
                unlock();
                return -9;
            }
            refresh(*slot);
            if (slot->done) {
                auto result = slot->error ? -slot->error : 1;
                if (result == 1) {
                    output = slot->status;
                }
                unlock();
                return result;
            }
            auto observed = __atomic_load_n(&changed_, __ATOMIC_ACQUIRE);
            unlock();
            if (!blocking) {
                return 0;
            }
            Platform::wait(&changed_, observed, -1);
        }
    }
    int32_t terminate(int64_t handle, bool force) {
        lock();
        auto slot = find(handle);
        if (!slot || slot->state != 2 || slot->detached) {
            unlock();
            return 9;
        }
        refresh(*slot);
        auto result = slot->done ? slot->error : Platform::kill(slot->pid, force);
        unlock();
        return result;
    }
    int32_t terminate_group(int64_t handle, bool force) {
        lock();
        auto slot = find(handle);
        if (!slot || slot->state != 2 || slot->detached) {
            unlock();
            return 9;
        }
        if (!slot->new_process_group) {
            unlock();
            return 22;
        }
        refresh(*slot);
        // Reaping and signaling share this lock. Never signal a recycled numeric PGID.
        auto result =
            slot->done ? (slot->error ? slot->error : 3) : Platform::kill(-slot->pid, force);
        unlock();
        return result;
    }
    int32_t release(int64_t handle) {
        lock();
        auto slot = find(handle);
        if (!slot || slot->state != 2 || slot->detached) {
            unlock();
            return 9;
        }
        slot->detached = true;
        if (slot->done) {
            slot->state = 0;
        } else {
            refresh(*slot);
        }
        notify();
        unlock();
        return 0;
    }
};

struct ChildRequest {
    const char* program = nullptr;
    const char* directory = nullptr;
    const char* arguments[4097]{};
    const char* environment[4097]{};
    uint32_t modes[3]{};
    bool new_process_group = false;
    bool decode(const void* request, int64_t size) {
        if (!request || size < 33 || size > 1048576 + 8228) {
            return false;
        }
        auto bytes = static_cast<const unsigned char*>(request);
        uint32_t fields[8];
        for (unsigned i = 0; i < 8; ++i) {
            auto p = bytes + i * 4;
            fields[i] = uint32_t(p[0]) | (uint32_t(p[1]) << 8) | (uint32_t(p[2]) << 16) |
                        (uint32_t(p[3]) << 24);
        }
        if ((fields[0] != 1 && fields[0] != 2) || !fields[1] || fields[1] > 4096 ||
            fields[2] > 4096 || fields[3] > 2 || fields[4] > 2 || fields[5] > 2 || fields[6] < 2 ||
            fields[6] > 4096 || fields[7] > 4096 || fields[7] == 1) {
            return false;
        }
        int64_t position = 32;
        new_process_group = false;
        if (fields[0] == 2) {
            if (size < 37 || bytes[32] > 1 || bytes[33] || bytes[34] || bytes[35]) {
                return false;
            }
            new_process_group = bytes[32] != 0;
            position = 36;
        }
        auto string = [&](uint32_t count, const char*& result) {
            if (count > size - position) {
                return false;
            }
            result = reinterpret_cast<const char*>(bytes + position);
            for (uint32_t i = 0; i < count; ++i) {
                if ((bytes[position + i] == 0) != (i + 1 == count)) {
                    return false;
                }
            }
            position += count;
            return true;
        };
        if (!string(fields[6], program) || (fields[7] && !string(fields[7], directory)) ||
            size - position > 1048576) {
            return false;
        }
        for (unsigned group = 0; group < 2; ++group) {
            auto entries = group ? environment : arguments;
            auto count = fields[group + 1];
            for (uint32_t i = 0; i < count; ++i) {
                auto start = position;
                while (position < size && bytes[position]) {
                    ++position;
                }
                if (position == size) {
                    return false;
                }
                entries[i] = reinterpret_cast<const char*>(bytes + start);
                ++position;
            }
            entries[count] = nullptr;
        }
        for (unsigned i = 0; i < 3; ++i) {
            modes[i] = fields[3 + i];
        }
        return position == size;
    }
};
}
#endif
