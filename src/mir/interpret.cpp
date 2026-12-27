#include "interpret_asm.h"
#include "interpreter_memory.h"
#include "scheduler.h"
#include "statics.h"
#include "yugo/cfg/arm64_evaluation.h"
#include "yugo/cfg/initialization.h"
#include "yugo/cfg/matrix.h"
#include "yugo/cfg/raw.h"
#include "yugo/cfg/scalar_evaluation.h"
#include "yugo/detail/gpu_timing.h"
#include "yugo/detail/utf8.h"
#include "yugo/entropy.h"
#include "yugo/float_text.h"
#include "yugo/gpu_runtime.h"
#include "yugo/interpreter.h"
#include "yugo/runtime.h"
#include <array>
#include <bit>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <iomanip>
#include <limits>
#include <map>
#include <memory>
#include <pthread.h>
#include <sstream>
#include <stdexcept>
#include <unordered_set>

namespace yugo::mir {
namespace interpreter_detail {
// shared_ptr owns interpreter bookkeeping only. These explicit counts determine
// language lifetime, including expiration while stale VM temporaries still exist.
struct RawAllocation {
    Value pointer;
    uint64_t size = 0, alignment = 1;
};
struct OwnerControl {
    Value context;
    FunctionId allocate_callback, deallocate_callback, destroy_callback;
    std::vector<RawAllocation> raw_allocations;
    Address raw_backing;
    uint64_t strong = 1, weak = 1;
    uint64_t capacity = 0, element_count = 0, storage_begin = 0;
    Address storage_backing;
    bool owns_storage_backing = false;
    int64_t borrows = 0;
    bool immortal = false;
    bool arena = false;
    uint64_t cursor = 0, live_allocations = 0, allocations = 0;
    std::shared_ptr<void> arena_memory;
    std::shared_ptr<Value> payload;
    std::shared_ptr<OwnerControl> allocator;
    uint32_t thread = 0, holder = 0;
    uint64_t gpu_batch = 0;
    std::array<TraceFrame, 4> origin{};
    uint8_t origin_count = 0;
    TypeId type;
};
struct ActiveFrame {
    FunctionId function;
    const Function* body = nullptr;
    std::vector<Address>* locals = nullptr;
    std::vector<bool>* live = nullptr;
    const Activation* activation = nullptr;
    uint32_t block = 1;
    SourceSpan span;
    ScopeId scope = {};
    uint32_t statement = 0, instruction = 0;
    bool terminator = false;
    bool returned = false;
    std::vector<LocalEnd> ended = {};
};
struct Trap {
    SourceSpan span;
    std::string message;
    std::vector<TraceFrame> backtrace = {}, history = {};
    bool limit = false;
};
// A future is pinned at its first poll; generators may move between resumes.
// Raw pointers into moved generators cannot be diagnosed here.
struct Activation {
    FunctionId function;
    std::vector<Address> locals;
    std::vector<bool> live;
    std::vector<Address> owned;
    uint32_t suspended = 1;
    enum class State : uint8_t { Suspended, Running, Completed } state = State::Suspended;
    bool started = false;
    const void* root = nullptr;
    std::vector<size_t> path;
    uint64_t region = 0, offset = 0;
    Value context;
    Value input;
    Value yielded;
    cfg::StepCase produced = cfg::StepCase::Pending;
};
class RaceDetector final : public AccessWatch {
    struct Shadow {
        uint32_t writer = 0;
        uint32_t readers[2] = {0, 0};
        uint32_t atomics[2] = {0, 0};
    };
    std::unordered_map<uint64_t, std::vector<Shadow>> shadows_;
    std::unordered_set<uint64_t> group_regions_;
    uint64_t grid_[3] = {1, 1, 1};
    static inline thread_local uint32_t thread_ = 0;
    static uint32_t other(const uint32_t (&first)[2], uint32_t self) {
        return first[0] && first[0] != self   ? first[0]
               : first[1] && first[1] != self ? first[1]
                                              : 0;
    }
    static void note(uint32_t (&first)[2], uint32_t self) {
        if (!first[0]) {
            first[0] = self;
        } else if (first[0] != self && !first[1]) {
            first[1] = self;
        }
    }

  public:
    // 1 + the running simulated GPU thread's global index; 0 on host threads.
    static uint32_t thread() {
        return thread_;
    }
    struct Running {
        uint32_t saved;
        explicit Running(uint64_t global) : saved(thread_) {
            thread_ = static_cast<uint32_t>(global + 1);
        }
        ~Running() {
            thread_ = saved;
        }
    };
    void begin(const int64_t grid[3]) {
        shadows_.clear();
        for (size_t i = 0; i < 3; ++i) {
            grid_[i] = grid[i] > 0 ? static_cast<uint64_t>(grid[i]) : 1;
        }
    }
    void end() {
        shadows_.clear();
        group_regions_.clear();
    }
    void group_memory(uint64_t region) {
        group_regions_.insert(region);
    }
    void barrier(uint64_t region) {
        shadows_.erase(region);
    }
    std::string position(uint32_t thread) const {
        uint64_t index = thread - 1;
        return "(" + std::to_string(index % grid_[0]) + ", " +
               std::to_string(index / grid_[0] % grid_[1]) + ", " +
               std::to_string(index / (grid_[0] * grid_[1])) + ")";
    }
    void access(uint64_t region, uint64_t offset, uint64_t size, Access access) override {
        auto self = thread_;
        if (!self) {
            return;
        }
        auto& shadow = shadows_[region];
        if (shadow.size() < offset + size) {
            shadow.resize(offset + size);
        }
        for (uint64_t b = offset; b < offset + size; ++b) {
            auto& s = shadow[b];
            uint32_t conflict = 0;
            const char* what = "";
            if (s.writer && s.writer != self) {
                conflict = s.writer, what = "wrote";
            } else if (access != Access::Read && (conflict = other(s.readers, self))) {
                what = "read";
            } else if (access != Access::Atomic && (conflict = other(s.atomics, self))) {
                what = "updated";
            }
            if (conflict) {
                bool group = group_regions_.contains(region);
                throw MemoryError{std::string("data race on ") +
                                  (group ? "group memory" : "GPU buffer memory") +
                                  " with GPU thread " + position(conflict) + ", which " + what +
                                  (group ? " it since the last barrier" : " it in this dispatch")};
            }
            if (access == Access::Read) {
                note(s.readers, self);
            } else if (access == Access::Write) {
                s.writer = self;
            } else {
                note(s.atomics, self);
            }
        }
    }
};
using cfg::scalar_mask;
using cfg::scalar_signed_value;
class Interpreter {
    const Module& module_;
    uint64_t steps_, budget_;
    ExecutionObserver* observer_ = nullptr;
    uint32_t history_ = 0;
    SystemHost* system_ = nullptr;
    std::optional<std::vector<std::string>> arguments_, environment_;
    std::optional<int32_t> exit_code_;
    std::string failure_code_;
    std::optional<uint64_t> seed_;
    bool verified_ = false;
    Memory memory_;
    std::vector<Address> globals_;
    std::vector<bool> global_ready_;
    struct StringLiteral {
        Address address;
        std::string text;
    };
    std::unordered_map<const Instruction*, StringLiteral> string_literals_;
    std::unordered_map<uint32_t, Address> blob_literals_;
    // Static evaluation may publish only the global whose initializer is running.
    struct StaticRun {
        uint32_t global = 0, stop = 0;
        const Function* initializer = nullptr;
        bool published = false;
        bool halted = false;
        StaticStop kind = StaticStop::SideEffect;
        SourceSpan span;
        std::string reason;
        std::vector<TraceFrame> backtrace;
    };
    struct StaticStopped {
        StaticStop kind;
        SourceSpan span;
        std::string reason;
        std::vector<TraceFrame> backtrace;
    };
    enum class GlobalState : uint8_t { Pending, Folded, Runtime };
    StaticRun* static_ = nullptr;
    std::optional<RuntimeFeatures> features_;
    std::vector<GlobalState> static_states_;
    FunctionId static_initializer_;
    std::vector<Address> static_literals_;
    std::vector<Address> static_locals_, static_owned_;
    std::vector<bool> static_live_;
    // Cooperative threads. Record zero is the entry thread. Only the scheduler's
    // baton holder executes, so these tables need no further synchronization.
    struct ThreadRecord {
        Value result;
        TypeId output;
        bool finished = false, detached = false;
        std::vector<Scheduler::ThreadId> joiners;
        unsigned depth = 0;
        FunctionId tail_callee;
        std::vector<Value> tail_arguments;
        // Deque elements stay in place while nested calls push and pop.
        std::deque<ActiveFrame> frames;
        std::vector<TraceFrame> history;
        uint64_t recorded = 0;
        size_t last_depth = 0;
        uint64_t entered = 0;
        std::array<std::optional<Address>, 4> context;
    };
    Scheduler scheduler_;
    std::deque<ThreadRecord> threads_{ThreadRecord{}};
    uint8_t context_claimed_ = 0;
    std::optional<Trap> thread_failure_;
    std::map<std::pair<uint64_t, uint64_t>, std::deque<Scheduler::ThreadId>> waiters_;
    std::map<const OwnerControl*, std::deque<Scheduler::ThreadId>> lock_waiters_;
    // Sweep after the bookkeeping list doubles past its live entries. Counting all
    // past allocations would exhaust the budget even when the program frees them.
    template <class T>
    static bool room_for_live(std::vector<std::weak_ptr<T>>& list, size_t& sweep_at) {
        constexpr size_t limit = 65536;
        if (list.size() < sweep_at) {
            return true;
        }
        std::erase_if(list, [](const std::weak_ptr<T>& entry) { return entry.expired(); });
        sweep_at = std::min(limit, std::max<size_t>(1024, 2 * list.size()));
        return list.size() < limit;
    }
    std::vector<std::weak_ptr<OwnerControl>> owner_bookkeeping_;
    size_t owner_sweep_at_ = 1024;
    std::shared_ptr<OwnerControl> new_owner() {
        if (!room_for_live(owner_bookkeeping_, owner_sweep_at_)) {
            trap({}, "interpreter owner budget exceeded", true);
        }
        auto result = std::make_shared<OwnerControl>();
        auto thread = scheduler_.current();
        if (thread < threads_.size()) {
            const auto& frames = threads_[thread].frames;
            for (auto it = frames.rbegin();
                 it != frames.rend() && result->origin_count < result->origin.size(); ++it) {
                result->origin[result->origin_count++] = {it->function, it->span};
            }
        }
        owner_bookkeeping_.push_back(result);
        return result;
    }
    uint64_t arena_bytes_ = 0;
    std::ostringstream output_;
    void debug_break(SourceSpan) {
        if (observer_) {
            observer_->debug_break(view_);
        }
    }
    std::string scalar_text(TypeId type, const Value& value, bool quote_chars = true) const {
        std::ostringstream text;
        if (type == builtin(Builtin::Bool)) {
            text << (value.integer ? "true" : "false");
        } else if (type == builtin(Builtin::Char)) {
            char bytes[4];
            auto size = encode_utf8_scalar(value.integer, bytes);
            text << (quote_chars ? "'" : "");
            text.write(bytes, size);
            text << (quote_chars ? "'" : "");
        } else if (module_.types.floating(type)) {
            text << std::setprecision(17) << value.floating;
        } else {
            auto scalar = module_.types.numeric(type);
            if (scalar.is_signed) {
                text << scalar_signed_value(value.integer, scalar.bits);
            } else {
                text << (value.integer & scalar_mask(scalar.bits));
            }
        }
        return text.str();
    }
    uint64_t random_word() {
        if (!seed_) {
            return collection_random_word();
        }
        uint64_t z = (*seed_ += 0x9e3779b97f4a7c15u);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
        return z ^ (z >> 31);
    }
    void emit_output(const std::string& text) {
        output_ << text;
        if (observer_) {
            observer_->output(text);
        }
    }
    // Inside a simulated dispatch on a flushing GPU. Per host thread: each interpreter
    // thread has its own, and simulated GPU threads run beside program threads.
    static inline thread_local bool gpu_flush_ = false;
    bool threaded_gpu_ = false;
    RaceDetector races_;
    // Simulated batches finish during submission and pin referenced buffers. Queues
    // add no ordering here; an encoding failure executes none of the batch.
    struct GpuBatch;
    std::unordered_map<uint64_t, std::unique_ptr<GpuBatch>> gpu_batches_;
    uint64_t next_gpu_batch_ = 1, next_gpu_queue_ = 1;
    static constexpr size_t backtrace_limit = 64;
    [[noreturn]] void trap(SourceSpan span, std::string message, bool limit = false) {
        if (observer_) {
            observer_->trap(view_, message);
        }
        Trap failure{span, std::move(message), {}, {}, limit};
        auto thread = scheduler_.current();
        if (thread < threads_.size()) {
            const auto& frames = threads_[thread].frames;
            for (auto it = frames.rbegin();
                 it != frames.rend() && failure.backtrace.size() < backtrace_limit; ++it) {
                failure.backtrace.push_back({it->function, it->span});
            }
            failure.history = history(thread);
        }
        throw failure;
    }
    [[noreturn]] void stop(StaticStop kind, SourceSpan span, std::string reason) {
        StaticStopped stopped{kind, span, std::move(reason), {}};
        const auto& frames = threads_[scheduler_.current()].frames;
        for (auto it = frames.rbegin(); it != frames.rend() && stopped.backtrace.size() < 64;
             ++it) {
            stopped.backtrace.push_back({it->function, it->span});
        }
        throw stopped;
    }
    void halt(StaticStop kind, SourceSpan span, std::string reason) {
        auto& run = *static_;
        run.halted = true;
        run.kind = kind;
        run.span = span;
        run.reason = std::move(reason);
        const auto& frames = threads_[scheduler_.current()].frames;
        for (auto it = frames.rbegin(); it != frames.rend() && run.backtrace.size() < 64; ++it) {
            run.backtrace.push_back({it->function, it->span});
        }
    }
    bool static_check(const Function& fn, const Instruction& in) {
        if (static_->halted) {
            return false;
        }
        if (in.op == Op::Asm) {
            // A block may read addresses, which are fixed only at load time, and its
            // effects on memory are not tracked for static folding.
            halt(StaticStop::SideEffect, in.span,
                 "runs inline assembly, which is not evaluated at compile time");
        } else if (in.op == Op::Raw && cfg::raw_address_value(in.raw)) {
            halt(StaticStop::Value, in.span,
                 "uses an address as a number, which is fixed only when the program is loaded");
        } else if (in.op == Op::Raw &&
                   (in.raw == cfg::RawOp::VolatileLoad || in.raw == cfg::RawOp::VolatileStore ||
                    in.raw == cfg::RawOp::AtomicLoadAt || in.raw == cfg::RawOp::AtomicStoreAt)) {
            halt(StaticStop::SideEffect, in.span,
                 "accesses memory as volatile, an effect outside the program");
        } else if (auto feature = features_->of(fn, in)) {
            halt(StaticStop::SideEffect, in.span,
                 (in.op == Op::Print ? "prints, which uses " : "uses ") +
                     std::string(runtime_feature_explanation(*feature)));
        }
        return !static_->halted;
    }
    std::vector<TraceFrame> history(uint32_t thread) const {
        std::vector<TraceFrame> result;
        if (thread >= threads_.size()) {
            return result;
        }
        const auto& record = threads_[thread];
        auto count = std::min<uint64_t>(record.recorded, record.history.size());
        for (uint64_t i = record.recorded - count; i < record.recorded; ++i) {
            result.push_back(record.history[i % record.history.size()]);
        }
        return result;
    }
    static void end_local(ActiveFrame& frame, const Function& fn, LocalId local, SourceSpan span,
                          bool dropped) {
        if (frame.ended.size() < fn.locals.size()) {
            frame.ended.resize(fn.locals.size());
        }
        frame.ended[local.value] = {span, dropped};
    }
    static constexpr uint64_t system_byte_limit = 16 << 20;
    std::string read_bytes(const Value& pointer, uint64_t count) {
        std::string bytes;
        auto element = builtin(Builtin::U8);
        for (uint64_t i = 0; i < count; ++i) {
            bytes += static_cast<char>(
                memory_
                    .read(memory_.offset(pointer.address, element, static_cast<int64_t>(i)),
                          element)
                    .integer);
        }
        return bytes;
    }
    void write_bytes(const Value& pointer, std::string_view bytes) {
        auto element = builtin(Builtin::U8);
        for (size_t i = 0; i < bytes.size(); ++i) {
            Value byte;
            byte.integer = static_cast<uint8_t>(bytes[i]);
            memory_.write(memory_.offset(pointer.address, element, static_cast<int64_t>(i)),
                          element, byte);
        }
    }
    static Value socket_value(const YugoSocketAddress& address) {
        Value value;
        value.elements.resize(6);
        value.elements[0].integer = address.kind;
        value.elements[1].integer = address.port;
        value.elements[2].integer = address.reserved;
        value.elements[3].integer = address.scope;
        value.elements[4].integer = address.length;
        value.elements[5].elements.resize(112);
        for (size_t i = 0; i < 112; ++i) {
            value.elements[5].elements[i].integer = address.bytes[i];
        }
        return value;
    }
    static YugoSocketAddress socket_address(const Value& value) {
        YugoSocketAddress result{};
        result.kind = static_cast<uint32_t>(value.elements.at(0).integer);
        result.port = static_cast<uint16_t>(value.elements.at(1).integer);
        result.reserved = static_cast<uint16_t>(value.elements.at(2).integer);
        result.scope = static_cast<uint32_t>(value.elements.at(3).integer);
        result.length = static_cast<uint32_t>(value.elements.at(4).integer);
        for (size_t i = 0; i < 112; ++i) {
            result.bytes[i] = static_cast<uint8_t>(value.elements.at(5).elements.at(i).integer);
        }
        return result;
    }
    static Value terminal_value(const YugoTerminalSettings& settings) {
        Value value;
        value.elements.resize(11);
        uint64_t flags[]{settings.input, settings.output,      settings.control,
                         settings.local, settings.input_speed, settings.output_speed};
        for (size_t i = 0; i < 6; ++i) {
            value.elements[i].integer = flags[i];
        }
        value.elements[6].elements.resize(32);
        for (size_t i = 0; i < 32; ++i) {
            value.elements[6].elements[i].integer = settings.characters[i];
        }
        value.elements[7].integer = settings.line;
        value.elements[8].integer = settings.count;
        value.elements[9].integer = settings.platform;
        value.elements[10].integer = settings.reserved;
        return value;
    }
    static YugoTerminalSettings terminal_settings(const Value& value) {
        YugoTerminalSettings settings{};
        settings.input = value.elements.at(0).integer;
        settings.output = value.elements.at(1).integer;
        settings.control = value.elements.at(2).integer;
        settings.local = value.elements.at(3).integer;
        settings.input_speed = value.elements.at(4).integer;
        settings.output_speed = value.elements.at(5).integer;
        for (size_t i = 0; i < 32; ++i) {
            settings.characters[i] =
                static_cast<uint8_t>(value.elements.at(6).elements.at(i).integer);
        }
        settings.line = static_cast<uint32_t>(value.elements.at(7).integer);
        settings.count = static_cast<uint32_t>(value.elements.at(8).integer);
        settings.platform = static_cast<uint32_t>(value.elements.at(9).integer);
        settings.reserved = static_cast<uint32_t>(value.elements.at(10).integer);
        return settings;
    }
    Value system_result(const Function& fn, int64_t value) const {
        Value result;
        result.integer = static_cast<uint64_t>(value);
        if (module_.types.integer(fn.result)) {
            result.integer &= scalar_mask(module_.types.numeric(fn.result).bits);
        }
        return result;
    }
    TypeId pointee(const Function& fn, size_t parameter) const {
        return module_.types.pointer(fn.parameters[parameter].type).element;
    }
    const std::vector<std::string>& process_entries(bool environment) {
        auto& cache = environment ? environment_ : arguments_;
        if (!cache) {
            cache = system_->process(environment);
        }
        return *cache;
    }
    Value system_call(const Function& fn, const std::vector<Value>& arguments) {
        std::string_view call = std::string_view(fn.symbol).substr(10);
        auto integer = [&](size_t index) {
            return static_cast<int64_t>(arguments.at(index).integer);
        };
        auto narrow = [&](size_t index) {
            return static_cast<int32_t>(static_cast<uint32_t>(arguments.at(index).integer));
        };
        auto null = [&](size_t index) {
            const auto& address = arguments.at(index).address;
            return !address.root && !address.region;
        };
        constexpr int64_t invalid = 22;   // EINVAL on every supported host.
        constexpr int64_t no_memory = 12; // ENOMEM on every supported host.
        auto path = [&](size_t index) {
            std::string value;
            auto element = builtin(Builtin::U8);
            for (int64_t i = 0; i < 4096; ++i) {
                auto byte =
                    memory_.read(memory_.offset(arguments.at(index).address, element, i), element);
                if (!byte.integer) {
                    return value;
                }
                value += static_cast<char>(byte.integer);
            }
            // The host rejects this bounded unterminated path without accessing more memory.
            value += '\0';
            return value;
        };
        int64_t result = 0;
        if (call == "exit") {
            exit_code_ = narrow(0);
            scheduler_.abort();
            throw Scheduler::Abort{};
        } else if (call == "page_size") {
            result = target_page_size(module_.target);
        } else if (call == "jit_supported" || call == "jit_arena_close" || call == "jit_release" ||
                   call == "jit_synchronize") {
            result = 0;
        } else if (call.starts_with("jit_")) {
            result = system_->unsupported_error();
        } else if (call == "dylib_supported" || call == "dylib_close") {
            result = 0;
        } else if (call == "dylib_open" || call == "dylib_symbol") {
            result =
                1; // Explicitly unavailable; never run foreign initializers in the interpreter.
        } else if (call == "signals_open") {
            result = system_->signals_open(narrow(0));
        } else if (call == "signals_poll") {
            result = system_->signals_poll(integer(0));
        } else if (call == "signals_close") {
            result = system_->signals_close(integer(0));
        } else if (call == "standard_file") {
            result = system_->standard_file(narrow(0));
        } else if (call == "terminal_is") {
            result = system_->terminal_is(integer(0));
        } else if (call == "terminal_get") {
            YugoTerminalSettings settings{};
            result = null(1) ? invalid : system_->terminal_get(integer(0), settings);
            if (!result) {
                memory_.write(arguments.at(1).address, pointee(fn, 1), terminal_value(settings));
            }
        } else if (call == "terminal_set") {
            result = null(1) ? invalid
                             : system_->terminal_set(integer(0),
                                                     terminal_settings(memory_.read(
                                                         arguments.at(1).address, pointee(fn, 1))),
                                                     narrow(2));
        } else if (call == "terminal_size") {
            YugoTerminalSize size{};
            result = null(1) ? invalid : system_->terminal_size(integer(0), size);
            if (!result) {
                Value value;
                value.elements.resize(4);
                value.elements[0].integer = size.rows;
                value.elements[1].integer = size.columns;
                value.elements[2].integer = size.x_pixels;
                value.elements[3].integer = size.y_pixels;
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "reactor_open") {
            result = system_->reactor_open();
        } else if (call == "reactor_control") {
            result = system_->reactor_control(integer(0), narrow(1), integer(2), narrow(3),
                                              arguments.at(4).integer);
        } else if (call == "reactor_close") {
            result = system_->reactor_close(integer(0));
        } else if (call == "reactor_wait") {
            auto count = narrow(2);
            if (null(1) || count < 1 || count > 64 || integer(3) < 0 || integer(3) > 1000000000) {
                result = -invalid;
            } else {
                std::array<YugoReactorEvent, 64> output{};
                auto timeout = scheduler_.park_io(static_cast<uint64_t>(integer(3)));
                result = system_->reactor_wait(integer(0),
                                               std::span(output).first(static_cast<size_t>(count)),
                                               static_cast<int64_t>(timeout));
                if (result == 0) {
                    scheduler_.advance(timeout);
                }
                if (result > 0 && result <= count) {
                    auto element = pointee(fn, 1);
                    for (int64_t i = 0; i < result; ++i) {
                        const auto& event = output[static_cast<size_t>(i)];
                        Value value;
                        value.elements.resize(3);
                        value.elements[0].integer = event.token;
                        value.elements[1].integer = event.events;
                        value.elements[2].integer = static_cast<uint32_t>(event.error);
                        memory_.write(memory_.offset(arguments.at(1).address, element, i), element,
                                      value);
                    }
                }
            }
        } else if (call == "socket_pair") {
            YugoSocketPair pair{};
            result = null(1) ? invalid : system_->socket_pair(narrow(0), pair);
            if (!result) {
                Value value;
                value.elements.resize(2);
                value.elements[0].integer = static_cast<uint64_t>(pair.first);
                value.elements[1].integer = static_cast<uint64_t>(pair.second);
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "socket_buffer") {
            result = system_->socket_buffer(integer(0), narrow(1), narrow(2));
        } else if (call == "socket_open") {
            result = system_->socket_open(narrow(0), narrow(1));
        } else if (call == "socket_control") {
            if (null(3) || null(4)) {
                result = invalid;
            } else {
                auto address =
                    socket_address(memory_.read(arguments.at(3).address, pointee(fn, 3)));
                YugoSocketAddress output{};
                result = system_->socket_control(integer(0), narrow(1), narrow(2), address, output);
                if (!result) {
                    memory_.write(arguments.at(4).address, pointee(fn, 4), socket_value(output));
                }
            }
        } else if (call == "socket_accept") {
            YugoSocketAddress output{};
            result = null(1) ? -invalid : system_->socket_accept(integer(0), output);
            if (result >= 0) {
                memory_.write(arguments.at(1).address, pointee(fn, 1), socket_value(output));
            }
        } else if (call == "file_space") {
            result =
                system_detail::valid_file_space(narrow(1), integer(2), integer(3), narrow(4))
                    ? system_->file_space(integer(0), narrow(1), integer(2), integer(3), narrow(4))
                    : invalid;
            if (result < 0 || result > 4095) {
                result = invalid;
            }
        } else if (call == "file_vector" || call == "socket_send_vectored" ||
                   call == "socket_receive_vectored") {
            bool file = call == "file_vector", sending = call == "socket_send_vectored";
            bool writing = file ? narrow(1) != 0 : sending;
            size_t vi = file ? 3 : 1, ci = file ? 4 : 2;
            auto count = integer(ci);
            if (count < 0 || count > system_detail::io_slice_limit || (count && null(vi)) ||
                (!file && null(sending ? 3 : 4)) || (file && (narrow(1) < 0 || narrow(1) > 1))) {
                result = -invalid;
            } else {
                std::array<Value, 16> pointers;
                std::array<YugoIoVector, 16> vectors{};
                std::array<std::vector<uint8_t>, 16> storage;
                auto element = pointee(fn, vi);
                int64_t total = 0;
                bool valid = true;
                for (int64_t i = 0; i < count; ++i) {
                    auto item =
                        memory_.read(memory_.offset(arguments.at(vi).address, element, i), element);
                    auto length = static_cast<int64_t>(item.elements.at(1).integer);
                    pointers[i] = item.elements.at(0);
                    if (length < 0 || length > system_detail::io_byte_limit - total ||
                        (length && !pointers[i].address.root && !pointers[i].address.region)) {
                        valid = false;
                        break;
                    }
                    total += length;
                    storage[i].resize(static_cast<size_t>(length));
                    if (writing && length) {
                        auto bytes = read_bytes(pointers[i], static_cast<uint64_t>(length));
                        std::memcpy(storage[i].data(), bytes.data(), bytes.size());
                    }
                    vectors[i] = {storage[i].data(), length};
                }
                if (!valid) {
                    result = -invalid;
                } else {
                    auto view = std::span(vectors).first(static_cast<size_t>(count));
                    YugoSocketReceive output{};
                    if (file) {
                        result = system_->file_vector(integer(0), narrow(1), integer(2), view);
                    } else if (sending) {
                        auto destination =
                            socket_address(memory_.read(arguments.at(3).address, pointee(fn, 3)));
                        result = system_->socket_send_vectored(integer(0), view, destination);
                    } else {
                        result =
                            system_->socket_receive_vectored(integer(0), view, narrow(3), output);
                    }
                    if (result < -4095 || result > total ||
                        (!file && !sending && result >= 0 &&
                         !system_detail::valid_socket_receive(output, narrow(3) != 0))) {
                        result = -invalid;
                    }
                    if (result >= 0 && !writing) {
                        auto remaining = result;
                        for (int64_t i = 0; i < count; ++i) {
                            auto take = std::min(remaining, vectors[i].count);
                            if (take) {
                                write_bytes(pointers[i],
                                            {reinterpret_cast<const char*>(storage[i].data()),
                                             static_cast<size_t>(take)});
                            }
                            remaining -= take;
                        }
                        if (!file) {
                            Value value;
                            value.elements.resize(3);
                            value.elements[0] = socket_value(output.source);
                            value.elements[1].integer = static_cast<uint32_t>(output.truncated);
                            memory_.write(arguments.at(4).address, pointee(fn, 4), value);
                        }
                    }
                }
            }
        } else if (call == "socket_send") {
            auto count = integer(2);
            if (count < 0 || static_cast<uint64_t>(count) > system_detail::socket_byte_limit ||
                (count && null(1)) || null(3)) {
                result = -invalid;
            } else {
                auto address =
                    socket_address(memory_.read(arguments.at(3).address, pointee(fn, 3)));
                auto bytes = read_bytes(arguments.at(1), static_cast<uint64_t>(count));
                result = system_->socket_send(
                    integer(0), {reinterpret_cast<const uint8_t*>(bytes.data()), bytes.size()},
                    address);
            }
        } else if (call == "socket_receive") {
            auto count = integer(2);
            if (count < 0 || static_cast<uint64_t>(count) > system_detail::socket_byte_limit ||
                (count && null(1)) || null(4)) {
                result = -invalid;
            } else {
                std::vector<uint8_t> bytes(static_cast<size_t>(count));
                YugoSocketReceive output{};
                result = system_->socket_receive(integer(0), bytes, narrow(3), output);
                if (result >= 0 && static_cast<uint64_t>(result) <= bytes.size()) {
                    Value value;
                    value.elements.resize(3);
                    value.elements[0] = socket_value(output.source);
                    value.elements[1].integer = static_cast<uint32_t>(output.truncated);
                    value.elements[2].integer = static_cast<uint32_t>(output.reserved);
                    memory_.write(arguments.at(4).address, pointee(fn, 4), value);
                    if (result) {
                        write_bytes(arguments.at(1), {reinterpret_cast<const char*>(bytes.data()),
                                                      static_cast<size_t>(result)});
                    }
                }
            }
        } else if (call == "socket_wait") {
            result = system_->socket_wait(integer(0), narrow(1), integer(2));
        } else if (call == "child_spawn") {
            auto size = integer(1);
            if (size < 33 || size > 1048576 + 8228 || null(0) || null(2)) {
                result = invalid;
            } else {
                auto request = read_bytes(arguments.at(0), static_cast<uint64_t>(size));
                YugoChildSpawn output{};
                result = system_->child_spawn(
                    {reinterpret_cast<const uint8_t*>(request.data()), request.size()}, output);
                if (!result) {
                    Value value;
                    value.elements.resize(4);
                    value.elements[0].integer = static_cast<uint64_t>(output.handle);
                    value.elements[1].integer = static_cast<uint64_t>(output.input);
                    value.elements[2].integer = static_cast<uint64_t>(output.output);
                    value.elements[3].integer = static_cast<uint64_t>(output.error);
                    memory_.write(arguments.at(2).address, pointee(fn, 2), value);
                }
            }
        } else if (call == "child_wait") {
            YugoChildStatus output{};
            result = null(2) ? -invalid : system_->child_wait(integer(0), narrow(1), output);
            if (result == 1) {
                Value value;
                value.elements.resize(4);
                value.elements[0].integer = static_cast<uint32_t>(output.kind);
                value.elements[1].integer = static_cast<uint32_t>(output.code);
                value.elements[2].integer = static_cast<uint32_t>(output.core_dumped);
                memory_.write(arguments.at(2).address, pointee(fn, 2), value);
            }
        } else if (call == "child_terminate") {
            result = system_->child_terminate(integer(0), narrow(1));
        } else if (call == "resource_limit") {
            if (null(2) || narrow(0) < 0 || narrow(0) > 4 || narrow(1) < 0 || narrow(1) > 1) {
                result = invalid;
            } else if (narrow(1)) {
                result = system_->unsupported_error();
            } else {
                YugoResourceLimits output{};
                result = system_->resource_limit(narrow(0), output);
                if (result < 0 || result > 4095 ||
                    (!result && !system_detail::valid_resource_limits(output))) {
                    result = invalid;
                }
                if (!result) {
                    Value value;
                    value.elements.resize(4);
                    value.elements[0].integer = output.soft;
                    value.elements[1].integer = output.hard;
                    value.elements[2].integer = static_cast<uint32_t>(output.soft_unlimited);
                    value.elements[3].integer = static_cast<uint32_t>(output.hard_unlimited);
                    memory_.write(arguments.at(2).address, pointee(fn, 2), value);
                }
            }
        } else if (call == "child_terminate_group") {
            result = system_->child_terminate_group(integer(0), narrow(1));
        } else if (call == "child_release") {
            result = system_->child_release(integer(0));
        } else if (call == "pipe_nonblocking") {
            result = system_->pipe_nonblocking(integer(0));
        } else if (call == "child_poll") {
            result = system_->child_poll(integer(0), integer(1), integer(2), integer(3));
        } else if (call == "fork_single_threaded" || call == "shared_memory" ||
                   call == "socket_send_descriptor" || call == "socket_receive_descriptor") {
            result = -system_->unsupported_error();
        } else if (call == "pipe" || call == "file_map" || call == "mapping_flush" ||
                   call == "map_advise" || call == "remap") {
            result = system_->unsupported_error();
        } else if (call == "map") {
            auto size = arguments.at(0).integer;
            if (!size || size > system_byte_limit * 4) {
                result = invalid;
            } else {
                Value pointer;
                pointer.address = memory_.allocate(size, 16384);
                if (!pointer.address.region) {
                    result = no_memory;
                } else {
                    memory_.fill(pointer.address, 0, size);
                    memory_.write(arguments.at(2).address, pointee(fn, 2), pointer);
                }
            }
        } else if (call == "protect") {
            result = null(0) ? invalid : 0; // Protection is not modelled.
        } else if (call == "map_reset") {
            auto page = target_page_size(module_.target);
            auto size = arguments.at(1).integer;
            if (null(0) || !size || size > system_byte_limit * 4 || size % page || narrow(2) < 0 ||
                narrow(2) > 2) {
                result = invalid;
            } else {
                memory_.fill(arguments.at(0).address, 0, size);
            }
        } else if (call == "unmap") {
            try {
                memory_.deallocate(arguments.at(0).address, arguments.at(1).integer, 16384);
            } catch (const MemoryError&) {
                result = invalid;
            }
        } else if (call == "open" || call == "open_options") {
            auto name = path(0);
            result = call == "open_options"
                         ? system_->open_options(name, narrow(1), narrow(2), narrow(3), narrow(4))
                         : system_->open(name, narrow(1));
        } else if (call == "open_at") {
            result =
                system_->open_at(integer(0), path(1), narrow(2), narrow(3), narrow(4), narrow(5));
        } else if (call == "entry_open" || call == "directory_open_entry") {
            result = system_->entry_open(integer(0), path(1), call == "directory_open_entry");
        } else if (call == "entry_permissions") {
            result = system_->entry_permissions(integer(0), narrow(1));
        } else if (call == "entry_times") {
            result =
                system_->entry_times(integer(0), integer(1), integer(2), integer(3), integer(4));
        } else if (call == "directory_position") {
            uint64_t cookie = 0;
            result = null(1) ? invalid : system_->directory_position(integer(0), cookie);
            if (!result) {
                Value value;
                value.integer = cookie;
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "directory_seek") {
            result = system_->directory_seek(integer(0), arguments.at(1).integer);
        } else if (call == "filesystem_info") {
            YugoFilesystemInfo info{};
            result = null(1) ? invalid : system_->filesystem_info(integer(0), info);
            if (!result) {
                Value value;
                value.elements.resize(7);
                value.elements[0].integer = info.block_size;
                value.elements[1].integer = info.blocks;
                value.elements[2].integer = info.blocks_free;
                value.elements[3].integer = info.blocks_available;
                value.elements[4].integer = info.files;
                value.elements[5].integer = info.files_free;
                value.elements[6].integer = info.name_max;
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "directory_open") {
            result = system_->directory_open(integer(0), path(1));
        } else if (call == "directory_entries") {
            result = system_->directory_entries(integer(0));
        } else if (call == "directory_close") {
            result = system_->directory_close(integer(0));
        } else if (call == "directory_next") {
            YugoDirectoryEntry entry{};
            result = system_->directory_next(integer(0), entry);
            if (result == 1) {
                Value value;
                value.elements.resize(3);
                value.elements[0].elements.resize(256);
                for (size_t i = 0; i < 256; ++i) {
                    value.elements[0].elements[i].integer = entry.name[i];
                }
                value.elements[1].integer = static_cast<uint32_t>(entry.count);
                value.elements[2].integer = static_cast<uint32_t>(entry.kind);
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "path_info") {
            YugoPathInfo info{};
            result = system_->path_info(integer(0), path(1), narrow(2), info);
            if (!result) {
                Value value;
                value.elements.resize(6);
                value.elements[0].integer = static_cast<uint64_t>(info.size);
                value.elements[1].integer = static_cast<uint64_t>(info.modified_seconds);
                value.elements[2].integer = static_cast<uint32_t>(info.modified_nanoseconds);
                value.elements[3].integer = static_cast<uint32_t>(info.kind);
                value.elements[4].integer = static_cast<uint32_t>(info.permissions);
                memory_.write(arguments.at(3).address, pointee(fn, 3), value);
            }
        } else if (call == "mkdir") {
            result = system_->mkdir(integer(0), path(1), narrow(2));
        } else if (call == "remove") {
            result = system_->remove(integer(0), path(1), narrow(2));
        } else if (call == "rename") {
            result = system_->rename(integer(0), path(1), integer(2), path(3));
        } else if (call == "rename_exclusive") {
            result = system_->rename_exclusive(integer(0), path(1), integer(2), path(3));
        } else if (call == "symlink") {
            result = system_->symlink(path(0), integer(1), path(2));
        } else if (call == "chmod") {
            result = system_->chmod(integer(0), path(1), narrow(2));
        } else if (call == "chdir") {
            result = system_->chdir(path(0));
        } else if (call == "readlink" || call == "cwd") {
            auto output = call == "cwd" ? 0u : 2u;
            auto capacity = integer(output + 1);
            if (capacity <= 0 || static_cast<uint64_t>(capacity) > system_byte_limit) {
                result = -invalid;
            } else {
                std::vector<uint8_t> bytes(static_cast<size_t>(capacity));
                result = call == "cwd" ? system_->cwd(bytes)
                                       : system_->readlink(integer(0), path(1), bytes);
                if (result >= 0 && static_cast<uint64_t>(result) <= bytes.size()) {
                    auto count = static_cast<size_t>(result);
                    if (call == "cwd" && count < bytes.size()) {
                        bytes[count++] = 0;
                    }
                    write_bytes(
                        arguments.at(output),
                        std::string_view(reinterpret_cast<const char*>(bytes.data()), count));
                }
            }
        } else if (call == "resize") {
            result = system_->resize(integer(0), integer(1));
        } else if (call == "close") {
            result = system_->close(integer(0));
        } else if (call == "read" || call == "read_at") {
            auto count = integer(2);
            if (count < 0 || static_cast<uint64_t>(count) > system_byte_limit) {
                result = -invalid;
            } else {
                std::vector<uint8_t> buffer(static_cast<size_t>(count));
                result = call == "read_at" ? system_->read_at(integer(0), buffer, integer(3))
                                           : system_->read(integer(0), buffer);
                if (result > 0) {
                    write_bytes(arguments.at(1),
                                std::string_view(
                                    reinterpret_cast<const char*>(buffer.data()),
                                    std::min<size_t>(buffer.size(), static_cast<size_t>(result))));
                }
            }
        } else if (call == "write" || call == "write_at") {
            auto count = integer(2);
            if (count < 0 || static_cast<uint64_t>(count) > system_byte_limit) {
                result = -invalid;
            } else {
                auto bytes = read_bytes(arguments.at(1), static_cast<uint64_t>(count));
                if (call == "write" && (integer(0) == 1 || integer(0) == 2)) {
                    emit_output(bytes);
                    result = count;
                } else {
                    auto source =
                        std::span(reinterpret_cast<const uint8_t*>(bytes.data()), bytes.size());
                    result = call == "write_at" ? system_->write_at(integer(0), source, integer(3))
                                                : system_->write(integer(0), source);
                }
            }
        } else if (call == "seek") {
            result = system_->seek(integer(0), integer(1), narrow(2));
        } else if (call == "descriptor_duplicate") {
            result = system_->descriptor_duplicate(integer(0));
        } else if (call == "file_lock") {
            result = system_->file_lock(integer(0), narrow(1), narrow(2));
        } else if (call == "file_permissions") {
            result = system_->file_permissions(integer(0), narrow(1));
        } else if (call == "file_times") {
            result =
                system_->file_times(integer(0), integer(1), integer(2), integer(3), integer(4));
        } else if (call == "file_metadata" || call == "entry_metadata") {
            YugoFileMetadata info{};
            auto output = call == "file_metadata" ? 1u : 2u;
            if (null(output)) {
                result = invalid;
            } else if (call == "file_metadata") {
                result = system_->file_metadata(integer(0), info);
            } else {
                result = system_->entry_metadata(integer(0), path(1), info);
            }
            if (!result) {
                Value value;
                value.elements.resize(13);
                value.elements[0].integer = static_cast<uint64_t>(info.device);
                value.elements[1].integer = static_cast<uint64_t>(info.inode);
                value.elements[2].integer = static_cast<uint64_t>(info.size);
                value.elements[3].integer = static_cast<uint64_t>(info.allocated_bytes);
                value.elements[4].integer = static_cast<uint64_t>(info.links);
                value.elements[5].integer = static_cast<uint64_t>(info.accessed_seconds);
                value.elements[6].integer = static_cast<uint64_t>(info.accessed_nanoseconds);
                value.elements[7].integer = static_cast<uint64_t>(info.modified_seconds);
                value.elements[8].integer = static_cast<uint64_t>(info.modified_nanoseconds);
                value.elements[9].integer = static_cast<uint64_t>(info.changed_seconds);
                value.elements[10].integer = static_cast<uint64_t>(info.changed_nanoseconds);
                value.elements[11].integer = static_cast<uint64_t>(info.permissions);
                value.elements[12].integer = static_cast<uint64_t>(info.kind);
                memory_.write(arguments.at(output).address, pointee(fn, output), value);
            }
        } else if (call == "file_info") {
            YugoFileInfo info{};
            result = system_->file_info(integer(0), info);
            if (!result) {
                Value value;
                value.elements.resize(4);
                value.elements[0].integer = static_cast<uint64_t>(info.size);
                value.elements[1].integer = static_cast<uint64_t>(info.modified_seconds);
                value.elements[2].integer = static_cast<uint32_t>(info.modified_nanoseconds);
                value.elements[3].integer = static_cast<uint32_t>(info.kind);
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "sync") {
            result = system_->sync(integer(0));
        } else if (call == "time") {
            YugoTime now{};
            result = system_->time(narrow(0), now);
            if (!result) {
                Value value;
                value.elements.resize(2);
                value.elements[0].integer = static_cast<uint64_t>(now.seconds);
                value.elements[1].integer = static_cast<uint64_t>(now.nanoseconds);
                memory_.write(arguments.at(1).address, pointee(fn, 1), value);
            }
        } else if (call == "sleep") {
            result = system_->sleep(integer(0), integer(1));
            if (!result && integer(0) >= 0 && integer(1) >= 0 &&
                integer(0) < INT64_MAX / 2000000000) {
                // Other interpreter threads run meanwhile.
                scheduler_.block(scheduler_.now() + static_cast<uint64_t>(integer(0)) * 1000000000 +
                                 static_cast<uint64_t>(integer(1)));
            }
        } else if (call == "random") {
            auto count = arguments.at(1).integer;
            if (count > system_byte_limit) {
                result = invalid;
            } else {
                std::vector<uint8_t> buffer(static_cast<size_t>(count));
                result = system_->random(buffer);
                if (!result) {
                    write_bytes(arguments.at(0),
                                std::string_view(reinterpret_cast<const char*>(buffer.data()),
                                                 buffer.size()));
                }
            }
        } else if (call == "pid") {
            result = system_->pid();
        } else if (call == "error_kind") {
            result = system_->error_kind(narrow(0));
        } else if (call == "process_count" || call == "process_bytes") {
            auto environment = narrow(0);
            if (environment != 0 && environment != 1) {
                result = -invalid;
            } else if (call == "process_count") {
                result = static_cast<int64_t>(process_entries(environment == 1).size());
            } else {
                const auto& entries = process_entries(environment == 1);
                auto index = integer(1), capacity = integer(3);
                if (index < 0 || static_cast<uint64_t>(index) >= entries.size() || capacity < 0) {
                    result = -invalid;
                } else {
                    const auto& entry = entries[static_cast<size_t>(index)];
                    result = static_cast<int64_t>(entry.size());
                    if (!null(2)) {
                        if (static_cast<uint64_t>(capacity) < entry.size()) {
                            result = -invalid;
                        } else {
                            write_bytes(arguments.at(2), entry);
                        }
                    }
                }
            }
        } else {
            trap(fn.span, "interpreter does not execute foreign functions");
        }
        if (auto divergence = system_->divergence(false); !divergence.empty()) {
            failure_code_ = "R0006";
            trap(fn.span, "replay diverged from its recording: " + divergence);
        }
        return system_result(fn, result);
    }
    // Observers must see the caller at the return point even when the call ended its statement.
    void returned_to(ActiveFrame& frame, const Instruction& in) {
        if (history_) {
            remember(frame, in.statement, in.span);
        }
        if (observer_) {
            frame.returned = true;
            observer_->step(view_);
            frame.returned = false;
        }
    }
    void remember(const ActiveFrame& frame, uint32_t statement, SourceSpan span) {
        auto& record = threads_[scheduler_.current()];
        auto depth = record.frames.size();
        if (!statement || (statement == frame.statement && depth == record.last_depth)) {
            return;
        }
        record.last_depth = depth;
        if (record.history.size() < history_) {
            record.history.resize(history_);
        }
        record.history[record.recorded++ % history_] = {frame.function, span};
    }
    struct FramePush {
        std::deque<ActiveFrame>& frames;
        ActiveFrame& frame;
        FramePush(std::deque<ActiveFrame>& stack, ActiveFrame value)
            : frames(stack), frame(stack.emplace_back(value)) {}
        ~FramePush() {
            frames.pop_back();
        }
    };
    void tick(SourceSpan span) {
        if (!steps_) {
            trap(span, "interpreter step limit exceeded", true);
        }
        --steps_;
    }
    Address place(const Function& fn, const std::vector<Address>& locals, const Place& source,
                  SourceSpan span) {
        Address result;
        TypeId type;
        if (source.base.is_global() && static_) [[unlikely]] {
            result = static_storage(source.base.value, span);
            type = module_.globals[source.base.value].type;
        } else if (source.base.is_global()) {
            const auto& global = module_.globals[source.base.value];
            if (global.external) {
                trap(span, "external C global '" + global.symbol + "' requires native execution");
            }
            if (!global_ready_[source.base.value]) {
                trap(span, "global '" + global.name + "' accessed before initialization completed");
            }
            result = globals_[source.base.value];
            type = global.type;
        } else {
            result = locals[source.base.value];
            type = fn.locals[source.base.value].type;
        }
        for (auto projection : source.projections) {
            if (projection.kind == ProjectionKind::Dereference) {
                auto pointer = memory_.read(result, type).address;
                bool raw = module_.types[type].kind == TypeKind::Pointer;
                result = raw ? memory_.raw(pointer) : pointer;
                if (raw) {
                    result.type = module_.types.pointer(type).element;
                }
                if (!result.root && !result.region) {
                    trap(span, "null pointer");
                }
                type = module_.types.pointer(type).element;
            } else if (projection.kind == ProjectionKind::SpanIndex) {
                auto descriptor = memory_.read(result, type);
                auto index = index_value(fn, locals, projection.index);
                if (index >= descriptor.integer) {
                    // Native code omits this check (Projection::in_range): a failure here is a
                    // compiler bug, reported as one, never an ordinary bounds trap.
                    trap(span, projection.in_range
                                   ? "internal: an index proven in range is out of bounds "
                                     "(index " +
                                         std::to_string(index) + ", count " +
                                         std::to_string(descriptor.integer) + ")"
                                   : "span index out of bounds");
                }
                result = descriptor.address;
                type = module_.types.span(type).element;
                if (result.region) {
                    result = memory_.offset(result, type, descriptor.span_offset + index);
                } else {
                    result.path.push_back(static_cast<size_t>(descriptor.span_offset + index));
                }
            } else if (projection.kind == ProjectionKind::GuardPayload) {
                auto owner = memory_.read(result, type).owner;
                if (!owner || !owner->payload || !owner->borrows) {
                    trap(span, "guard payload is no longer live");
                }
                type = module_.types.guard(type).element;
                result = {owner->payload, {}, 0, 0, type};
            } else if (projection.kind == ProjectionKind::OwnerPayload) {
                auto descriptor = memory_.read(result, type);
                auto owner = descriptor.owner;
                if (!owner || !owner->payload) {
                    trap(span, "owner payload is no longer live");
                }
                type = module_.types.owner(type).element;
                if (module_.types[type].kind == TypeKind::Dynamic) {
                    type = module_.witnesses[descriptor.witness.value].concrete;
                }
                result = {owner->payload, {}, 0, 0, type};
                result.witness = descriptor.witness;
            } else if (projection.kind == ProjectionKind::Payload) {
                if (memory_.read(result, type).integer != projection.field) {
                    trap(span, "invalid enum payload access");
                }
                result.path.push_back(0);
                type = module_.types.enumeration(type).variants[projection.field].payload;
            } else if (projection.kind == ProjectionKind::Field) {
                if (module_.types.record(type).union_layout ||
                    module_.types.record(type).c_layout.explicit_layout) {
                    result = memory_.raw(result);
                }
                result.path.push_back(projection.field);
                type = module_.types.record(type).fields[projection.field].type;
            } else {
                auto array = module_.types.array(type);
                auto index = index_value(fn, locals, projection.index);
                if (index >= array.count) {
                    trap(span, projection.in_range
                                   ? "internal: an index proven in range is out of bounds "
                                     "(index " +
                                         std::to_string(index) + ", count " +
                                         std::to_string(array.count) + ")"
                                   : "index out of bounds");
                }
                result.path.push_back(static_cast<size_t>(index));
                type = array.element;
            }
        }
        return result;
    }
    // Integer locals contain the low bits of the target value. Sign-extend
    // Int counts and displacements before using host-width arithmetic.
    int64_t target_int(uint64_t bits) const {
        return scalar_signed_value(bits, module_.target.layout.integers.default_bits);
    }
    uint64_t index_value(const Function& function, const std::vector<Address>& locals, LocalId id) {
        auto value = memory_.read(locals[id.value], function.locals[id.value].type).integer;
        auto scalar = module_.types.numeric(function.locals[id.value].type);
        return scalar.is_signed ? std::bit_cast<uint64_t>(scalar_signed_value(value, scalar.bits))
                                : value;
    }
    Value arithmetic(const Instruction& in, TypeId type, const Value& lhs, const Value& rhs) {
        if (gpu_flush_ && module_.types.floating(type)) {
            switch (cfg::float_format_of(module_.types, type)) {
            case cfg::FloatFormat::Binary32:
                return gpu_arithmetic(in, type, lhs, rhs);
            case cfg::FloatFormat::BFloat16: {
                auto result = gpu_arithmetic(in, builtin(Builtin::F32), lhs, rhs);
                if (in.binary < Binary::Equal || in.binary > Binary::GreaterEqual) {
                    result.floating = gpu_narrow16(result.floating, cfg::FloatFormat::BFloat16);
                }
                return result;
            }
            case cfg::FloatFormat::Binary16: {
                // Native half arithmetic is IEEE without flushing; NaN results are canonical.
                auto result = cfg::evaluate_scalar_binary(
                    module_.types, in, type, lhs, rhs,
                    [&](SourceSpan span, const char* message) { trap(span, message); });
                if ((in.binary < Binary::Equal || in.binary > Binary::GreaterEqual) &&
                    std::isnan(result.floating)) {
                    result.floating = gpu_narrow16(result.floating, cfg::FloatFormat::Binary16);
                }
                return result;
            }
            case cfg::FloatFormat::Binary64:
                break;
            }
        }
        return cfg::evaluate_scalar_binary(
            module_.types, in, type, lhs, rhs,
            [&](SourceSpan span, const char* message) { trap(span, message); });
    }
    // The GPU's conversions into the 16-bit formats: rounded to nearest even without flushing; a
    // NaN becomes 0x7e00 (f16) or 0x7fff with its sign (bf16), as measured on Apple GPUs.
    static double gpu_narrow16(double value, cfg::FloatFormat format) {
        if (!std::isnan(value)) {
            return cfg::round_to_format(value, format);
        }
        uint16_t bits = format == cfg::FloatFormat::Binary16 ? 0x7e00
                        : std::signbit(value)                ? 0xffff
                                                             : 0x7fff;
        return cfg::widen16(bits, format);
    }
    // Flush exact binary32 results below the smallest normal before rounding, even
    // when IEEE rounding would produce 2^-126. Copies preserve their bits.
    Value gpu_arithmetic(const Instruction& in, TypeId type, Value lhs, Value rhs) {
        bool comparison = in.binary >= Binary::Equal && in.binary <= Binary::GreaterEqual;
        if (comparison) {
            lhs.floating = gpu_flush(lhs.floating);
            rhs.floating = gpu_flush(rhs.floating);
            return cfg::evaluate_scalar_binary(
                module_.types, in, type, lhs, rhs,
                [&](SourceSpan span, const char* message) { trap(span, message); });
        }
        if (in.binary != Binary::Add && in.binary != Binary::Subtract &&
            in.binary != Binary::Multiply && in.binary != Binary::Divide) {
            trap(in.span, "unsupported floating operation");
        }
        Value result;
        result.floating = gpu_binary32(in.binary, lhs.floating, rhs.floating);
        return result;
    }
    static double gpu_flush(double value) {
        return value != 0 && std::fabs(value) < 0x1p-126 ? std::copysign(0.0, value) : value;
    }
    static double gpu_binary32(Binary op, double a, double b) {
        a = gpu_flush(a);
        b = gpu_flush(b);
        double exact = 0;
        switch (op) {
        case Binary::Add:
            exact = a + b; // Exact in binary64 wherever the result is near the normal range.
            break;
        case Binary::Subtract:
            exact = a - b;
            break;
        case Binary::Multiply:
            exact = a * b; // Exact: 24-bit significands.
            break;
        default:
            exact = a / b;
            break;
        }
        if (std::isnan(exact)) {
            return cfg::binary32_to_double(0x7fc00000u);
        }
        // The quotient's binary64 rounding could reach 2^-126 from below: compare exactly.
        bool tiny = op == Binary::Divide && b != 0 && std::isfinite(b)
                        ? std::fabs(a) < std::ldexp(std::fabs(b), -126)
                        : std::fabs(exact) < 0x1p-126;
        return tiny ? std::copysign(0.0, exact) : cfg::round_binary32(exact);
    }
    // GPU binary32 arithmetic flushes subnormal operands, canonicalizes NaN results and
    // flushes exact FMA results below 2^-126. Sign operations must preserve all bits.
    static double gpu_float(cfg::RawOp op, double a, double b, double c) {
        using enum cfg::RawOp;
        auto flush = [](double value) {
            return value != 0 && std::fabs(value) < 0x1p-126 ? std::copysign(0.0, value) : value;
        };
        const double canonical = cfg::binary32_to_double(0x7fc00000u);
        switch (op) {
        case FloatAbs:
        case FloatCopySign:
            return cfg::evaluate_scalar_float(op, cfg::FloatFormat::Binary32, a, b, c);
        case FloatSqrt:
        case FloatFloor:
        case FloatCeil:
        case FloatTrunc:
        case FloatRoundEven: {
            double x = flush(a);
            return std::isnan(x)
                       ? canonical
                       : cfg::evaluate_scalar_float(op, cfg::FloatFormat::Binary32, x, 0, 0);
        }
        case FloatFma: {
            double x = flush(a), y = flush(b), z = flush(c);
            if (std::isnan(x) || std::isnan(y) || std::isnan(z)) {
                return canonical;
            }
            double rounded = cfg::evaluate_scalar_float(op, cfg::FloatFormat::Binary32, x, y, z);
            if (std::isnan(rounded)) {
                return canonical;
            }
            // Tininess of the exact x * y + z: the product is exact in binary64, and an
            // error-free sum (TwoSum) recovers what rounding the sum would hide.
            double product = x * y;
            double sum = product + z;
            double back = sum - product;
            double error = (product - (sum - back)) + (z - back);
            bool tiny = std::fabs(sum) < 0x1p-126 || (std::fabs(sum) == 0x1p-126 && error != 0 &&
                                                      std::signbit(error) != std::signbit(sum));
            return tiny ? std::copysign(0.0, rounded) : rounded;
        }
        case FloatRound: {
            double t = gpu_float(FloatTrunc, a, 0, 0);
            double fraction = std::isnan(t) ? canonical : flush(a) - flush(t);
            double r = std::fabs(fraction) >= 0.5 ? t + std::copysign(1.0, a) : t;
            return std::copysign(r, a);
        }
        case FloatMinimum:
        case FloatMaximum: {
            if (std::isnan(a) || std::isnan(b)) {
                return canonical;
            }
            bool minimum = op == FloatMinimum;
            double x = flush(a), y = flush(b);
            if (x < y) {
                return minimum ? a : b;
            }
            if (y < x) {
                return minimum ? b : a;
            }
            return std::signbit(a) == minimum ? a : b;
        }
        case FloatMinimumNumber:
        case FloatMaximumNumber: {
            bool minimum = op == FloatMinimumNumber;
            if (std::isnan(a)) {
                return std::isnan(b) ? canonical : b;
            }
            if (std::isnan(b)) {
                return a;
            }
            return gpu_float(minimum ? FloatMinimum : FloatMaximum, a, b, 0);
        }
        default:
            return 0;
        }
    }
    // GPU half arithmetic does not flush subnormals. NaN results canonicalize to 0x7e00;
    // sign operations preserve bits.
    static double gpu_half(cfg::RawOp op, double a, double b, double c) {
        using enum cfg::RawOp;
        constexpr auto half = cfg::FloatFormat::Binary16;
        const double canonical = cfg::widen16(0x7e00, half);
        switch (op) {
        case FloatAbs:
        case FloatCopySign:
            return cfg::evaluate_scalar_float(op, half, a, b, c);
        case FloatRound:
            // copysign(r, x) of the trunc-based formula gives a NaN x's sign.
            return std::isnan(a) ? std::copysign(canonical, a) : std::round(a);
        case FloatMinimumNumber:
        case FloatMaximumNumber:
            if (std::isnan(a)) {
                return std::isnan(b) ? canonical : b;
            }
            if (std::isnan(b)) {
                return a;
            }
            return cfg::evaluate_scalar_float(op, half, a, b, c);
        default: {
            double result = cfg::evaluate_scalar_float(op, half, a, b, c);
            return std::isnan(result) ? canonical : result;
        }
        }
    }
    // Match GPU bf16 arithmetic through binary32, including the emitter's round-to-odd
    // fma correction; sign operations must preserve every payload bit.
    static double gpu_brain(cfg::RawOp op, double a, double b, double c) {
        using enum cfg::RawOp;
        constexpr auto brain = cfg::FloatFormat::BFloat16;
        switch (op) {
        case FloatAbs:
        case FloatCopySign:
            return cfg::evaluate_scalar_float(op, brain, a, b, c);
        case FloatFma: {
            double p = gpu_binary32(Binary::Multiply, a, b);
            double s = gpu_binary32(Binary::Add, p, c);
            double t = gpu_binary32(Binary::Subtract, s, p);
            double e = gpu_binary32(
                Binary::Add,
                gpu_binary32(Binary::Subtract, p, gpu_binary32(Binary::Subtract, s, t)),
                gpu_binary32(Binary::Subtract, c, t));
            uint32_t bits = cfg::double_to_binary32(s);
            // Comparisons read denormals as zero, like arithmetic.
            if (std::isfinite(s) && gpu_flush(e) != 0 && !(bits & 1)) {
                bits += (gpu_flush(e) > 0) == (gpu_flush(s) > 0) ? 1u : 0xffffffffu;
            }
            return gpu_narrow16(cfg::binary32_to_double(bits), brain);
        }
        default:
            return gpu_narrow16(gpu_float(op, a, b, c), brain);
        }
    }
    Value cast(const Instruction& in, TypeId from, TypeId to, const Value& value) {
        if (gpu_flush_ && module_.types.floating(from) && module_.types.floating(to) &&
            from != to) {
            // Half-to-binary32 NaNs canonicalize to 0x7fc00000; bfloat-to-binary32 preserves bits.
            auto source = cfg::float_format_of(module_.types, from);
            auto target = cfg::float_format_of(module_.types, to);
            if (cfg::narrow_float(source) || cfg::narrow_float(target)) {
                double number = value.floating;
                if (std::isnan(number) && source == cfg::FloatFormat::Binary16) {
                    number = cfg::binary32_to_double(0x7fc00000u);
                }
                Value result;
                result.floating = cfg::narrow_float(target) ? gpu_narrow16(number, target) : number;
                return result;
            }
        }
        return cfg::evaluate_scalar_cast(
            module_.types, in, from, to, value,
            [&](SourceSpan span, const char* message) { trap(span, message); });
    }
    void retain(const Value& value, TypeId type) {
        if (!module_.types.needs_drop(type)) {
            return;
        }
        auto kind = module_.types[type].kind;
        if (kind == TypeKind::Owner) {
            auto owner_kind = module_.types.owner(type).kind;
            if (value.owner->immortal) {
                return;
            }
            if (cfg::weak_family(owner_kind)) {
                ++value.owner->weak;
            } else {
                ++value.owner->strong;
            }
        } else if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            auto fields = module_.types.record(type).fields;
            for (size_t i = 0; i < fields.size(); ++i) {
                retain(value.elements[i], fields[i].type);
            }
        } else if (kind == TypeKind::Array) {
            for (auto& element : value.elements) {
                retain(element, module_.types.array(type).element);
            }
        } else if (kind == TypeKind::Enum) {
            retain(value.elements[0],
                   module_.types.enumeration(type).variants[value.integer].payload);
        }
    }
    bool reserve_allocation(const std::shared_ptr<OwnerControl>& allocator, uint64_t bytes,
                            uint64_t alignment) {
        if (!allocator->arena) {
            return true;
        }
        auto address =
            reinterpret_cast<uintptr_t>(allocator->arena_memory.get()) + allocator->cursor;
        auto padding = (alignment - (address & (alignment - 1))) & (alignment - 1);
        auto remaining = allocator->capacity - allocator->cursor;
        bytes = bytes ? bytes : 1;
        if (padding > remaining || bytes > remaining - padding) {
            return false;
        }
        allocator->cursor += padding + bytes;
        ++allocator->live_allocations;
        return true;
    }
    static Value integer(uint64_t n) {
        Value value;
        value.integer = n;
        return value;
    }
    Value allocate_raw(const std::shared_ptr<OwnerControl>& allocator, uint64_t size,
                       uint64_t alignment) {
        if (!allocator || (!allocator->immortal && !allocator->strong)) {
            trap({}, "allocator context is no longer live");
        }
        if (size > INT64_MAX || !alignment || alignment > INT64_MAX ||
            (alignment & (alignment - 1))) {
            return {};
        }
        if (allocator->allocate_callback) {
            return call(allocator->allocate_callback,
                        {allocator->context, integer(size ? size : 1), integer(alignment)}, 0);
        }
        Value result;
        if (allocator->arena) {
            if (!allocator->raw_backing.region) {
                allocator->raw_backing = memory_.allocate(allocator->capacity, 1);
                memory_.emulate_origin(allocator->raw_backing,
                                       reinterpret_cast<uintptr_t>(allocator->arena_memory.get()));
            }
            auto start = allocator->cursor;
            if (!reserve_allocation(allocator, size, alignment)) {
                return {};
            }
            // Model the managed arena's native cursor, including alignment slack.
            auto padding = allocator->cursor - start - (size ? size : 1);
            result.address = allocator->raw_backing;
            result.address.offset = start + padding;
        } else {
            result.address = memory_.allocate(size, alignment);
        }
        return result;
    }
    void deallocate_raw(const std::shared_ptr<OwnerControl>& allocator, const Value& pointer,
                        uint64_t size, uint64_t alignment) {
        if (!pointer.address.region && !pointer.address.root) {
            return;
        }
        if (!allocator || (!allocator->immortal && !allocator->strong)) {
            trap({}, "allocator context is no longer live");
        }
        if (allocator->deallocate_callback) {
            call(allocator->deallocate_callback,
                 {allocator->context, pointer, integer(size ? size : 1), integer(alignment)}, 0);
        } else if (allocator->arena) {
            --allocator->live_allocations;
        } else {
            memory_.deallocate(pointer.address, size, alignment);
        }
    }
    bool reserve_owned(const std::shared_ptr<OwnerControl>& owner, uint64_t size,
                       uint64_t alignment) {
        if (!owner->allocator->allocate_callback) {
            return reserve_allocation(owner->allocator, size, alignment);
        }
        auto pointer = allocate_raw(owner->allocator, size, alignment);
        if (!pointer.address.root && !pointer.address.region) {
            return false;
        }
        owner->raw_allocations.push_back({pointer, size, alignment});
        return true;
    }
    void release_owned(const std::shared_ptr<OwnerControl>& owner, uint64_t count) {
        if (!owner->allocator->allocate_callback) {
            release_allocations(owner->allocator, count);
            return;
        }
        for (uint64_t i = 0; i < count; ++i) {
            auto allocation = owner->raw_allocations.back();
            owner->raw_allocations.pop_back();
            deallocate_raw(owner->allocator, allocation.pointer, allocation.size,
                           allocation.alignment);
        }
    }
    void release_allocations(const std::shared_ptr<OwnerControl>& allocator, uint64_t count) {
        if (allocator->arena) {
            allocator->live_allocations -= count;
        }
    }
    void release_allocator(const std::shared_ptr<OwnerControl>& allocator) {
        if (!allocator->immortal && --allocator->strong == 0) {
            if (allocator->arena) {
                arena_bytes_ -= allocator->capacity;
            }
            allocator->arena_memory.reset();
            if (allocator->destroy_callback) {
                call(allocator->destroy_callback, {allocator->context}, 0);
            }
        }
    }
    void release_control(const std::shared_ptr<OwnerControl>& owner) {
        if (owner->allocator) {
            release_owned(owner, owner->allocations);
            owner->allocations = 0;
            release_allocator(owner->allocator);
            owner->allocator.reset();
        }
    }
    std::shared_ptr<OwnerControl> allocate_control(const std::shared_ptr<OwnerControl>& allocator,
                                                   uint64_t size) {
        auto owner = new_owner();
        owner->allocator = allocator;
        if (!reserve_owned(owner, size, YUGO_CONTROL_ALIGNMENT)) {
            return {};
        }
        owner->allocations = 1;
        if (!allocator->immortal) {
            ++allocator->strong;
        }
        return owner;
    }
    static bool single_block(OwnerKind kind) {
        return cfg::shared_family(kind) || kind == OwnerKind::Unique || kind == OwnerKind::Storage;
    }
    std::shared_ptr<OwnerControl> allocate_block(const std::shared_ptr<OwnerControl>& allocator,
                                                 uint64_t bytes, uint64_t alignment,
                                                 bool storage = false) {
        auto offset =
            storage ? yugo_storage_data_offset(alignment) : yugo_owner_payload_offset(alignment);
        if (bytes > static_cast<uint64_t>(INT64_MAX) - offset) {
            return {};
        }
        auto owner = new_owner();
        owner->allocator = allocator;
        // Storage blocks need at least 16-byte alignment to match the runtime.
        if (!reserve_owned(owner, offset + bytes,
                           std::max<uint64_t>(alignment, storage ? 16 : YUGO_CONTROL_ALIGNMENT))) {
            return {};
        }
        owner->allocations = 1;
        if (!allocator->immortal) {
            ++allocator->strong;
        }
        owner->payload = std::make_shared<Value>();
        memory_.register_root({owner->payload, {}});
        return owner;
    }
    void attach_payload(const std::shared_ptr<OwnerControl>& owner, TypeId type) {
        if (owner->raw_allocations.empty()) {
            return;
        }
        auto layout = module_.types.layout(type, module_.target).value();
        auto block = owner->raw_allocations.back().pointer.address;
        memory_.attach(
            {owner->payload, {}, 0, 0, type},
            memory_.offset(block, builtin(Builtin::U8),
                           static_cast<int64_t>(yugo_owner_payload_offset(layout.alignment))),
            type);
    }
    std::shared_ptr<OwnerControl> allocate_heap(const std::shared_ptr<OwnerControl>& allocator,
                                                uint64_t metadata, uint64_t bytes,
                                                uint64_t alignment) {
        auto owner = allocate_control(allocator, metadata);
        if (!owner) {
            return {};
        }
        if (!reserve_owned(owner, bytes, alignment)) {
            release_control(owner);
            return {};
        }
        ++owner->allocations;
        owner->payload = std::make_shared<Value>();
        memory_.register_root({owner->payload, {}});
        return owner;
    }
    Value variant(uint32_t tag, std::optional<Value> element = {}) {
        Value result, payload;
        result.integer = tag;
        if (element) {
            payload.elements.push_back(std::move(*element));
        }
        result.elements.push_back(std::move(payload));
        return result;
    }
    void destroy(const Address& address, TypeId type, unsigned depth) {
        if (!module_.types.needs_drop(type)) {
            return;
        }
        if (module_.types[type].kind == TypeKind::Guard) {
            auto owner = memory_.read(address, type).owner;
            auto kind = module_.types.guard(type).kind;
            if (kind == GuardKind::ScopedThread) {
                // Dropping a scoped handle joins and destroys the unclaimed result.
                auto result = join_thread(owner->thread);
                discard(result, module_.types.guard(type).element, depth);
                return;
            }
            if (kind == GuardKind::GpuPending) {
                gpu_batches_.erase(owner->gpu_batch);
                return;
            }
            if (kind == GuardKind::KutuRead) {
                if (owner->borrows <= 0) {
                    trap({}, "invalid Kutu read guard release");
                }
                --owner->borrows;
            } else {
                if (owner->borrows != -1) {
                    trap({}, "invalid exclusive guard release");
                }
                owner->borrows = 0;
                if (auto found = lock_waiters_.find(owner.get()); found != lock_waiters_.end()) {
                    for (auto waiter : found->second) {
                        scheduler_.wake(waiter);
                    }
                    lock_waiters_.erase(found);
                }
            }
        } else if (module_.types[type].kind == TypeKind::Owner &&
                   module_.types.owner(type).kind == OwnerKind::Thread) {
            // Dropping an owned handle detaches; the worker destroys its own result.
            auto& record = threads_.at(memory_.read(address, type).owner->thread);
            if (record.finished) {
                discard(std::move(record.result), record.output, depth);
            } else {
                record.detached = true;
            }
        } else if (module_.types[type].kind == TypeKind::Owner) {
            auto descriptor = memory_.read(address, type);
            auto owner = descriptor.owner;
            auto metadata = module_.types.owner(type);
            if (module_.types[metadata.element].kind == TypeKind::Dynamic) {
                metadata.element = module_.witnesses[descriptor.witness.value].concrete;
            }
            if (owner->immortal) {
                return;
            }
            if (!cfg::owner_has_payload(metadata.kind)) {
                release_allocator(owner);
            } else if (cfg::weak_family(metadata.kind)) {
                if (--owner->weak == 0) {
                    release_control(owner);
                }
            } else if (--owner->strong == 0) {
                if (owner->borrows) {
                    trap({}, "container destroyed with a live guard");
                }
                if (metadata.kind == OwnerKind::Storage) {
                    for (uint64_t i = owner->element_count; i > 0; --i) {
                        auto element = memory_.offset(owner->storage_backing, metadata.element,
                                                      owner->storage_begin + i - 1);
                        destroy(element, metadata.element, depth + 1);
                        memory_.uninitialize(element, metadata.element);
                    }
                    if (owner->owns_storage_backing) {
                        auto layout =
                            module_.types.layout(metadata.element, module_.target).value();
                        memory_.deallocate(owner->storage_backing, owner->capacity * layout.size,
                                           layout.alignment);
                    }
                    owner->payload.reset();
                } else {
                    destroy({owner->payload, {}}, metadata.element, depth + 1);
                    memory_.invalidate({owner->payload, {}, 0, 0, metadata.element});
                    owner->payload.reset();
                }
                // A Shared, Unique or Storage payload is part of its block, freed with it.
                if (!single_block(metadata.kind)) {
                    release_owned(owner, 1);
                    --owner->allocations;
                }
                if (--owner->weak == 0) {
                    release_control(owner);
                }
            }
        } else if (module_.types[type].kind == TypeKind::Reference &&
                   module_.types.pointer(type).owning) {
            // A Local destroys its payload where it is; the region keeps the memory.
            auto element = module_.types.pointer(type).element;
            auto target = memory_.read(address, type).address;
            target.type = element;
            destroy(target, element, depth + 1);
            memory_.uninitialize(target, element);
        } else if (module_.types[type].kind == TypeKind::Record ||
                   module_.types[type].kind == TypeKind::Tuple) {
            const auto& record = module_.types.record(type);
            if (record.destructor) {
                Value self;
                self.address = address;
                call(record.destructor, {self}, depth + 1);
            }
            for (size_t i = record.fields.size(); i > 0; --i) {
                auto field = address;
                field.path.push_back(i - 1);
                destroy(field, record.fields[i - 1].type, depth + 1);
            }
        } else if (module_.types[type].kind == TypeKind::Coroutine) {
            // Dropping a suspended frame runs its cancellation path.
            auto activation = memory_.read(address, type).activation;
            if (activation->state == Activation::State::Running) {
                trap({}, std::string("a ") +
                             cfg::coroutine_policy(module_.types.coroutine(type).kind).noun +
                             " was dropped while it is running");
            }
            if (activation->state == Activation::State::Suspended) {
                step(*activation, true, depth + 1);
            }
        } else if (module_.types[type].kind == TypeKind::Cell) {
            auto element = address;
            element.path.push_back(0);
            destroy(element, module_.types.cell(type).element, depth + 1);
        } else if (module_.types[type].kind == TypeKind::Enum) {
            auto payload = address;
            payload.path.push_back(0);
            destroy(payload,
                    module_.types.enumeration(type)
                        .variants[memory_.read(address, type).integer]
                        .payload,
                    depth + 1);
        } else if (module_.types[type].kind == TypeKind::Array) {
            auto array = module_.types.array(type);
            for (uint64_t i = array.count; i > 0; --i) {
                auto element = address;
                element.path.push_back(static_cast<size_t>(i - 1));
                destroy(element, array.element, depth + 1);
            }
        }
    }
    void discard(Value value, TypeId type, unsigned depth) {
        auto root = std::make_shared<Value>(std::move(value));
        destroy({root, {}, 0, 0, type}, type, depth + 1);
    }
    // Starts a cooperative worker. Failure (the live-thread limit) transfers
    // nothing, matching native spawn failure.
    std::optional<Scheduler::ThreadId> spawn_thread(FunctionId callee, Value input, TypeId output) {
        auto id = scheduler_.spawn([this, callee, input]() mutable {
            auto self = scheduler_.current();
            try {
                auto result = call(callee, {std::move(input)}, 0);
                auto& record = threads_.at(self);
                record.finished = true;
                for (auto joiner : record.joiners) {
                    scheduler_.wake(joiner);
                }
                if (record.detached) {
                    discard(std::move(result), record.output, 0);
                } else {
                    record.result = std::move(result);
                }
            } catch (const Scheduler::Abort&) {
            } catch (const Trap& trap) {
                fail_thread(trap);
            } catch (const MemoryError& error) {
                fail_thread({{}, error.message, {}, {}, error.limit});
            } catch (const std::bad_alloc&) {
                fail_thread({{}, "interpreter memory budget exhausted", {}, {}, true});
            } catch (const std::logic_error&) {
                fail_thread({{}, "invalid interpreter storage representation"});
            }
        });
        if (id) {
            threads_.resize(std::max<size_t>(threads_.size(), *id + 1));
            threads_[*id].output = output;
        }
        return id;
    }
    void fail_thread(Trap trap) {
        if (!thread_failure_) {
            thread_failure_ = std::move(trap);
        }
        scheduler_.abort();
    }
    Value join_thread(Scheduler::ThreadId id) {
        auto& record = threads_.at(id);
        while (!record.finished) {
            record.joiners.push_back(scheduler_.current());
            scheduler_.block();
        }
        return std::move(record.result);
    }
    std::pair<uint64_t, uint64_t> wait_key(Address address) {
        auto raw = memory_.raw(std::move(address));
        return {raw.region, raw.offset};
    }
    template <class Operand>
    Value sha256_instruction(cfg::RawOp op, Operand operand) {
        using enum cfg::RawOp;
        using Words = std::array<uint32_t, 4>;
        auto words = [](const Value& vector) {
            Words result;
            for (size_t i = 0; i < result.size(); ++i) {
                result[i] = static_cast<uint32_t>(vector.elements.at(0).elements.at(i).integer);
            }
            return result;
        };
        auto result = operand(0);
        auto first = words(result), second = words(operand(1));
        Words out;
        if (op == Arm64Sha256su0 || op == X86Sha256msg1) {
            for (size_t i = 0; i < 4; ++i) {
                auto x = i < 3 ? first[i + 1] : second[0];
                out[i] = first[i] + (std::rotr(x, 7) ^ std::rotr(x, 18) ^ (x >> 3));
            }
        } else if (op == Arm64Sha256su1 || op == X86Sha256msg2) {
            auto last = second;
            if (op == Arm64Sha256su1) {
                last = words(operand(2));
                // Arm includes W[t-7] here. x86's caller adds it before MSG2.
                for (size_t i = 0; i < 4; ++i) {
                    first[i] += i < 3 ? second[i + 1] : last[0];
                }
            }
            for (size_t i = 0; i < 4; ++i) {
                auto x = i < 2 ? last[i + 2] : out[i - 2];
                out[i] = first[i] + (std::rotr(x, 17) ^ std::rotr(x, 19) ^ (x >> 10));
            }
        } else {
            bool x86 = op == X86Sha256rnds2;
            // Intel packs its two operands from low lane to high as HGDC and FEBA.
            auto abcd = first, efgh = second;
            if (x86) {
                abcd = {second[3], second[2], first[3], first[2]};
                efgh = {second[1], second[0], first[1], first[0]};
            } else if (op == Arm64Sha256h2) {
                std::swap(abcd, efgh);
            }
            auto wk = words(operand(2));
            for (size_t i = 0; i < (x86 ? 2u : 4u); ++i) {
                auto [a, b, c, d] = abcd;
                auto [e, f, g, h] = efgh;
                auto t1 = h + (std::rotr(e, 6) ^ std::rotr(e, 11) ^ std::rotr(e, 25)) +
                          ((e & f) ^ (~e & g)) + wk[i];
                auto t2 = (std::rotr(a, 2) ^ std::rotr(a, 13) ^ std::rotr(a, 22)) +
                          ((a & b) ^ (a & c) ^ (b & c));
                abcd = {t1 + t2, a, b, c};
                efgh = {d + t1, e, f, g};
            }
            out = x86 ? Words{efgh[1], efgh[0], abcd[1], abcd[0]}
                      : (op == Arm64Sha256h ? abcd : efgh);
        }
        for (size_t i = 0; i < 4; ++i) {
            result.elements.at(0).elements.at(i).integer = out[i];
        }
        return result;
    }
    template <class Operand>
    Value arm64_instruction(const Instruction& in, TypeId element, Operand operand) {
        using enum cfg::RawOp;
        namespace model = cfg::arm64;
        const auto& types = module_.types;
        auto lanes = [](const Value& vector) {
            std::vector<uint64_t> bits;
            for (const auto& lane : vector.elements.at(0).elements) {
                bits.push_back(lane.integer);
            }
            return bits;
        };
        auto with_lanes = [](Value vector, const std::vector<uint64_t>& bits) {
            auto& items = vector.elements.at(0).elements;
            for (size_t i = 0; i < items.size(); ++i) {
                items[i].integer = bits.at(i);
            }
            return vector;
        };
        auto state = [&](const Value& vector) {
            model::AesState bytes{};
            auto bits = lanes(vector);
            for (size_t i = 0; i < 16; ++i) {
                bytes[i] = static_cast<uint8_t>(bits.at(i));
            }
            return bytes;
        };
        auto from_state = [&](Value vector, const model::AesState& bytes) {
            return with_lanes(std::move(vector), std::vector<uint64_t>(bytes.begin(), bytes.end()));
        };
        auto lane_type = [&](TypeId vector) {
            return types.array(types.record(vector).fields[0].type).element;
        };
        Value result;
        switch (in.raw) {
        case Arm64Crc32:
        case Arm64Crc32c:
            result.integer =
                model::crc32(static_cast<uint32_t>(operand(0).integer), operand(1).integer,
                             types.numeric(element).bits / 8, in.raw == Arm64Crc32c);
            return result;
        case Arm64Sdot:
        case Arm64Udot:
        case Arm64Usdot:
        case Arm64Smmla:
        case Arm64Ummla:
        case Arm64Usmmla: {
            auto acc = lanes(operand(0));
            auto a = lanes(operand(1)), b = lanes(operand(2));
            bool a_signed = in.raw == Arm64Sdot || in.raw == Arm64Smmla;
            bool b_signed = in.raw != Arm64Udot && in.raw != Arm64Ummla;
            if (in.raw == Arm64Sdot || in.raw == Arm64Udot || in.raw == Arm64Usdot) {
                model::dot(acc, a, b, a_signed, b_signed);
            } else {
                model::matrix_multiply_accumulate(acc, a, b, a_signed, b_signed);
            }
            return with_lanes(operand(0), acc);
        }
        case Arm64Tbl:
        case Arm64Tbx: {
            bool extend = in.raw == Arm64Tbx;
            auto table = lanes(operand(extend ? 1 : 0));
            auto indices = lanes(operand(extend ? 2 : 1));
            auto fallback = extend ? lanes(operand(0)) : std::vector<uint64_t>(indices.size());
            for (size_t i = 0; i < indices.size(); ++i) {
                indices[i] = model::table_lookup(table, indices[i], fallback[i]);
            }
            return with_lanes(operand(extend ? 0 : 1), indices);
        }
        case Arm64Sqrdmulh: {
            auto a = lanes(operand(0)), b = lanes(operand(1));
            auto bits = types.numeric(lane_type(element)).bits;
            for (size_t i = 0; i < a.size(); ++i) {
                a[i] = model::rounding_doubling_high_multiply(a[i], b[i], bits);
            }
            return with_lanes(operand(0), a);
        }
        case Arm64Frecpe:
        case Arm64Frsqrte: {
            auto estimate = [&](double value, TypeId type) {
                auto format = cfg::float_format_of(types, type);
                bool wide = format == cfg::FloatFormat::Binary64;
                auto bits = cfg::float_to_bits(value, format);
                bits = in.raw == Arm64Frecpe ? model::reciprocal_estimate(bits, wide)
                                             : model::reciprocal_sqrt_estimate(bits, wide);
                return cfg::float_from_bits(bits, format);
            };
            if (types.floating(element)) {
                result.floating = estimate(operand(0).floating, element);
                return result;
            }
            result = operand(0);
            for (auto& lane : result.elements.at(0).elements) {
                lane.floating = estimate(lane.floating, lane_type(element));
            }
            return result;
        }
        case Arm64Aese:
        case Arm64Aesd:
            return from_state(operand(0), model::aes_round(state(operand(0)), state(operand(1)),
                                                           in.raw == Arm64Aesd));
        case Arm64Aesmc:
        case Arm64Aesimc:
            return from_state(operand(0),
                              model::aes_mix_columns(state(operand(0)), in.raw == Arm64Aesimc));
        case Arm64Pmull: {
            auto product = model::polynomial_multiply(operand(0).integer, operand(1).integer);
            Value low, high, array;
            low.integer = product[0];
            high.integer = product[1];
            array.elements = {low, high};
            result.elements = {array};
            return result;
        }
        case Arm64VirtualCounter:
            // The interpreter models the virtual counter at 24 MHz.
            result.integer = static_cast<uint64_t>(scheduler_.now()) * 3 / 125;
            return result;
        case Arm64CounterFrequency:
            result.integer = 24000000;
            return result;
        default: // Arm64Isb: no observable effect in the interpreter.
            return result;
        }
    }
    uint8_t span_byte(const Value& view, uint64_t i) {
        auto address = view.address;
        auto byte = builtin(Builtin::U8);
        if (address.region) {
            address = memory_.offset(address, byte, static_cast<int64_t>(view.span_offset + i));
        } else {
            address.path.push_back(static_cast<size_t>(view.span_offset + i));
        }
        return static_cast<uint8_t>(memory_.read(address, byte).integer);
    }
    template <class Found>
    uint64_t span_search(const Value& view, uint64_t from, SourceSpan span, Found found) {
        if (from > view.integer) {
            trap(span, "byte search start out of bounds");
        }
        for (auto i = from; i < view.integer; ++i) {
            if (found(span_byte(view, i))) {
                return i;
            }
        }
        return view.integer;
    }
    Value raw_instruction(const Instruction& in, const Function& fn,
                          const std::vector<Address>& locals, unsigned depth) {
        using enum cfg::RawOp;
        TypeId element{in.element_type.value};
        auto operand = [&](size_t i) {
            return memory_.read(locals[in.operands[i].value], fn.locals[in.operands[i].value].type);
        };
        auto address = [&](size_t i) { return operand(i).address; };
        Value result;
        switch (in.raw) {
        case CollectionRandomWord:
            result.integer = random_word();
            break;
        case ContextSlot: {
            auto slot = operand(0).integer;
            if (slot >= 4) {
                trap(in.span, "context slot out of range");
            }
            context_claimed_ |= uint8_t(1u << slot);
            auto& context = threads_[scheduler_.current()].context[slot];
            if (!context) {
                // Every thread's slots start as none: an Optional's zero tag.
                context = memory_.global_storage(element);
                memory_.fill(*context, 0, memory_.size_of(element));
            }
            result.address = *context;
            result.address.type = element;
            break;
        }
        case ContextClaimed: {
            auto slot = operand(0).integer;
            if (slot >= 4) {
                trap(in.span, "context slot out of range");
            }
            result.integer = (context_claimed_ >> slot) & 1;
            break;
        }
        case ConsoleWrite:
            emit_output(read_bytes(operand(1), static_cast<uint64_t>(operand(2).integer)));
            break;
        case ManualCopy: {
            auto wrapper_type = module_.types.pointer(fn.locals[in.operands[0].value].type).element;
            auto wrapper = memory_.read(address(0), wrapper_type);
            auto value = memory_.unwrap(element, wrapper);
            retain(value, element);
            result = memory_.wrap(element, &value);
            break;
        }
        case AllocatorBorrow:
            result.owner =
                memory_
                    .read(address(0),
                          module_.types.pointer(fn.locals[in.operands[0].value].type).element)
                    .owner;
            break;
        case AllocatorAllocate:
            result = allocate_raw(operand(0).owner, operand(1).integer, operand(2).integer);
            break;
        case AllocatorDeallocate:
            deallocate_raw(operand(0).owner, operand(1), operand(2).integer, operand(3).integer);
            break;
        case LocalShare:
        case Anchor:
            result = operand(0);
            break;
        case Ref:
        case MutRef:
        case AnchoredRef:
        case AnchoredMutRef:
        case AnchoredLocal:
            result.address = memory_.raw(address(0));
            if (!result.address.root && !result.address.region) {
                trap(in.span, "null reference");
            }
            result.address.type = element;
            break;
        case ReadSpan:
        case WriteSpan:
        case AnchoredReadSpan:
        case AnchoredWriteSpan:
            result.address = memory_.raw(address(0));
            result.address.type = element;
            result.integer = operand(cfg::raw_anchored(in.raw) ? 2 : 1).integer;
            if (target_int(result.integer) < 0) {
                trap(in.span, "negative raw span count");
            }
            break;
        case OffsetOf:
            result.integer = memory_.offset_of(element, in.variant);
            break;
        case Size:
        case Stride:
        case Alignment: {
            auto layout = module_.types.layout(element, module_.target).value();
            result.integer = in.raw == Alignment ? layout.alignment : layout.size;
            break;
        }
        case Cast:
        case CastConst:
        case Erase:
        case FromVoid:
        case AsConst:
            result = operand(0);
            result.address = memory_.raw(result.address);
            result.address.type = module_.types.pointer(fn.locals[in.result.value].type).element;
            break;
        case Offset:
        case OffsetConst:
            result.address = memory_.offset(address(0), element, target_int(operand(1).integer));
            break;
        case Initialize:
        case Replace:
        case WriteUnaligned: {
            auto target = memory_.raw(address(0));
            target.type = element;
            auto incoming = operand(1);
            if (in.raw == Replace) {
                destroy(target, element, depth + 1);
            }
            memory_.write(target, element, incoming, in.raw == WriteUnaligned);
            break;
        }
        case ReadCopy:
        case Take:
        case AnchoredTake:
        case ReadUnaligned: {
            auto target = memory_.raw(address(0));
            target.type = element;
            result = memory_.read(target, element, in.raw == ReadUnaligned);
            if (in.raw == ReadCopy) {
                retain(result, element);
            }
            if (in.raw == Take || in.raw == AnchoredTake) {
                memory_.uninitialize(target, element);
            }
            break;
        }
        case Destroy: {
            auto target = memory_.raw(address(0));
            target.type = element;
            // Even a trivial destruction requires a valid initialized value.
            memory_.read(target, element);
            destroy(target, element, depth + 1);
            memory_.uninitialize(target, element);
            break;
        }
        case Uninit:
        case Zeroed:
            result = memory_.wrap(element, nullptr, in.raw == Zeroed);
            break;
        case UninitPointer:
        case ManualPointer:
            result.address = memory_.raw(address(0));
            result.address.type = element;
            break;
        case AssumeInit:
        case ManualTake:
            result = memory_.unwrap(element, operand(0));
            break;
        case Manual: {
            auto incoming = operand(0);
            result = memory_.wrap(element, &incoming);
            break;
        }
        case ManualDestroy: {
            auto incoming = std::make_shared<Value>(memory_.unwrap(element, operand(0)));
            destroy({incoming, {}, 0, 0, element}, element, depth + 1);
            break;
        }
        case SystemAllocate:
            result.address = memory_.allocate(operand(0).integer, operand(1).integer);
            break;
        case SystemDeallocate:
            memory_.deallocate(address(0), operand(1).integer, operand(2).integer);
            break;
        case FillBytes:
            memory_.fill(address(0), static_cast<uint8_t>(operand(1).integer), operand(2).integer);
            break;
        case CopyBytes:
        case MoveBytes:
            memory_.copy(address(0), address(1), operand(2).integer, in.raw == MoveBytes);
            break;
        case SliceRead: {
            result = operand(0);
            auto start = operand(1).integer, count = operand(2).integer;
            if (start > result.integer || count > result.integer - start) {
                trap(in.span, "span slice out of bounds");
            }
            result.address = memory_.offset(result.address, element, static_cast<int64_t>(start));
            result.integer = count;
            break;
        }
        case LoadBe:
        case LoadLe: {
            const auto view = operand(0);
            const auto at = operand(1).integer;
            const auto width = module_.types.numeric(element).bits / 8;
            if (at > view.integer || view.integer - at < width) {
                trap(in.span, "integer load outside its byte span");
            }
            for (unsigned i = 0; i < width; ++i) {
                const auto index = in.raw == LoadBe ? i : width - 1 - i;
                result.integer = (result.integer << 8) | span_byte(view, at + index);
            }
            break;
        }
        case BytesEqual:
        case CompareBytes: {
            auto a = operand(0), b = operand(1);
            int64_t order = 0;
            auto shorter = std::min(a.integer, b.integer);
            for (uint64_t i = 0; order == 0 && i < shorter; ++i) {
                auto x = span_byte(a, i), y = span_byte(b, i);
                order = x < y ? -1 : x > y ? 1 : 0;
            }
            if (order == 0) {
                order = a.integer < b.integer ? -1 : a.integer > b.integer ? 1 : 0;
            }
            result.integer = in.raw == BytesEqual ? order == 0 : static_cast<uint64_t>(order);
            break;
        }
        case FindByte: {
            auto byte = static_cast<uint8_t>(operand(2).integer);
            result.integer = span_search(operand(0), operand(1).integer, in.span,
                                         [&](uint8_t value) { return value == byte; });
            break;
        }
        case FindNonAscii:
            result.integer = span_search(operand(0), operand(1).integer, in.span,
                                         [](uint8_t value) { return value >= 0x80; });
            break;
        case IsUtf8: {
            const auto view = operand(0);
            result.integer = yugo::detail::is_utf8(
                view.integer, [&](uint64_t at) { return span_byte(view, at); });
            break;
        }
        case CountUtf8Leads: {
            const auto view = operand(0);
            for (uint64_t at = 0; at < view.integer; ++at) {
                auto byte = span_byte(view, at);
                result.integer += byte < 0x80 || byte >= 0xc0;
            }
            break;
        }
        case MultiplyHigh:
            result.integer = static_cast<uint64_t>(
                (static_cast<unsigned __int128>(operand(0).integer) * operand(1).integer) >> 64);
            break;
        case ByteGroup:
        case ByteGroupHigh: {
            auto view = operand(0);
            auto at = operand(1).integer;
            if (at > view.integer || view.integer - at < 16) {
                trap(in.span, "byte group out of bounds");
            }
            auto byte = in.raw == ByteGroup ? static_cast<uint8_t>(operand(2).integer) : 0;
            for (uint64_t i = 0; i < 16; ++i) {
                auto value = span_byte(view, at + i);
                if (in.raw == ByteGroup ? value == byte : value >= 0x80) {
                    result.integer |= uint64_t{1} << (4 * i);
                }
            }
            break;
        }
        case BytesPointer:
        case StringBytes:
            result.address = operand(0).address;
            break;
        case SpanBase: {
            // SpanSplit keeps its displacement in elements, separately from the
            // allocation address. A raw pointer carries only the address.
            auto view = operand(0);
            result.address =
                view.span_offset
                    ? memory_.offset(view.address, element, static_cast<int64_t>(view.span_offset))
                    : view.address;
            break;
        }
        case BytesCount:
            result.integer = operand(0).integer;
            break;
        case StringCount:
            result.integer = operand(0).text.size();
            break;
        case AtomicNew:
        case CellNew:
            result.elements.push_back(operand(0));
            break;
        case AtomicTake:
        case CellTake:
            result = operand(0).elements.at(0);
            break;
        case AtomicMutRef:
        case CellMutRef:
            result.address = address(0);
            result.address.path.push_back(0);
            break;
        case CellPointer: {
            auto target = address(0);
            target.path.push_back(0);
            result.address = memory_.raw(target);
            result.address.type = element;
            break;
        }
        case AtomicLoad:
        case AtomicStore:
        case AtomicLoadAt:
        case AtomicStoreAt:
        case AtomicExchange:
        case AtomicCompareExchange:
        case AtomicCompareExchangeWeak:
        case AtomicFetchAdd:
        case AtomicFetchSubtract:
        case AtomicFetchAnd:
        case AtomicFetchOr:
        case AtomicFetchXor:
        case AtomicFetchMax:
        case AtomicFetchMin:
            result = atomic_instruction(in, fn, locals);
            break;
        case AtomicFence:
            if (!cfg::atomic_ordering_allowed(in.raw, false, operand(0).integer)) {
                trap(in.span, "invalid atomic memory ordering");
            }
            break;
        case AtomicWait: {
            auto cell_type = module_.types.pointer(fn.locals[in.operands[0].value].type).element;
            auto current = memory_.read(address(0), cell_type).elements.at(0).integer;
            auto timeout = std::bit_cast<int64_t>(operand(2).integer);
            if (current != operand(1).integer) {
                result.integer = 0;
            } else if (timeout == 0) {
                result.integer = 1;
            } else {
                auto key = wait_key(address(0));
                auto self = scheduler_.current();
                waiters_[key].push_back(self);
                std::optional<uint64_t> deadline;
                if (timeout > 0) {
                    deadline = scheduler_.now() + static_cast<uint64_t>(timeout);
                }
                result.integer = scheduler_.block(deadline);
                if (result.integer) {
                    std::erase(waiters_[key], self);
                }
            }
            break;
        }
        case AtomicWake: {
            auto& queue = waiters_[wait_key(address(0))];
            do {
                if (queue.empty()) {
                    break;
                }
                scheduler_.wake(queue.front());
                queue.pop_front();
            } while (operand(1).integer);
            break;
        }
        case SpinHint:
        case ThreadYield:
            scheduler_.yield();
            break;
        case CountOnes:
        case LeadingZeros:
        case TrailingZeros:
        case ReverseBits:
        case ByteSwap:
        case RotateLeft:
        case RotateRight: {
            bool rotate = in.raw == RotateLeft || in.raw == RotateRight;
            result.integer = cfg::evaluate_scalar_bits(in.raw, operand(0).integer,
                                                       module_.types.numeric(element).bits,
                                                       rotate ? operand(1).integer : 0);
            break;
        }
        case FloatBits:
            result.integer = cfg::float_to_bits(operand(0).floating,
                                                cfg::float_format_of(module_.types, element));
            break;
        case FloatFromBits:
            result.floating = cfg::float_from_bits(operand(0).integer,
                                                   cfg::float_format_of(module_.types, element));
            break;
        case FloatSqrt:
        case FloatFma:
        case FloatFloor:
        case FloatCeil:
        case FloatTrunc:
        case FloatRound:
        case FloatRoundEven:
        case FloatAbs:
        case FloatCopySign:
        case FloatMinimum:
        case FloatMaximum:
        case FloatMinimumNumber:
        case FloatMaximumNumber: {
            double a = operand(0).floating;
            double b = in.operands.size() > 1 ? operand(1).floating : 0;
            double c = in.operands.size() > 2 ? operand(2).floating : 0;
            auto format = cfg::float_format_of(module_.types, element);
            if (!gpu_flush_ || format == cfg::FloatFormat::Binary64) {
                result.floating = cfg::evaluate_scalar_float(in.raw, format, a, b, c);
            } else {
                result.floating = format == cfg::FloatFormat::Binary32 ? gpu_float(in.raw, a, b, c)
                                  : format == cfg::FloatFormat::Binary16
                                      ? gpu_half(in.raw, a, b, c)
                                      : gpu_brain(in.raw, a, b, c);
            }
            break;
        }
        case MonotonicNanoseconds:
            result.integer = scheduler_.now();
            break;
        case X86Crc32c:
            result.integer =
                cfg::arm64::crc32(static_cast<uint32_t>(operand(0).integer), operand(1).integer,
                                  module_.types.numeric(element).bits / 8, true);
            break;
        case X86Pdep:
        case X86Pext: {
            auto value = operand(0).integer, mask = operand(1).integer;
            uint64_t bit = 1;
            while (mask) {
                auto low = mask & (~mask + 1);
                if (in.raw == X86Pdep ? (value & bit) : (value & low)) {
                    result.integer |= in.raw == X86Pdep ? low : bit;
                }
                mask &= mask - 1;
                bit <<= 1;
            }
            break;
        }
        case Arm64Sha256h:
        case Arm64Sha256h2:
        case Arm64Sha256su0:
        case Arm64Sha256su1:
        case X86Sha256rnds2:
        case X86Sha256msg1:
        case X86Sha256msg2:
            result = sha256_instruction(in.raw, operand);
            break;
        case X86Rdtsc:
            result.integer = static_cast<uint64_t>(scheduler_.now());
            break;
        case X86Rdtscp: {
            Value ticks, auxiliary;
            ticks.integer = static_cast<uint64_t>(scheduler_.now());
            result.elements = {ticks, auxiliary};
            break;
        }
        case X86Pause:
        case X86Lfence:
        case X86Sfence:
        case X86Mfence:
            break;
        case Arm64Crc32:
        case Arm64Crc32c:
        case Arm64Sdot:
        case Arm64Udot:
        case Arm64Usdot:
        case Arm64Smmla:
        case Arm64Ummla:
        case Arm64Usmmla:
        case Arm64Tbl:
        case Arm64Tbx:
        case Arm64Sqrdmulh:
        case Arm64Frecpe:
        case Arm64Frsqrte:
        case Arm64Aese:
        case Arm64Aesd:
        case Arm64Aesmc:
        case Arm64Aesimc:
        case Arm64Pmull:
        case Arm64VirtualCounter:
        case Arm64CounterFrequency:
        case Arm64Isb:
            result = arm64_instruction(in, element, operand);
            break;
        case Arm64Dmb:
        case Arm64Dsb: {
            // Barriers order nothing the interpreter can observe; their domain is checked.
            auto domain = operand(0).integer;
            if (domain > 15 || !((0xeeeeu >> domain) & 1)) {
                trap(in.span, "invalid barrier domain");
            }
            break;
        }
        case CompilerFence:
            if (!cfg::atomic_ordering_allowed(AtomicFence, false, operand(0).integer)) {
                trap(in.span, "invalid atomic memory ordering");
            }
            break;
        case LaneBits: {
            auto vector = operand(0);
            const auto& lanes = vector.elements.at(0).elements;
            for (size_t i = 0; i < lanes.size(); ++i) {
                result.integer |= uint64_t(lanes[i].integer != 0) << i;
            }
            break;
        }
        case EnumBits:
            // Values hold the case index; the representation is its raw value.
            result.integer = module_.types.enumeration(element).raw_values.at(operand(0).integer);
            break;
        case AssumeInitialized:
            break;
        case Address:
            result.integer = memory_.expose(address(0));
            break;
        case FromAddress:
            result.address = memory_.from_exposed(operand(0).integer, element);
            break;
        case WithAddress:
        case WithAddressConst: {
            auto pointer = address(0);
            pointer.type = element;
            result.address = memory_.with_address(pointer, operand(1).integer);
            break;
        }
        case ByteOffset:
        case ByteOffsetConst: {
            auto pointer = address(0);
            pointer.type = element;
            result.address =
                memory_.byte_offset(pointer, target_int(operand(1).integer), "raw.byte_offset");
            break;
        }
        case IsAligned: {
            auto alignment = operand(1).integer;
            if (!alignment || (alignment & (alignment - 1))) {
                trap(in.span, "raw.is_aligned needs a power-of-two alignment");
            }
            auto pointer = address(0);
            result.integer =
                (!pointer.root && !pointer.region) || memory_.aligned(pointer, alignment);
            break;
        }
        case Distance:
            if (!memory_.size_of(element)) {
                trap(in.span, "raw.distance of zero-size elements");
            }
            result.integer =
                std::bit_cast<uint64_t>(memory_.distance(address(0), address(1), element));
            break;
        case ContainerOf:
        case ContainerOfConst: {
            auto pointer = address(0);
            pointer.type = element;
            result.address = memory_.byte_offset(
                pointer, -static_cast<int64_t>(memory_.offset_of(element, in.variant)),
                "raw.container_of");
            break;
        }
        case Prefetch:
        case PrefetchWrite:
            break; // A cache hint never inspects the pointed-to storage.
        case VolatileLoad: {
            auto target = memory_.raw(address(0));
            target.type = element;
            result = memory_.read(target, element);
            break;
        }
        case VolatileStore: {
            auto target = memory_.raw(address(0));
            target.type = element;
            memory_.write(target, element, operand(1));
            break;
        }
        case CpuSupports:
            // The build's features, never the host's: runs and recordings replay anywhere.
            result.integer =
                operand(0).integer < cpu_feature_table().size() &&
                module_.target.cpu_features.contains(static_cast<CpuFeature>(operand(0).integer));
            break;
        case GpuAvailable:
            result.integer = 1;
            break;
        case GpuAllocate:
            result.address = memory_.allocate_gpu(operand(0).integer, operand(1).integer);
            break;
        case GpuRelease:
            memory_.deallocate_gpu(address(0), operand(1).integer, operand(2).integer);
            break;
        case GpuDispatch:
            result.integer = dispatch(in, fn, locals, depth);
            break;
        case GpuEncode:
            result.integer = encode(in, fn, locals);
            break;
        case GpuQueue:
            result.integer = next_gpu_queue_++;
            break;
        case GpuQueueRelease:
            break;
        case GpuWait:
            result.integer = gpu_batch(in.span, operand(0).integer).status;
            break;
        case GpuTimingMark: {
            auto& batch = gpu_batch(in.span, operand(0).integer);
            if (!batch.open) {
                trap(in.span, "GPU timing marker after submission");
            }
            if (batch.status == YUGO_GPU_SUCCESS && !batch.ranges.mark(operand(1).integer != 0)) {
                batch.status = YUGO_GPU_EXECUTION_FAILED;
            }
            break;
        }
        case GpuTimingCount:
            result.integer = gpu_batch(in.span, operand(0).integer).ranges.count;
            break;
        case GpuWaitProfiled:
        case GpuTimingRange: {
            // Execution is simulated. Never substitute interpreter time for device time.
            auto& batch = gpu_batch(in.span, operand(0).integer);
            result.elements.resize(3);
            result.elements[0].integer = batch.status;
            if (in.raw == GpuTimingRange && operand(1).integer >= batch.ranges.count) {
                result.elements[0].integer = YUGO_GPU_EXECUTION_FAILED;
            }
            break;
        }
        case GpuFinished:
            gpu_batch(in.span, operand(0).integer);
            result.integer = 1;
            break;
        case GpuWatch:
            gpu_batch(in.span, operand(0).integer);
            result.integer = 0;
            break;
        case GpuNextCompletion:
            trap(in.span, "no GPU batch is being watched", true);
        case GpuAddress:
            result.integer = memory_.gpu_handle(address(0));
            break;
        case GpuPointer:
            result.address = memory_.gpu_pointer(operand(0).integer, element);
            break;
        case GpuBarrier:
            gpu_barrier(in);
            break;
        case MetalSimdSum:
        case GpuSubgroup:
        case GpuSubgroupBallot: {
            std::vector<Value> operands;
            for (size_t i = 0; i < in.operands.size(); ++i) {
                operands.push_back(operand(i));
            }
            result = gpu_subgroup(in, element, operands);
            break;
        }
        case GpuAtomic:
        case GpuAtomicCompareExchange:
        case GpuAtomicLoad:
        case GpuAtomicStore: {
            std::vector<Value> operands;
            for (size_t i = 0; i < in.operands.size(); ++i) {
                operands.push_back(operand(i));
            }
            result = gpu_atomic(in, element, operands);
            break;
        }
        case GpuMatrixMultiply:
        case GpuMatrixConvert:
        case GpuMatrixReduce:
        case GpuMatrixLoad:
        case GpuMatrixStore: {
            std::vector<Value> operands;
            for (size_t i = 0; i < in.operands.size(); ++i) {
                operands.push_back(operand(i));
            }
            result = gpu_matrix(in, operands);
            break;
        }
        case GpuMatrixCoordinate:
            result.integer = gpu_matrix_coordinate(in, element, operand(0).integer);
            break;
        case GpuTextureRead:
        case GpuTextureSample:
            trap(in.span, "texture operations require a fragment shader");
        case GpuAligned: {
            auto bytes = target_int(operand(1).integer);
            result.integer = bytes > 0 && memory_.aligned(address(0), uint64_t(bytes));
            break;
        }
        case AvailableParallelism:
            result.integer = 4;
            break;
        case None:
            trap(in.span, "invalid raw memory operation");
        }
        return result;
    }
    std::vector<int8_t> collective_;
    bool collective(size_t index) {
        collective_.resize(module_.entries.size(), -1);
        if (collective_[index] >= 0) {
            return collective_[index];
        }
        std::vector<bool> seen(module_.functions.size());
        std::vector<uint32_t> work{module_.entries[index].function.value};
        seen[work.back()] = true;
        bool found = false;
        while (!work.empty() && !found) {
            auto function = work.back();
            work.pop_back();
            for (const auto& block : module_.functions[function].blocks) {
                for (const auto& in : block.instructions) {
                    found |= in.op == Op::Raw &&
                             (cfg::raw_collective(in.raw) || cfg::raw_matrix(in.raw));
                    if (in.op == Op::Call && in.callee && !seen[in.callee.value]) {
                        seen[in.callee.value] = true;
                        work.push_back(in.callee.value);
                    }
                }
            }
        }
        collective_[index] = found;
        return found;
    }
    // A simulated GPU thread and its group (threaded simulation). The group outlives
    // its dispatching thread's frame: an aborted interpretation unwinds them separately.
    struct GpuThread {
        uint64_t position[3] = {};
        uint64_t global = 0;
        uint32_t lane = 0, subgroup = 0;
        std::vector<Value> arguments;
        Scheduler::ThreadId id = 0;
        uint64_t passed = 0, subgroup_passed = 0;
        bool finished = false;
    };
    struct SubgroupWait {
        uint64_t generation = 0;
        size_t arrived = 0, opener = 0;
        std::vector<uint64_t> site;
        std::vector<Value> values, operands;
        std::vector<std::vector<Value>> inputs;
        struct Lane {
            Value value;
            const char* trap = nullptr;
        };
        std::vector<Lane> results;
        std::vector<size_t> waiting;
    };
    struct GpuGroup {
        std::vector<GpuThread> threads;
        size_t running = 0;
        Scheduler::ThreadId dispatcher = 0;
        std::exception_ptr failure;
        uint64_t generation = 0;
        size_t arrived = 0, opener = 0;
        std::vector<size_t> waiting;
        std::vector<uint64_t> site;
        std::vector<uint64_t> memory;
        uint32_t width = 32;
        std::vector<SubgroupWait> subgroups;
    };
    static inline thread_local GpuGroup* gpu_group_ = nullptr;
    static inline thread_local size_t gpu_member_ = 0;
    static std::string gpu_thread_suffix(const uint64_t position[3]) {
        return " (GPU thread " + position_text(position) + ")";
    }
    // Simulated GPU threads: recycled host threads outside the program's live-thread limit.
    static constexpr Scheduler::SpawnOptions gpu_thread_options{size_t{8} << 20, false, true};
    void run_group(SourceSpan span, FunctionId function, GpuGroup members, bool flushing,
                   unsigned depth) {
        auto group = std::make_shared<GpuGroup>(std::move(members));
        group->dispatcher = scheduler_.current();
        size_t started = 0;
        for (size_t t = 0; t < group->threads.size(); ++t) {
            auto id = scheduler_.spawn(
                [this, group, t, function, flushing, depth]() {
                    auto self = scheduler_.current();
                    auto& member = group->threads[t];
                    gpu_flush_ = flushing;
                    gpu_group_ = group.get();
                    gpu_member_ = t;
                    RaceDetector::Running running(member.global);
                    try {
                        call(function, member.arguments, depth + 1);
                        member.finished = true;
                        if (group->arrived) {
                            // Hardware would let the waiting threads pass without it, or hang.
                            throw Trap{module_.functions[function.value].span,
                                       "GPU thread finished while other threads of its group "
                                       "wait at a barrier"};
                        }
                        if (group->subgroups[member.subgroup].arrived) {
                            throw Trap{module_.functions[function.value].span,
                                       "GPU thread finished while other threads of its subgroup "
                                       "wait at a subgroup operation"};
                        }
                    } catch (const Scheduler::Abort&) {
                    } catch (Trap& failure) {
                        if (!failure.limit) {
                            failure.message += gpu_thread_suffix(member.position);
                        }
                        fail_group(*group, std::make_exception_ptr(failure));
                    } catch (...) {
                        fail_group(*group, std::current_exception());
                    }
                    member.finished = true;
                    gpu_group_ = nullptr;
                    threads_[self].finished = true;
                    if (--group->running == 0) {
                        scheduler_.wake(group->dispatcher);
                    }
                },
                gpu_thread_options);
            if (!id) {
                break;
            }
            threads_.resize(std::max<size_t>(threads_.size(), *id + 1));
            threads_[*id] = ThreadRecord{};
            group->threads[t].id = *id;
            ++started;
        }
        group->running = started;
        if (started < group->threads.size()) {
            group->threads.resize(started);
            fail_group(*group,
                       std::make_exception_ptr(
                           Trap{span, "the GPU simulator could not start a thread", {}, {}, true}));
        }
        // A thread cancelled before it starts never runs its body: after a failure, wait by
        // yielding until the scheduler has finished every thread.
        auto finished = [&] {
            for (const auto& member : group->threads) {
                if (!scheduler_.finished(member.id)) {
                    return false;
                }
            }
            return true;
        };
        while (!finished()) {
            if (group->failure) {
                scheduler_.yield();
            } else {
                scheduler_.block();
            }
        }
        for (const auto& member : group->threads) {
            scheduler_.reap(member.id);
        }
        if (group->failure) {
            std::rethrow_exception(group->failure);
        }
    }
    // Unsafe code can evade uniformity analysis. Require every thread to reach the
    // same barrier and reject any thread finishing before it.
    void gpu_barrier(const Instruction& in) {
        auto* group = gpu_group_;
        if (!group) {
            trap(in.span, RaceDetector::thread() ? "a barrier needs the threaded GPU simulation"
                                                 : "GPU operations run only in kernels");
        }
        auto self = gpu_member_;
        auto site = call_site();
        for (const auto& member : group->threads) {
            if (member.finished && member.passed == group->generation) {
                trap(in.span, "GPU thread " + position_text(member.position) +
                                  " of this group finished without reaching this barrier");
            }
        }
        if (!group->arrived) {
            group->site = std::move(site);
            group->opener = self;
        } else if (site != group->site) {
            trap(in.span, "threads of a group reached different barriers: GPU thread " +
                              position_text(group->threads[group->opener].position) +
                              " waits at another one");
        }
        size_t unfinished = 0;
        for (const auto& member : group->threads) {
            unfinished += !member.finished;
        }
        if (++group->arrived == unfinished) {
            ++group->generation;
            group->arrived = 0;
            for (auto region : group->memory) {
                races_.barrier(region);
            }
            for (auto waiter : group->waiting) {
                scheduler_.wake(group->threads[waiter].id);
            }
            group->waiting.clear();
        } else {
            group->waiting.push_back(self);
            auto generation = group->generation;
            while (group->generation == generation) {
                scheduler_.block();
            }
        }
        ++group->threads[self].passed;
    }
    std::vector<uint64_t> call_site() {
        std::vector<uint64_t> site;
        for (const auto& frame : threads_[scheduler_.current()].frames) {
            site.push_back(uint64_t(frame.function.value) << 40 | uint64_t(frame.block) << 20 |
                           frame.instruction);
        }
        return site;
    }
    template <class Open, class Arrive, class Complete>
    Value subgroup_rendezvous(const Instruction& in, Open open, Arrive arrive, Complete complete) {
        auto* group = gpu_group_;
        if (!group) {
            trap(in.span, RaceDetector::thread()
                              ? "a subgroup operation needs the threaded GPU simulation"
                              : "GPU operations run only in kernels");
        }
        auto self = gpu_member_;
        auto& member = group->threads[self];
        auto& wait = group->subgroups[member.subgroup];
        size_t first = size_t(member.subgroup) * group->width;
        size_t present = std::min<size_t>(group->width, group->threads.size() - first);
        auto site = call_site();
        for (size_t l = 0; l < present; ++l) {
            const auto& lane = group->threads[first + l];
            if (lane.finished && lane.subgroup_passed == wait.generation) {
                trap(in.span, "GPU thread " + position_text(lane.position) +
                                  " of this subgroup finished without reaching this subgroup "
                                  "operation");
            }
        }
        if (!wait.arrived) {
            wait.site = std::move(site);
            wait.opener = self;
            open(wait, present);
        } else if (site != wait.site) {
            trap(in.span, "threads of a subgroup reached different subgroup operations: GPU "
                          "thread " +
                              position_text(group->threads[wait.opener].position) +
                              " waits at another one");
        }
        arrive(wait, member.lane);
        if (++wait.arrived == present) {
            wait.results = complete(wait, group->width);
            ++wait.generation;
            wait.arrived = 0;
            for (auto waiter : wait.waiting) {
                scheduler_.wake(group->threads[waiter].id);
            }
            wait.waiting.clear();
        } else {
            wait.waiting.push_back(self);
            auto generation = wait.generation;
            while (wait.generation == generation) {
                scheduler_.block();
            }
        }
        ++member.subgroup_passed;
        const auto& result = wait.results[member.lane];
        if (result.trap) {
            trap(in.span, result.trap);
        }
        return result.value;
    }
    Value gpu_subgroup(const Instruction& in, TypeId element, const std::vector<Value>& operands) {
        // Only the generic operation takes a kind and an auxiliary operand.
        // Simulate Metal's f32 reduction with the fixed tree. Native rounding may differ.
        bool generic = in.raw == cfg::RawOp::GpuSubgroup;
        if (in.raw == cfg::RawOp::MetalSimdSum) {
            element = builtin(Builtin::F32);
        }
        return subgroup_rendezvous(
            in,
            [&](SubgroupWait& wait, size_t present) {
                wait.values.assign(present, {});
                wait.operands.assign(present, {});
            },
            [&](SubgroupWait& wait, uint32_t lane) {
                wait.values[lane] = operands[generic ? 1 : 0];
                if (generic) {
                    wait.operands[lane] = operands[2];
                }
            },
            [&](const SubgroupWait& wait, uint32_t width) {
                auto kind = generic ? operands[0].integer : uint64_t(cfg::GpuSubgroupKind::Sum);
                return subgroup_results(in, element, kind, wait, width);
            });
    }
    // Match GPU reduction order: lane-xor butterflies, absent lanes adding -0.0,
    // and Hillis-Steele prefix sums. Float reassociation would change result bits.
    std::vector<SubgroupWait::Lane> subgroup_results(const Instruction& in, TypeId element,
                                                     uint64_t code, const SubgroupWait& wait,
                                                     uint32_t width) {
        using Kind = cfg::GpuSubgroupKind;
        const auto& values = wait.values;
        size_t present = values.size();
        std::vector<SubgroupWait::Lane> results(present);
        if (in.raw == cfg::RawOp::GpuSubgroupBallot) {
            uint64_t bits = 0;
            for (size_t l = 0; l < present; ++l) {
                bits |= uint64_t(values[l].integer != 0) << l;
            }
            for (auto& result : results) {
                result.value.integer = bits;
            }
            return results;
        }
        auto kind = Kind(code);
        const auto& types = module_.types;
        bool floating = types.floating(element);
        bool boolean = element == builtin(Builtin::Bool);
        auto bits = floating || boolean ? 32u : types.numeric(element).bits;
        bool is_signed = !floating && !boolean && types.numeric(element).is_signed;
        auto mask = scalar_mask(bits);
        auto binary = [&](Binary op, const Value& a, const Value& b) {
            Instruction instruction;
            instruction.op = Op::Binary;
            instruction.binary = op;
            instruction.span = in.span;
            return arithmetic(instruction, element, a, b);
        };
        auto signed_value = [&](const Value& value) -> int64_t {
            return is_signed ? scalar_signed_value(value.integer & mask, bits)
                             : int64_t(value.integer & mask);
        };
        auto exact = [&](SubgroupWait::Lane& lane, int64_t value) {
            bool fits = is_signed ? value >= INT32_MIN && value <= INT32_MAX
                                  : value >= 0 && value <= int64_t(UINT32_MAX);
            if (!fits && module_.overflow_checked) {
                lane.trap = "integer overflow";
            }
            lane.value.integer = uint64_t(value) & mask;
        };
        auto choose = [&](const Value& a, const Value& b, bool maximum) {
            return gpu_choose(in, element, a, b, maximum);
        };
        auto butterfly = [&](auto combine) {
            std::vector<Value> current = values;
            for (uint32_t offset = width / 2; offset > 0; offset >>= 1) {
                std::vector<Value> next = current;
                for (size_t l = 0; l < present; ++l) {
                    auto partner = l ^ offset;
                    next[l] = combine(current[l], partner < present ? &current[partner] : nullptr);
                }
                current = std::move(next);
            }
            return current;
        };
        auto prefix = [&]() {
            std::vector<Value> current = values;
            for (uint32_t offset = 1; offset < width; offset <<= 1) {
                std::vector<Value> next = current;
                for (size_t l = offset; l < present; ++l) {
                    next[l] = binary(Binary::Add, current[l], current[l - offset]);
                }
                current = std::move(next);
            }
            return current;
        };
        auto lane_of = [&](size_t l) { return wait.operands[l].integer & 0xffffffffu; };
        switch (kind) {
        case Kind::Sum:
        case Kind::Min:
        case Kind::Max:
            if (floating) {
                Value negative_zero;
                negative_zero.floating = -0.0;
                auto reduced = butterfly([&](const Value& own, const Value* other) {
                    if (kind == Kind::Sum) {
                        return binary(Binary::Add, own, other ? *other : negative_zero);
                    }
                    return other ? choose(own, *other, kind == Kind::Max) : own;
                });
                for (size_t l = 0; l < present; ++l) {
                    // The high lanes of an incomplete butterfly can miss partners.
                    results[l].value = reduced[present == width ? l : 0];
                }
            } else {
                int64_t total = signed_value(values[0]);
                for (size_t l = 1; l < present; ++l) {
                    auto value = signed_value(values[l]);
                    total = kind == Kind::Sum   ? total + value
                            : kind == Kind::Min ? std::min(total, value)
                                                : std::max(total, value);
                }
                for (auto& result : results) {
                    exact(result, total);
                }
            }
            break;
        case Kind::And:
        case Kind::Or:
        case Kind::Xor: {
            uint64_t total = values[0].integer & mask;
            for (size_t l = 1; l < present; ++l) {
                auto value = values[l].integer & mask;
                total = kind == Kind::And  ? total & value
                        : kind == Kind::Or ? total | value
                                           : total ^ value;
            }
            for (auto& result : results) {
                result.value.integer = total;
            }
            break;
        }
        case Kind::Broadcast:
        case Kind::Shuffle:
            for (size_t l = 0; l < present; ++l) {
                auto source = lane_of(l);
                if (source >= present) {
                    results[l].trap = "subgroup lane out of range";
                    results[l].value = values[l];
                } else {
                    results[l].value = values[source];
                }
            }
            break;
        case Kind::BroadcastFirst:
            for (auto& result : results) {
                result.value = values[0];
            }
            break;
        case Kind::ShuffleDown:
        case Kind::ShuffleUp:
        case Kind::ShuffleXor:
            for (size_t l = 0; l < present; ++l) {
                auto amount = lane_of(l);
                uint64_t source = kind == Kind::ShuffleDown
                                      ? (amount < present - l ? l + amount : l)
                                  : kind == Kind::ShuffleUp ? (amount <= l ? l - amount : l)
                                                            : l ^ amount;
                results[l].value = values[source < present ? source : l];
            }
            break;
        case Kind::InclusiveSum:
        case Kind::ExclusiveSum:
            if (floating) {
                auto inclusive = prefix();
                for (size_t l = 0; l < present; ++l) {
                    if (kind == Kind::InclusiveSum) {
                        results[l].value = inclusive[l];
                    } else if (l) {
                        results[l].value = inclusive[l - 1];
                    } else {
                        results[l].value.floating = 0.0;
                    }
                }
            } else {
                int64_t running = 0;
                for (size_t l = 0; l < present; ++l) {
                    auto value = signed_value(values[l]);
                    exact(results[l], kind == Kind::InclusiveSum ? running + value : running);
                    running += value;
                }
            }
            break;
        }
        return results;
    }
    const DeviceCapabilities& matrix_capabilities() const {
        return module_.device_capabilities();
    }
    struct FragmentShape {
        cfg::MatrixRole role = cfg::MatrixRole::None;
        TypeId element;
        uint32_t lanes = 0;
    };
    FragmentShape fragment_shape(TypeId type) const {
        const auto& record = module_.types.record(type);
        auto lanes = module_.types.array(record.fields[0].type);
        return {record.matrix, lanes.element, static_cast<uint32_t>(lanes.count)};
    }
    std::vector<double> matrix_gather(TypeId type, const std::vector<const Value*>& lanes) const {
        const auto& matrix = matrix_capabilities().matrix;
        auto shape = fragment_shape(type);
        std::vector<double> elements(size_t(matrix.side) * matrix.side);
        for (uint32_t l = 0; l < lanes.size(); ++l) {
            for (uint32_t k = 0; k < shape.lanes; ++k) {
                auto at = cfg::matrix_coordinate(matrix.layout, shape.role, l, k);
                elements[size_t(at.row) * matrix.side + at.column] =
                    lanes[l]->elements[0].elements[k].floating;
            }
        }
        return elements;
    }
    Value matrix_scatter(TypeId type, const std::vector<double>& elements, uint32_t lane) const {
        const auto& matrix = matrix_capabilities().matrix;
        auto shape = fragment_shape(type);
        Value fragment;
        fragment.elements.resize(1);
        fragment.elements[0].elements.resize(shape.lanes);
        for (uint32_t k = 0; k < shape.lanes; ++k) {
            auto at = cfg::matrix_coordinate(matrix.layout, shape.role, lane, k);
            fragment.elements[0].elements[k].floating =
                elements[size_t(at.row) * matrix.side + at.column];
        }
        return fragment;
    }
    // Apple matrix accumulations use k-ordered FMA: f32 in GPU binary32, f16 in half,
    // bf16 in binary32 with one final rounding. Bound targets need only a conforming result.
    std::vector<double> matrix_product(const std::vector<double>& a, const std::vector<double>& b,
                                       const std::vector<double>& c,
                                       cfg::FloatFormat accumulator) const {
        using enum cfg::RawOp;
        const auto& matrix = matrix_capabilities().matrix;
        bool apple = matrix.arithmetic == MatrixArithmetic::AppleSimdgroup;
        bool once = apple && accumulator == cfg::FloatFormat::BFloat16;
        auto step = once ? cfg::FloatFormat::Binary32 : accumulator;
        auto fma = [&](double x, double y, double z) {
            if (apple && step == cfg::FloatFormat::Binary16) {
                return gpu_half(FloatFma, x, y, z);
            }
            if (apple && step == cfg::FloatFormat::Binary32 && gpu_flush_) {
                return gpu_float(FloatFma, x, y, z);
            }
            return cfg::evaluate_scalar_float(FloatFma, step, x, y, z);
        };
        size_t side = matrix.side;
        std::vector<double> d(side * side);
        for (size_t i = 0; i < side; ++i) {
            for (size_t j = 0; j < side; ++j) {
                double sum = c[i * side + j];
                for (size_t k = 0; k < side; ++k) {
                    sum = fma(a[i * side + k], b[k * side + j], sum);
                }
                d[i * side + j] = once ? gpu_narrow16(sum, accumulator) : sum;
            }
        }
        return d;
    }
    // Break equal-value ties by signed bit patterns and canonicalize NaNs so reduction
    // order cannot change the result.
    Value gpu_choose(const Instruction& in, TypeId element, const Value& a, const Value& b,
                     bool maximum) {
        auto format = cfg::float_format_of(module_.types, element);
        if (std::isnan(a.floating) || std::isnan(b.floating)) {
            Value nan;
            nan.floating = format == cfg::FloatFormat::Binary16 ? cfg::widen16(0x7e00, format)
                           : format == cfg::FloatFormat::BFloat16
                               ? cfg::widen16(0x7fc0, format)
                               : cfg::binary32_to_double(0x7fc00000u);
            return nan;
        }
        Instruction less;
        less.op = Op::Binary;
        less.binary = Binary::Less;
        less.span = in.span;
        if (arithmetic(less, element, a, b).integer) {
            return maximum ? b : a;
        }
        if (arithmetic(less, element, b, a).integer) {
            return maximum ? a : b;
        }
        auto bits = [&](const Value& value) -> int32_t {
            return cfg::narrow_float(format)
                       ? int16_t(cfg::float_to_bits(value.floating, format))
                       : std::bit_cast<int32_t>(static_cast<float>(value.floating));
        };
        return (bits(a) < bits(b)) != maximum ? a : b;
    }
    std::vector<SubgroupWait::Lane> matrix_results(const Instruction& in, const SubgroupWait& wait,
                                                   uint32_t width) {
        using enum cfg::RawOp;
        const auto& inputs = wait.inputs;
        size_t present = inputs.size();
        std::vector<SubgroupWait::Lane> results(present);
        if (present != width) {
            // Unreachable: dispatches of these kernels have full subgroups (prepare_dispatch).
            for (auto& result : results) {
                result.trap = "subgroup matrix operations need full subgroups";
            }
            return results;
        }
        TypeId t{in.element_type.value}, u{in.target_type.value};
        auto lanes = [&](size_t operand, int field) {
            std::vector<const Value*> values;
            for (const auto& lane : inputs) {
                values.push_back(field < 0 ? &lane[operand] : &lane[operand].elements[field]);
            }
            return values;
        };
        auto scatter = [&](TypeId type, const std::vector<double>& elements) {
            for (uint32_t l = 0; l < present; ++l) {
                results[l].value = matrix_scatter(type, elements, l);
            }
        };
        switch (in.raw) {
        case GpuMatrixLoad:
        case GpuMatrixStore: {
            size_t pointer = in.raw == GpuMatrixLoad ? 0 : 1;
            for (size_t l = 1; l < present; ++l) {
                if (!memory_.equal(inputs[l][pointer].address, inputs[0][pointer].address) ||
                    inputs[l][pointer + 1].integer != inputs[0][pointer + 1].integer ||
                    inputs[l][pointer + 2].integer != inputs[0][pointer + 2].integer) {
                    for (auto& result : results) {
                        result.trap = "the lanes of a subgroup passed different memory to one "
                                      "fragment load or store";
                    }
                    break;
                }
            }
            break;
        }
        case GpuMatrixMultiply: {
            const auto& pair = module_.types.record(t);
            auto a = matrix_gather(pair.fields[0].type, lanes(0, 0));
            auto b = matrix_gather(pair.fields[1].type, lanes(0, 1));
            auto c = matrix_gather(u, lanes(1, -1));
            scatter(u,
                    matrix_product(a, b, c,
                                   cfg::float_format_of(module_.types, fragment_shape(u).element)));
            break;
        }
        case GpuMatrixConvert: {
            auto elements = matrix_gather(t, lanes(0, -1));
            auto from = fragment_shape(t).element, to = fragment_shape(u).element;
            for (auto& element : elements) {
                Value value;
                value.floating = element;
                element = cast(in, from, to, value).floating;
            }
            scatter(u, elements);
            break;
        }
        case GpuMatrixReduce: {
            // Rows reduce by the balanced pairwise tree over their columns in order; minimum and
            // maximum are order-free (gpu_choose).
            using Kind = cfg::GpuMatrixReduceKind;
            auto kind = Kind(inputs[0][0].integer);
            auto element = fragment_shape(t).element;
            auto elements = matrix_gather(t, lanes(1, -1));
            size_t side = matrix_capabilities().matrix.side;
            Instruction add;
            add.op = Op::Binary;
            add.binary = Binary::Add;
            add.span = in.span;
            for (size_t r = 0; r < side; ++r) {
                std::vector<Value> row(side);
                for (size_t c = 0; c < side; ++c) {
                    row[c].floating = elements[r * side + c];
                }
                while (row.size() > 1) {
                    std::vector<Value> next(row.size() / 2);
                    for (size_t c = 0; c < next.size(); ++c) {
                        next[c] = kind == Kind::Sum
                                      ? arithmetic(add, element, row[2 * c], row[2 * c + 1])
                                      : gpu_choose(in, element, row[2 * c], row[2 * c + 1],
                                                   kind == Kind::Maximum);
                    }
                    row = std::move(next);
                }
                std::fill_n(elements.begin() + r * side, side, row[0].floating);
            }
            scatter(t, elements);
            break;
        }
        default:
            break;
        }
        return results;
    }
    Address matrix_element(const Instruction& in, const Value& base, TypeId element, int64_t stride,
                           bool transposed, cfg::MatrixCoordinate at) {
        auto row = transposed ? at.column : at.row, column = transposed ? at.row : at.column;
        auto offset = static_cast<__int128>(row) * stride + column;
        if (offset > INT64_MAX || offset < INT64_MIN) {
            trap(in.span, "raw pointer offset overflow");
        }
        return memory_.offset(base.address, element, static_cast<int64_t>(offset));
    }
    // A subgroup matrix operation in the threaded simulation. Loads and stores access memory
    // from each lane's own thread, which the race detector attributes to it.
    Value gpu_matrix(const Instruction& in, const std::vector<Value>& operands) {
        using enum cfg::RawOp;
        auto result = subgroup_rendezvous(
            in, [&](SubgroupWait& wait, size_t present) { wait.inputs.assign(present, {}); },
            [&](SubgroupWait& wait, uint32_t lane) { wait.inputs[lane] = operands; },
            [&](const SubgroupWait& wait, uint32_t width) {
                return matrix_results(in, wait, width);
            });
        if (in.raw != GpuMatrixLoad && in.raw != GpuMatrixStore) {
            return result;
        }
        TypeId t{in.element_type.value}, u{in.target_type.value};
        const auto& matrix = matrix_capabilities().matrix;
        auto shape = fragment_shape(t);
        auto lane = gpu_group_->threads[gpu_member_].lane;
        bool load = in.raw == GpuMatrixLoad;
        const auto& base = operands[load ? 0 : 1];
        auto stride = std::bit_cast<int64_t>(operands[load ? 1 : 2].integer);
        bool transposed = operands[load ? 2 : 3].integer != 0;
        if (load) {
            result.elements.assign(1, {});
            result.elements[0].elements.resize(shape.lanes);
        }
        for (uint32_t k = 0; k < shape.lanes; ++k) {
            auto at = cfg::matrix_coordinate(matrix.layout, shape.role, lane, k);
            auto address = matrix_element(in, base, u, stride, transposed, at);
            if (load) {
                result.elements[0].elements[k] = memory_.read(address, u);
            } else {
                memory_.write(address, u, operands[0].elements[0].elements[k]);
            }
        }
        return result;
    }
    uint64_t gpu_matrix_coordinate(const Instruction& in, TypeId type, uint64_t element) {
        if (!gpu_group_) {
            trap(in.span, "GPU operations run only in kernels");
        }
        auto lane = gpu_group_->threads[gpu_member_].lane;
        auto at =
            cfg::matrix_coordinate(matrix_capabilities().matrix.layout, fragment_shape(type).role,
                                   lane, static_cast<uint32_t>(element));
        return uint64_t(at.row) << 16 | at.column;
    }
    static std::string position_text(const uint64_t position[3]) {
        return "(" + std::to_string(position[0]) + ", " + std::to_string(position[1]) + ", " +
               std::to_string(position[2]) + ")";
    }
    void fail_group(GpuGroup& group, std::exception_ptr failure) {
        if (group.failure) {
            return;
        }
        group.failure = std::move(failure);
        auto self = scheduler_.current();
        for (const auto& member : group.threads) {
            if (member.id && member.id != self) {
                scheduler_.cancel(member.id);
            }
        }
        scheduler_.wake(group.dispatcher);
    }
    struct PreparedDispatch {
        SourceSpan span;
        uint64_t kernel = 0;
        int64_t grid[3] = {}, group[3] = {};
        std::vector<Value> values;
        std::vector<uint64_t> regions;
    };
    struct GpuBatch {
        uint32_t status = YUGO_GPU_SUCCESS;
        bool open = true;
        gpu::TimingRanges ranges;
        std::vector<PreparedDispatch> dispatches;
    };
    GpuBatch& gpu_batch(SourceSpan span, uint64_t id) {
        auto found = gpu_batches_.find(id);
        if (found == gpu_batches_.end()) {
            trap(span, "invalid GPU batch handle");
        }
        return *found->second;
    }
    uint64_t encode(const Instruction& in, const Function& fn, const std::vector<Address>& locals) {
        auto id = memory_.read(locals[in.operands[0].value], fn.locals[in.operands[0].value].type)
                      .integer;
        auto& batch = gpu_batch(in.span, id);
        if (!batch.open) {
            trap(in.span, "GPU batch encoded after its submission");
        }
        if (batch.status != YUGO_GPU_SUCCESS) {
            return batch.status;
        }
        PreparedDispatch prepared;
        auto status = prepare_dispatch(in, fn, locals, 1, prepared);
        if (status != YUGO_GPU_SUCCESS) {
            batch.status = static_cast<uint32_t>(status);
            return status;
        }
        for (auto region : prepared.regions) {
            memory_.pin_gpu(region);
        }
        batch.dispatches.push_back(std::move(prepared));
        return YUGO_GPU_SUCCESS;
    }
    Value submit(const Instruction& in, const Value& worker, Value input, unsigned depth) {
        auto target = worker.integer;
        if (!target || target >= module_.functions.size()) {
            trap(in.span, "null GPU encoder function pointer");
        }
        auto id = next_gpu_batch_++;
        gpu_batches_[id] = std::make_unique<GpuBatch>();
        Value handle;
        handle.integer = id;
        call(FunctionId{static_cast<uint32_t>(target)}, {std::move(input), std::move(handle)},
             depth + 1);
        auto& batch = gpu_batch(in.span, id);
        batch.open = false;
        if (batch.status == YUGO_GPU_SUCCESS && batch.ranges.active) {
            batch.status = YUGO_GPU_EXECUTION_FAILED;
        }
        if (batch.status == YUGO_GPU_SUCCESS) {
            for (const auto& prepared : batch.dispatches) {
                execute_dispatch(prepared, depth);
            }
        }
        for (const auto& prepared : batch.dispatches) {
            for (auto region : prepared.regions) {
                memory_.unpin_gpu(region);
            }
        }
        batch.dispatches.clear();
        Value result;
        result.owner = new_owner();
        result.owner->gpu_batch = id;
        return result;
    }
    uint64_t prepare_dispatch(const Instruction& in, const Function& fn,
                              const std::vector<Address>& locals, size_t first,
                              PreparedDispatch& prepared) {
        auto operand = [&](size_t i) {
            return memory_.read(locals[in.operands[first + i].value],
                                fn.locals[in.operands[first + i].value].type);
        };
        auto index = operand(0).integer;
        if (index >= module_.entries.size() ||
            module_.entries[index].stage != cfg::EntryStage::Compute) {
            trap(in.span, "dispatch of an invalid kernel");
        }
        const auto& kernel = module_.entries[index];
        if (fn.locals[in.operands[first + 7].value].type != kernel.arguments) {
            trap(in.span, "dispatch arguments differ from the kernel's contract");
        }
        prepared.span = in.span;
        prepared.kernel = index;
        auto& grid = prepared.grid;
        auto& group = prepared.group;
        for (size_t i = 0; i < 3; ++i) {
            grid[i] = static_cast<int64_t>(operand(1 + i).integer);
            group[i] = static_cast<int64_t>(operand(4 + i).integer);
        }
        const auto& caps = module_.device_capabilities();
        uint64_t limit = caps.max_group_threads;
        uint64_t threads = 1, total = 1;
        for (size_t i = 0; i < 3; ++i) {
            if (grid[i] < 0 || grid[i] > UINT32_MAX || group[i] < 1 ||
                static_cast<uint64_t>(group[i]) > limit) {
                return YUGO_GPU_INVALID_GRID;
            }
            threads *= static_cast<uint64_t>(group[i]);
            total *= static_cast<uint64_t>(grid[i]);
        }
        auto capacity = group_capacity(kernel);
        if (threads > limit || total > UINT32_MAX || (capacity && threads > capacity)) {
            return YUGO_GPU_INVALID_GRID;
        }
        // Whole groups of whole subgroups for kernels whose operations need every lane.
        if (requires_full_subgroups(module_, index)) {
            uint64_t width = caps.simd_width ? caps.simd_width : 32;
            for (size_t i = 0; i < 3; ++i) {
                if (grid[i] % group[i] != 0) {
                    return YUGO_GPU_INVALID_GRID;
                }
            }
            if (threads % width != 0) {
                return YUGO_GPU_INVALID_GRID;
            }
        }
        return entry_arguments(kernel, operand(7), prepared.values, prepared.regions);
    }
    uint64_t entry_arguments(const Entry& kernel, Value arguments, std::vector<Value>& values,
                             std::vector<uint64_t>& regions) {
        size_t host_count = 0;
        for (const auto& parameter : kernel.parameters) {
            host_count += parameter.argument != EntryParameter::none;
        }
        std::vector<Value> hosts;
        if (host_count == 1) {
            hosts.push_back(std::move(arguments));
        } else {
            hosts = std::move(arguments.elements);
        }
        values.assign(kernel.parameters.size(), Value{});
        for (size_t i = 0; i < kernel.parameters.size(); ++i) {
            const auto& parameter = kernel.parameters[i];
            if (parameter.group()) {
                continue;
            }
            auto& host = hosts.at(parameter.argument);
            if (parameter.kind == EntryParameter::Kind::Value) {
                values[i] = host;
                continue;
            }
            bool block = parameter.kind == EntryParameter::Kind::BlockWrite;
            bool nested = block || parameter.kind == EntryParameter::Kind::Matrix;
            auto& view = nested ? host.elements.at(0) : host;
            auto element = module_.types.span(kernel_span(module_.types, parameter)).element;
            auto base = view.address;
            if (base.region && view.span_offset) {
                base = memory_.offset(base, element, static_cast<int64_t>(view.span_offset));
            }
            if (view.integer && !memory_.gpu_resident(base, element, view.integer)) {
                return YUGO_GPU_NOT_DEVICE_MEMORY;
            }
            if (view.integer) {
                regions.push_back(memory_.raw(base).region);
            }
            if (parameter.view()) {
                Value pointer, count;
                pointer.address = base;
                pointer.address.type = element;
                count.integer = view.integer;
                values[i].elements = {std::move(pointer), std::move(count)};
                if (block) {
                    values[i].elements.push_back(host.elements.at(1));
                }
            } else {
                values[i] = host;
            }
        }
        return YUGO_GPU_SUCCESS;
    }
    uint64_t dispatch(const Instruction& in, const Function& fn, const std::vector<Address>& locals,
                      unsigned depth) {
        PreparedDispatch prepared;
        auto status = prepare_dispatch(in, fn, locals, 0, prepared);
        if (status == YUGO_GPU_SUCCESS) {
            execute_dispatch(prepared, depth);
        }
        return status;
    }
    void execute_dispatch(const PreparedDispatch& prepared, unsigned depth) {
        const auto& span = prepared.span;
        auto index = prepared.kernel;
        const auto& kernel = module_.entries[index];
        const auto& grid = prepared.grid;
        const auto& group = prepared.group;
        const auto& values = prepared.values;
        auto u32 = [](uint64_t value) {
            Value result;
            result.integer = value;
            return result;
        };
        auto index3 = [&](uint64_t x, uint64_t y, uint64_t z) {
            Value result;
            result.elements = {u32(x), u32(y), u32(z)};
            return result;
        };
        auto groups = [&](size_t i) { return (grid[i] + group[i] - 1) / group[i]; };
        struct FloatModel {
            bool& flag;
            bool saved;
            ~FloatModel() {
                flag = saved;
            }
        } model{gpu_flush_, gpu_flush_};
        const auto& caps = module_.device_capabilities();
        bool flushing = module_.device_target() && caps.flushes_f32_denormals;
        gpu_flush_ = flushing;
        const auto& thread_fields = module_.types.record(kernel.info).fields;
        auto index_fields = [&](size_t field) {
            return module_.types.record(thread_fields[field].type).fields.size();
        };
        uint64_t width = caps.simd_width ? caps.simd_width : 32;
        auto sealed = [&](size_t field, uint64_t value) {
            Value result;
            result.elements.resize(index_fields(field));
            result.elements[0] = u32(value);
            return result;
        };
        auto thread_arguments = [&](const GpuThread& member, const uint64_t local[3],
                                    const int64_t group_position[3],
                                    const std::vector<Value>& shared) {
            const auto* position = member.position;
            uint64_t extent[3];
            for (size_t a = 0; a < 3; ++a) {
                extent[a] = std::min<uint64_t>(group[a], grid[a] - group_position[a] * group[a]);
            }
            auto local_index = local[0] + extent[0] * (local[1] + extent[1] * local[2]);
            uint64_t groups[3];
            for (size_t a = 0; a < 3; ++a) {
                groups[a] = (grid[a] + group[a] - 1) / group[a];
            }
            Value thread;
            auto spec = std::span(cfg::thread_info);
            for (size_t f = 0; f < spec.size(); ++f) {
                switch (spec[f].value) {
                case cfg::InfoValue::Position:
                    thread.elements.push_back(index3(position[0], position[1], position[2]));
                    break;
                case cfg::InfoValue::LocalPosition:
                    thread.elements.push_back(index3(local[0], local[1], local[2]));
                    break;
                case cfg::InfoValue::GroupPosition:
                    thread.elements.push_back(
                        index3(group_position[0], group_position[1], group_position[2]));
                    break;
                case cfg::InfoValue::GridSize:
                    thread.elements.push_back(index3(grid[0], grid[1], grid[2]));
                    break;
                case cfg::InfoValue::GroupSize:
                    thread.elements.push_back(index3(group[0], group[1], group[2]));
                    break;
                case cfg::InfoValue::ThreadIndex:
                    thread.elements.push_back(sealed(f, member.global));
                    break;
                case cfg::InfoValue::LocalIndex: {
                    auto value = sealed(f, local_index);
                    value.elements[1] = u32(extent[0] * extent[1] * extent[2]);
                    thread.elements.push_back(std::move(value));
                    break;
                }
                case cfg::InfoValue::SubgroupLane:
                    thread.elements.push_back(u32(local_index % width));
                    break;
                case cfg::InfoValue::SubgroupIndex:
                    thread.elements.push_back(u32(local_index / width));
                    break;
                case cfg::InfoValue::SubgroupSize:
                    thread.elements.push_back(u32(width));
                    break;
                case cfg::InfoValue::GroupIndex:
                    thread.elements.push_back(
                        sealed(f, group_position[0] + groups[0] * (group_position[1] +
                                                                   groups[1] * group_position[2])));
                    break;
                default:
                    break;
                }
            }
            std::vector<Value> result(values.size() + 1);
            result[0] = std::move(thread);
            for (size_t i = 0; i < values.size(); ++i) {
                result[i + 1] = kernel.parameters[i].group() ? shared[i] : values[i];
            }
            return result;
        };
        races_.begin(grid);
        struct Watching {
            Memory& memory;
            RaceDetector& races;
            AccessWatch* saved;
            ~Watching() {
                memory.watch(saved);
                races.end();
            }
        } watching{memory_, races_, memory_.watch(&races_)};
        bool threaded = threaded_gpu_ || collective(index);
        for (int64_t gz = 0; gz < groups(2); ++gz) {
            for (int64_t gy = 0; gy < groups(1); ++gy) {
                for (int64_t gx = 0; gx < groups(0); ++gx) {
                    int64_t group_position[3] = {gx, gy, gz};
                    GpuGroup members;
                    std::vector<Value> shared(kernel.parameters.size());
                    struct Release {
                        Memory& memory;
                        std::vector<std::tuple<Address, TypeId, uint64_t>> regions;
                        ~Release() {
                            for (const auto& [address, element, count] : regions) {
                                try {
                                    memory.release_group(address, element, count);
                                } catch (const MemoryError&) {
                                }
                            }
                        }
                    } release{memory_, {}};
                    for (size_t i = 0; i < kernel.parameters.size(); ++i) {
                        const auto& parameter = kernel.parameters[i];
                        if (!parameter.group()) {
                            continue;
                        }
                        auto field = module_.types.record(parameter.device).fields[0].type;
                        auto element = module_.types.pointer(field).element;
                        Value pointer;
                        pointer.address = memory_.allocate_group(element, parameter.count);
                        if (!pointer.address.region) {
                            trap(span, "interpreter memory budget exhausted", true);
                        }
                        races_.group_memory(pointer.address.region);
                        members.memory.push_back(pointer.address.region);
                        release.regions.emplace_back(pointer.address, element, parameter.count);
                        shared[i].elements = {std::move(pointer)};
                    }
                    for (int64_t lz = 0; lz < group[2]; ++lz) {
                        for (int64_t ly = 0; ly < group[1]; ++ly) {
                            for (int64_t lx = 0; lx < group[0]; ++lx) {
                                uint64_t local[3] = {uint64_t(lx), uint64_t(ly), uint64_t(lz)};
                                GpuThread member;
                                bool inside = true;
                                for (size_t a = 0; a < 3; ++a) {
                                    member.position[a] = group_position[a] * group[a] + local[a];
                                    inside = inside && member.position[a] < uint64_t(grid[a]);
                                }
                                if (!inside) {
                                    continue;
                                }
                                member.global =
                                    member.position[0] +
                                    grid[0] * (member.position[1] + grid[1] * member.position[2]);
                                member.arguments =
                                    thread_arguments(member, local, group_position, shared);
                                auto local_index = members.threads.size();
                                member.lane = static_cast<uint32_t>(local_index % width);
                                member.subgroup = static_cast<uint32_t>(local_index / width);
                                members.threads.push_back(std::move(member));
                            }
                        }
                    }
                    if (threaded) {
                        members.width = static_cast<uint32_t>(width);
                        members.subgroups.resize((members.threads.size() + width - 1) / width);
                        run_group(span, kernel.function, std::move(members), flushing, depth);
                        continue;
                    }
                    for (auto& member : members.threads) {
                        RaceDetector::Running running(member.global);
                        try {
                            call(kernel.function, member.arguments, depth + 1);
                        } catch (Trap& failure) {
                            if (!failure.limit) {
                                failure.message += gpu_thread_suffix(member.position);
                            }
                            throw;
                        }
                    }
                }
            }
        }
    }
    Value gpu_atomic(const Instruction& in, TypeId element, const std::vector<Value>& operands) {
        using enum cfg::RawOp;
        if (!RaceDetector::thread()) {
            trap(in.span, "GPU operations run only in kernels");
        }
        const auto& types = module_.types;
        bool floating = types.floating(element);
        auto bits = floating ? 32u : types.numeric(element).bits;
        auto mask = scalar_mask(bits);
        bool is_signed = !floating && types.numeric(element).is_signed;
        auto pointer = operands[in.raw == GpuAtomic ? 1 : 0].address;
        auto f32_bits = [](const Value& value) {
            return std::bit_cast<uint32_t>(static_cast<float>(value.floating));
        };
        auto same = [&](const Value& a, const Value& b) {
            return floating ? f32_bits(a) == f32_bits(b) : (a.integer & mask) == (b.integer & mask);
        };
        bool exchanged = false;
        auto previous =
            memory_.update(pointer, element, [&](const Value& old) -> std::optional<Value> {
                switch (in.raw) {
                case GpuAtomicLoad:
                    return std::nullopt;
                case GpuAtomicStore:
                    return operands[1];
                case GpuAtomicCompareExchange:
                    exchanged = same(old, operands[1]);
                    return exchanged ? std::optional<Value>(operands[2]) : std::nullopt;
                default:
                    break;
                }
                const auto& value = operands[2];
                auto kind = static_cast<cfg::GpuAtomicKind>(operands[0].integer);
                if (kind == cfg::GpuAtomicKind::Exchange) {
                    return value;
                }
                if (floating) {
                    if (kind != cfg::GpuAtomicKind::Add && kind != cfg::GpuAtomicKind::Subtract) {
                        trap(in.span, "invalid GPU atomic operation");
                    }
                    Instruction binary;
                    binary.op = Op::Binary;
                    binary.binary =
                        kind == cfg::GpuAtomicKind::Add ? Binary::Add : Binary::Subtract;
                    binary.span = in.span;
                    return arithmetic(binary, element, old, value);
                }
                auto a = old.integer & mask, b = value.integer & mask;
                auto less =
                    is_signed ? scalar_signed_value(a, bits) < scalar_signed_value(b, bits) : a < b;
                Value next;
                switch (kind) {
                case cfg::GpuAtomicKind::Add:
                    next.integer = (a + b) & mask;
                    break;
                case cfg::GpuAtomicKind::Subtract:
                    next.integer = (a - b) & mask;
                    break;
                case cfg::GpuAtomicKind::Min:
                    next.integer = less ? a : b;
                    break;
                case cfg::GpuAtomicKind::Max:
                    next.integer = less ? b : a;
                    break;
                case cfg::GpuAtomicKind::And:
                    next.integer = a & b;
                    break;
                case cfg::GpuAtomicKind::Or:
                    next.integer = a | b;
                    break;
                case cfg::GpuAtomicKind::Xor:
                    next.integer = a ^ b;
                    break;
                default:
                    trap(in.span, "invalid GPU atomic operation");
                }
                return next;
            });
        if (in.raw == GpuAtomicCompareExchange) {
            Value flag, result;
            flag.integer = exchanged;
            result.elements = {std::move(previous), std::move(flag)};
            return result;
        }
        return in.raw == GpuAtomicStore ? Value{} : previous;
    }
    // Sequentially consistent execution satisfies every ordering; orderings are
    // still validated so interpreter parity catches invalid codes.
    Value atomic_instruction(const Instruction& in, const Function& fn,
                             const std::vector<Address>& locals) {
        using enum cfg::RawOp;
        auto operand = [&](size_t i) {
            return memory_.read(locals[in.operands[i].value], fn.locals[in.operands[i].value].type);
        };
        bool exchange = in.raw == AtomicCompareExchange || in.raw == AtomicCompareExchangeWeak;
        size_t ordering = in.raw == AtomicLoad || in.raw == AtomicLoadAt ? 1 : exchange ? 3 : 2;
        if (!cfg::atomic_ordering_allowed(in.raw, false, operand(ordering).integer) ||
            (exchange && !cfg::atomic_ordering_allowed(in.raw, true, operand(4).integer))) {
            trap(in.span, "invalid atomic memory ordering");
        }
        if (in.raw == AtomicLoadAt || in.raw == AtomicStoreAt) {
            auto word = TypeId{in.element_type.value};
            auto target = memory_.raw(operand(0).address);
            target.type = word;
            if (!memory_.aligned(target, memory_.size_of(word))) {
                trap(in.span, "atomic access requires a live pointer aligned to the word size");
            }
            if (in.raw == AtomicLoadAt) {
                return memory_.read(target, word);
            }
            memory_.write(target, word, operand(1));
            return {};
        }
        auto cell_type = module_.types.pointer(fn.locals[in.operands[0].value].type).element;
        auto element = module_.types.cell(cell_type).element;
        auto target = operand(0).address;
        auto cell = memory_.read(target, cell_type);
        auto previous = cell.elements.at(0);
        if (in.raw == AtomicLoad) {
            return previous;
        }
        auto incoming = operand(1);
        auto equal = [&](const Value& a, const Value& b) {
            if (module_.types[element].kind != TypeKind::Pointer) {
                return a.integer == b.integer;
            }
            return a.owner || b.owner ? a.owner == b.owner : memory_.equal(a.address, b.address);
        };
        Value stored = incoming;
        Value result = previous;
        if (exchange) {
            bool success = equal(previous, incoming);
            stored = success ? operand(2) : previous;
            result = {};
            Value flag;
            flag.integer = success;
            result.elements = {previous, flag};
        } else if (in.raw != AtomicStore && in.raw != AtomicExchange) {
            auto scalar = module_.types.numeric(element);
            auto a = previous.integer, b = incoming.integer;
            auto sa = scalar_signed_value(a, scalar.bits), sb = scalar_signed_value(b, scalar.bits);
            auto mask = scalar_mask(scalar.bits);
            uint64_t value = 0;
            switch (in.raw) {
            case AtomicFetchAdd:
                value = a + b;
                break;
            case AtomicFetchSubtract:
                value = a - b;
                break;
            case AtomicFetchAnd:
                value = a & b;
                break;
            case AtomicFetchOr:
                value = a | b;
                break;
            case AtomicFetchXor:
                value = a ^ b;
                break;
            case AtomicFetchMax:
                value = scalar.is_signed ? (sa > sb ? a : b) : ((a & mask) > (b & mask) ? a : b);
                break;
            default:
                value = scalar.is_signed ? (sa < sb ? a : b) : ((a & mask) < (b & mask) ? a : b);
                break;
            }
            stored = {};
            stored.integer = value & mask;
        }
        cell.elements.at(0) = stored;
        memory_.write(target, cell_type, cell);
        return in.raw == AtomicStore ? Value{} : result;
    }
    struct Outcome {
        TermKind kind = TermKind::Return;
        Value value;
        uint32_t block = 0;
    };
    Outcome run_frame(const Function& fn, std::vector<Address>& locals, std::vector<bool>& live,
                      uint32_t block, unsigned depth, Activation* activation, ActiveFrame& frame) {
        try {
            return execute(fn, locals, live, block, depth, activation, frame);
        } catch (const MemoryError& error) {
            if (error.restricted && static_) {
                stop(StaticStop::State, frame.span, error.message);
            }
            trap(frame.span, error.message, error.limit);
        } catch (const std::bad_alloc&) {
            trap(frame.span, "interpreter memory budget exhausted", true);
        } catch (const std::logic_error&) {
            trap(frame.span, "invalid interpreter storage representation");
        }
    }
    std::vector<std::weak_ptr<Activation>> activations_;
    size_t activation_sweep_at_ = 1024;
    Value start_coroutine(FunctionId id, const std::vector<Value>& arguments) {
        if (!room_for_live(activations_, activation_sweep_at_)) {
            trap(module_.functions[id.value].span, "interpreter coroutine budget exceeded", true);
        }
        auto activation = std::make_shared<Activation>();
        activation->function = id;
        bind(module_.functions[id.value], arguments, activation->locals, activation->live,
             activation->owned);
        activations_.push_back(activation);
        Value frame;
        frame.activation = std::move(activation);
        return frame;
    }
    Outcome step(Activation& activation, bool cancel, unsigned depth) {
        const auto& fn = module_.functions[activation.function.value];
        auto& call_depth = threads_.at(scheduler_.current()).depth;
        struct CallDepth {
            unsigned& count;
            ~CallDepth() {
                --count;
            }
        } guard{call_depth};
        if (++call_depth > 256 || depth >= 256) {
            trap(fn.span, "interpreter call depth exceeded", true);
        }
        const auto& held = fn.blocks[activation.suspended].terminator;
        activation.state = Activation::State::Running;
        Outcome outcome;
        auto resume = cancel ? held.second.value : held.first.value;
        auto& resumed = threads_.at(scheduler_.current());
        ++resumed.entered;
        FramePush active(resumed.frames, {activation.function, &fn, &activation.locals,
                                          &activation.live, &activation, resume, fn.span});
        try {
            outcome = run_frame(fn, activation.locals, activation.live, resume, depth, &activation,
                                active.frame);
        } catch (...) {
            activation.state = Activation::State::Completed;
            throw;
        }
        activation.context = {};
        if (outcome.kind == TermKind::Suspend) {
            activation.suspended = outcome.block;
            activation.state = Activation::State::Suspended;
        } else {
            activation.state = Activation::State::Completed;
            for (const auto& local : activation.owned) {
                memory_.invalidate(local);
            }
            activation.owned.clear();
        }
        return outcome;
    }
    Value poll_frame(const Address& address, TypeId type, Value context, Value input,
                     SourceSpan span, unsigned depth) {
        auto activation = memory_.read(address, type).activation;
        if (!activation) {
            trap(span, "invalid coroutine frame");
        }
        auto kind = module_.types.coroutine(type).kind;
        auto policy = cfg::coroutine_policy(kind);
        bool future = kind == cfg::CoroutineKind::Future;
        if (activation->state == Activation::State::Running) {
            trap(span, future ? std::string("a future was polled while it is running")
                              : std::string(cfg::coroutine_article(kind)) + policy.noun +
                                    " was resumed while it is running");
        }
        if (activation->state == Activation::State::Completed) {
            // A finished generator keeps producing none.
            if (policy.fused) {
                return variant(0);
            }
            trap(span, future ? std::string("a completed future was polled again")
                              : std::string("a completed ") + policy.noun + " was resumed again");
        }
        if (!policy.movable) {
            if (activation->started &&
                (activation->root != address.root.get() || activation->path != address.path ||
                 activation->region != address.region || activation->offset != address.offset)) {
                trap(span,
                     "a future moved after its first poll; a polled future must stay in place");
            }
            activation->root = address.root.get();
            activation->path = address.path;
            activation->region = address.region;
            activation->offset = address.offset;
        }
        activation->started = true;
        if (policy.context) {
            activation->context = std::move(context);
        }
        if (policy.input) {
            activation->input = std::move(input);
        }
        auto outcome = step(*activation, false, depth + 1);
        if (outcome.kind == TermKind::Return) {
            return policy.returns_value ? variant(0, std::move(outcome.value)) : variant(0);
        }
        auto produced = std::exchange(activation->produced, cfg::StepCase::Pending);
        auto tag = cfg::step_tag(kind, produced);
        return produced == cfg::StepCase::Pending ? variant(tag)
                                                  : variant(tag, std::move(activation->yielded));
    }
    Value call(FunctionId id, const std::vector<Value>& arguments, unsigned depth) {
        const auto& fn = module_.functions.at(id.value);
        auto& call_depth = threads_.at(scheduler_.current()).depth;
        struct CallDepth {
            unsigned& count;
            ~CallDepth() {
                --count;
            }
        } guard{call_depth};
        if (++call_depth > 256) {
            trap(fn.span, "interpreter call depth exceeded", true);
        }
        if (depth >= 256) {
            trap(fn.span, "interpreter call depth exceeded", true);
        }
        // End the caller Frame before binding tail-call arguments so owned roots die
        // as they do when native execution replaces the stack frame.
        const std::vector<Value>* incoming = &arguments;
        std::vector<Value> tail_arguments;
        for (const Function* current = &fn;;) {
            auto outcome = call_once(id, *current, *incoming, depth);
            if (outcome.kind != TermKind::None) {
                return std::move(outcome.value);
            }
            auto& thread = threads_.at(scheduler_.current());
            id = thread.tail_callee;
            current = &module_.functions.at(id.value);
            tail_arguments = std::move(thread.tail_arguments);
            thread.tail_arguments.clear();
            incoming = &tail_arguments;
        }
    }
    Outcome tail_call(FunctionId callee, std::vector<Value> arguments, uint32_t block) {
        auto& thread = threads_.at(scheduler_.current());
        thread.tail_callee = callee;
        thread.tail_arguments = std::move(arguments);
        return {TermKind::None, {}, block};
    }
    Outcome call_once(FunctionId id, const Function& fn, const std::vector<Value>& arguments,
                      unsigned depth) {
        if (static_ && (fn.external || fn.traced)) [[unlikely]] {
            halt(StaticStop::SideEffect, threads_[scheduler_.current()].frames.back().span,
                 fn.external ? "calls the foreign function '" + fn.symbol + "'"
                             : "calls '" + fn.name + "', whose @trace events need the run time");
            return {};
        }
        if (fn.external) {
            if (fn.symbol == "_yugo_sys_debug_break" && fn.parameters.empty()) {
                debug_break(fn.span);
                return {};
            }
            if (fn.symbol == "_yugo_sys_trace_mark" && fn.parameters.size() == 2) {
                if (observer_) {
                    std::string label;
                    auto element = builtin(Builtin::U8);
                    auto count = std::min<uint64_t>(arguments[1].integer, 4096);
                    for (uint64_t i = 0; i < count; ++i) {
                        auto byte = memory_.offset(arguments[0].address, element, i);
                        label += static_cast<char>(memory_.read(byte, element).integer);
                    }
                    observer_->mark(view_, label);
                }
                return {};
            }
            if (fn.symbol.starts_with("_yugo_sys_")) {
                // No interpreter exposes native descriptors or mappings. The
                // capability query needs no host, including in deny mode.
                if (fn.symbol == "_yugo_sys_capabilities" && fn.parameters.empty()) {
                    return {};
                }
                if (system_) {
                    return {TermKind::Return, system_call(fn, arguments), 0};
                }
                trap(fn.span,
                     "system call '" + fn.symbol +
                         "' needs a system host (yugoc --interpret --system=host|virtual)");
            }
            trap(fn.span, "interpreter does not execute foreign functions");
        }
        if (fn.coroutine) {
            // Calling an async function only builds its frame.
            return {TermKind::Return, start_coroutine(id, arguments), 0};
        }
        std::vector<Address> locals;
        std::vector<bool> live;
        struct Frame {
            Memory& memory;
            std::vector<Address> owned;
            ~Frame() {
                for (const auto& local : owned) {
                    memory.invalidate(local);
                }
            }
        } frame{memory_, {}};
        bind(fn, arguments, locals, live, frame.owned);
        auto& caller = threads_.at(scheduler_.current());
        ++caller.entered;
        FramePush active(caller.frames, {id, &fn, &locals, &live, nullptr, 1, fn.span});
        return run_frame(fn, locals, live, 1, depth, nullptr, active.frame);
    }
    size_t out_slot(const Function& fn, uint32_t local, uint32_t field) const {
        size_t index = fn.locals.size();
        for (size_t p = 0; p < fn.parameters.size(); ++p) {
            if (fn.parameters[p].convention != Convention::Out) {
                continue;
            }
            if (p + 1 == local) {
                return index + field;
            }
            index += std::max<uint32_t>(1, cfg::out_fields(module_.types, fn.locals[p + 1].type));
        }
        return index;
    }
    bool out_slot_access(const Function& fn, std::vector<Address>& locals, std::vector<bool>& live,
                         const Instruction& in, unsigned depth, const Value* incoming) {
        if (!in.place.base.is_local() || !in.place.base ||
            fn.locals[in.place.base.value].convention != Convention::Out) {
            return false;
        }
        auto local = in.place.base.value;
        auto type = fn.locals[local].type;
        auto fields = cfg::out_fields(module_.types, type);
        bool whole = in.place.projections.empty();
        if (!whole && (!fields || in.place.projections.size() != 1 ||
                       in.place.projections[0].kind != ProjectionKind::Field)) {
            return false;
        }
        auto first = whole ? 0 : in.place.projections[0].field;
        auto count = whole ? std::max<uint32_t>(1, fields) : 1;
        auto slot_place = [&](uint32_t field) {
            Place place{in.place.base, {}};
            if (fields) {
                place.projections.push_back({ProjectionKind::Field, field, {}});
            }
            return place;
        };
        if (in.op == Op::Store || in.op == Op::Drop) {
            for (uint32_t f = first + count; f-- > first;) {
                auto flag = out_slot(fn, local, f);
                if (live[flag]) {
                    auto place = slot_place(f);
                    destroy(this->place(fn, locals, place, in.span), place_type(module_, fn, place),
                            depth);
                    live[flag] = false;
                }
            }
        }
        if (in.op == Op::Store) {
            memory_.c_write(place(fn, locals, in.place, in.span), place_type(module_, fn, in.place),
                            *incoming, c_place_access(module_, fn, in.place));
        }
        if (in.op == Op::Store || in.op == Op::OutCommit) {
            for (uint32_t f = first; f < first + count; ++f) {
                live[out_slot(fn, local, f)] = true;
            }
        }
        return true;
    }
    void bind(const Function& fn, const std::vector<Value>& arguments, std::vector<Address>& locals,
              std::vector<bool>& live, std::vector<Address>& owned) {
        locals.assign(fn.locals.size(), {});
        live.assign(fn.locals.size(), false);
        if (cfg::has_out_parameters(fn)) {
            live.resize(out_slot(fn, UINT32_MAX, 0), false);
        }
        for (size_t i = 1; i < locals.size(); ++i) {
            locals[i].root = std::make_shared<Value>();
            locals[i].type = fn.locals[i].type;
            memory_.register_root(locals[i]);
            owned.push_back(locals[i]);
            if (i <= arguments.size()) {
                live[i] = true;
                if (fn.locals[i].convention != Convention::Owned) {
                    locals[i] = arguments[i - 1].address;
                } else {
                    locals[i].get() = arguments[i - 1];
                }
            }
        }
    }
    Outcome execute(const Function& fn, std::vector<Address>& locals, std::vector<bool>& live,
                    uint32_t block, unsigned depth, Activation* activation, ActiveFrame& frame) {
        for (;;) {
            if (static_ && (static_->halted ||
                            (block == static_->stop && &fn == static_->initializer))) [[unlikely]] {
                return {TermKind::Return, {}, block};
            }
            const auto& body = fn.blocks[block];
            frame.block = block;
            for (const auto& in : body.instructions) {
                if (history_) [[unlikely]] {
                    remember(frame, in.statement, in.span);
                }
                if (static_ && !static_check(fn, in)) [[unlikely]] {
                    return {TermKind::Return, {}, block};
                }
                frame.span = in.span;
                frame.scope = in.scope;
                frame.statement = in.statement;
                frame.instruction = static_cast<uint32_t>(&in - body.instructions.data());
                frame.terminator = false;
                if (observer_) [[unlikely]] {
                    observer_->step(view_);
                }
                tick(in.span);
                uint64_t entered =
                    observer_ || history_ ? threads_[scheduler_.current()].entered : 0;
                Value result;
                auto operand = [&](size_t index) {
                    return memory_.read(locals[in.operands[index].value],
                                        fn.locals[in.operands[index].value].type);
                };
                auto operand_type = [&](size_t index) {
                    return fn.locals[in.operands[index].value].type;
                };
                switch (in.op) {
                case Op::CompileTimeQuery:
                    trap(in.span, "compile-time query escaped into executable MIR");
                    break;
                case Op::DynamicBorrow:
                case Op::DynamicErase:
                    result = operand(0);
                    result.witness = in.witness;
                    if (in.op == Op::DynamicBorrow) {
                        result.address.witness = in.witness;
                    }
                    break;
                case Op::DynamicUpcast: {
                    result = operand(0);
                    auto target =
                        module_.types
                            .dynamic(module_.types.dynamic_payload(fn.locals[in.result.value].type))
                            .interface;
                    const auto& witness = module_.witnesses[result.witness.value];
                    if (target != witness.interface) {
                        const auto& ancestors =
                            module_.interfaces[witness.interface.value].ancestors;
                        auto index = std::find(ancestors.begin(), ancestors.end(), target) -
                                     ancestors.begin();
                        result.witness = witness.ancestors.at(index);
                        if (!result.witness) {
                            trap(in.span, "a scoped callback has no owning invocation");
                        }
                        result.address.witness = result.witness;
                    }
                    break;
                }
                case Op::OwnerExtract: {
                    auto owner = operand(0).owner;
                    auto payload_type = fn.locals[in.result.value].type;
                    result = memory_.read({owner->payload, {}}, payload_type);
                    memory_.invalidate({owner->payload, {}, 0, 0, payload_type});
                    owner->payload.reset();
                    owner->strong = 0;
                    if (!single_block(module_.types.owner(operand_type(0)).kind)) {
                        release_owned(owner, 1);
                        --owner->allocations;
                    }
                    release_control(owner);
                    break;
                }
                case Op::CallableConsume:
                case Op::DynamicCall: {
                    const auto& signature = module_.functions[in.callee.value];
                    auto receiver = operand(0);
                    const auto& witness = module_.witnesses[receiver.witness.value];
                    std::vector<Value> arguments;
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        arguments.push_back(operand(i));
                    }
                    arguments[0].witness = {};
                    arguments[0].address.witness = {};
                    result = call(witness.methods[signature.dynamic_slot.value],
                                  std::move(arguments), depth + 1);
                    break;
                }
                case Op::Raw:
                    result = raw_instruction(in, fn, locals, depth);
                    break;
                case Op::Constant: {
                    result.integer = in.integer;
                    result.floating = in.floating;
                    bool bytes = fn.locals[in.result.value].type == builtin(Builtin::Bytes);
                    const auto& literal_text = module_.constant_text(in);
                    if (bytes) {
                        result.integer = literal_text.size();
                    } else {
                        result.text = literal_text;
                    }
                    if (module_.types[fn.locals[in.result.value].type].kind == TypeKind::String) {
                        if (in.blob) {
                            auto [literal, inserted] = blob_literals_.try_emplace(in.blob.value);
                            if (inserted) {
                                literal->second = memory_.string(literal_text);
                            }
                            result.address = literal->second;
                        } else {
                            auto [literal, inserted] = string_literals_.try_emplace(&in);
                            if (inserted) {
                                literal->second.text = literal_text;
                                literal->second.address = memory_.string(literal->second.text);
                            }
                            result.address = literal->second.address;
                            if (!bytes) {
                                result.text = literal->second.text;
                            }
                        }
                    }
                    if (module_.types.integer(fn.locals[in.result.value].type)) {
                        result.integer &= scalar_mask(
                            module_.types.numeric(fn.locals[in.result.value].type).bits);
                    }
                    if (module_.types.floating(fn.locals[in.result.value].type)) {
                        result.floating = cfg::round_to_format(
                            result.floating,
                            cfg::float_format_of(module_.types, fn.locals[in.result.value].type));
                    }
                    break;
                }
                case Op::Load:
                case Op::Move:
                    result = memory_.c_read(place(fn, locals, in.place, in.span),
                                            fn.locals[in.result.value].type,
                                            c_place_access(module_, fn, in.place));
                    if (in.op == Op::Move) {
                        live[in.place.base.value] = false;
                        if (observer_) [[unlikely]] {
                            end_local(frame, fn, LocalId{in.place.base.value}, in.span, false);
                        }
                        memory_.invalidate(locals[in.place.base.value]);
                    } else {
                        retain(result, fn.locals[in.result.value].type);
                    }
                    break;
                case Op::Drop:
                    if (out_slot_access(fn, locals, live, in, depth, nullptr)) {
                        break;
                    }
                    if (live[in.place.base.value]) {
                        live[in.place.base.value] = false;
                        if (observer_) [[unlikely]] {
                            end_local(frame, fn, LocalId{in.place.base.value}, in.span, true);
                        }
                        destroy(locals[in.place.base.value], fn.locals[in.place.base.value].type,
                                depth);
                        memory_.invalidate(locals[in.place.base.value]);
                    }
                    break;
                case Op::GlobalInit: {
                    auto g = in.place.base.value;
                    if (static_) [[unlikely]] {
                        if (g != static_->global || static_->published) {
                            stop(StaticStop::Internal, in.span, "publishes another global's value");
                        }
                        auto value = operand(0);
                        auto region = static_storage(g, in.span).region;
                        memory_.restrict(region, StaticAccess::Free);
                        memory_.write(globals_[g], module_.globals[g].type, value);
                        // Fixed from here on: the rest of this code may still read it.
                        memory_.restrict(region, StaticAccess::ReadOnly);
                        static_->published = true;
                        global_ready_[g] = true;
                        break;
                    }
                    memory_.write(globals_[g], module_.globals[g].type, operand(0));
                    global_ready_[g] = true;
                    break;
                }
                case Op::Store: {
                    auto incoming = operand(0);
                    if (out_slot_access(fn, locals, live, in, depth, &incoming)) {
                        break;
                    }
                    auto destination = place(fn, locals, in.place, in.span);
                    if (in.place.base.is_global() || !in.place.projections.empty() ||
                        live[in.place.base.value]) {
                        destroy(destination, place_type(module_, fn, in.place), depth);
                    }
                    if (in.place.base.is_local() && in.place.projections.empty() &&
                        !live[in.place.base.value]) {
                        memory_.register_root(destination);
                    }
                    memory_.c_write(destination, place_type(module_, fn, in.place), incoming,
                                    c_place_access(module_, fn, in.place));
                    if (in.place.base.is_local()) {
                        live[in.place.base.value] = true;
                    }
                    break;
                }
                case Op::OutAddress: {
                    result.address = place(fn, locals, in.place, in.span);
                    // Storage that holds nothing has no shape yet: give it a zero-filled
                    // value of its type so the callee can fill it field by field.
                    if (result.address.root) {
                        auto& storage = result.address.get();
                        if (storage.elements.empty() && !storage.storage) {
                            auto type = place_type(module_, fn, in.place);
                            storage = memory_.empty(type);
                        }
                    }
                    break;
                }
                case Op::OutCommit:
                    if (!out_slot_access(fn, locals, live, in, depth, nullptr) &&
                        in.place.base.is_local() && in.place.projections.empty()) {
                        live[in.place.base.value] = true;
                    }
                    break;
                case Op::Address:
                    result.address = place(fn, locals, in.place, in.span);
                    result.witness = result.address.witness;
                    if (module_.types[fn.locals[in.result.value].type].kind == TypeKind::Pointer) {
                        result.address = memory_.raw(result.address);
                    }
                    break;
                case Op::Unary:
                    if (in.unary == Unary::Not) {
                        result.integer = !operand(0).integer;
                    } else if (in.unary == Unary::Complement) {
                        result.integer = ~operand(0).integer &
                                         scalar_mask(module_.types.numeric(operand_type(0)).bits);
                    } else if (module_.types.floating(operand_type(0))) {
                        result.floating = -operand(0).floating;
                    } else {
                        auto subtraction = in;
                        subtraction.binary = Binary::Subtract;
                        result = arithmetic(subtraction, operand_type(0), Value{}, operand(0));
                    }
                    break;
                case Op::Binary:
                    if (module_.types[operand_type(0)].kind == TypeKind::Pointer) {
                        bool equal = operand(0).owner || operand(1).owner
                                         ? operand(0).owner == operand(1).owner
                                         : memory_.equal(operand(0).address, operand(1).address);
                        result.integer = in.binary == Binary::Equal ? equal : !equal;
                    } else if (module_.types[operand_type(0)].kind == TypeKind::Function) {
                        bool equal = operand(0).integer == operand(1).integer;
                        result.integer = in.binary == Binary::Equal ? equal : !equal;
                    } else {
                        result = arithmetic(in, operand_type(0), operand(0), operand(1));
                    }
                    break;
                case Op::LaneUnary:
                case Op::LaneBinary: {
                    auto vector = fn.locals[in.result.value].type;
                    auto lane =
                        module_.types.array(module_.types.record(vector).fields[0].type).element;
                    std::vector<Value> values;
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        values.push_back(operand(i));
                    }
                    auto at = [&](size_t i, size_t k) -> const Value& {
                        return operand_type(i) == vector ? values[i].elements.at(0).elements.at(k)
                                                         : values[i];
                    };
                    result = values[operand_type(0) == vector ? 0 : 1];
                    auto& lanes = result.elements.at(0).elements;
                    for (size_t k = 0; k < lanes.size(); ++k) {
                        if (in.op == Op::LaneBinary) {
                            lanes[k] = arithmetic(in, lane, at(0, k), at(1, k));
                        } else if (in.unary == Unary::Complement) {
                            lanes[k].integer =
                                ~at(0, k).integer & scalar_mask(module_.types.numeric(lane).bits);
                        } else if (module_.types.floating(lane)) {
                            lanes[k].floating = -at(0, k).floating;
                        } else {
                            auto subtraction = in;
                            subtraction.binary = Binary::Subtract;
                            lanes[k] = arithmetic(subtraction, lane, Value{}, at(0, k));
                        }
                    }
                    break;
                }
                case Op::Cast:
                    result = cast(in, operand_type(0), fn.locals[in.result.value].type, operand(0));
                    break;
                case Op::ArrayRepeat: {
                    auto array = module_.types.array(fn.locals[in.result.value].type);
                    auto seed = operand(0);
                    // Every copy holds the seed's whole value: `[[67; 3000]; 3000]` makes nine
                    // million elements, so the budget counts all of them, not only the outer ones.
                    uint64_t size = 1;
                    std::vector<const Value*> pending{&seed};
                    while (!pending.empty() && size <= 1000000) {
                        auto value = pending.back();
                        pending.pop_back();
                        size += value->elements.size();
                        for (const auto& element : value->elements) {
                            pending.push_back(&element);
                        }
                    }
                    if (array.count > 1000000 || array.count * size > 1000000) {
                        trap(in.span, "interpreter element budget exceeded", true);
                    }
                    for (uint64_t i = 0; i < array.count; ++i) {
                        tick(in.span);
                        result.elements.push_back(seed);
                        retain(seed, array.element);
                    }
                    break;
                }
                case Op::Construct:
                    if (auto type = fn.locals[in.result.value].type;
                        module_.types[type].kind == TypeKind::Record &&
                        module_.types.record(type).column_view && in.operands.size() > 1) {
                        auto count = operand(0).integer;
                        for (size_t i = 1; i < in.operands.size(); ++i) {
                            if (operand(i).integer != count) {
                                trap(in.span, "inconsistent column view lengths");
                            }
                        }
                    }
                    if (auto type = fn.locals[in.result.value].type;
                        module_.types[type].kind == TypeKind::Record &&
                        module_.types.record(type).c_layout.explicit_layout) {
                        std::vector<Value> values;
                        for (size_t i = 0; i < in.operands.size(); ++i) {
                            values.push_back(operand(i));
                        }
                        result = memory_.c_record_value(type, in.variant, values);
                        break;
                    }
                    if (auto type = fn.locals[in.result.value].type;
                        module_.types[type].kind == TypeKind::Record &&
                        module_.types.record(type).union_layout) {
                        result = memory_.union_value(type, in.variant, operand(0));
                        break;
                    }
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        result.elements.push_back(operand(i));
                    }
                    break;
                case Op::Variant: {
                    result.integer = in.variant;
                    Value payload;
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        payload.elements.push_back(operand(i));
                    }
                    result.elements.push_back(std::move(payload));
                    break;
                }
                case Op::Tag:
                    result.integer = operand(0).integer;
                    break;
                case Op::PlaceTag: {
                    auto target = place(fn, locals, in.place, in.span);
                    result.integer =
                        memory_.read(target, place_type(module_, fn, in.place)).integer;
                    break;
                }
                case Op::ExtractPayload:
                    if (operand(0).integer != in.variant) {
                        trap(in.span, "invalid enum payload access");
                    }
                    result = operand(0).elements[0];
                    break;
                case Op::Unpack: {
                    auto incoming = operand(0);
                    for (size_t i = 0; i < in.outputs.size(); ++i) {
                        auto output = in.outputs[i];
                        if (live[output.value]) {
                            destroy(locals[output.value], fn.locals[output.value].type, depth);
                        }
                        memory_.write(locals[output.value], fn.locals[output.value].type,
                                      incoming.elements[i]);
                        live[output.value] = true;
                    }
                    break;
                }
                case Op::Call: {
                    std::vector<Value> values;
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        values.push_back(operand(i));
                    }
                    if (in.tail) [[unlikely]] {
                        return tail_call(in.callee, std::move(values), block);
                    }
                    result = call(in.callee, values, depth + 1);
                    break;
                }
                case Op::FunctionAddress:
                    result.integer = in.callee.value;
                    break;
                case Op::KernelReference: {
                    Value index;
                    index.integer = in.integer;
                    result.elements = {std::move(index)};
                    break;
                }
                case Op::IndirectCall: {
                    auto target = operand(0).integer;
                    if (!target || target >= module_.functions.size()) {
                        throw Trap{in.span, "invalid function pointer"};
                    }
                    const auto& signature = module_.types.function(operand_type(0));
                    const auto& function = module_.functions[target];
                    bool matches = signature.result == function.result &&
                                   signature.unsafe == function.unsafe &&
                                   signature.borrow_contract == function.borrow_contract &&
                                   signature.parameters.size() == function.parameters.size() &&
                                   !function.dynamic_interface;
                    for (size_t i = 0; matches && i < signature.parameters.size(); ++i) {
                        matches = signature.parameters[i] == function.parameters[i].type &&
                                  signature.convention(i) == function.parameters[i].convention;
                    }
                    if (!matches) {
                        throw Trap{in.span, "function pointer signature mismatch"};
                    }
                    std::vector<Value> values;
                    for (size_t i = 1; i < in.operands.size(); ++i) {
                        values.push_back(operand(i));
                    }
                    if (in.tail) [[unlikely]] {
                        return tail_call(FunctionId{static_cast<uint32_t>(target)},
                                         std::move(values), block);
                    }
                    result = call(FunctionId{static_cast<uint32_t>(target)}, values, depth + 1);
                    break;
                }
                case Op::ArenaCreate: {
                    auto capacity = operand(0).integer;
                    // The test oracle has a bounded arena budget. Allocation may
                    // fail before the native allocator would exhaust the host.
                    void* memory = capacity <= 64 * 1024 * 1024 - arena_bytes_
                                       ? std::malloc(static_cast<size_t>(capacity ? capacity : 1))
                                       : nullptr;
                    if (!memory) {
                        result = variant(0);
                        break;
                    }
                    Value arena;
                    arena.owner = new_owner();
                    arena.owner->arena = true;
                    arena.owner->capacity = capacity;
                    arena_bytes_ += capacity;
                    arena.owner->arena_memory = std::shared_ptr<void>(memory, std::free);
                    result = variant(1, std::move(arena));
                    break;
                }
                case Op::ArenaAllocator:
                    result.owner = memory_
                                       .read(operand(0).address,
                                             module_.types.pointer(operand_type(0)).element)
                                       .owner;
                    ++result.owner->strong;
                    break;
                case Op::ThreadSpawn: {
                    auto target = operand(0).integer;
                    if (!target || target >= module_.functions.size()) {
                        trap(in.span, "null thread function pointer");
                    }
                    // The interpreter uses virtual workers. Reject invalid sizes
                    // without transferring the input or scheduling a callback.
                    if (in.operands.size() == 3) {
                        auto stack = target_int(operand(2).integer);
                        if (stack && stack < YUGO_THREAD_MIN_STACK) {
                            result = variant(1, operand(1));
                            break;
                        }
                    }
                    auto result_type = fn.locals[in.result.value].type;
                    auto payload = module_.types.enumeration(result_type).variants[0].payload;
                    auto handle_type = module_.types.record(payload).fields[0].type;
                    auto output = module_.types[handle_type].kind == TypeKind::Guard
                                      ? module_.types.guard(handle_type).element
                                      : module_.types.owner(handle_type).element;
                    auto id =
                        spawn_thread(FunctionId{static_cast<uint32_t>(target)}, operand(1), output);
                    if (!id) {
                        result = variant(1, operand(1));
                        break;
                    }
                    Value handle;
                    handle.owner = new_owner();
                    handle.owner->thread = *id;
                    result = variant(0, std::move(handle));
                    break;
                }
                case Op::ThreadJoin:
                    result = join_thread(operand(0).owner->thread);
                    break;
                case Op::GpuSubmit:
                    result = submit(in, operand(0), operand(1), depth);
                    break;
                case Op::GpuHandle: {
                    auto pending = memory_.read(operand(0).address,
                                                module_.types.pointer(operand_type(0)).element);
                    result.integer = pending.owner ? pending.owner->gpu_batch : 0;
                    break;
                }
                case Op::GuardAcquire: {
                    auto result_type = fn.locals[in.result.value].type;
                    auto tuple = module_.types.enumeration(result_type).variants[1].payload;
                    auto guard = module_.types.record(tuple).fields[0].type;
                    auto kind = module_.types.guard(guard).kind;
                    auto owner = memory_
                                     .read(operand(0).address,
                                           module_.types.pointer(operand_type(0)).element)
                                     .owner;
                    // A blocking lock held by another cooperative thread waits for
                    // its release; holding it already remains a recursive-lock failure.
                    auto self = scheduler_.current();
                    while (kind == GuardKind::Mutex && in.checked && owner->borrows == -1 &&
                           owner->holder != self) {
                        lock_waiters_[owner.get()].push_back(self);
                        scheduler_.block();
                    }
                    bool success = kind == GuardKind::KutuRead
                                       ? owner->borrows >= 0 && owner->borrows < INT64_MAX
                                       : owner->borrows == 0;
                    if (success) {
                        if (kind == GuardKind::KutuRead) {
                            ++owner->borrows;
                        } else {
                            owner->borrows = -1;
                            owner->holder = self;
                        }
                        Value descriptor;
                        descriptor.owner = owner;
                        result = variant(1, std::move(descriptor));
                    } else {
                        result = variant(0);
                    }
                    break;
                }
                case Op::ArenaReset: {
                    auto arena = memory_
                                     .read(operand(0).address,
                                           module_.types.pointer(operand_type(0)).element)
                                     .owner;
                    result.integer = arena->live_allocations == 0;
                    if (result.integer) {
                        arena->cursor = 0;
                    }
                    break;
                }
                case Op::StorageAllocate:
                case Op::StorageAllocateZeroed: {
                    auto result_type = fn.locals[in.result.value].type;
                    auto tuple = module_.types.enumeration(result_type).variants[1].payload;
                    auto storage = module_.types.record(tuple).fields[0].type;
                    auto layout =
                        module_.types.layout(module_.types.owner(storage).element, module_.target)
                            .value();
                    auto capacity = operand(0).integer;
                    auto limit = module_.target.layout.object_size_limit();
                    if (capacity > limit || (layout.size && capacity > limit / layout.size)) {
                        result = variant(0);
                        break;
                    }
                    Value owner;
                    owner.owner =
                        allocate_block(memory_
                                           .read(operand(1).address,
                                                 module_.types.pointer(operand_type(1)).element)
                                           .owner,
                                       capacity * layout.size, layout.alignment, true);
                    if (!owner.owner) {
                        result = variant(0);
                        break;
                    }
                    owner.owner->capacity = capacity;
                    owner.owner->type = storage;
                    owner.owner->owns_storage_backing = owner.owner->raw_allocations.empty();
                    owner.owner->storage_backing =
                        owner.owner->owns_storage_backing
                            ? memory_.allocate(capacity * layout.size, layout.alignment)
                            : memory_.offset(
                                  owner.owner->raw_allocations.back().pointer.address,
                                  builtin(Builtin::U8),
                                  static_cast<int64_t>(yugo_storage_data_offset(layout.alignment)));
                    if (!owner.owner->storage_backing.region &&
                        !owner.owner->storage_backing.root) {
                        release_control(owner.owner);
                        result = variant(0);
                        break;
                    }
                    if (in.op == Op::StorageAllocateZeroed) {
                        memory_.fill(owner.owner->storage_backing, 0, capacity * layout.size);
                        owner.owner->element_count = capacity;
                    }
                    result = variant(1, std::move(owner));
                    break;
                }
                case Op::StorageCount:
                case Op::StorageCapacity:
                case Op::StorageAllocator:
                case Op::StorageAppend:
                case Op::StoragePop:
                case Op::StoragePopFront:
                case Op::StorageMove:
                case Op::StorageTruncate:
                case Op::StorageAppendBytes:
                case Op::StorageExtendUninit:
                case Op::StorageSpan: {
                    auto storage = memory_
                                       .read(operand(0).address,
                                             module_.types.pointer(operand_type(0)).element)
                                       .owner;
                    auto storage_type = module_.types.pointer(operand_type(0)).element;
                    auto element = module_.types.owner(storage_type).element;
                    auto element_at = [&](const std::shared_ptr<OwnerControl>& owner,
                                          uint64_t index) {
                        return memory_.offset(owner->storage_backing, element,
                                              owner->storage_begin + index);
                    };
                    if (in.op == Op::StorageCount) {
                        result.integer = storage->element_count;
                    } else if (in.op == Op::StorageCapacity) {
                        result.integer = storage->capacity;
                    } else if (in.op == Op::StorageAllocator) {
                        result.owner = storage->allocator;
                        if (!result.owner->immortal) {
                            ++result.owner->strong;
                        }
                    } else if (in.op == Op::StorageAppend) {
                        if (storage->element_count == storage->capacity) {
                            result = variant(1, operand(1));
                        } else {
                            if (storage->storage_begin + storage->element_count ==
                                storage->capacity) {
                                for (uint64_t i = 0; i < storage->element_count; ++i) {
                                    auto source = element_at(storage, i);
                                    auto moved = memory_.read(source, element);
                                    memory_.uninitialize(source, element);
                                    memory_.write(
                                        memory_.offset(storage->storage_backing, element, i),
                                        element, moved);
                                }
                                storage->storage_begin = 0;
                            }
                            memory_.write(element_at(storage, storage->element_count++), element,
                                          operand(1));
                            result = variant(0, Value{});
                        }
                    } else if (in.op == Op::StoragePop || in.op == Op::StoragePopFront) {
                        if (!storage->element_count) {
                            result = variant(0);
                        } else {
                            --storage->element_count;
                            auto address = element_at(
                                storage, in.op == Op::StoragePopFront ? 0 : storage->element_count);
                            result = variant(1, memory_.read(address, element));
                            memory_.uninitialize(address, element);
                            if (in.op == Op::StoragePopFront) {
                                ++storage->storage_begin;
                            }
                            if (!storage->element_count) {
                                storage->storage_begin = 0;
                            }
                        }
                    } else if (in.op == Op::StorageTruncate) {
                        auto keep = operand(1).integer;
                        result.integer = target_int(keep) >= 0;
                        while (result.integer && storage->element_count > keep) {
                            auto address = element_at(storage, --storage->element_count);
                            destroy(address, element, depth);
                            memory_.uninitialize(address, element);
                        }
                        if (!storage->element_count) {
                            storage->storage_begin = 0;
                        }
                    } else if (in.op == Op::StorageExtendUninit) {
                        auto extra = operand(1).integer;
                        result.integer = target_int(extra) >= 0 &&
                                         extra <= storage->capacity - storage->element_count;
                        if (result.integer &&
                            storage->storage_begin + storage->element_count + extra >
                                storage->capacity) {
                            for (uint64_t i = 0; i < storage->element_count; ++i) {
                                auto source = element_at(storage, i);
                                auto moved = memory_.read(source, element);
                                memory_.uninitialize(source, element);
                                memory_.write(memory_.offset(storage->storage_backing, element, i),
                                              element, moved);
                            }
                            storage->storage_begin = 0;
                        }
                        auto slot = module_.types.manual_storage(element).element;
                        for (uint64_t i = 0; result.integer && i < extra; ++i) {
                            memory_.write(element_at(storage, storage->element_count++), element,
                                          memory_.wrap(slot, nullptr, false));
                        }
                    } else if (in.op == Op::StorageAppendBytes) {
                        auto bytes = operand(1);
                        std::vector<Value> copied;
                        copied.reserve(bytes.integer);
                        for (uint64_t i = 0; i < bytes.integer; ++i) {
                            auto at = static_cast<int64_t>(bytes.span_offset + i);
                            copied.push_back(
                                memory_.read(memory_.offset(bytes.address, element, at), element));
                        }
                        result.integer =
                            bytes.integer <= storage->capacity - storage->element_count;
                        if (result.integer &&
                            storage->storage_begin + storage->element_count + bytes.integer >
                                storage->capacity) {
                            for (uint64_t i = 0; i < storage->element_count; ++i) {
                                auto source = element_at(storage, i);
                                auto moved = memory_.read(source, element);
                                memory_.uninitialize(source, element);
                                memory_.write(memory_.offset(storage->storage_backing, element, i),
                                              element, moved);
                            }
                            storage->storage_begin = 0;
                        }
                        for (uint64_t i = 0; result.integer && i < copied.size(); ++i) {
                            memory_.write(element_at(storage, storage->element_count++), element,
                                          copied[i]);
                        }
                    } else if (in.op == Op::StorageMove) {
                        auto target = memory_
                                          .read(operand(1).address,
                                                module_.types.pointer(operand_type(1)).element)
                                          .owner;
                        result.integer = target != storage && !target->element_count &&
                                         target->capacity >= storage->element_count;
                        if (result.integer) {
                            target->storage_begin = 0;
                            for (uint64_t i = 0; i < storage->element_count; ++i) {
                                auto address = element_at(storage, i);
                                memory_.write(element_at(target, i), element,
                                              memory_.read(address, element));
                                memory_.uninitialize(address, element);
                            }
                            target->element_count = storage->element_count;
                            storage->element_count = 0;
                            storage->storage_begin = 0;
                        }
                    } else {
                        result.address = element_at(storage, 0);
                        result.integer = storage->element_count;
                    }
                    break;
                }
                case Op::SpanFromArray: {
                    auto array = module_.types.pointer(operand_type(0)).element;
                    result.integer = module_.types.array(array).count;
                    result.address = operand(0).address;
                    break;
                }
                case Op::SpanSplit: {
                    auto first = operand(0), second = first;
                    auto index = operand(1).integer;
                    if (index > first.integer) {
                        trap(in.span, "span split index out of bounds");
                    }
                    first.integer = index;
                    second.integer -= index;
                    second.span_offset += index;
                    result.elements = {std::move(first), std::move(second)};
                    break;
                }
                case Op::SpanReadOnly:
                    result = operand(0);
                    break;
                case Op::SpanReborrow:
                    result = memory_.read(place(fn, locals, in.place, in.span),
                                          place_type(module_, fn, in.place));
                    break;
                case Op::SpanCount:
                    result.integer = memory_
                                         .read(place(fn, locals, in.place, in.span),
                                               place_type(module_, fn, in.place))
                                         .integer;
                    break;
                case Op::SystemAllocator:
                    result.owner = new_owner();
                    result.owner->immortal = true;
                    break;
                case Op::AllocatorCreate: {
                    if (!operand(1).integer || !operand(2).integer || !operand(3).integer) {
                        result = variant(0);
                        break;
                    }
                    Value allocator;
                    allocator.owner = new_owner();
                    allocator.owner->context = operand(0);
                    allocator.owner->allocate_callback =
                        FunctionId{static_cast<uint32_t>(operand(1).integer)};
                    allocator.owner->deallocate_callback =
                        FunctionId{static_cast<uint32_t>(operand(2).integer)};
                    allocator.owner->destroy_callback =
                        FunctionId{static_cast<uint32_t>(operand(3).integer)};
                    result = variant(1, allocator);
                    break;
                }
                case Op::OwnerAllocate: {
                    Value owner;
                    auto result_type = fn.locals[in.result.value].type;
                    auto tuple = module_.types.enumeration(result_type).variants[0].payload;
                    auto owner_type = module_.types.record(tuple).fields[0].type;
                    auto metadata = module_.types.owner(owner_type);
                    auto layout = module_.types.layout(metadata.element, module_.target).value();
                    auto allocator = memory_
                                         .read(operand(1).address,
                                               module_.types.pointer(operand_type(1)).element)
                                         .owner;
                    owner.owner = single_block(metadata.kind)
                                      ? allocate_block(allocator, layout.size, layout.alignment)
                                      : allocate_heap(allocator, YUGO_GUARDED_CONTROL_SIZE,
                                                      layout.size, layout.alignment);
                    if (!owner.owner) {
                        result = variant(1, operand(0));
                        break;
                    }
                    *owner.owner->payload = operand(0);
                    owner.owner->type = owner_type;
                    if (single_block(metadata.kind)) {
                        attach_payload(owner.owner, operand_type(0));
                    } else if (!owner.owner->raw_allocations.empty()) {
                        memory_.attach({owner.owner->payload, {}, 0, 0, operand_type(0)},
                                       owner.owner->raw_allocations.back().pointer.address,
                                       operand_type(0));
                    }
                    result = variant(0, std::move(owner));
                    break;
                }
                case Op::OwnerDowngrade:
                    result = memory_.read(operand(0).address,
                                          module_.types.pointer(operand_type(0)).element);
                    ++result.owner->weak;
                    break;
                case Op::OwnerUpgrade: {
                    auto descriptor = memory_.read(operand(0).address,
                                                   module_.types.pointer(operand_type(0)).element);
                    auto control = descriptor.owner;
                    if (control->strong) {
                        ++control->strong;
                        Value owner;
                        owner.owner = control;
                        owner.witness = descriptor.witness;
                        result = variant(1, std::move(owner));
                    } else {
                        result = variant(0);
                    }
                    break;
                }
                case Op::OwnerShare:
                case Op::OwnerTakeUnique: {
                    // Weak handles keep the old block alive when Shared becomes Unique; move the
                    // payload to a new block unless no Weak handles remain.
                    auto input = operand(0).owner;
                    auto result_owner =
                        module_.types
                            .record(module_.types.enumeration(fn.locals[in.result.value].type)
                                        .variants[0]
                                        .payload)
                            .fields[0]
                            .type;
                    if (in.op == Op::OwnerTakeUnique && input->strong != 1) {
                        result = variant(1, operand(0));
                        break;
                    }
                    Value owner;
                    owner.witness = operand(0).witness;
                    if (in.op == Op::OwnerShare || input->weak == 1) {
                        input->strong = 1;
                        input->weak = 1;
                        input->type = result_owner;
                        owner.owner = input;
                        result = variant(0, std::move(owner));
                        break;
                    }
                    // An erased payload's layout is its concrete type's.
                    auto element = module_.types.owner(result_owner).element;
                    if (module_.types[element].kind == TypeKind::Dynamic) {
                        element = module_.witnesses[operand(0).witness.value].concrete;
                    }
                    auto layout = module_.types.layout(element, module_.target).value();
                    auto control = allocate_block(input->allocator, layout.size, layout.alignment);
                    if (!control) {
                        result = variant(1, operand(0));
                        break;
                    }
                    control->payload = std::move(input->payload);
                    control->origin = input->origin;
                    control->origin_count = input->origin_count;
                    control->type = result_owner;
                    attach_payload(control, element);
                    input->strong = 0;
                    if (--input->weak == 0) {
                        release_control(input);
                    }
                    owner.owner = std::move(control);
                    result = variant(0, std::move(owner));
                    break;
                }
                case Op::Trap: {
                    if (operand_type(0) == builtin(Builtin::String)) {
                        trap(in.span, std::string(operand(0).text));
                    }
                    const auto& view = operand(0);
                    auto element = builtin(Builtin::U8);
                    std::string message;
                    for (uint64_t i = 0; i < std::min<uint64_t>(view.integer, 4096); ++i) {
                        message += static_cast<char>(
                            memory_
                                .read(memory_.offset(view.address, element,
                                                     view.span_offset + static_cast<int64_t>(i)),
                                      element)
                                .integer);
                    }
                    trap(in.span, std::move(message));
                }
                case Op::Print: {
                    auto type = operand_type(0);
                    std::string text;
                    if (type == builtin(Builtin::String)) {
                        text = operand(0).text;
                    } else if (module_.types.floating(type)) {
                        auto format = cfg::float_format_of(module_.types, type);
                        char bytes[64];
                        auto bits = cfg::float_to_bits(operand(0).floating, format);
                        text.assign(bytes, float_text::format(bits, unsigned(format), bytes));
                    } else {
                        text = scalar_text(type, operand(0), false);
                    }
                    emit_output(text + "\n");
                    break;
                }
                case Op::CoroutineContext:
                    result = activation->context;
                    break;
                case Op::CoroutineInput:
                    // The answer the resuming poll passed in, consumed once.
                    result = std::move(activation->input);
                    activation->input = {};
                    break;
                case Op::CoroutineRequest:
                    activation->yielded = operand(0);
                    activation->produced = cfg::StepCase::Requested;
                    break;
                case Op::CoroutinePoll: {
                    auto frame = place_type(module_, fn, in.place);
                    auto policy = cfg::coroutine_policy(module_.types.coroutine(frame).kind);
                    Value context, input;
                    if (policy.context && policy.input) {
                        context = operand(0);
                        input = operand(1);
                    } else if (policy.input) {
                        input = in.operands.empty() ? Value{} : operand(0);
                    } else if (!in.operands.empty()) {
                        context = operand(0);
                    }
                    result = poll_frame(place(fn, locals, in.place, in.span), frame,
                                        std::move(context), std::move(input), in.span, depth);
                    break;
                }
                case Op::CoroutineYield:
                    activation->yielded = operand(0);
                    activation->produced = cfg::StepCase::Yielded;
                    break;
                case Op::GpuNative:
                    trap(in.span, "inline GPU code cannot run in the simulator; select a Yugo "
                                  "fallback with const if target.gpu_is_simulator");
                case Op::Asm: {
                    std::vector<Value> inputs;
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        inputs.push_back(operand(i));
                    }
                    AsmHost host{[&](SourceSpan span) { tick(span); },
                                 [&](SourceSpan span, std::string message) {
                                     trap(span, std::move(message));
                                 }};
                    auto produced = run_asm_block(module_, memory_, fn, in, inputs, host);
                    if (in.result) {
                        result = std::move(produced);
                    }
                    break;
                }
                case Op::Assert:
                    if (!operand(0).integer) {
                        if (in.operands.size() == 3) {
                            auto type = operand_type(1);
                            trap(in.span, "assertion failed: " + in.text +
                                              " (left: " + scalar_text(type, operand(1)) +
                                              ", right: " + scalar_text(type, operand(2)) + ")");
                        }
                        trap(in.span, "assertion failed");
                    }
                    break;
                }
                if (static_ && static_->halted) [[unlikely]] {
                    return {TermKind::Return, {}, block};
                }
                for (auto consumed : consumed_operands(module_, fn, in)) {
                    live[consumed.value] = false;
                    if (observer_) [[unlikely]] {
                        end_local(frame, fn, consumed, in.span, false);
                    }
                }
                if (in.result) {
                    if (!live[in.result.value]) {
                        memory_.register_root(locals[in.result.value]);
                    }
                    memory_.write(locals[in.result.value], fn.locals[in.result.value].type, result);
                    live[in.result.value] = true;
                }
                if (observer_ || history_) [[unlikely]] {
                    if (threads_[scheduler_.current()].entered != entered) {
                        returned_to(frame, in);
                    }
                }
            }
            auto term = body.terminator;
            if (history_) [[unlikely]] {
                remember(frame, term.statement, term.span);
            }
            frame.span = term.span;
            frame.scope = term.scope;
            frame.statement = term.statement;
            frame.instruction = static_cast<uint32_t>(body.instructions.size());
            frame.terminator = true;
            if (observer_) [[unlikely]] {
                observer_->step(view_);
            }
            tick(term.span);
            if (term.kind == TermKind::Return) {
                return {TermKind::Return,
                        term.value ? memory_.read(locals[term.value.value],
                                                  fn.locals[term.value.value].type)
                                   : Value{},
                        block};
            }
            if (term.kind == TermKind::Suspend || term.kind == TermKind::Cancel) {
                return {term.kind, {}, block};
            }
            if (term.kind == TermKind::Unreachable) {
                trap(term.span, "unreachable code executed");
            }
            block = term.kind == TermKind::Jump ||
                            memory_.read(locals[term.value.value], fn.locals[term.value.value].type)
                                .integer
                        ? term.first.value
                        : term.second.value;
        }
    }

    class Inspected final : public debug::ValueSource {
        Interpreter& vm_;
        TypeId type_;
        Value value_;
        std::string problem_;
        std::vector<bool> missing_;
        const Types& types() const {
            return vm_.module_.types;
        }
        TypeId concrete(TypeId element) const {
            if (types()[element].kind == TypeKind::Dynamic && value_.witness &&
                value_.witness.value < vm_.module_.witnesses.size()) {
                return vm_.module_.witnesses[value_.witness.value].concrete;
            }
            return element;
        }
        static std::unique_ptr<debug::ValueSource> of(Interpreter& vm, TypeId type, Value value) {
            return std::make_unique<Inspected>(vm, type, std::move(value), std::string{});
        }

      public:
        Inspected(Interpreter& vm, TypeId type, Value value, std::string problem)
            : vm_(vm), type_(type), value_(std::move(value)), problem_(std::move(problem)) {}
        void missing(std::vector<bool> fields) {
            missing_ = std::move(fields);
        }
        static std::unique_ptr<debug::ValueSource> read(Interpreter& vm, const Address& address,
                                                        TypeId type) {
            try {
                return of(vm, type, vm.memory_.read(address, type));
            } catch (const MemoryError& error) {
                return std::make_unique<Inspected>(vm, type, Value{}, error.message);
            } catch (const std::exception&) {
                return std::make_unique<Inspected>(vm, type, Value{}, "unreadable storage");
            }
        }
        TypeId type() const override {
            return type_;
        }
        std::optional<uint64_t> bits() const override {
            auto kind = types()[type_].kind;
            if (!problem_.empty()) {
                return {};
            }
            if (kind == TypeKind::Bool || kind == TypeKind::Char || kind == TypeKind::Function) {
                return value_.integer;
            }
            if (kind == TypeKind::Integer) {
                return value_.integer & scalar_mask(types().numeric(type_).bits);
            }
            return {};
        }
        std::optional<double> number() const override {
            if (problem_.empty() && types()[type_].kind == TypeKind::Float) {
                return value_.floating;
            }
            return {};
        }
        std::optional<std::string> text(size_t limit, uint64_t& size) const override {
            if (!problem_.empty() || types()[type_].kind != TypeKind::String) {
                return {};
            }
            if (type_ != builtin(Builtin::Bytes)) {
                size = value_.text.size();
                return std::string(value_.text.substr(0, limit));
            }
            size = value_.integer;
            std::string bytes;
            try {
                for (uint64_t i = 0; i < std::min<uint64_t>(size, limit); ++i) {
                    auto element = vm_.memory_.offset(value_.address, builtin(Builtin::U8), i);
                    bytes +=
                        static_cast<char>(vm_.memory_.read(element, builtin(Builtin::U8)).integer);
                }
            } catch (const std::exception&) {
            } catch (const MemoryError&) {
            }
            return bytes;
        }
        std::optional<uint32_t> tag() const override {
            if (problem_.empty() && types()[type_].kind == TypeKind::Enum) {
                return static_cast<uint32_t>(value_.integer);
            }
            return {};
        }
        std::optional<uint64_t> count() const override {
            if (!problem_.empty()) {
                return {};
            }
            auto kind = types()[type_].kind;
            if (kind == TypeKind::Array) {
                return types().array(type_).count;
            }
            if (kind == TypeKind::Span) {
                return value_.integer;
            }
            if (kind == TypeKind::Owner && types().owner(type_).kind == OwnerKind::Storage &&
                value_.owner) {
                return value_.owner->element_count;
            }
            return {};
        }
        std::unique_ptr<debug::ValueSource> child(uint64_t index) const override {
            if (!problem_.empty()) {
                return {};
            }
            try {
                auto kind = types()[type_].kind;
                if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
                    const auto& record = types().record(type_);
                    if (record.union_layout || index >= record.fields.size() ||
                        index >= value_.elements.size()) {
                        return {};
                    }
                    if (index < missing_.size() && missing_[index]) {
                        return std::make_unique<Inspected>(vm_, record.fields[index].type, Value{},
                                                           "uninitialized");
                    }
                    return of(vm_, record.fields[index].type, value_.elements[index]);
                }
                if (kind == TypeKind::Array) {
                    auto array = types().array(type_);
                    if (index >= array.count || index >= value_.elements.size()) {
                        return {};
                    }
                    return of(vm_, array.element, value_.elements[index]);
                }
                if (kind == TypeKind::Cell && index == 0 && !value_.elements.empty()) {
                    return of(vm_, types().cell(type_).element, value_.elements[0]);
                }
                if (kind == TypeKind::Enum) {
                    const auto& variants = types().enumeration(type_).variants;
                    if (value_.integer >= variants.size() || value_.elements.empty()) {
                        return {};
                    }
                    auto payload_type = variants[value_.integer].payload;
                    const auto& payload = value_.elements[0];
                    auto payload_kind = types()[payload_type].kind;
                    if (payload_kind == TypeKind::Tuple || payload_kind == TypeKind::Record) {
                        return Inspected(vm_, payload_type, payload, {}).child(index);
                    }
                    return index == 0 && payload_type != builtin(Builtin::Void)
                               ? of(vm_, payload_type, payload)
                               : nullptr;
                }
                if (kind == TypeKind::Span) {
                    if (index >= value_.integer) {
                        return {};
                    }
                    auto element = types().span(type_).element;
                    return read(vm_, vm_.memory_.offset(value_.address, element, index), element);
                }
                if (kind == TypeKind::Owner && types().owner(type_).kind == OwnerKind::Storage &&
                    value_.owner && index < value_.owner->element_count) {
                    auto element = types().owner(type_).element;
                    return read(vm_,
                                vm_.memory_.offset(value_.owner->storage_backing, element,
                                                   value_.owner->storage_begin + index),
                                element);
                }
            } catch (const MemoryError& error) {
                return std::make_unique<Inspected>(vm_, type_, Value{}, error.message);
            } catch (const std::exception&) {
                return {};
            }
            return {};
        }
        std::unique_ptr<debug::ValueSource> target() const override {
            if (!problem_.empty()) {
                return {};
            }
            auto kind = types()[type_].kind;
            if (kind == TypeKind::Reference || kind == TypeKind::Pointer) {
                if (!value_.address.root && !value_.address.region) {
                    return {};
                }
                return read(vm_, value_.address, concrete(types().pointer(type_).element));
            }
            if ((kind == TypeKind::Owner || kind == TypeKind::Guard) && value_.owner) {
                auto owner_kind = kind == TypeKind::Owner
                                      ? types().owner(type_).kind
                                      : cfg::guard_owner(types().guard(type_).kind);
                if (!cfg::owner_has_payload(owner_kind) || owner_kind == OwnerKind::Storage ||
                    owner_kind == OwnerKind::Thread || !value_.owner->payload ||
                    ((cfg::weak_family(owner_kind) || cfg::shared_family(owner_kind)) &&
                     !value_.owner->strong)) {
                    return {};
                }
                auto element = kind == TypeKind::Owner ? types().owner(type_).element
                                                       : types().guard(type_).element;
                return of(vm_, concrete(element), *value_.owner->payload);
            }
            return {};
        }
        debug::OwnerState owner() const override {
            debug::OwnerState state;
            auto kind = types()[type_].kind;
            if (!problem_.empty() || (kind != TypeKind::Owner && kind != TypeKind::Guard) ||
                !value_.owner) {
                return state;
            }
            const auto& control = *value_.owner;
            state.present = true;
            auto owner_kind = kind == TypeKind::Owner ? types().owner(type_).kind
                                                      : cfg::guard_owner(types().guard(type_).kind);
            switch (owner_kind) {
            case OwnerKind::Shared:
            case OwnerKind::Weak:
            case OwnerKind::AtomicShared:
            case OwnerKind::AtomicWeak:
                state.strong = control.strong;
                state.weak = control.weak;
                state.expired = control.strong == 0;
                break;
            case OwnerKind::Kutu:
                state.borrows = control.borrows;
                break;
            case OwnerKind::Mutex:
                state.locked = control.borrows == -1;
                if (state.locked) {
                    state.holder = control.holder;
                }
                break;
            case OwnerKind::Storage:
                state.count = control.element_count;
                state.capacity = control.capacity;
                break;
            default:
                break;
            }
            return state;
        }
        std::optional<debug::FrameState> frame() const override {
            if (!problem_.empty() || types()[type_].kind != TypeKind::Coroutine ||
                !value_.activation) {
                return {};
            }
            const auto& activation = *value_.activation;
            debug::FrameState state;
            using Kind = debug::FrameState::Kind;
            switch (activation.state) {
            case Activation::State::Suspended:
                state.kind = activation.started ? Kind::Suspended : Kind::Unstarted;
                break;
            case Activation::State::Running:
                state.kind = Kind::Running;
                break;
            case Activation::State::Completed:
                state.kind = Kind::Completed;
                break;
            }
            const auto& body = vm_.module_.functions[activation.function.value];
            if (activation.suspended < body.blocks.size()) {
                state.suspended = body.blocks[activation.suspended].terminator.span;
            }
            return state;
        }
        std::optional<uint64_t> identity() const override {
            if (value_.owner) {
                return reinterpret_cast<uintptr_t>(value_.owner.get());
            }
            if (value_.address.region) {
                return (value_.address.region << 32 ^ value_.address.offset) ^
                       (value_.address.region >> 32) * 0x9E3779B97F4A7C15;
            }
            if (value_.address.root) {
                return reinterpret_cast<uintptr_t>(value_.address.root.get());
            }
            return {};
        }
        std::string problem() const override {
            return problem_;
        }
    };
    class View final : public Execution {
        Interpreter& vm_;
        const ActiveFrame* active(uint32_t thread, size_t index) const {
            if (thread >= vm_.threads_.size()) {
                return nullptr;
            }
            const auto& frames = vm_.threads_[thread].frames;
            return index < frames.size() ? &frames[frames.size() - 1 - index] : nullptr;
        }

      public:
        explicit View(Interpreter& vm) : vm_(vm) {}
        uint32_t thread() const override {
            return vm_.scheduler_.current();
        }
        std::vector<uint32_t> threads() const override {
            std::vector<uint32_t> result;
            for (uint32_t i = 0; i < vm_.threads_.size(); ++i) {
                if (!vm_.threads_[i].finished && !vm_.threads_[i].frames.empty()) {
                    result.push_back(i);
                }
            }
            return result;
        }
        size_t frame_count(uint32_t thread) const override {
            return thread < vm_.threads_.size() ? vm_.threads_[thread].frames.size() : 0;
        }
        FrameView frame(uint32_t thread, size_t index) const override {
            auto frame = active(thread, index);
            if (!frame) {
                return {};
            }
            return {frame->function,   frame->span,
                    frame->block,      frame->scope,
                    frame->statement,  frame->instruction,
                    frame->terminator, frame->activation != nullptr,
                    frame->returned};
        }
        bool live(uint32_t thread, size_t index, LocalId local) const override {
            auto frame = active(thread, index);
            return frame && local.value < frame->live->size() && (*frame->live)[local.value];
        }
        std::unique_ptr<debug::ValueSource> local(uint32_t thread, size_t index,
                                                  LocalId local) override {
            auto frame = active(thread, index);
            if (!frame || !local || local.value >= frame->locals->size()) {
                return {};
            }
            auto type = frame->body->locals[local.value].type;
            if (!(*frame->live)[local.value]) {
                return std::make_unique<Inspected>(vm_, type, Value{}, "not live");
            }
            if (frame->body->locals[local.value].convention == Convention::Out) {
                const auto& fn = *frame->body;
                auto fields = cfg::out_fields(vm_.module_.types, type);
                auto filled = [&](uint32_t field) {
                    auto slot = vm_.out_slot(fn, local.value, field);
                    return slot < frame->live->size() && (*frame->live)[slot];
                };
                if (!fields) {
                    if (!filled(0)) {
                        return std::make_unique<Inspected>(vm_, type, Value{}, "uninitialized");
                    }
                    return Inspected::read(vm_, (*frame->locals)[local.value], type);
                }
                std::vector<bool> missing(fields);
                bool all = true;
                for (uint32_t f = 0; f < fields; ++f) {
                    missing[f] = !filled(f);
                    all = all && missing[f];
                }
                if (all) {
                    return std::make_unique<Inspected>(vm_, type, Value{}, "uninitialized");
                }
                auto source = Inspected::read(vm_, (*frame->locals)[local.value], type);
                static_cast<Inspected&>(*source).missing(std::move(missing));
                return source;
            }
            return Inspected::read(vm_, (*frame->locals)[local.value], type);
        }
        std::vector<TraceFrame> history(uint32_t thread) const override {
            return vm_.history(thread);
        }
        std::optional<LocalEnd> ended(uint32_t thread, size_t index, LocalId local) const override {
            auto frame = active(thread, index);
            if (!frame || !local || local.value >= frame->ended.size() ||
                (*frame->live)[local.value] || !frame->ended[local.value].span.file) {
                return {};
            }
            return frame->ended[local.value];
        }
        std::unique_ptr<debug::ValueSource> global(GlobalId id) override {
            if (!id || id.value >= vm_.globals_.size()) {
                return {};
            }
            auto type = vm_.module_.globals[id.value].type;
            if (!vm_.global_ready_[id.value]) {
                return std::make_unique<Inspected>(vm_, type, Value{}, "not initialized");
            }
            return Inspected::read(vm_, vm_.globals_[id.value], type);
        }
        uint64_t time() const override {
            return vm_.budget_ - vm_.steps_;
        }
        [[noreturn]] void abort(std::string message) override {
            vm_.observer_ = nullptr;
            auto frame = active(thread(), 0);
            vm_.trap(frame ? frame->span : SourceSpan{}, std::move(message));
        }
    };
    View view_;

  public:
    Interpreter(const Module& module, const InterpretOptions& options)
        : module_(module), steps_(options.steps), budget_(options.steps),
          observer_(options.observer), history_(std::min<uint32_t>(options.history, 4096)),
          system_(options.system), seed_(options.seed), verified_(options.verified),
          memory_(module), view_(*this) {
        threaded_gpu_ = options.threaded_gpu;
    }
    ~Interpreter() {
        // Tear down VM bookkeeping even if the program deliberately leaked a
        // manual token or an ARC cycle. This never runs language destructors.
        for (auto& weak : owner_bookkeeping_) {
            if (auto owner = weak.lock()) {
                owner->payload.reset();
                owner->context = {};
                owner->raw_allocations.clear();
                owner->allocator.reset();
            }
        }
        for (auto& weak : activations_) {
            if (auto activation = weak.lock()) {
                activation->locals.clear();
                activation->owned.clear();
                activation->context = {};
            }
        }
    }
    void static_begin() {
        features_.emplace(module_);
        auto count = module_.globals.size();
        globals_.assign(count, {});
        global_ready_.assign(count, false);
        static_states_.assign(count, GlobalState::Pending);
        for (uint32_t g = 1; g < count; ++g) {
            if (module_.statics[g].present) {
                static_states_[g] = GlobalState::Folded;
                global_ready_[g] = true;
            }
        }
    }
    Address static_storage(uint32_t g, SourceSpan span, unsigned depth = 0) {
        const auto& global = module_.globals[g];
        auto state = static_states_[g];
        if (g != static_->global && state != GlobalState::Folded && !global.external &&
            !global.static_storage) {
            stop(StaticStop::State, span,
                 state == GlobalState::Runtime
                     ? "uses '" + global.name + "', which is initialized at run time"
                     : "uses '" + global.name + "' before its initializer runs");
        }
        if (!globals_[g].region) {
            if (depth >= 256) {
                stop(StaticStop::Limit, span, "static relocation nesting exceeds the depth limit");
            }
            const auto& data = module_.statics[g];
            auto alignment = global.placement.alignment;
            bool readable = !global.mutable_global && !holds_cell(module_.types, global.type) &&
                            memory_.size_of(global.type) <= 65536;
            if (global.external || (data.present && !readable)) {
                globals_[g] = memory_.address_only_storage(global.type, g, alignment);
            } else {
                globals_[g] = memory_.global_storage(global.type, g, alignment);
                if (data.present) {
                    // A prebuilt constant can point to strings and other immutable tables.
                    static_literals_.resize(module_.static_strings.size());
                    load_static_data(g, static_literals_, [&](uint32_t target) {
                        return static_storage(target, span, depth + 1);
                    });
                    memory_.restrict(globals_[g].region, StaticAccess::ReadOnly);
                } else {
                    memory_.restrict(globals_[g].region, StaticAccess::Pending);
                }
            }
        }
        return globals_[g];
    }
    StaticData static_contents(uint32_t g, std::vector<std::string>& strings,
                               std::unordered_map<std::string, uint32_t>& interned) {
        auto span = module_.globals[g].span;
        auto contents = memory_.contents(globals_[g].region);
        if (contents.split) {
            stop(StaticStop::Value, span, "holds part of a pointer");
        }
        StaticData data;
        data.present = true;
        for (const auto& [offset, value, width] : contents.pointers) {
            if (value->owner) {
                stop(StaticStop::Value, span,
                     "owns memory through a reference-counted owner, which static data cannot");
            }
            if (value->activation) {
                stop(StaticStop::Value, span, "holds a coroutine frame");
            }
            if (value->witness || value->address.witness) {
                stop(StaticStop::Value, span,
                     "holds a dynamic value, which static data does not support");
            }
            auto target = memory_.target_of(value->address);
            Relocation relocation{offset};
            switch (target.kind) {
            case Memory::Target::Kind::None:
                if (!value->integer) {
                    continue;
                }
                if (value->integer >= module_.functions.size()) {
                    stop(StaticStop::Internal, span, "holds an invalid function value");
                }
                relocation.kind = Relocation::Kind::Function;
                relocation.target = static_cast<uint32_t>(value->integer);
                break;
            case Memory::Target::Kind::Global:
                relocation.kind = Relocation::Kind::Global;
                relocation.target = target.global;
                relocation.addend = target.offset;
                break;
            case Memory::Target::Kind::Literal: {
                if (!value->text.empty() && value->text != target.literal.substr(target.offset)) {
                    stop(StaticStop::Value, span, "holds part of a string literal");
                }
                auto [found, inserted] = interned.try_emplace(
                    std::string(target.literal), static_cast<uint32_t>(strings.size()));
                if (inserted) {
                    strings.emplace_back(target.literal);
                }
                relocation.kind = Relocation::Kind::String;
                relocation.target = found->second;
                relocation.addend = target.offset;
                break;
            }
            case Memory::Target::Kind::Other:
                stop(StaticStop::Value, span,
                     target.alive ? "points to a temporary or to heap memory, which static "
                                    "data cannot"
                                  : "holds a dangling pointer");
            }
            if (relocation.bytes(module_.target.layout) != width) {
                stop(StaticStop::Value, span, "pointer width differs from its relocation target");
            }
            data.relocations.push_back(relocation);
        }
        if (std::any_of(contents.bytes.begin(), contents.bytes.end(),
                        [](uint8_t byte) { return byte != 0; })) {
            data.bytes = std::move(contents.bytes);
        }
        for (uint64_t i = 0; i < contents.defined.size();) {
            if (contents.defined[i]) {
                ++i;
                continue;
            }
            auto begin = i;
            while (i < contents.defined.size() && !contents.defined[i]) {
                ++i;
            }
            data.undefined.emplace_back(begin, i);
        }
        return data;
    }
    StaticOutcome static_evaluate(uint32_t g, FunctionId initializer, uint32_t start,
                                  uint32_t stop_block, uint64_t steps,
                                  std::vector<std::string>& strings,
                                  std::unordered_map<std::string, uint32_t>& interned) {
        StaticOutcome outcome;
        const auto& fn = module_.functions[initializer.value];
        if (static_initializer_ != initializer) {
            for (const auto& local : static_owned_) {
                memory_.invalidate(local);
            }
            static_owned_.clear();
            bind(fn, {}, static_locals_, static_live_, static_owned_);
            static_initializer_ = initializer;
        }
        StaticRun run;
        run.global = g;
        run.stop = stop_block;
        run.initializer = &fn;
        static_ = &run;
        steps_ = budget_ = steps;
        try {
            {
                FramePush active(
                    threads_[scheduler_.current()].frames,
                    {initializer, &fn, &static_locals_, &static_live_, nullptr, start, fn.span});
                run_frame(fn, static_locals_, static_live_, start, 0, nullptr, active.frame);
            }
            if (!run.halted) {
                if (!run.published) {
                    stop(StaticStop::Internal, module_.globals[g].span,
                         "ends without publishing its value");
                }
                outcome.data = static_contents(g, strings, interned);
                outcome.folded = true;
            }
        } catch (const StaticStopped& stopped) {
            outcome.stop = stopped.kind;
            outcome.reason = stopped.reason;
            outcome.span = stopped.span;
            outcome.backtrace = stopped.backtrace;
        } catch (const Trap& trapped) {
            outcome.stop = trapped.limit ? StaticStop::Limit : StaticStop::Trap;
            outcome.reason = trapped.message;
            outcome.span = trapped.span;
            outcome.backtrace = trapped.backtrace;
        } catch (const MemoryError& error) {
            outcome.stop = error.limit ? StaticStop::Limit : StaticStop::Internal;
            outcome.reason = error.message;
        } catch (const std::bad_alloc&) {
            outcome.stop = StaticStop::Limit;
            outcome.reason = "interpreter memory budget exhausted";
        } catch (const std::logic_error&) {
            outcome.stop = StaticStop::Internal;
            outcome.reason = "invalid interpreter storage representation";
        }
        // A halt is the reason, even when a frame failed on its way out.
        if (run.halted) {
            outcome = {};
            outcome.stop = run.kind;
            outcome.reason = std::move(run.reason);
            outcome.span = run.span;
            outcome.backtrace = std::move(run.backtrace);
        }
        static_ = nullptr;
        const auto& global = module_.globals[g];
        static_states_[g] = outcome.folded ? GlobalState::Folded : GlobalState::Runtime;
        if (auto region = globals_[g].region) {
            bool readable =
                outcome.folded && !global.mutable_global && !holds_cell(module_.types, global.type);
            memory_.restrict(region, readable ? StaticAccess::ReadOnly : StaticAccess::AddressOnly);
        }
        return outcome;
    }
    void static_skip(uint32_t g) {
        static_states_[g] = GlobalState::Runtime;
    }
    uint64_t static_steps() const {
        return budget_ - steps_;
    }
    void static_module() {
        memory_.begin_allowance();
    }
    template <class AddressOf>
    void load_static_data(uint32_t g, std::vector<Address>& literals, AddressOf address) {
        const auto& data = module_.statics[g];
        std::vector<std::pair<uint64_t, Value>> pointers;
        for (const auto& relocation : data.relocations) {
            Value value;
            if (relocation.kind == Relocation::Kind::Function) {
                value.integer = relocation.target;
            } else if (relocation.kind == Relocation::Kind::Global) {
                const auto& global = module_.globals[relocation.target];
                auto target = address(relocation.target);
                value.address =
                    memory_.region_address(target.region, relocation.addend,
                                           relocation.addend ? builtin(Builtin::U8) : global.type);
            } else {
                const auto& text = module_.static_strings[relocation.target];
                auto& literal = literals[relocation.target];
                if (!literal.region) {
                    literal = memory_.string(text);
                }
                value.address =
                    memory_.region_address(literal.region, relocation.addend, builtin(Builtin::U8));
                auto rest = std::min<uint64_t>(relocation.addend, text.size());
                value.text = std::string_view(text).substr(rest);
                value.integer = text.size() - rest;
            }
            pointers.emplace_back(relocation.offset, std::move(value));
        }
        memory_.lay_out(globals_[g].region, data, pointers);
    }
    void lay_out_statics() {
        std::vector<Address> literals(module_.static_strings.size());
        for (uint32_t g = 1; g < module_.globals.size(); ++g) {
            const auto& data = module_.statics[g];
            if (!data.present) {
                continue;
            }
            load_static_data(g, literals, [&](uint32_t target) {
                if (!globals_[target].region) {
                    globals_[target] =
                        memory_.address_only_storage(module_.globals[target].type, target);
                }
                return globals_[target];
            });
            // Read-only data natively (.rodata): a write through a pointer traps here too.
            const auto& global = module_.globals[g];
            if (!global.mutable_global && !holds_cell(module_.types, global.type)) {
                memory_.restrict(globals_[g].region, StaticAccess::ReadOnly);
            }
            global_ready_[g] = true;
        }
    }
    Interpretation run(FunctionId entry) {
        Interpretation result;
        Diagnostics diagnostics;
        if (!verified_ && !verify(module_, diagnostics)) {
            result.error = "interpreter rejected invalid MIR";
            return result;
        }
        if (!entry) {
            entry = module_.main;
        }
        if (!entry || entry == module_.initializer || entry.value >= module_.functions.size() ||
            !module_.functions[entry.value].parameters.empty() ||
            std::find(module_.initializers.begin(), module_.initializers.end(), entry) !=
                module_.initializers.end()) {
            result.error = "interpreter requires a parameterless ordinary entry function";
            return result;
        }
        try {
            globals_.resize(module_.globals.size());
            global_ready_.resize(module_.globals.size(), false);
            for (uint32_t g = 1; g < module_.globals.size(); ++g) {
                if (!module_.globals[g].external) {
                    globals_[g] = memory_.global_storage(module_.globals[g].type, g,
                                                         module_.globals[g].placement.alignment);
                }
            }
            lay_out_statics();
            if (module_.initializer) {
                call(module_.initializer, {}, 0);
            }
            result.result = call(entry, {}, 0).integer;
        } catch (const Scheduler::Abort&) {
        } catch (const MemoryError& error) {
            result.error = error.message;
            result.resource_limit = error.limit;
        } catch (const Trap& error) {
            result.error = error.message;
            result.trap_span = error.span;
            result.backtrace = error.backtrace;
            result.history = error.history;
            result.resource_limit = error.limit;
        } catch (const std::bad_alloc&) {
            result.error = "interpreter memory budget exhausted";
            result.resource_limit = true;
        } catch (const std::logic_error&) {
            result.error = "invalid interpreter storage representation";
        }
        // Like process exit, ending the entry thread abandons remaining workers.
        scheduler_.shutdown();
        if (result.error.empty()) {
            // Owners reachable from globals live for the process and are not leaks.
            std::unordered_set<const OwnerControl*> global_owners;
            std::vector<const Value*> pending;
            std::vector<Value> roots;
            for (uint32_t g = 1; g < globals_.size(); ++g) {
                if (global_ready_[g]) {
                    try {
                        roots.push_back(memory_.read(globals_[g], module_.globals[g].type));
                    } catch (const MemoryError&) {
                    }
                }
            }
            for (const auto& root : roots) {
                pending.push_back(&root);
            }
            std::unordered_set<const Provenance*> handles;
            // Payloads and collection elements are read through memory, which knows
            // their raw backing; the deque keeps the pointers in `pending` stable.
            std::deque<Value> contents;
            auto follow = [&](const OwnerControl& owner) {
                if (!module_.types.valid(owner.type) ||
                    module_.types[owner.type].kind != TypeKind::Owner) {
                    if (owner.payload) {
                        pending.push_back(owner.payload.get());
                    }
                    return;
                }
                auto metadata = module_.types.owner(owner.type);
                try {
                    if (metadata.kind == OwnerKind::Storage) {
                        for (uint64_t i = 0; i < owner.element_count; ++i) {
                            contents.push_back(memory_.read(
                                memory_.offset(owner.storage_backing, metadata.element,
                                               static_cast<int64_t>(owner.storage_begin + i)),
                                metadata.element));
                            pending.push_back(&contents.back());
                        }
                    } else if (owner.payload) {
                        contents.push_back(memory_.read({owner.payload, {}, 0, 0, metadata.element},
                                                        metadata.element));
                        pending.push_back(&contents.back());
                    }
                } catch (const MemoryError&) {
                }
            };
            while (!pending.empty() && global_owners.size() < 65536) {
                auto value = pending.back();
                pending.pop_back();
                for (const auto& element : value->elements) {
                    pending.push_back(&element);
                }
                if (value->storage) {
                    for (const auto& byte : value->storage->bytes) {
                        if (byte.provenance && handles.insert(byte.provenance.get()).second) {
                            pending.push_back(&byte.provenance->value);
                        }
                    }
                }
                if (value->owner && global_owners.insert(value->owner.get()).second) {
                    follow(*value->owner);
                }
            }
            for (const auto& weak : owner_bookkeeping_) {
                auto owner = weak.lock();
                if (!owner || owner->immortal || !owner->strong || !owner->payload ||
                    global_owners.contains(owner.get())) {
                    continue;
                }
                ++result.live_owner_count;
                if (result.live_owners.size() < 16) {
                    result.live_owners.push_back(
                        {module_.types.valid(owner->type) ? module_.types[owner->type].name : "",
                         {owner->origin.begin(), owner->origin.begin() + owner->origin_count},
                         owner->strong});
                }
            }
        }
        if (exit_code_ && result.error.empty() && !thread_failure_) {
            result.result = static_cast<uint64_t>(static_cast<int64_t>(*exit_code_));
            result.exited = true;
        }
        if (system_ && result.error.empty() && !thread_failure_) {
            if (auto divergence = system_->divergence(true); !divergence.empty()) {
                failure_code_ = "R0006";
                result.error = "replay diverged from its recording: " + divergence;
            }
        }
        if (result.error.empty() && thread_failure_) {
            result.error = thread_failure_->message;
            result.trap_span = thread_failure_->span;
            result.backtrace = thread_failure_->backtrace;
            result.history = thread_failure_->history;
            result.resource_limit = thread_failure_->limit;
        } else if (result.error.empty() && !scheduler_.failure().empty()) {
            result.error = scheduler_.failure();
        }
        if (!result.error.empty()) {
            result.result = 0;
            result.code = failure_code_.empty() ? "R0001" : failure_code_;
        }
        result.output = output_.str();
        result.steps = budget_ - steps_;
        return result;
    }
};
} // namespace interpreter_detail
// Use a dedicated stack for the full call-depth limit so user recursion traps
// instead of overflowing the embedding thread's stack.
void on_interpreter_stack(const std::function<void()>& body) {
    struct Job {
        const std::function<void()>& body;
        std::exception_ptr failure;
    } job{body, {}};
    auto run = [](void* context) -> void* {
        auto& job = *static_cast<Job*>(context);
        try {
            job.body();
        } catch (...) {
            job.failure = std::current_exception();
        }
        return nullptr;
    };
    pthread_attr_t attributes;
    pthread_t thread;
    bool started = pthread_attr_init(&attributes) == 0 &&
                   pthread_attr_setstacksize(&attributes, size_t{256} << 20) == 0 &&
                   pthread_create(&thread, &attributes, run, &job) == 0;
    pthread_attr_destroy(&attributes);
    if (!started) {
        run(&job);
    } else {
        pthread_join(thread, nullptr);
    }
    if (job.failure) {
        std::rethrow_exception(job.failure);
    }
}
Interpretation interpret(const Module& module, FunctionId entry, uint64_t steps) {
    InterpretOptions options;
    options.entry = entry;
    options.steps = steps;
    return interpret(module, options);
}
Interpretation interpret(const Module& module, const InterpretOptions& options) {
    Interpretation result;
    on_interpreter_stack(
        [&] { result = interpreter_detail::Interpreter(module, options).run(options.entry); });
    return result;
}
struct StaticEvaluator::Engine {
    InterpretOptions options;
    interpreter_detail::Interpreter vm;
    std::vector<std::string> strings;
    std::unordered_map<std::string, uint32_t> interned;
    uint64_t steps = 0, module_start = 0;
    explicit Engine(const Module& module) : vm(module, options), strings(module.static_strings) {
        for (uint32_t i = 0; i < strings.size(); ++i) {
            interned.emplace(strings[i], i);
        }
        vm.static_begin();
    }
};
StaticEvaluator::StaticEvaluator(const Module& module)
    : engine_(std::make_unique<Engine>(module)) {}
StaticEvaluator::~StaticEvaluator() = default;
StaticOutcome StaticEvaluator::evaluate(GlobalId global, FunctionId initializer, BlockId start,
                                        BlockId stop, uint64_t steps) {
    auto outcome = engine_->vm.static_evaluate(global.value, initializer, start.value, stop.value,
                                               steps, engine_->strings, engine_->interned);
    engine_->steps += engine_->vm.static_steps();
    return outcome;
}
void StaticEvaluator::skip(GlobalId global) {
    engine_->vm.static_skip(global.value);
}
void StaticEvaluator::begin_module() {
    engine_->vm.static_module();
    engine_->module_start = engine_->steps;
}
uint64_t StaticEvaluator::module_steps() const {
    return engine_->steps - engine_->module_start;
}
uint64_t StaticEvaluator::steps_used() const {
    return engine_->steps;
}
std::vector<std::string>& StaticEvaluator::strings() {
    return engine_->strings;
}
} // namespace yugo::mir
