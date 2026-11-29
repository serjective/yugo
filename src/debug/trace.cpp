#include "yugo/debug.h"
#include <istream>
#include <map>
#include <ostream>

namespace yugo::debug {
namespace {
class Tracer final : public mir::ExecutionObserver {
    const Compilation& compilation_;
    const TraceOptions& options_;
    const std::function<void(const json::Value&)>& event_;
    std::vector<size_t> depth_;
    std::vector<bool> traced_;
    size_t emitted_ = 0;
    bool full_ = false;

    json::Value location(SourceSpan span) const {
        auto result = json::Value::object();
        if (span.file) {
            auto position = compilation_.sources.position(span);
            result.set("file", compilation_.sources.file(span.file).name);
            result.set("line", position.line);
            result.set("column", position.column);
        }
        return result;
    }
    void emit(json::Value value) {
        if (emitted_ >= options_.limit) {
            if (!full_) {
                full_ = true;
                auto note = json::Value::object();
                note.set("event", "truncated");
                note.set("limit", options_.limit);
                event_(note);
            }
            return;
        }
        ++emitted_;
        event_(value);
    }

  public:
    Tracer(const Compilation& compilation, const TraceOptions& options,
           const std::function<void(const json::Value&)>& event)
        : compilation_(compilation), options_(options), event_(event) {
        const auto& functions = compilation.module.functions;
        traced_.resize(functions.size());
        for (size_t f = 1; f < functions.size(); ++f) {
            const auto& function = functions[f];
            auto dot = function.name.rfind('.', function.name.find('<'));
            auto base = function.name.substr(dot == std::string::npos ? 0 : dot + 1);
            bool named = options.functions.empty() ||
                         std::find(options.functions.begin(), options.functions.end(),
                                   function.name) != options.functions.end() ||
                         std::find(options.functions.begin(), options.functions.end(), base) !=
                             options.functions.end();
            traced_[f] = named && !function.artificial && !function.blocks.empty();
        }
    }
    void step(mir::Execution& execution) override {
        auto thread = execution.thread();
        if (thread >= depth_.size()) {
            depth_.resize(thread + 1);
        }
        auto count = execution.frame_count(thread);
        auto frame = execution.frame(thread, 0);
        const auto& module = compilation_.module;
        const auto& function = module.functions[frame.function.value];
        if (count > depth_[thread] && traced_[frame.function.value]) {
            auto value = json::Value::object();
            value.set("event", "enter");
            value.set("function", function.name);
            value.set("thread", thread);
            value.set("depth", count);
            value.set("time", execution.time());
            auto& arguments = value.set("arguments", json::Value::array());
            for (uint32_t i = 1; i <= function.parameters.size() && i < function.locals.size();
                 ++i) {
                if (auto source = execution.local(thread, 0, mir::LocalId{i})) {
                    arguments.push(to_json(render(module, *source, function.locals[i].name,
                                                  function.locals[i].name, options_.depth)));
                }
            }
            value.set("location", location(function.span));
            emit(std::move(value));
        }
        depth_[thread] = count;
        if (frame.terminator && traced_[frame.function.value] &&
            frame.block < function.blocks.size()) {
            const auto& terminator = function.blocks[frame.block].terminator;
            if (terminator.kind == mir::TermKind::Return) {
                auto value = json::Value::object();
                value.set("event", "exit");
                value.set("function", function.name);
                value.set("thread", thread);
                value.set("depth", count);
                value.set("time", execution.time());
                if (terminator.value) {
                    if (auto source = execution.local(thread, 0, terminator.value)) {
                        value.set("result", to_json(render(module, *source, "result", "result",
                                                           options_.depth)));
                    }
                }
                value.set("location", location(frame.span));
                emit(std::move(value));
            }
        }
    }
    void mark(mir::Execution& execution, std::string_view label) override {
        auto value = json::Value::object();
        value.set("event", "mark");
        value.set("name", std::string(label));
        value.set("thread", execution.thread());
        value.set("time", execution.time());
        emit(std::move(value));
    }
    void trap(mir::Execution& execution, std::string_view message) override {
        auto value = json::Value::object();
        value.set("event", "trap");
        value.set("message", std::string(message));
        value.set("thread", execution.thread());
        value.set("time", execution.time());
        value.set("location", location(execution.frame(execution.thread(), 0).span));
        emit(std::move(value));
    }
};
}
mir::Interpretation trace(const Compilation& compilation, const TraceOptions& options,
                          const std::function<void(const json::Value&)>& event) {
    Tracer tracer(compilation, options, event);
    mir::InterpretOptions interpret;
    interpret.steps = options.steps;
    interpret.seed = options.seed;
    interpret.observer = &tracer;
    return mir::interpret(compilation.module, interpret);
}
bool convert_trace(std::istream& input, TraceFormat format, std::ostream& output,
                   std::string& error) {
    struct Open {
        std::string function;
        double begin = 0, children = 0;
    };
    struct Totals {
        uint64_t calls = 0;
        double total = 0, self = 0;
    };
    std::map<int64_t, std::vector<Open>> stacks;
    std::map<std::string, Totals> functions;
    std::map<std::string, uint64_t> marks;
    auto counters = json::Value::object();
    std::optional<json::Value> leaks;
    std::string clock = "ns", target, line;
    double last = 0;
    size_t number = 0;
    bool first = true, header = false;
    auto microseconds = [&](double time) { return clock == "ns" ? time / 1000 : time; };
    auto event_out = [&](const json::Value& event) {
        if (format == TraceFormat::Perfetto) {
            output << (first ? "\n" : ",\n") << event.dump();
            first = false;
        }
    };
    if (format == TraceFormat::Perfetto) {
        output << "{\"displayTimeUnit\":\"ns\",\"traceEvents\":[";
    }
    auto slice = [&](const std::string& phase, const std::string& name, int64_t thread,
                     double time) {
        auto event = json::Value::object();
        event.set("name", name);
        event.set("ph", phase);
        event.set("ts", microseconds(time));
        event.set("pid", 1);
        event.set("tid", thread);
        event_out(event);
    };
    auto close = [&](int64_t thread, double time) {
        auto& stack = stacks[thread];
        auto open = stack.back();
        stack.pop_back();
        auto duration = time - open.begin;
        auto& totals = functions[open.function];
        ++totals.calls;
        totals.total += duration;
        totals.self += duration - open.children;
        if (!stack.empty()) {
            stack.back().children += duration;
        }
        slice("E", open.function, thread, time);
    };
    while (std::getline(input, line)) {
        ++number;
        if (line.empty()) {
            continue;
        }
        auto parsed = json::parse(line);
        if (!parsed.value || !parsed.value->is_object()) {
            error = "line " + std::to_string(number) + ": " +
                    (parsed.error.empty() ? "expected a JSON object" : parsed.error);
            return false;
        }
        const auto& event = *parsed.value;
        auto kind = event.string_field("event").value_or("");
        auto thread = event.integer_field("thread").value_or(0);
        const auto* stamp = event.find("time");
        double time = stamp && stamp->is_number() ? stamp->number() : last;
        last = std::max(last, time);
        if (format == TraceFormat::Jsonl && kind != "begin") {
            output << event.dump() << '\n';
        }
        if (kind == "begin") {
            if (event.string_field("kind") != "yugo.trace" ||
                event.integer_field("schemaVersion") != 1) {
                error = "line " + std::to_string(number) + ": not a yugo.trace v1 log";
                return false;
            }
            header = true;
            clock = std::string(event.string_field("clock").value_or("ns"));
            target = std::string(event.string_field("target").value_or(""));
            if (format == TraceFormat::Jsonl) {
                output << event.dump() << '\n';
            }
            continue;
        }
        if (!header) {
            error = "line " + std::to_string(number) + ": the log has no begin record";
            return false;
        }
        if (kind == "enter") {
            auto function = std::string(event.string_field("function").value_or("?"));
            auto& stack = stacks[thread];
            if (stack.size() >= 4096) {
                error = "line " + std::to_string(number) + ": call nesting exceeds 4096";
                return false;
            }
            stack.push_back({function, time, 0});
            slice("B", function, thread, time);
        } else if (kind == "exit") {
            // A ring that wrapped loses early entries: unmatched exits are dropped.
            auto& stack = stacks[thread];
            if (!stack.empty()) {
                close(thread, time);
            }
        } else if (kind == "mark") {
            auto name = std::string(event.string_field("name").value_or(""));
            ++marks[name];
            auto instant = json::Value::object();
            instant.set("name", name);
            instant.set("ph", "i");
            instant.set("s", "t");
            instant.set("ts", microseconds(time));
            instant.set("pid", 1);
            instant.set("tid", thread);
            event_out(instant);
        } else if (kind == "counter") {
            if (const auto* value = event.find("value"); value && value->is_number()) {
                counters.set(std::string(event.string_field("name").value_or("?")), *value);
            }
        } else if (kind == "leaks") {
            leaks = event;
        } else if (kind == "trap" || kind == "end") {
            auto instant = json::Value::object();
            instant.set("name",
                        kind == "trap"
                            ? "trap: " + std::string(event.string_field("message").value_or(""))
                            : std::string("end"));
            instant.set("ph", "i");
            instant.set("s", "g");
            instant.set("ts", microseconds(time));
            instant.set("pid", 1);
            instant.set("tid", thread);
            event_out(instant);
        }
    }
    if (!header) {
        error = "the log is empty";
        return false;
    }
    // Calls still open (a trap or an abandoned thread) end at the last timestamp.
    for (auto& [thread, stack] : stacks) {
        while (!stack.empty()) {
            close(thread, last);
        }
    }
    if (format == TraceFormat::Perfetto) {
        if (counters.size()) {
            auto event = json::Value::object();
            event.set("name", "runtime");
            event.set("ph", "C");
            event.set("ts", microseconds(last));
            event.set("pid", 1);
            event.set("args", counters);
            event_out(event);
        }
        output << "\n]}\n";
    } else if (format == TraceFormat::Summary) {
        auto summary = json::Value::object();
        summary.set("schemaVersion", 1);
        summary.set("kind", "yugo.trace.summary");
        summary.set("clock", clock);
        summary.set("target", target);
        std::vector<std::pair<std::string, Totals>> ranked(functions.begin(), functions.end());
        std::stable_sort(ranked.begin(), ranked.end(), [](const auto& a, const auto& b) {
            return a.second.self > b.second.self;
        });
        auto& list = summary.set("functions", json::Value::array());
        for (const auto& [name, totals] : ranked) {
            auto item = json::Value::object();
            item.set("function", name);
            item.set("calls", totals.calls);
            item.set("total", totals.total);
            item.set("self", totals.self);
            list.push(std::move(item));
        }
        auto& mark_list = summary.set("marks", json::Value::object());
        for (const auto& [name, count] : marks) {
            mark_list.set(name, count);
        }
        summary.set("counters", counters);
        if (leaks) {
            summary.set("leaks", *leaks);
        }
        output << summary.dump() << '\n';
    }
    return true;
}
}
