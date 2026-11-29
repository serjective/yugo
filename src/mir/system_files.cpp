#include "yugo/detail/child_registry.h"
#include "yugo/system_host.h"
#include "yugo/system_options.h"
#include <algorithm>
#include <array>
#include <cstring>
#include <deque>
#include <map>
#include <new>
#include <stdexcept>

namespace yugo::mir {
namespace {
constexpr int missing = 2, bad_fd = 9, no_memory = 12, permission = 13, exists = 17;
constexpr int not_directory = 20, is_directory = 21, invalid = 22, too_many = 24;
constexpr int no_space = 28, name_long = 36, not_empty = 39, loop = 40;
constexpr int64_t iterator_base = int64_t(1) << 40;
}

struct VirtualSystem::State {
    struct Budget {
        uint64_t bytes = 0, nodes = 0, limit = 0, next_inode = 1;
    };
    struct Node {
        std::shared_ptr<Budget> budget;
        std::weak_ptr<Node> parent;
        std::string name, contents;
        std::map<std::string, std::shared_ptr<Node>, std::less<>> children;
        int32_t kind = 1, permissions = 0666;
        int64_t modified = 0, changed = 0;
        uint64_t inode = 0;
        std::optional<YugoTime> access_time, modify_time;
        bool linked = true;
        explicit Node(std::shared_ptr<Budget> value) : budget(std::move(value)) {
            ++budget->nodes;
            inode = budget->next_inode++;
        }
        ~Node() {
            budget->bytes -= contents.size();
            --budget->nodes;
        }
        int resize(uint64_t count) {
            auto old = static_cast<uint64_t>(contents.size());
            if (count > old &&
                count - old > budget->limit - std::min(budget->bytes, budget->limit)) {
                return no_space;
            }
            try {
                contents.resize(static_cast<size_t>(count), '\0');
            } catch (const std::bad_alloc&) {
                return no_memory;
            } catch (const std::length_error&) {
                return no_space;
            }
            budget->bytes = budget->bytes - old + count;
            return 0;
        }
    };
    using NodePtr = std::shared_ptr<Node>;
    struct Child {
        std::shared_ptr<Budget> budget;
        const VirtualChildScript* script = nullptr;
        YugoChildStatus status{};
        int64_t deadline = 0;
        bool done = false, input_closed = false, terminated = false;
        std::string input;
        ~Child() {
            if (budget) {
                budget->bytes -= input.size();
            }
        }
        void refresh(int64_t now) {
            if (!done && now >= deadline && (!script->wait_for_input_close || input_closed)) {
                status = script->status;
                done = true;
            }
        }
    };
    struct Description {
        uint64_t offset = 0;
        int32_t lock = 0;
    };
    struct Descriptor {
        NodePtr node;
        bool readable = false, writable = false, append = false, open = true;
        std::shared_ptr<Child> child = {};
        int32_t stream = 0;
        bool socket = false;
        int32_t standard = -1;
        std::shared_ptr<Description> description = std::make_shared<Description>();
    };
    struct Lookup {
        NodePtr node, parent;
        std::string name;
        int error = 0;
    };
    struct Cursor {
        std::vector<std::pair<std::string, int32_t>> entries;
        size_t index = 0;
    };
    VirtualSystemOptions options;
    std::shared_ptr<Budget> budget = std::make_shared<Budget>();
    NodePtr root, working;
    std::vector<Descriptor> descriptors{{{}, true, false, false, true},
                                        {{}, false, true, false, true},
                                        {{}, false, true, false, true}};
    std::map<int64_t, Cursor> iterators;
    int64_t next_iterator = iterator_base;
    std::string output, error;
    uint64_t input_offset = 0, random = 0;
    int64_t clock = 0;
    int64_t signal_generation = 0;
    int32_t signal_mask = 0;
    size_t signal_index = 0;
    std::map<int64_t, std::shared_ptr<Child>> children;
    int64_t next_child = 256;
    size_t next_script = 0, next_network = 0;
    bool network_valid = true;
    std::array<uint64_t, 64> reactor_generations{};
    std::array<bool, 64> reactors{};
    const VirtualNetworkStep* network_expect(std::string_view name,
                                             std::initializer_list<int64_t> input,
                                             std::string_view text = {}) {
        if (!network_valid || next_network >= options.network.size()) {
            return nullptr;
        }
        const auto& step = options.network[next_network];
        const auto& call = step.call;
        if (call.call != name || call.input.size() != input.size() ||
            !std::equal(input.begin(), input.end(), call.input.begin()) || call.text != text) {
            return nullptr;
        }
        return &step;
    }
    int network_error() const {
        return options.network.empty() ? 95 : invalid;
    }
    bool socket(int64_t fd) {
        auto entry = find(fd);
        return entry && entry->socket;
    }
    int64_t own_socket(int64_t expected) {
        size_t slot = 3;
        while (slot < descriptors.size() && descriptors[slot].open) {
            ++slot;
        }
        if (slot >= 1024) {
            return -too_many;
        }
        if (expected != static_cast<int64_t>(slot)) {
            return -invalid;
        }
        Descriptor value{};
        value.socket = true;
        try {
            return own(std::move(value));
        } catch (const std::bad_alloc&) {
            return -no_memory;
        }
    }

    ~State() {
        // Break the tree iteratively: deeply nested user fixtures must not consume the
        // embedding thread's stack during shared_ptr destruction. No cleanup allocation.
        auto node = root;
        while (node) {
            if (!node->children.empty()) {
                node = node->children.begin()->second;
                continue;
            }
            auto parent = node->parent.lock();
            if (parent) {
                parent->children.erase(node->name);
            }
            node = std::move(parent);
        }
    }

    Descriptor* find(int64_t descriptor) {
        if (descriptor < 0 || static_cast<uint64_t>(descriptor) >= descriptors.size() ||
            !descriptors[static_cast<size_t>(descriptor)].open) {
            return nullptr;
        }
        return &descriptors[static_cast<size_t>(descriptor)];
    }
    int64_t own(Descriptor descriptor) {
        for (size_t i = 3; i < descriptors.size(); ++i) {
            if (!descriptors[i].open) {
                descriptors[i] = std::move(descriptor);
                return static_cast<int64_t>(i);
            }
        }
        if (descriptors.size() >= 1024) {
            return -too_many;
        }
        descriptors.push_back(std::move(descriptor));
        return static_cast<int64_t>(descriptors.size() - 1);
    }
    NodePtr make_node(NodePtr parent, std::string name, int32_t kind, int32_t permissions) {
        if (budget->nodes >= 16384) {
            return {};
        }
        auto node = std::make_shared<Node>(budget);
        node->parent = parent;
        node->name = std::move(name);
        node->kind = kind;
        node->permissions = permissions;
        node->modified = node->changed = clock;
        if (parent) {
            parent->children[node->name] = node;
            parent->modified = parent->changed = clock;
            parent->modify_time.reset();
        }
        return node;
    }
    static std::deque<std::string> parts(std::string_view path) {
        std::deque<std::string> result;
        size_t begin = 0;
        while (begin < path.size()) {
            auto end = path.find('/', begin);
            if (end == std::string_view::npos) {
                end = path.size();
            }
            if (end != begin) {
                result.emplace_back(path.substr(begin, end - begin));
            }
            begin = end + 1;
        }
        return result;
    }
    Lookup resolve(int64_t directory, std::string_view path, bool follow = true,
                   bool allow_missing = false) {
        if (directory < -1 || directory > INT32_MAX) {
            return {{}, {}, {}, bad_fd};
        }
        if (path.empty()) {
            return {{}, {}, {}, missing};
        }
        if (path.find('\0') != std::string_view::npos) {
            return {{}, {}, {}, invalid};
        }
        if (path.size() >= 4096) {
            return {{}, {}, {}, name_long};
        }
        NodePtr node;
        if (path.front() == '/') {
            node = root;
        } else if (directory == -1) {
            node = working;
        } else {
            auto descriptor = find(directory);
            if (!descriptor) {
                return {{}, {}, {}, bad_fd};
            }
            node = descriptor->node;
        }
        if (!node || node->kind != 2) {
            return {{}, {}, {}, not_directory};
        }
        auto pending = parts(path);
        bool require_directory = path.back() == '/';
        unsigned links = 0, steps = 0;
        NodePtr parent = node->parent.lock();
        std::string name = node->name;
        while (!pending.empty()) {
            if (++steps > 4096) {
                return {{}, {}, {}, loop};
            }
            if (node->kind != 2) {
                return {{}, {}, {}, not_directory};
            }
            if (!(node->permissions & 0100)) {
                return {{}, {}, {}, permission};
            }
            name = std::move(pending.front());
            pending.pop_front();
            if (name.size() > 255) {
                return {{}, {}, {}, name_long};
            }
            if (name == ".") {
                continue;
            }
            if (name == "..") {
                auto up = node->parent.lock();
                if (up) {
                    node = up;
                }
                continue;
            }
            parent = node;
            auto found = node->children.find(name);
            if (found == node->children.end()) {
                if (allow_missing && pending.empty() && !require_directory) {
                    return {{}, parent, name, 0};
                }
                return {{}, {}, {}, missing};
            }
            node = found->second;
            if (node->kind == 3 && (follow || !pending.empty())) {
                if (++links > 40) {
                    return {{}, {}, {}, loop};
                }
                if (node->contents.empty()) {
                    return {{}, {}, {}, missing};
                }
                auto target = parts(node->contents);
                auto absolute = node->contents.front() == '/';
                if (pending.empty() && node->contents.back() == '/') {
                    require_directory = true;
                }
                while (!pending.empty()) {
                    target.push_back(std::move(pending.front()));
                    pending.pop_front();
                }
                pending = std::move(target);
                node = absolute ? root : parent;
            }
        }
        if (require_directory && node->kind != 2) {
            return {{}, {}, {}, not_directory};
        }
        return {node, node->parent.lock(), node->name, 0};
    }
    static int writable_parent(const Lookup& found) {
        if (!found.parent || found.name.empty() || found.name == "." || found.name == "..") {
            return invalid;
        }
        if (!found.parent->linked) {
            return missing;
        }
        return (found.parent->permissions & 0300) == 0300 ? 0 : permission;
    }
    static bool special_leaf(std::string_view path) {
        if (path.empty() || path.back() == '/') {
            return true;
        }
        auto slash = path.find_last_of('/');
        auto leaf = path.substr(slash == std::string_view::npos ? 0 : slash + 1);
        return leaf.empty() || leaf == "." || leaf == "..";
    }
    static void info(const Node& node, YugoPathInfo& output) {
        output = {static_cast<int64_t>(node.contents.size()),
                  node.modify_time ? node.modify_time->seconds
                                   : 1767225600 + node.modified / 1000000000,
                  static_cast<int32_t>(node.modify_time ? node.modify_time->nanoseconds
                                                        : node.modified % 1000000000),
                  node.kind,
                  node.permissions,
                  0};
    }
    static bool valid_entry_name(std::string_view name) {
        return !name.empty() && name.size() <= 255 && name != "." && name != ".." &&
               name.find('/') == std::string_view::npos &&
               name.find('\0') == std::string_view::npos;
    }
    static void metadata(const Node& node, YugoFileMetadata& output) {
        YugoPathInfo info{};
        State::info(node, info);
        auto accessed = node.access_time.value_or(YugoTime{1767225600, 0});
        output = {1,
                  node.inode,
                  info.size,
                  info.size,
                  node.linked ? 1u : 0u,
                  accessed.seconds,
                  accessed.nanoseconds,
                  info.modified_seconds,
                  info.modified_nanoseconds,
                  1767225600 + node.changed / 1000000000,
                  node.changed % 1000000000,
                  node.permissions,
                  node.kind};
    }
};

VirtualSystem::VirtualSystem(VirtualSystemOptions options) : state_(std::make_unique<State>()) {
    auto& state = *state_;
    state.options = std::move(options);
    state.network_valid = state.options.network.size() <= 4096;
    uint64_t network_bytes = 0;
    for (const auto& step : state.options.network) {
        auto& call = step.call;
        if (call.text.size() > (64u << 20) - network_bytes) {
            state.network_valid = false;
            break;
        }
        network_bytes += call.text.size();
        if (call.data.size() > (64u << 20) - network_bytes) {
            state.network_valid = false;
            break;
        }
        network_bytes += call.data.size();
        if (call.input.size() > 8 || call.call.size() > 64 || step.elapsed_nanoseconds < 0 ||
            (call.call != "socket_wait" && call.call != "reactor_wait" &&
             step.elapsed_nanoseconds)) {
            state.network_valid = false;
        }
    }
    state.random = state.options.seed;
    state.budget->limit = state.options.file_limit;
    state.root = state.make_node({}, "", 2, 0755);
    state.working = state.root;
    for (const auto& fixture : state.options.files) {
        auto pending = State::parts(fixture.path);
        auto parent = state.root;
        while (pending.size() > 1) {
            auto name = std::move(pending.front());
            pending.pop_front();
            auto found = parent->children.find(name);
            parent = found == parent->children.end() ? state.make_node(parent, name, 2, 0755)
                                                     : found->second;
            if (!parent || parent->kind != 2) {
                break;
            }
        }
        if (!parent || pending.empty()) {
            continue;
        }
        auto node = state.make_node(parent, pending.front(), 1, 0666);
        if (node && !node->resize(fixture.contents.size())) {
            node->contents = fixture.contents;
        }
    }
}
VirtualSystem::~VirtualSystem() = default;
int64_t VirtualSystem::open(std::string_view path, int32_t mode) {
    switch (mode) {
    case 0:
        return open_options(path, 0, 0, 0, 0666);
    case 1:
        return open_options(path, 1, 2, 0, 0666);
    case 2:
        return open_options(path, 1, 1, 2, 0666);
    case 3:
        return open_options(path, 1, 1, 1, 0666);
    default:
        return -invalid;
    }
}
int64_t VirtualSystem::open_options(std::string_view path, int32_t access, int32_t creation,
                                    int32_t flags, int32_t permissions) {
    return open_at(-1, path, access, creation, flags, permissions);
}
int64_t VirtualSystem::open_at(int64_t directory, std::string_view path, int32_t access,
                               int32_t creation, int32_t flags, int32_t permissions) {
    if (!system_detail::valid_open_options(access, creation, flags, permissions) ||
        ((flags & 8) && path.size() > 1 && path.back() == '/')) {
        return -invalid;
    }
    auto& state = *state_;
    auto found = state.resolve(directory, path, creation != 2 && !(flags & 8), creation != 0);
    if (found.error) {
        return -found.error;
    }
    if (found.node && creation == 2) {
        return -exists;
    }
    if (found.node && found.node->kind == 3 && (flags & 8)) {
        return -loop;
    }
    bool created = !found.node;
    if (created) {
        auto error = State::writable_parent(found);
        if (error) {
            return -error;
        }
        found.node = state.make_node(found.parent, found.name, 1, permissions & ~0022);
        if (!found.node) {
            return -no_space;
        }
    }
    if (found.node->kind == 2 && access != 0) {
        return -is_directory;
    }
    if (!created && ((access != 1 && !(found.node->permissions & 0400)) ||
                     (access != 0 && !(found.node->permissions & 0200)))) {
        return -permission;
    }
    auto descriptor = state.own({found.node, access != 1, access != 0, (flags & 1) != 0, true});
    if (descriptor < 0) {
        if (created) {
            found.parent->children.erase(found.name);
        }
        return descriptor;
    }
    if (flags & 2) {
        found.node->resize(0);
        found.node->modified = found.node->changed = state.clock;
        found.node->modify_time.reset();
    }
    return descriptor;
}
int32_t VirtualSystem::child_spawn(std::span<const uint8_t> bytes, YugoChildSpawn& output) {
    auto request = std::make_unique<system_detail::ChildRequest>();
    if (!request->decode(bytes.data(), static_cast<int64_t>(bytes.size()))) {
        return invalid;
    }
    auto& state = *state_;
    if (state.next_script >= state.options.children.size()) {
        return missing;
    }
    auto& script = state.options.children[state.next_script];
    auto equal = [](const char* const* entries, const std::vector<std::string>& expected) {
        size_t i = 0;
        for (; entries[i]; ++i) {
            if (i >= expected.size() || expected[i] != entries[i]) {
                return false;
            }
        }
        return i == expected.size();
    };
    if (script.new_process_group != request->new_process_group ||
        script.program != request->program || !equal(request->arguments, script.arguments) ||
        !equal(request->environment, script.environment) ||
        bool(script.directory) != bool(request->directory) ||
        (script.directory && *script.directory != request->directory)) {
        return invalid;
    }
    if (script.spawn_error > 0) {
        ++state.next_script;
        return script.spawn_error;
    }
    if (script.spawn_error < 0 || !system_detail::valid_child_status(script.status) ||
        script.duration_nanoseconds < 0 || script.duration_nanoseconds > INT64_MAX - state.clock ||
        !script.io_chunk || script.output.size() > state.options.file_limit ||
        script.error.size() > state.options.file_limit - script.output.size()) {
        return invalid;
    }
    if (state.children.size() >= 256 || state.next_child == INT64_MAX) {
        return too_many;
    }
    size_t required = 0;
    for (auto mode : request->modes) {
        required += mode == 2;
    }
    auto available = 1024 - state.descriptors.size();
    for (size_t i = 3; i < state.descriptors.size(); ++i) {
        available += !state.descriptors[i].open;
    }
    if (required > available) {
        return too_many;
    }
    auto inherited = (request->modes[1] == 0 ? script.output.size() : 0) +
                     (request->modes[2] == 0 ? script.error.size() : 0);
    if (inherited >
        state.options.file_limit - std::min<uint64_t>(state.options.file_limit,
                                                      state.output.size() + state.error.size())) {
        return no_space;
    }
    auto child = std::make_shared<State::Child>();
    child->budget = state.budget;
    child->script = &script;
    child->deadline = state.clock + script.duration_nanoseconds;
    child->input_closed = request->modes[0] != 2;
    // All allocations precede publishing descriptors and consuming the script.
    state.descriptors.reserve(std::min<size_t>(1024, state.descriptors.size() + required));
    state.output.reserve(state.output.size() + (request->modes[1] == 0 ? script.output.size() : 0));
    state.error.reserve(state.error.size() + (request->modes[2] == 0 ? script.error.size() : 0));
    auto handle = state.next_child++;
    state.children.emplace(handle, child);
    int64_t descriptors[] = {-1, -1, -1};
    for (unsigned i = 0; i < 3; ++i) {
        if (request->modes[i] == 2) {
            State::Descriptor descriptor;
            descriptor.child = child;
            descriptor.stream = static_cast<int32_t>(i + 1);
            descriptor.readable = i != 0;
            descriptor.writable = i == 0;
            descriptors[i] = state.own(std::move(descriptor));
        }
    }
    if (request->modes[1] == 0) {
        state.output += script.output;
    }
    if (request->modes[2] == 0) {
        state.error += script.error;
    }
    ++state.next_script;
    output = {handle, descriptors[0], descriptors[1], descriptors[2]};
    return 0;
}
int32_t VirtualSystem::child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) {
    auto& state = *state_;
    if (blocking != 0 && blocking != 1) {
        return -invalid;
    }
    auto found = state.children.find(handle);
    if (found == state.children.end()) {
        return -bad_fd;
    }
    auto& child = *found->second;
    child.refresh(state.clock);
    if (!child.done && blocking) {
        if (child.script->wait_for_input_close && !child.input_closed) {
            return -11;
        }
        state.clock = std::max(state.clock, child.deadline);
        child.refresh(state.clock);
    }
    if (!child.done) {
        return 0;
    }
    if (!child.terminated && child.script->expected_input &&
        child.input != *child.script->expected_input) {
        return -invalid;
    }
    output = child.status;
    return 1;
}
int32_t VirtualSystem::child_terminate(int64_t handle, int32_t force) {
    if (force != 0 && force != 1) {
        return invalid;
    }
    auto found = state_->children.find(handle);
    if (found == state_->children.end()) {
        return bad_fd;
    }
    auto& child = *found->second;
    child.refresh(state_->clock);
    if (!child.done) {
        child.done = true;
        child.terminated = true;
        child.status = {1, force ? 9 : 15, 0, 0};
    }
    return 0;
}
int32_t VirtualSystem::child_terminate_group(int64_t handle, int32_t force) {
    if (force != 0 && force != 1) {
        return invalid;
    }
    auto found = state_->children.find(handle);
    if (found == state_->children.end()) {
        return bad_fd;
    }
    auto& child = *found->second;
    if (!child.script->new_process_group) {
        return invalid;
    }
    child.refresh(state_->clock);
    if (child.done) {
        return 3;
    }
    return child_terminate(handle, force);
}
int32_t VirtualSystem::child_release(int64_t handle) {
    return state_->children.erase(handle) ? 0 : bad_fd;
}
int32_t VirtualSystem::pipe_nonblocking(int64_t descriptor) {
    auto entry = state_->find(descriptor);
    return !entry ? bad_fd : !entry->child ? invalid : 0;
}
int32_t VirtualSystem::child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) {
    if (timeout < 0 || timeout > 1000000000) {
        return invalid;
    }
    int64_t descriptors[] = {input, output, error};
    for (unsigned i = 0; i < 3; ++i) {
        if (descriptors[i] == -1) {
            continue;
        }
        auto entry = state_->find(descriptors[i]);
        if (!entry || !entry->child || entry->stream != static_cast<int32_t>(i + 1)) {
            return bad_fd;
        }
    }
    if (timeout > INT64_MAX - state_->clock) {
        return invalid;
    }
    state_->clock += timeout;
    return 0;
}
size_t VirtualSystem::network_remaining() const {
    return state_->options.network.size() - state_->next_network;
}
namespace {
template <class T> std::string network_bytes(const T& value) {
    return {reinterpret_cast<const char*>(&value), sizeof value};
}
bool network_result(int64_t result, uint64_t maximum) {
    return result < 0 ? result >= -4095 : static_cast<uint64_t>(result) <= maximum;
}
}
int64_t VirtualSystem::reactor_open() {
    auto& state = *state_;
    auto step = state.network_expect("reactor_open", {});
    if (!step) {
        return -state.network_error();
    }
    auto result = step->call.result;
    if (result < -4095 || !step->call.data.empty()) {
        return -invalid;
    }
    if (result >= 0) {
        size_t index = 0;
        while (index < 64 && (state.reactors[index] || state.reactor_generations[index] >=
                                                           static_cast<uint64_t>(INT64_MAX) / 64)) {
            ++index;
        }
        if (index == 64) {
            return -24;
        }
        auto generation = state.reactor_generations[index] + 1;
        if (result != static_cast<int64_t>(generation * 64 + index)) {
            return -invalid;
        }
        state.reactor_generations[index] = generation;
        state.reactors[index] = true;
    }
    ++state.next_network;
    return result;
}
int32_t VirtualSystem::reactor_control(int64_t handle, int32_t operation, int64_t fd,
                                       int32_t events, uint64_t token) {
    auto& state = *state_;
    if (handle < 64 || !state.reactors[static_cast<uint64_t>(handle) % 64] ||
        state.reactor_generations[static_cast<uint64_t>(handle) % 64] !=
            static_cast<uint64_t>(handle) / 64) {
        return bad_fd;
    }
    if (operation < 1 || operation > 3 || (operation == 3 ? fd != -1 : fd < 3 || fd > INT32_MAX) ||
        (operation == 1 ? events < 1 || events > 3 || token == 0 || token > INT64_MAX
                        : events != 0 || token != 0)) {
        return invalid;
    }
    if (operation != 3 && !state.find(fd)) {
        return bad_fd;
    }
    auto step = state.network_expect("reactor_control",
                                     {handle, operation, fd, events, static_cast<int64_t>(token)});
    if (!step) {
        return state.network_error();
    }
    if (step->call.result < 0 || step->call.result > 4095 || !step->call.data.empty()) {
        return invalid;
    }
    ++state.next_network;
    return static_cast<int32_t>(step->call.result);
}
int32_t VirtualSystem::reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                                    int64_t timeout) {
    auto& state = *state_;
    if (handle < 64 || !state.reactors[static_cast<uint64_t>(handle) % 64] ||
        state.reactor_generations[static_cast<uint64_t>(handle) % 64] !=
            static_cast<uint64_t>(handle) / 64) {
        return -bad_fd;
    }
    if (output.empty() || output.size() > 64 || timeout < 0 || timeout > 1000000000) {
        return -invalid;
    }
    auto step = state.network_expect("reactor_wait",
                                     {handle, static_cast<int64_t>(output.size()), timeout});
    if (!step) {
        return -state.network_error();
    }
    auto count = step->call.result;
    if (count < -4095 || count > static_cast<int64_t>(output.size()) ||
        step->call.data.size() !=
            (count > 0 ? static_cast<size_t>(count) * sizeof(YugoReactorEvent) : 0) ||
        step->elapsed_nanoseconds > timeout ||
        step->elapsed_nanoseconds > INT64_MAX - state.clock) {
        return -invalid;
    }
    std::array<YugoReactorEvent, 64> batch{};
    if (count > 0) {
        std::memcpy(batch.data(), step->call.data.data(), step->call.data.size());
        for (int64_t i = 0; i < count; ++i) {
            if (!system_detail::valid_reactor_event(batch[static_cast<size_t>(i)])) {
                return -invalid;
            }
        }
        std::copy_n(batch.begin(), count, output.begin());
    }
    state.clock += step->elapsed_nanoseconds;
    ++state.next_network;
    return static_cast<int32_t>(count);
}
int32_t VirtualSystem::reactor_close(int64_t handle) {
    auto& state = *state_;
    if (handle < 64 || !state.reactors[static_cast<uint64_t>(handle) % 64] ||
        state.reactor_generations[static_cast<uint64_t>(handle) % 64] !=
            static_cast<uint64_t>(handle) / 64) {
        return bad_fd;
    }
    state.reactors[static_cast<uint64_t>(handle) % 64] = false;
    return 0;
}
int32_t VirtualSystem::socket_pair(int32_t type, YugoSocketPair& output) {
    auto& state = *state_;
    if (type < 1 || type > 2) {
        return invalid;
    }
    auto step = state.network_expect("socket_pair", {type});
    if (!step) {
        return state.network_error();
    }
    if (step->call.result < 0 || step->call.result > 4095 ||
        (step->call.result && !step->call.data.empty())) {
        return invalid;
    }
    ++state.next_network;
    if (step->call.result) {
        return static_cast<int32_t>(step->call.result);
    }
    if (step->call.data.size() != sizeof output) {
        state.network_valid = false;
        return invalid;
    }
    YugoSocketPair pair{};
    std::memcpy(&pair, step->call.data.data(), sizeof pair);
    auto first = state.own_socket(pair.first);
    if (first < 0) {
        state.network_valid = false;
        return static_cast<int32_t>(-first);
    }
    auto second = state.own_socket(pair.second);
    if (second < 0) {
        close(first);
        state.network_valid = false;
        return static_cast<int32_t>(-second);
    }
    output = pair;
    return 0;
}
int64_t VirtualSystem::socket_buffer(int64_t fd, int32_t receive, int32_t requested) {
    auto& state = *state_;
    if (!state.socket(fd)) {
        return -bad_fd;
    }
    if (receive < 0 || receive > 1 || requested < 0) {
        return -invalid;
    }
    auto step = state.network_expect("socket_buffer", {fd, receive, requested});
    if (!step) {
        return -state.network_error();
    }
    if (!step->call.data.empty() || !network_result(step->call.result, INT32_MAX) ||
        step->call.result == 0) {
        return -invalid;
    }
    ++state.next_network;
    return step->call.result;
}
int64_t VirtualSystem::socket_open(int32_t family, int32_t type) {
    if (family < 1 || family > 3 || type < 1 || type > 2) {
        return -invalid;
    }
    auto& state = *state_;
    auto step = state.network_expect("socket_open", {family, type});
    if (!step) {
        return -state.network_error();
    }
    auto result = step->call.result;
    if (!step->call.data.empty() || !network_result(result, 1023)) {
        return -invalid;
    }
    if (result >= 0) {
        auto owned = state.own_socket(result);
        if (owned != result) {
            return owned;
        }
    }
    ++state.next_network;
    return result;
}
int32_t VirtualSystem::socket_control(int64_t fd, int32_t operation, int32_t value,
                                      const YugoSocketAddress& address, YugoSocketAddress& output) {
    auto& state = *state_;
    if (!state.socket(fd)) {
        return bad_fd;
    }
    bool has_address = operation == 1 || operation == 2;
    if (operation < 1 || operation > 10 ||
        !system_detail::valid_socket_address(address, !has_address) ||
        (!has_address && address.kind) || (has_address && value)) {
        return invalid;
    }
    if ((operation == 3 && (value < 1 || value > 65535)) ||
        (operation == 4 && (value < 0 || value > 2)) ||
        (operation >= 5 && operation <= 7 && (value < 0 || value > 1)) ||
        (operation >= 8 && value)) {
        return invalid;
    }
    auto step =
        state.network_expect("socket_control", {fd, operation, value}, network_bytes(address));
    if (!step) {
        return state.network_error();
    }
    auto& call = step->call;
    if (call.result < 0 || call.result > 4095 ||
        call.data.size() != (call.result == 0 ? sizeof output : 0)) {
        return invalid;
    }
    if (!call.result) {
        YugoSocketAddress result{};
        std::memcpy(&result, call.data.data(), sizeof result);
        bool named = operation == 8 || operation == 9;
        if (!system_detail::valid_socket_address(result, !named, true) || (!named && result.kind)) {
            return invalid;
        }
        output = result;
    }
    ++state.next_network;
    return static_cast<int32_t>(call.result);
}
int64_t VirtualSystem::socket_accept(int64_t fd, YugoSocketAddress& peer) {
    auto& state = *state_;
    if (!state.socket(fd)) {
        return -bad_fd;
    }
    auto step = state.network_expect("socket_accept", {fd});
    if (!step) {
        return -state.network_error();
    }
    auto& call = step->call;
    if (!network_result(call.result, 1023) ||
        call.data.size() != (call.result >= 0 ? sizeof peer : 0)) {
        return -invalid;
    }
    if (call.result >= 0) {
        YugoSocketAddress result{};
        std::memcpy(&result, call.data.data(), sizeof result);
        if (!system_detail::valid_socket_address(result, false, true)) {
            return -invalid;
        }
        auto owned = state.own_socket(call.result);
        if (owned != call.result) {
            return owned;
        }
        peer = result;
    }
    ++state.next_network;
    return call.result;
}
int64_t VirtualSystem::socket_send(int64_t fd, std::span<const uint8_t> bytes,
                                   const YugoSocketAddress& destination) {
    auto& state = *state_;
    if (!state.socket(fd)) {
        return -bad_fd;
    }
    if (bytes.size() > system_detail::socket_byte_limit ||
        !system_detail::valid_socket_address(destination, true)) {
        return -invalid;
    }
    auto text = network_bytes(destination);
    if (!bytes.empty()) {
        text.append(reinterpret_cast<const char*>(bytes.data()), bytes.size());
    }
    auto step = state.network_expect("socket_send", {fd, static_cast<int64_t>(bytes.size())}, text);
    if (!step) {
        return -state.network_error();
    }
    if (!step->call.data.empty() || !network_result(step->call.result, bytes.size())) {
        return -invalid;
    }
    ++state.next_network;
    return step->call.result;
}
int64_t VirtualSystem::socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                                      YugoSocketReceive& output) {
    auto& state = *state_;
    if (!state.socket(fd)) {
        return -bad_fd;
    }
    if (datagram < 0 || datagram > 1 || bytes.size() > system_detail::socket_byte_limit) {
        return -invalid;
    }
    auto step =
        state.network_expect("socket_receive", {fd, static_cast<int64_t>(bytes.size()), datagram});
    if (!step) {
        return -state.network_error();
    }
    auto& call = step->call;
    if (!network_result(call.result, bytes.size()) ||
        call.data.size() !=
            (call.result >= 0 ? sizeof output + static_cast<uint64_t>(call.result) : 0)) {
        return -invalid;
    }
    if (call.result >= 0) {
        YugoSocketReceive result{};
        std::memcpy(&result, call.data.data(), sizeof result);
        if (!system_detail::valid_socket_receive(result, datagram != 0)) {
            return -invalid;
        }
        output = result;
        if (call.result) {
            std::memcpy(bytes.data(), call.data.data() + sizeof output,
                        static_cast<size_t>(call.result));
        }
    }
    ++state.next_network;
    return call.result;
}
int32_t VirtualSystem::socket_wait(int64_t fd, int32_t events, int64_t timeout) {
    auto& state = *state_;
    if (!state.socket(fd)) {
        return -bad_fd;
    }
    if (events < 1 || events > 3 || timeout < 0 || timeout > 1000000000) {
        return -invalid;
    }
    auto step = state.network_expect("socket_wait", {fd, events, timeout});
    if (!step) {
        return -state.network_error();
    }
    auto result = step->call.result;
    if (!network_result(result, 3) || !step->call.data.empty() ||
        (result >= 0 && (result & ~events)) || step->elapsed_nanoseconds > timeout ||
        step->elapsed_nanoseconds > INT64_MAX - state.clock) {
        return -invalid;
    }
    state.clock += step->elapsed_nanoseconds;
    ++state.next_network;
    return static_cast<int32_t>(result);
}
int64_t VirtualSystem::signals_open(int32_t mask) {
    auto& state = *state_;
    if (mask <= 0 || mask > 63 || state.options.signals.size() > 4096) {
        return -invalid;
    }
    if (state.signal_mask) {
        return -16;
    }
    if (state.signal_generation == (INT64_MAX >> 16)) {
        return -24;
    }
    state.signal_mask = mask;
    return ++state.signal_generation;
}
int32_t VirtualSystem::signals_poll(int64_t handle) {
    auto& state = *state_;
    if (handle <= 0 || handle != state.signal_generation || !state.signal_mask) {
        return -bad_fd;
    }
    if (state.signal_index == state.options.signals.size()) {
        return 0;
    }
    auto result = state.options.signals[state.signal_index];
    if (result < 0 || result > 63 || (result & ~state.signal_mask)) {
        return -invalid;
    }
    ++state.signal_index;
    return result;
}
int32_t VirtualSystem::signals_close(int64_t handle) {
    auto& state = *state_;
    if (handle <= 0 || handle != state.signal_generation || !state.signal_mask) {
        return bad_fd;
    }
    state.signal_mask = 0;
    return 0;
}
int64_t VirtualSystem::standard_file(int32_t stream) {
    if (stream < 0 || stream > 2) {
        return -invalid;
    }
    auto entry = state_->find(stream);
    if (!entry) {
        return -bad_fd;
    }
    auto copy = *entry;
    copy.standard = stream;
    return state_->own(std::move(copy));
}
int32_t VirtualSystem::terminal_is(int64_t fd) {
    auto entry = state_->find(fd);
    if (!entry) {
        return -bad_fd;
    }
    auto stream = fd < 3 ? static_cast<int32_t>(fd) : entry->standard;
    return stream >= 0 && state_->options.terminals[static_cast<size_t>(stream)] ? 1 : 0;
}
int32_t VirtualSystem::terminal_size(int64_t fd, YugoTerminalSize& output) {
    auto is = terminal_is(fd);
    if (is <= 0) {
        return is < 0 ? -is : 25;
    }
    auto stream = fd < 3 ? static_cast<int32_t>(fd) : state_->find(fd)->standard;
    output = state_->options.terminals[static_cast<size_t>(stream)]->size;
    return 0;
}
int32_t VirtualSystem::terminal_get(int64_t fd, YugoTerminalSettings& output) {
    auto is = terminal_is(fd);
    if (is <= 0) {
        return is < 0 ? -is : 25;
    }
    auto stream = fd < 3 ? static_cast<int32_t>(fd) : state_->find(fd)->standard;
    auto& settings = state_->options.terminals[static_cast<size_t>(stream)]->settings;
    if (!system_detail::valid_terminal_settings(settings)) {
        return invalid;
    }
    output = settings;
    return 0;
}
int32_t VirtualSystem::terminal_set(int64_t fd, const YugoTerminalSettings& value, int32_t action) {
    YugoTerminalSettings previous{};
    auto error = terminal_get(fd, previous);
    if (error) {
        return error;
    }
    if (action < 0 || action > 2 || !system_detail::valid_terminal_settings(value) ||
        value.platform != previous.platform) {
        return invalid;
    }
    auto stream = fd < 3 ? static_cast<int32_t>(fd) : state_->find(fd)->standard;
    state_->options.terminals[static_cast<size_t>(stream)]->settings = value;
    if (action == 2 && stream == 0) {
        state_->input_offset = state_->options.input.size();
    }
    return 0;
}
int64_t VirtualSystem::close(int64_t descriptor) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return -bad_fd;
    }
    if (entry->child && entry->stream == 1 && entry->description.use_count() == 1) {
        entry->child->input_closed = true;
    }
    entry->open = false;
    entry->node.reset();
    entry->child.reset();
    entry->description.reset();
    return 0;
}
int64_t VirtualSystem::read(int64_t descriptor, std::span<uint8_t> destination) {
    auto& state = *state_;
    auto entry = state.find(descriptor);
    if (entry && entry->socket) {
        return -95;
    }
    if (!entry || !entry->readable) {
        return -bad_fd;
    }
    if (entry->child) {
        if (destination.empty()) {
            return 0;
        }
        auto& child = *entry->child;
        child.refresh(state.clock);
        auto& bytes = entry->stream == 2 ? child.script->output : child.script->error;
        auto count =
            entry->description->offset < bytes.size()
                ? std::min<uint64_t>({destination.size(), bytes.size() - entry->description->offset,
                                      child.script->io_chunk})
                : 0;
        if (!count) {
            return child.done ? 0 : -11;
        }
        std::memcpy(destination.data(), bytes.data() + entry->description->offset,
                    static_cast<size_t>(count));
        entry->description->offset += count;
        return static_cast<int64_t>(count);
    }
    if (entry->node && entry->node->kind == 2) {
        return -is_directory;
    }
    const auto& bytes = entry->node ? entry->node->contents : state.options.input;
    auto& offset = entry->node ? entry->description->offset : state.input_offset;
    auto count =
        offset < bytes.size() ? std::min<uint64_t>(destination.size(), bytes.size() - offset) : 0;
    if (count) {
        std::memcpy(destination.data(), bytes.data() + offset, static_cast<size_t>(count));
    }
    offset += count;
    return static_cast<int64_t>(count);
}
int64_t VirtualSystem::write(int64_t descriptor, std::span<const uint8_t> source) {
    auto& state = *state_;
    auto entry = state.find(descriptor);
    if (entry && entry->socket) {
        return -95;
    }
    if (!entry || !entry->writable) {
        return -bad_fd;
    }
    if (source.empty()) {
        return 0;
    }
    if (entry->child) {
        auto& child = *entry->child;
        child.refresh(state.clock);
        if (child.done || child.input_closed) {
            return -32;
        }
        auto count = std::min<uint64_t>(source.size(), child.script->io_chunk);
        if (count > state.budget->limit - std::min(state.budget->bytes, state.budget->limit)) {
            return -no_space;
        }
        child.input.append(reinterpret_cast<const char*>(source.data()),
                           static_cast<size_t>(count));
        state.budget->bytes += count;
        return static_cast<int64_t>(count);
    }
    if (!entry->node) {
        if (source.size() > state.options.file_limit -
                                std::min<uint64_t>(state.options.file_limit,
                                                   state.output.size() + state.error.size())) {
            return -no_space;
        }
        (entry->standard == 1 || descriptor == 1 ? state.output : state.error)
            .append(reinterpret_cast<const char*>(source.data()), source.size());
        return static_cast<int64_t>(source.size());
    }
    if (entry->node->kind != 1) {
        return -is_directory;
    }
    auto& node = *entry->node;
    auto offset = entry->append ? node.contents.size() : entry->description->offset;
    if (offset > INT64_MAX || source.size() > static_cast<uint64_t>(INT64_MAX) - offset) {
        return -invalid;
    }
    auto end = offset + source.size();
    if (end > node.contents.size()) {
        auto error = node.resize(end);
        if (error) {
            return -error;
        }
    }
    std::memcpy(node.contents.data() + offset, source.data(), source.size());
    node.modified = node.changed = state.clock;
    node.modify_time.reset();
    entry->description->offset = end;
    return static_cast<int64_t>(source.size());
}
int64_t VirtualSystem::read_at(int64_t descriptor, std::span<uint8_t> bytes, int64_t offset) {
    auto entry = state_->find(descriptor);
    if (entry && entry->socket) {
        return -95;
    }
    if (!entry || !entry->readable) {
        return -bad_fd;
    }
    if (!entry->node || offset < 0) {
        return -invalid;
    }
    auto saved = entry->description->offset;
    entry->description->offset = static_cast<uint64_t>(offset);
    auto result = read(descriptor, bytes);
    entry->description->offset = saved;
    return result;
}
int64_t VirtualSystem::write_at(int64_t descriptor, std::span<const uint8_t> bytes,
                                int64_t offset) {
    auto entry = state_->find(descriptor);
    if (entry && entry->socket) {
        return -95;
    }
    if (!entry || !entry->writable) {
        return -bad_fd;
    }
    if (!entry->node || offset < 0 || entry->append) {
        return -invalid;
    }
    auto saved = entry->description->offset;
    entry->description->offset = static_cast<uint64_t>(offset);
    auto result = write(descriptor, bytes);
    entry->description->offset = saved;
    return result;
}
int32_t VirtualSystem::resize(int64_t descriptor, int64_t size) {
    auto entry = state_->find(descriptor);
    if (entry && entry->socket) {
        return -95;
    }
    if (!entry || !entry->writable) {
        return bad_fd;
    }
    if (!entry->node || size < 0 || entry->node->kind != 1) {
        return invalid;
    }
    auto error = entry->node->resize(static_cast<uint64_t>(size));
    if (!error) {
        entry->node->modified = entry->node->changed = state_->clock;
        entry->node->modify_time.reset();
    }
    return error;
}
int64_t VirtualSystem::seek(int64_t descriptor, int64_t offset, int32_t origin) {
    auto entry = state_->find(descriptor);
    if (!entry || !entry->node) {
        return entry ? -invalid : -bad_fd;
    }
    if (origin == 3 || origin == 4) {
        if (offset < 0) {
            return -invalid;
        }
        auto size = static_cast<int64_t>(entry->node->contents.size());
        if (offset >= size) {
            return -6;
        }
        auto result = origin == 3 ? offset : size;
        entry->description->offset = static_cast<uint64_t>(result);
        return result;
    }
    int64_t base = origin == 0   ? 0
                   : origin == 1 ? static_cast<int64_t>(entry->description->offset)
                   : origin == 2 ? static_cast<int64_t>(entry->node->contents.size())
                                 : -1;
    if (base < 0 || offset < -base || offset > INT64_MAX - base) {
        return -invalid;
    }
    entry->description->offset = static_cast<uint64_t>(base + offset);
    return base + offset;
}
int64_t VirtualSystem::descriptor_duplicate(int64_t descriptor) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return -bad_fd;
    }
    return state_->own(*entry);
}
int32_t VirtualSystem::file_metadata(int64_t descriptor, YugoFileMetadata& output) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return bad_fd;
    }
    if (!entry->node) {
        return 95;
    }
    State::metadata(*entry->node, output);
    return 0;
}
int32_t VirtualSystem::file_lock(int64_t descriptor, int32_t operation, int32_t blocking) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return bad_fd;
    }
    if (operation < 0 || operation > 2 || blocking < 0 || blocking > 1) {
        return invalid;
    }
    if (!entry->node || entry->node->kind != 1) {
        return 95;
    }
    if (operation) {
        for (const auto& other : state_->descriptors) {
            if (other.open && other.node == entry->node &&
                other.description != entry->description && other.description->lock &&
                (other.description->lock == 2 || operation == 2)) {
                // No implicit clock advance or busy wait in the deterministic host.
                return blocking ? 95 : 11;
            }
        }
    }
    entry->description->lock = operation;
    return 0;
}
int32_t VirtualSystem::file_permissions(int64_t descriptor, int32_t permissions) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return bad_fd;
    }
    if (permissions < 0 || permissions > 0777) {
        return invalid;
    }
    if (!entry->node) {
        return 95;
    }
    entry->node->permissions = permissions;
    entry->node->changed = state_->clock;
    return 0;
}
int32_t VirtualSystem::file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms,
                                  int64_t mn) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return bad_fd;
    }
    if (an < 0 || an >= 1000000000 || mn < 0 || mn >= 1000000000) {
        return invalid;
    }
    if (!entry->node) {
        return 95;
    }
    entry->node->access_time = YugoTime{as, an};
    entry->node->modify_time = YugoTime{ms, mn};
    entry->node->changed = state_->clock;
    return 0;
}
int32_t VirtualSystem::file_info(int64_t descriptor, YugoFileInfo& output) {
    auto entry = state_->find(descriptor);
    if (!entry) {
        return bad_fd;
    }
    if (!entry->node) {
        output = {};
        return 0;
    }
    YugoPathInfo info{};
    State::info(*entry->node, info);
    output = {info.size, info.modified_seconds, info.modified_nanoseconds, info.kind};
    return 0;
}
int32_t VirtualSystem::sync(int64_t descriptor) {
    return state_->find(descriptor) ? 0 : bad_fd;
}

int64_t VirtualSystem::entry_open(int64_t directory, std::string_view name, bool directory_only) {
    if (!State::valid_entry_name(name)) {
        return -invalid;
    }
    auto found = state_->resolve(directory, name, false);
    if (found.error) {
        return -found.error;
    }
    if (directory_only && found.node->kind != 2) {
        return -not_directory;
    }
    return state_->own({found.node, directory_only, false, false, true});
}
int32_t VirtualSystem::entry_metadata(int64_t directory, std::string_view name,
                                      YugoFileMetadata& output) {
    if (!State::valid_entry_name(name)) {
        return invalid;
    }
    auto found = state_->resolve(directory, name, false);
    if (found.error) {
        return found.error;
    }
    State::metadata(*found.node, output);
    return 0;
}
int32_t VirtualSystem::entry_permissions(int64_t fd, int32_t permissions) {
    auto entry = state_->find(fd);
    if (entry && entry->node && entry->node->kind == 3) {
        return 95;
    }
    return file_permissions(fd, permissions);
}
int32_t VirtualSystem::entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    return file_times(fd, as, an, ms, mn);
}
int32_t VirtualSystem::directory_position(int64_t iterator, uint64_t& cookie) {
    auto found = state_->iterators.find(iterator);
    if (found == state_->iterators.end()) {
        return bad_fd;
    }
    cookie = found->second.index;
    return 0;
}
int32_t VirtualSystem::directory_seek(int64_t iterator, uint64_t cookie) {
    auto found = state_->iterators.find(iterator);
    if (found == state_->iterators.end()) {
        return bad_fd;
    }
    if (cookie > found->second.entries.size()) {
        return invalid;
    }
    found->second.index = static_cast<size_t>(cookie);
    return 0;
}
int32_t VirtualSystem::filesystem_info(int64_t fd, YugoFilesystemInfo& output) {
    auto entry = state_->find(fd);
    if (!entry) {
        return bad_fd;
    }
    if (!entry->node) {
        return 95;
    }
    auto& budget = *state_->budget;
    output = {1,
              budget.limit,
              budget.limit - budget.bytes,
              budget.limit - budget.bytes,
              16384,
              16384 - budget.nodes,
              255};
    return 0;
}
int64_t VirtualSystem::directory_open(int64_t directory, std::string_view path) {
    auto found = state_->resolve(directory, path);
    if (found.error) {
        return -found.error;
    }
    if (found.node->kind != 2) {
        return -not_directory;
    }
    if (!(found.node->permissions & 0400)) {
        return -permission;
    }
    return state_->own({found.node, true, false, false, true});
}
int64_t VirtualSystem::directory_entries(int64_t directory) {
    auto found = state_->resolve(directory, ".");
    if (found.error) {
        return -found.error;
    }
    if (!(found.node->permissions & 0400)) {
        return -permission;
    }
    if (state_->iterators.size() >= 1024) {
        return -too_many;
    }
    State::Cursor cursor;
    for (const auto& [name, node] : found.node->children) {
        cursor.entries.emplace_back(name, node->kind);
    }
    auto id = state_->next_iterator++;
    state_->iterators.emplace(id, std::move(cursor));
    return id;
}
int32_t VirtualSystem::directory_next(int64_t iterator, YugoDirectoryEntry& output) {
    auto found = state_->iterators.find(iterator);
    if (found == state_->iterators.end()) {
        return -bad_fd;
    }
    auto& cursor = found->second;
    if (cursor.index == cursor.entries.size()) {
        return 0;
    }
    const auto& [name, kind] = cursor.entries[cursor.index++];
    if (name.size() >= sizeof output.name) {
        return -name_long;
    }
    output = {};
    std::memcpy(output.name, name.data(), name.size());
    output.count = static_cast<int32_t>(name.size());
    output.kind = kind;
    return 1;
}
int32_t VirtualSystem::directory_close(int64_t iterator) {
    return state_->iterators.erase(iterator) ? 0 : bad_fd;
}
int32_t VirtualSystem::path_info(int64_t directory, std::string_view path, int32_t follow,
                                 YugoPathInfo& output) {
    if (follow != 0 && follow != 1) {
        return invalid;
    }
    auto found = state_->resolve(directory, path, follow != 0);
    if (found.error) {
        return found.error;
    }
    State::info(*found.node, output);
    return 0;
}
int32_t VirtualSystem::mkdir(int64_t directory, std::string_view path, int32_t permissions) {
    if (permissions < 0 || permissions > 0777) {
        return invalid;
    }
    // mkdir permits a trailing slash for a missing final directory.
    while (path.size() > 1 && path.back() == '/') {
        path.remove_suffix(1);
    }
    auto found = state_->resolve(directory, path, false, true);
    if (found.error) {
        return found.error;
    }
    if (found.node) {
        return exists;
    }
    auto error = State::writable_parent(found);
    if (error) {
        return error;
    }
    return state_->make_node(found.parent, found.name, 2, permissions & ~0022) ? 0 : no_space;
}
int32_t VirtualSystem::remove(int64_t directory, std::string_view path, int32_t directory_only) {
    if (directory_only != 0 && directory_only != 1) {
        return invalid;
    }
    if (State::special_leaf(path)) {
        return invalid;
    }
    auto found = state_->resolve(directory, path, false);
    if (found.error) {
        return found.error;
    }
    auto error = State::writable_parent(found);
    if (error) {
        return error;
    }
    if (directory_only && found.node->kind != 2) {
        return not_directory;
    }
    if (!directory_only && found.node->kind == 2) {
        return is_directory;
    }
    if (!found.node->children.empty()) {
        return not_empty;
    }
    found.node->linked = false;
    found.node->changed = state_->clock;
    found.parent->children.erase(found.name);
    found.parent->modified = found.parent->changed = state_->clock;
    found.parent->modify_time.reset();
    return 0;
}
int32_t VirtualSystem::rename(int64_t from, std::string_view source, int64_t to,
                              std::string_view destination) {
    return rename_at(from, source, to, destination, false);
}
int32_t VirtualSystem::rename_exclusive(int64_t from, std::string_view source, int64_t to,
                                        std::string_view destination) {
    return rename_at(from, source, to, destination, true);
}
int32_t VirtualSystem::rename_at(int64_t from, std::string_view source, int64_t to,
                                 std::string_view destination, bool no_replace) {
    if (State::special_leaf(source) || State::special_leaf(destination)) {
        return invalid;
    }
    auto& state = *state_;
    auto first = state.resolve(from, source, false);
    if (first.error) {
        return first.error;
    }
    auto second = state.resolve(to, destination, false, true);
    if (second.error) {
        return second.error;
    }
    auto error = State::writable_parent(first);
    if (error) {
        return error;
    }
    error = State::writable_parent(second);
    if (error) {
        return error;
    }
    if (no_replace && second.node) {
        return exists;
    }
    if (first.node == second.node) {
        return 0;
    }
    if (second.node) {
        if (first.node->kind == 2 && second.node->kind != 2) {
            return not_directory;
        }
        if (first.node->kind != 2 && second.node->kind == 2) {
            return is_directory;
        }
        if (!second.node->children.empty()) {
            return not_empty;
        }
    }
    for (auto ancestor = second.parent; ancestor; ancestor = ancestor->parent.lock()) {
        if (ancestor == first.node) {
            return invalid;
        }
    }
    if (second.node) {
        second.node->linked = false;
        second.node->changed = state.clock;
    }
    second.parent->children[second.name] = first.node;
    first.parent->children.erase(first.name);
    first.node->parent = second.parent;
    first.node->name = second.name;
    first.node->changed = state.clock;
    first.parent->modified = first.parent->changed = state.clock;
    second.parent->modified = second.parent->changed = state.clock;
    first.parent->modify_time.reset();
    second.parent->modify_time.reset();
    return 0;
}
int32_t VirtualSystem::symlink(std::string_view target, int64_t directory, std::string_view name) {
    if (target.empty()) {
        return missing;
    }
    if (target.find('\0') != std::string_view::npos) {
        return invalid;
    }
    if (target.size() >= 4096) {
        return name_long;
    }
    auto found = state_->resolve(directory, name, false, true);
    if (found.error) {
        return found.error;
    }
    if (found.node) {
        return exists;
    }
    auto error = State::writable_parent(found);
    if (error) {
        return error;
    }
    auto node = state_->make_node(found.parent, found.name, 3, 0777);
    if (!node) {
        return no_space;
    }
    error = node->resize(target.size());
    if (error) {
        found.parent->children.erase(found.name);
        return error;
    }
    node->contents.assign(target);
    return 0;
}
int64_t VirtualSystem::readlink(int64_t directory, std::string_view path,
                                std::span<uint8_t> bytes) {
    if (bytes.empty()) {
        return -invalid;
    }
    auto found = state_->resolve(directory, path, false);
    if (found.error) {
        return -found.error;
    }
    if (found.node->kind != 3) {
        return -invalid;
    }
    auto count = std::min(bytes.size(), found.node->contents.size());
    std::memcpy(bytes.data(), found.node->contents.data(), count);
    return static_cast<int64_t>(count);
}
int32_t VirtualSystem::chmod(int64_t directory, std::string_view path, int32_t permissions) {
    if (permissions < 0 || permissions > 0777) {
        return invalid;
    }
    auto found = state_->resolve(directory, path);
    if (found.error) {
        return found.error;
    }
    found.node->permissions = permissions;
    found.node->changed = state_->clock;
    return 0;
}
int64_t VirtualSystem::cwd(std::span<uint8_t> bytes) {
    if (bytes.empty()) {
        return -invalid;
    }
    std::string path;
    for (auto node = state_->working; node != state_->root; node = node->parent.lock()) {
        if (!node || !node->linked) {
            return -missing;
        }
        path = "/" + node->name + path;
    }
    if (path.empty()) {
        path = "/";
    }
    if (path.size() >= bytes.size()) {
        return -34;
    }
    std::memcpy(bytes.data(), path.data(), path.size());
    bytes[path.size()] = 0;
    return static_cast<int64_t>(path.size());
}
int32_t VirtualSystem::chdir(std::string_view path) {
    auto found = state_->resolve(-1, path);
    if (found.error) {
        return found.error;
    }
    if (found.node->kind != 2) {
        return not_directory;
    }
    if (!(found.node->permissions & 0100)) {
        return permission;
    }
    state_->working = found.node;
    return 0;
}
int32_t VirtualSystem::time(int32_t clock, YugoTime& now) {
    if (clock != 0 && clock != 1) {
        return invalid;
    }
    // Readings advance the clock so consecutive readings stay strictly ordered.
    state_->clock += 1000;
    auto nanoseconds = state_->clock;
    now = {(clock ? 1767225600 : 0) + nanoseconds / 1000000000, nanoseconds % 1000000000};
    return 0;
}
int32_t VirtualSystem::sleep(int64_t seconds, int64_t nanoseconds) {
    if (seconds < 0 || nanoseconds < 0 || nanoseconds >= 1000000000 ||
        seconds > (INT64_MAX - state_->clock) / 1000000000 - 1) {
        return invalid;
    }
    state_->clock += seconds * 1000000000 + nanoseconds;
    return 0;
}
int32_t VirtualSystem::random(std::span<uint8_t> destination) {
    for (size_t i = 0; i < destination.size(); ++i) {
        if (i % 8 == 0) {
            state_->random += 0x9e3779b97f4a7c15ull;
        }
        auto z = state_->random;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
        z ^= z >> 31;
        destination[i] = static_cast<uint8_t>(z >> (i % 8 * 8));
    }
    return 0;
}
int64_t VirtualSystem::pid() {
    return state_->options.pid;
}
std::vector<std::string> VirtualSystem::process(bool environment) {
    return environment ? state_->options.environment : state_->options.arguments;
}
const std::string& VirtualSystem::standard_output() const {
    return state_->output;
}
const std::string& VirtualSystem::standard_error() const {
    return state_->error;
}
std::optional<std::string> VirtualSystem::file(std::string_view path) const {
    auto found = state_->resolve(-1, path);
    return found.error || !found.node || found.node->kind != 1
               ? std::nullopt
               : std::optional(found.node->contents);
}
}
