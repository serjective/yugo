#include "windows_command.h"
#include "../platform.h"

namespace yugo::rt::win {
namespace {
constexpr int invalid_parameter = 87, too_long = 206, out_of_memory = 8;
constexpr int command_limit = 32767; // Includes the terminating NUL.

struct Scratch {
    void* data;
    explicit Scratch(size_t size) : data(allocate(size, alignof(void*))) {}
    ~Scratch() {
        deallocate(data);
    }
};

// Resolve the application separately from argv[0]. Never ask Windows to split
// a path containing spaces or search the parent's PATH for the executable.
int32_t paths(SpawnCommand& command) {
    wchar_t path[path_limit];
    Word base = 0;
    if (command.request.directory) {
        if (auto error = resolve_path(-1, command.request.directory, path)) {
            return error;
        }
        base = GetFullPathNameW(path, path_limit, command.directory, nullptr);
        if (!base || base >= path_limit) {
            return base ? too_long : int32_t(GetLastError());
        }
    }
    if (auto error = resolve_path(-1, command.request.program, path)) {
        return error;
    }
    if (path[1] == ':') {
        if (path[2] != '\\') {
            return invalid_parameter; // Ambiguous drive-relative path.
        }
        base = 0;
    } else if (path[0] == '\\') {
        base = base && path[1] != '\\' && command.directory[1] == ':' ? 2 : 0;
    }
    if (base) {
        Word length = 0;
        while (path[length]) {
            ++length;
        }
        bool separator = path[0] != '\\' && command.directory[base - 1] != '\\';
        if (length + base + separator >= path_limit) {
            return too_long;
        }
        move(path + base + separator, path, (length + 1) * sizeof(wchar_t));
        copy(path, command.directory, base * sizeof(wchar_t));
        if (separator) {
            path[base] = '\\';
        }
    }
    auto size = GetFullPathNameW(path, path_limit, command.program, nullptr);
    if (!size) {
        return int32_t(GetLastError());
    }
    return size < path_limit ? 0 : too_long;
}

int32_t arguments(SpawnCommand& command, int size) {
    // In the worst case every byte doubles, with quotes and separators for
    // empty arguments. The serialized NULs already count towards size.
    auto capacity = size * 3 < command_limit ? size * 3 : command_limit;
    Scratch buffer(capacity * sizeof(wchar_t));
    auto value = static_cast<wchar_t*>(buffer.data);
    command.line = static_cast<wchar_t*>(allocate(capacity * sizeof(wchar_t), alignof(wchar_t)));
    if (!value || !command.line) {
        return out_of_memory;
    }
    int used = 0;
    auto append = [&](wchar_t ch, int count = 1) {
        if (count > capacity - used) {
            return false;
        }
        while (count--) {
            command.line[used++] = ch;
        }
        return true;
    };
    for (unsigned i = 0; command.request.arguments[i]; ++i) {
        auto length =
            MultiByteToWideChar(65001, 8, command.request.arguments[i], -1, value, capacity);
        if (!length) {
            return GetLastError() == 122 ? too_long : int32_t(GetLastError());
        }
        if ((i && !append(' ')) || !append('"')) {
            return too_long;
        }
        // CommandLineToArgvW treats the initial quoted program name specially.
        // Other arguments double backslashes only before quotes or end quotes.
        int slashes = 0;
        for (int j = 0; j < length; ++j) {
            auto ch = value[j];
            if (!i && ch == '"') {
                return invalid_parameter;
            }
            if (i && ch == '\\') {
                ++slashes;
                continue;
            }
            bool quote = ch == '"' || !ch;
            if (!append('\\', (quote ? slashes * 2 : slashes) + (ch == '"')) ||
                !append(ch ? ch : '"')) {
                return too_long;
            }
            slashes = 0;
        }
    }
    return append(0) ? 0 : too_long;
}

struct Variable {
    wchar_t* text;
    int key, length;
};
// Merge sort by case-insensitive ordinal name, including inherited drive
// entries of the form "=C:=...". Keep duplicate names in their original order.
Variable* sorted(Variable* source, Variable* target, int count) {
    for (int width = 1; width < count; width *= 2) {
        for (int start = 0; start < count; start += width * 2) {
            int mid = start + width < count ? start + width : count;
            int end = mid + width < count ? mid + width : count;
            int left = start, right = mid;
            for (int i = start; i < end; ++i) {
                bool first = right == end ||
                             (left < mid &&
                              CompareStringOrdinal(source[left].text, source[left].key,
                                                   source[right].text, source[right].key, 1) != 3);
                target[i] = first ? source[left++] : source[right++];
            }
        }
        auto temp = source;
        source = target;
        target = temp;
    }
    return source;
}

int32_t variables(SpawnCommand& command, const char* end) {
    auto entries = command.request.environment;
    int count = 0;
    while (entries[count]) {
        ++count;
    }
    // Always pass an explicit block. A null pointer would inherit the parent.
    if (!count) {
        command.environment = static_cast<wchar_t*>(allocate_zeroed(2 * sizeof(wchar_t), 2));
        return command.environment ? 0 : out_of_memory;
    }
    int capacity = int(end - entries[0]);
    Scratch scratch(2 * count * sizeof(Variable) + capacity * sizeof(wchar_t));
    if (!scratch.data) {
        return out_of_memory;
    }
    auto index = static_cast<Variable*>(scratch.data);
    auto text = reinterpret_cast<wchar_t*>(index + 2 * count);
    int used = 0;
    for (int i = 0; i < count; ++i) {
        auto entry = text + used;
        auto length = MultiByteToWideChar(65001, 8, entries[i], -1, entry, capacity - used);
        if (!length) {
            return int32_t(GetLastError());
        }
        int key = 0;
        if (length >= 5 && entry[0] == '=' && entry[2] == ':') {
            key = 3;
        }
        while (entry[key] && entry[key] != '=') {
            ++key;
        }
        if (!key || entry[key] != '=') {
            return invalid_parameter;
        }
        index[i] = {entry, key, length};
        used += length;
    }
    index = sorted(index, index + count, count);
    command.environment = static_cast<wchar_t*>(allocate((used + 1) * sizeof(wchar_t), 2));
    if (!command.environment) {
        return out_of_memory;
    }
    auto output = command.environment;
    for (int i = 0; i < count; ++i) {
        copy(output, index[i].text, index[i].length * sizeof(wchar_t));
        output += index[i].length;
    }
    *output = 0;
    return 0;
}
} // namespace

SpawnCommand::~SpawnCommand() {
    deallocate(line);
    deallocate(environment);
}

int32_t SpawnCommand::prepare(const void* bytes, int64_t size) {
    if (!request.decode(bytes, size)) {
        return invalid_parameter;
    }
    if (auto error = paths(*this)) {
        return error;
    }
    if (auto error = arguments(*this, int(size))) {
        return error;
    }
    return variables(*this, static_cast<const char*>(bytes) + size);
}
} // namespace yugo::rt::win
