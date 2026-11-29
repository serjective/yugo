#ifndef YUGO_SYSTEM_OPTIONS_H
#define YUGO_SYSTEM_OPTIONS_H
#include <stdint.h>

namespace yugo::system_detail {
inline bool valid_entry_name(const char* name) {
    if (!name) {
        return false;
    }
    uint32_t count = 0;
    while (count < 256 && name[count]) {
        if (name[count] == '/') {
            return false;
        }
        ++count;
    }
    return count > 0 && count < 256 && !(count == 1 && name[0] == '.') &&
           !(count == 2 && name[0] == '.' && name[1] == '.');
}
// A trailing slash can make the kernel follow the final link despite O_NOFOLLOW.
inline bool valid_nofollow_path(const char* path) {
    if (!path) {
        return false;
    }
    uint32_t count = 0;
    while (count < 4096 && path[count]) {
        ++count;
    }
    return count > 0 && count < 4096 && (count == 1 || path[count - 1] != '/');
}
inline bool valid_open_options(int32_t access, int32_t creation, int32_t flags,
                               int32_t permissions) {
    return access >= 0 && access <= 2 && creation >= 0 && creation <= 2 && flags >= 0 &&
           flags <= 15 && permissions >= 0 && permissions <= 0777 &&
           (access != 0 || (flags & 3) == 0);
}
// Mutation addresses an entry, never a trailing-slash link target. Hosts disagree on
// unlinkat("link/", AT_REMOVEDIR); reject that spelling before entering the kernel.
inline bool valid_mutation_path(const char* path) {
    uint32_t count = 0, leaf = 0;
    while (count < 4096 && path[count]) {
        if (path[count] == '/') {
            leaf = count + 1;
        }
        ++count;
    }
    return count > 0 && count < 4096 && leaf < count && !(count - leaf == 1 && path[leaf] == '.') &&
           !(count - leaf == 2 && path[leaf] == '.' && path[leaf + 1] == '.');
}
}
#endif
