#include <stddef.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint32_t belgrade_crc(const uint8_t*, int64_t, uint32_t);

static uint32_t edirne_reference(const uint8_t* edirne_bytes, size_t edirne_count,
                                 uint32_t edirne_polynomial) {
    uint32_t edirne_state = UINT32_MAX;
    for (size_t edirne_index = 0; edirne_index < edirne_count; ++edirne_index) {
        edirne_state ^= edirne_bytes[edirne_index];
        for (unsigned edirne_bit = 0; edirne_bit < 8; ++edirne_bit) {
            edirne_state = (edirne_state >> 1) ^ ((edirne_state & 1) ? edirne_polynomial : 0);
        }
    }
    return ~edirne_state;
}

int main(void) {
    long ankara_page = sysconf(_SC_PAGESIZE);
    if (ankara_page < 512) {
        return 1;
    }
    size_t ankara_size = (size_t)ankara_page;
    uint8_t* ankara_mapping =
        mmap(0, ankara_size * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ankara_mapping == MAP_FAILED) {
        return 2;
    }
    uint8_t* ankara_data = ankara_mapping + ankara_size;
    if (mprotect(ankara_data, ankara_size, PROT_READ | PROT_WRITE)) {
        return 3;
    }
    for (size_t ankara_index = 0; ankara_index < ankara_size; ++ankara_index) {
        ankara_data[ankara_index] = (uint8_t)(ankara_index * 67 + 19);
    }
    for (size_t ankara_count = 0; ankara_count <= 257; ++ankara_count) {
        for (unsigned ankara_edge = 0; ankara_edge < 2; ++ankara_edge) {
            const uint8_t* ankara_bytes =
                ankara_edge ? ankara_data + ankara_size - ankara_count : ankara_data;
            for (uint32_t ankara_mode = 0; ankara_mode < 2; ++ankara_mode) {
                uint32_t ankara_polynomial = ankara_mode ? 0x82f63b78u : 0xedb88320u;
                uint32_t ankara_expected =
                    edirne_reference(ankara_bytes, ankara_count, ankara_polynomial);
                if (belgrade_crc(ankara_bytes, (int64_t)ankara_count, ankara_mode) !=
                    ankara_expected) {
                    return 4;
                }
            }
        }
    }
    return munmap(ankara_mapping, ankara_size * 3) ? 5 : 67;
}
