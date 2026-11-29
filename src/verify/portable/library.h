#ifndef YUGO_VERIFY_PORTABLE_LIBRARY_H
#define YUGO_VERIFY_PORTABLE_LIBRARY_H
#include "../lean/library.h"
#include "yugo/proof.h"
namespace yugo::proof::portable {
const std::vector<lean::LibraryFile>& library_files(Backend backend);
}
#endif
