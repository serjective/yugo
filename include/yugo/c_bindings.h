#ifndef YUGO_C_BINDINGS_H
#define YUGO_C_BINDINGS_H
#include "yugo/support.h"
#include <filesystem>
#include <string>
#include <vector>

// Provider-owned ASTs never cross this boundary. IDs and all strings belong to Module.
namespace yugo::c_bindings {
using TypeId = Id<struct TypeTag>;
enum class Kind {
    Unsupported,
    Void,
    Bool,
    Integer,
    Float,
    Pointer,
    Array,
    Function,
    Record,
    String,
    Vector
};
enum Qualifier : unsigned { Const = 1, Volatile = 2, Restrict = 4, Atomic = 8 };
struct Location {
    std::string file;
    unsigned line = 0, column = 0;
};
struct Field {
    std::string name;
    TypeId type;
    uint64_t bit_offset = 0;
    unsigned bit_width = 0;
    bool bitfield = false, anonymous = false, flexible = false;
    Location location;
};
struct Type {
    Kind kind = Kind::Unsupported;
    std::string name, spelling, unsupported;
    unsigned qualifiers = 0, bits = 0;
    bool signed_integer = false, incomplete = false, union_layout = false, variadic = false;
    bool stdcall = false;
    bool helper_only = false;
    uint64_t size = 0, alignment = 1, natural_alignment = 1, count = 0;
    TypeId element, result;
    std::vector<TypeId> parameters;
    std::vector<Field> fields;
    Location location;
};
enum class DeclarationKind { Function, Global, Alias, Constant };
struct Declaration {
    DeclarationKind kind = DeclarationKind::Function;
    std::string name, symbol, value, helper;
    TypeId type;
    bool inline_function = false, thread_local_storage = false;
    Location location;
};
struct Issue {
    std::string code, message;
    Location location;
    bool error = true;
};
struct Dependency {
    std::string path, content_hash;
    bool exists = true;
};
struct Module {
    std::string provider, target;
    std::vector<Type> types{Type{}};
    std::vector<Declaration> declarations;
    std::vector<Dependency> dependencies;
    std::vector<Issue> issues;
    bool ok() const;
};
struct Request {
    std::vector<std::string> headers, allow, arguments;
    std::string target, standard = "gnu11";
    std::string source_unit;
    std::filesystem::path directory;
    std::string clang;
    size_t declaration_limit = 65536, output_limit = 16 * 1024 * 1024;
    unsigned depth_limit = 128;
};
struct Output {
    std::string source, helpers, metadata;
    std::vector<Issue> issues;
    bool ok() const;
};
bool selected(std::string_view name, const std::vector<std::string>& patterns);
bool named(std::string_view name, const std::vector<std::string>& patterns);
Module import_clang(const Request& request);
Output generate(const Module& module, const Request& request);
std::string describe(const Module& module);
} // namespace yugo::c_bindings
#endif
