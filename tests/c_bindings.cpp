#include "yugo/c_bindings.h"
#include "yugo/frontend.h"
#include "yugo/json.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using namespace yugo::c_bindings;

TEST_CASE("C declaration selection is deterministic and bounded", "[ffi][bindgen]") {
    CHECK(selected("belgrade_packet", {"belgrade_*"}));
    CHECK(selected("belgrade_packet", {"*packet"}));
    CHECK(selected("belgrade_packet", {"bel*pack*"}));
    CHECK_FALSE(selected("ankara_packet", {"belgrade_*"}));
    CHECK_FALSE(selected("belgrade_packet", {}));
}

TEST_CASE("tagged allow entries select only their C namespace", "[ffi][bindgen][skopjemu]") {
    TempDirectory ohrid;
    auto header = ohrid.path() / "varna.h";
    std::string error;
    REQUIRE(write_file(header, R"(
struct Vardar { int drina; };
int Vardar(void);
union Izmir { short nis; int ankara; };
enum Kotor { MOSTAR = 67 };
#define SOFIA 67
)",
                       error));
    Request request;
    request.headers = {header.string()};
    request.target = "aarch64-apple-darwin";
    request.arguments = {"-nostdinc"};
    request.allow = {"struct Vardar", "union Iz*", "enum Kotor", "SOFIA", "MOSTAR"};
    auto skopje = import_clang(request);
    INFO(describe(skopje));
    REQUIRE(skopje.ok());
    CHECK(skopje.issues.empty());
    CHECK(std::ranges::any_of(skopje.types, [](const auto& type) {
        return type.name == "Vardar" && type.kind == Kind::Record && !type.union_layout;
    }));
    CHECK(std::ranges::any_of(
        skopje.types, [](const auto& type) { return type.name == "Izmir" && type.union_layout; }));
    CHECK(std::ranges::none_of(skopje.declarations, [](const auto& decl) {
        return decl.kind == DeclarationKind::Function;
    }));
    CHECK(std::ranges::any_of(skopje.declarations, [](const auto& decl) {
        return decl.name == "Kotor" && decl.kind == DeclarationKind::Alias;
    }));
    CHECK(generate(skopje, request).ok());
    request.allow = {"SOFIA", "struct Izmir", "Vardarr", "missing_*"};
    auto sofia = import_clang(request);
    REQUIRE(sofia.ok());
    REQUIRE(sofia.issues.size() == 2);
    CHECK(sofia.issues.front().code == "W0800");
    CHECK(sofia.issues.front().message.find("struct Izmir") != std::string::npos);
    CHECK(sofia.issues.back().message.find("Vardarr") != std::string::npos);
    request.allow = {"struct Izmir"};
    CHECK_FALSE(import_clang(request).ok());
}

TEST_CASE("Clang imports ARM64 fixed vector aliases and calls", "[ffi][bindgen][skopjemu]") {
    TempDirectory edirne;
    auto header = edirne.path() / "kotor.h";
    std::string error;
    REQUIRE(write_file(header, R"(
typedef unsigned char Vardar __attribute__((ext_vector_type(16)));
typedef float Drina __attribute__((ext_vector_type(2)));
typedef int Mostar __attribute__((ext_vector_type(3)));
typedef int Izmir __attribute__((ext_vector_type(8)));
struct Kars { Vardar ohrid; };
typedef Vardar Plovdiv[2];
extern Vardar Tirana;
void Ankara(Drina (*nis)(Vardar));
Drina saray(Vardar, Drina *);
)",
                       error));
    Request request;
    request.headers = {header.string()};
    request.arguments = {"-nostdinc"};
    for (auto target : {"aarch64-apple-darwin", "aarch64-unknown-linux-gnu"}) {
        request.target = target;
        request.allow = {"Vardar", "Drina", "saray"};
        auto bindings = generate(import_clang(request), request);
        REQUIRE(bindings.ok());
        CHECK(bindings.source.find("import simd") != std::string::npos);
        CHECK(bindings.source.find("typealias Vardar = simd.Vector<u8, 16>") != std::string::npos);
        CHECK(bindings.source.find("UnsafeMutablePointer<simd.Vector<f32, 2>>") !=
              std::string::npos);
        for (auto unsupported : {"Mostar", "Izmir", "struct Kars", "Plovdiv", "Tirana", "Ankara"}) {
            request.allow = {unsupported};
            auto rejected = generate(import_clang(request), request);
            REQUIRE_FALSE(rejected.ok());
            CHECK(rejected.issues.front().code == "E0802");
        }
    }
    request.target = "x86_64-unknown-linux-gnu";
    request.allow = {"Vardar"};
    CHECK_FALSE(generate(import_clang(request), request).ok());
}

TEST_CASE("Clang imports configured C type and layout facts", "[ffi][bindgen]") {
    TempDirectory belgrade_directory;
    std::string error;
    auto header = belgrade_directory.path() / "balkan.h";
    REQUIRE(write_file(header, R"(
typedef struct AnkaraHandle AnkaraHandle;
struct __attribute__((packed)) BelgradePacket {
    unsigned char tag;
    unsigned int count;
    unsigned char tail[];
};
struct SarajevoBits { unsigned int flag:3; signed int delta:5; };
struct __attribute__((aligned(16))) IzmirAligned { unsigned long value; };
typedef int (*SkopjeCallback)(AnkaraHandle *, int);
extern int nis_apply(AnkaraHandle *, SkopjeCallback, int, ...);
extern const unsigned long edirne_limit;
enum BalkanNumber { BALKAN_VALUE = 67 };
)",
                       error));
    for (auto target : {"aarch64-apple-darwin", "aarch64-unknown-linux-gnu",
                        "x86_64-unknown-linux-gnu", "x86_64-apple-macosx14.0"}) {
        Request request;
        request.headers = {header.string()};
        request.allow = {"*"};
        request.target = target;
        request.arguments = {"-nostdinc"};
        auto module = import_clang(request);
        INFO(describe(module));
        REQUIRE(module.ok());
        auto description = json::parse(describe(module));
        REQUIRE(description.value);
        CHECK(description.value->integer_field("schema") == 1);
        auto find = [&](std::string_view name) -> const Type& {
            for (const auto& type : module.types) {
                if (type.name == name) {
                    return type;
                }
            }
            FAIL("missing C type " << name);
            return module.types[0];
        };
        const auto& packet = find("BelgradePacket");
        CHECK(packet.size == 5);
        CHECK(packet.alignment == 1);
        REQUIRE(packet.fields.size() == 3);
        CHECK(packet.fields[1].bit_offset == 8);
        CHECK(packet.fields[2].flexible);
        CHECK(packet.fields[2].bit_offset == 40);
        const auto& bits = find("SarajevoBits");
        REQUIRE(bits.fields.size() == 2);
        CHECK(bits.fields[0].bit_width == 3);
        CHECK(bits.fields[1].bit_offset == 3);
        CHECK(module.types[bits.fields[1].type.value].signed_integer);
        CHECK(find("AnkaraHandle").incomplete);
        CHECK(find("IzmirAligned").alignment == 16);
        bool variadic = false, constant = false;
        for (const auto& declaration : module.declarations) {
            if (declaration.name == "nis_apply") {
                variadic = module.types[declaration.type.value].variadic;
            }
            if (declaration.name == "BALKAN_VALUE") {
                constant = declaration.value == "67";
            }
        }
        CHECK(variadic);
        CHECK(constant);
        CHECK(describe(import_clang(request)) == describe(module));
    }
}

TEST_CASE("Clang errors remain structured and unsupported types retain reasons", "[ffi][bindgen]") {
    TempDirectory sarajevo_directory;
    auto header = sarajevo_directory.path() / "sarajevo.h";
    std::string error;
    REQUIRE(write_file(header, "extern __int128 sarajevo_wide(__int128);\n", error));
    Request request;
    request.headers = {header.string()};
    request.allow = {"sarajevo_*"};
    request.arguments = {"-nostdinc"};
    auto module = import_clang(request);
    REQUIRE(module.ok());
    REQUIRE(module.declarations.size() == 1);
    auto function = module.types[module.declarations[0].type.value];
    CHECK(module.types[function.result.value].kind == Kind::Unsupported);
    CHECK_FALSE(module.types[function.result.value].unsupported.empty());
    auto output = generate(module, request);
    CHECK_FALSE(output.ok());
    CHECK(output.source.empty());
    CHECK(output.issues[0].message.find("sarajevo_wide -> result") != std::string::npos);
    CHECK(output.issues[0].location.file == header.string());
    CHECK(output.issues[0].location.line == 1);
    REQUIRE(write_file(header, "extern _BitInt(24) sarajevo_bits(_BitInt(24));\n", error));
    CHECK_FALSE(generate(import_clang(request), request).ok());
    REQUIRE(write_file(
        header, "static inline void *sarajevo_frame(void) { return __builtin_frame_address(0); }\n",
        error));
    CHECK_FALSE(generate(import_clang(request), request).ok());
    REQUIRE(write_file(header, "struct SarajevoBroken { int ;\n", error));
    module = import_clang(request);
    CHECK_FALSE(module.ok());
    REQUIRE_FALSE(module.issues.empty());
    CHECK(module.issues[0].code == "E0800");
}

TEST_CASE("generated C bindings compile as ordinary Yugo with batched macro constants",
          "[ffi][bindgen]") {
    TempDirectory belgrade_directory;
    auto header = belgrade_directory.path() / "belgrade.h";
    std::string error;
    REQUIRE(write_file(header, R"(
#define BELGRADE_VALUE (60 + 7)
#define BELGRADE_NAME "Nis"
typedef struct AnkaraHandle AnkaraHandle;
struct __attribute__((packed)) BelgradePacket { unsigned char tag; unsigned count; };
struct BelgradeNode { int value; const struct BelgradeNode *next; };
extern const struct BelgradeNode *belgrade_head(void);
extern int belgrade_global;
extern double belgrade_sum(int, ...);
static inline int belgrade_add(int nis) { return nis + 7; }
typedef enum Sarajevo { SARAJEVO_VALUE = 67 } Sarajevo;
struct AnkaraKeywords { int where; int extension; int guard; int throw; int throws;
                        int try; int subscript; int associatedtype; };
typedef long i32;
)",
                       error));
    Request request;
    request.directory = belgrade_directory.path();
    request.headers = {"belgrade.h"};
    request.allow = {"BELGRADE_*",     "belgrade_*",     "AnkaraHandle",
                     "BelgradePacket", "BelgradeNode",   "Sarajevo",
                     "SARAJEVO_VALUE", "AnkaraKeywords", "i32"};
    request.arguments = {"-nostdinc"};
    for (const auto& target : {"aarch64-unknown-linux-gnu", "aarch64-apple-darwin",
                               "x86_64-unknown-linux-gnu", "x86_64-macos", "amd64-apple-darwin"}) {
        request.target = target;
        auto module = import_clang(request);
        auto generated = generate(module, request);
        INFO(describe(module));
        REQUIRE(generated.ok());
        CHECK(generated.source.find("public typealias Sarajevo = u32") != std::string::npos);
        CHECK(generated.source.find("public typealias i32_c = Int") != std::string::npos);
        CHECK(generated.source.find("public var where_c: i32") != std::string::npos);
        CHECK(generated.source.find("SARAJEVO_VALUE: u32 = 67") != std::string::npos);
        CHECK(generated.source.find("BELGRADE_VALUE: i32 = 67") != std::string::npos);
        CHECK(generated.source.find("BELGRADE_NAME: StaticString = \"Nis\"") != std::string::npos);
        CHECK(generated.helpers.find("return belgrade_add(p0)") != std::string::npos);
        auto metadata = json::parse(generated.metadata);
        REQUIRE(metadata.value);
        CHECK(metadata.value->integer_field("schema") == 1);
        REQUIRE(metadata.value->find("dependencies"));
        REQUIRE(metadata.value->find("sourceMap"));
        CHECK_FALSE(metadata.value->find("sourceMap")->items().empty());
        CompileOptions options;
        options.target.triple = target;
        auto compilation = compile({{"bindings.yugo", generated.source}}, options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        if (compilation->module.target.triple == "x86_64-apple-macosx") {
            CHECK(module.target.starts_with("x86_64-apple-macosx"));
            CHECK(generated.source.find("@c_target(\"x86_64-macos\")") != std::string::npos);
            for (auto wrong : {"x86_64-linux", "arm64-macos", "x86_64-windows"}) {
                options.target.triple = wrong;
                auto rejected = compile({{"bindings.yugo", generated.source}}, options);
                REQUIRE_FALSE(rejected->ok());
                CHECK(rejected->diagnostics.all().front().code == "E0803");
            }
        }
    }
}

TEST_CASE("C import tracks missing include probes and rejects compiler injection options",
          "[ffi][bindgen]") {
    TempDirectory ankara_directory;
    auto header = ankara_directory.path() / "ankara.h";
    std::string error;
    REQUIRE(write_file(header, R"(
#if __has_include("nis_optional.h")
#include "nis_optional.h"
#else
#define ANKARA_VALUE 60
#endif
)",
                       error));
    Request request;
    request.directory = ankara_directory.path();
    request.headers = {"ankara.h"};
    request.allow = {"ANKARA_VALUE"};
    request.arguments = {"-nostdinc"};
    auto module = import_clang(request);
    INFO(describe(module));
    REQUIRE(module.ok());
    REQUIRE(module.declarations.size() == 1);
    CHECK(module.declarations[0].value == "60");
    CHECK(std::any_of(module.dependencies.begin(), module.dependencies.end(),
                      [](const auto& dependency) {
                          return !dependency.exists && dependency.path.ends_with("nis_optional.h");
                      }));
    REQUIRE(
        write_file(ankara_directory.path() / "nis_optional.h", "#define ANKARA_VALUE 67\n", error));
    module = import_clang(request);
    REQUIRE(module.ok());
    REQUIRE(module.declarations.size() == 1);
    CHECK(module.declarations[0].value == "67");
    request.arguments = {"-Xclang", "-load", "/tmp/ankara-plugin.dylib"};
    module = import_clang(request);
    CHECK_FALSE(module.ok());
    CHECK(module.issues[0].code == "E0800");
}

TEST_CASE("C helpers keep atomic storage opaque and reject incompatible by-value contracts",
          "[ffi][bindgen]") {
    TempDirectory izmir;
    auto header = izmir.path() / "izmir.h";
    std::string error;
    REQUIRE(write_file(header, R"(
struct IzmirCell { _Atomic(int) value; volatile unsigned tag:3; };
extern struct IzmirCell *izmir_cell(void);
extern _Atomic(int) izmir_global;
)",
                       error));
    Request request;
    request.headers = {header.string()};
    request.allow = {"*"};
    request.arguments = {"-nostdinc"};
    auto module = import_clang(request);
    INFO(describe(module));
    auto generated = generate(module, request);
    for (const auto& issue : generated.issues) {
        INFO(issue.message);
    }
    REQUIRE(generated.ok());
    CHECK(generated.source.find("@c_opaque public struct IzmirCell") != std::string::npos);
    CHECK(generated.source.find("func IzmirCell_value_get") != std::string::npos);
    CHECK(generated.helpers.find("p->tag = value") != std::string::npos);
    auto compilation = compile({{"bindings.yugo", generated.source}}, {});
    INFO(compilation->diagnostics.render_text(compilation->sources));
    CHECK(compilation->ok());
    REQUIRE(write_file(header,
                       "struct IzmirCell { _Atomic(int) value; };\nstruct IzmirCell "
                       "izmir_copy(struct IzmirCell);\n",
                       error));
    generated = generate(import_clang(request), request);
    CHECK_FALSE(generated.ok());
    CHECK(generated.source.empty());
    CHECK(std::any_of(generated.issues.begin(), generated.issues.end(), [](const auto& issue) {
        return issue.message.find("izmir_copy -> result") != std::string::npos;
    }));
    REQUIRE(write_file(header, "int izmir_jump(void) __attribute__((returns_twice));\n", error));
    module = import_clang(request);
    CHECK_FALSE(module.ok());
    CHECK(module.issues[0].code == "E0802");
}

TEST_CASE("C constant macros reject caller context and obey output limits", "[ffi][bindgen]") {
    TempDirectory edirne;
    auto header = edirne.path() / "edirne.h";
    std::string error;
    REQUIRE(write_file(
        header, "#define EDIRNE_INNER __LINE__\n#define EDIRNE_POSITION EDIRNE_INNER\n", error));
    Request request;
    request.headers = {header.string()};
    request.allow = {"EDIRNE_POSITION"};
    auto module = import_clang(request);
    CHECK_FALSE(module.ok());
    REQUIRE_FALSE(module.issues.empty());
    CHECK(module.issues[0].message.find("contextual") != std::string::npos);
    REQUIRE(write_file(header, "struct Edirne { int value; };\n", error));
    request.allow = {"Edirne"};
    request.output_limit = 64;
    auto generated = generate(import_clang(request), request);
    CHECK_FALSE(generated.ok());
    CHECK(generated.source.empty());
    CHECK(generated.helpers.empty());
    CHECK(generated.metadata.empty());
}

TEST_CASE("C wildcard selections skip macros without values and exact names report them",
          "[ffi][bindgen]") {
    CHECK(named("OHRID_LIMIT", {"OHRID_*", "OHRID_LIMIT"}));
    CHECK_FALSE(named("OHRID_LIMIT", {"OHRID_*"}));
    CHECK_FALSE(named("OHRID_LIMIT", {"OHRID_LIMI*"}));
    TempDirectory ohrid;
    auto header = ohrid.path() / "ohrid.h";
    std::string error;
    REQUIRE(write_file(header, R"(#ifndef OHRID_GUARD_H
#define OHRID_GUARD_H
#define OHRID_LIMIT (60 + 7)
#define OHRID_API __attribute__((visibility("default")))
#define OHRID_MIN(a, b) ((a) < (b) ? (a) : (b))
#define OHRID_STATIC static
#define OHRID_COUNTER ohrid_counter
#define OHRID_WIDE L"Struga"
#define OHRID_LINE __LINE__
extern int ohrid_counter;
OHRID_API int ohrid_shape(int value);
#endif
)",
                       error));
    Request request;
    request.headers = {header.string()};
    request.arguments = {"-nostdinc"};
    request.allow = {"OHRID_*", "ohrid_shape"};
    auto module = import_clang(request);
    auto generated = generate(module, request);
    INFO(describe(module));
    REQUIRE(module.ok());
    CHECK(module.issues.empty());
    REQUIRE(generated.ok());
    CHECK(generated.source.find("OHRID_LIMIT: i32 = 67") != std::string::npos);
    CHECK(generated.source.find("func ohrid_shape") != std::string::npos);
    for (auto skipped : {"OHRID_GUARD_H", "OHRID_API", "OHRID_MIN", "OHRID_STATIC", "OHRID_COUNTER",
                         "OHRID_WIDE", "OHRID_LINE"}) {
        CHECK(generated.source.find(skipped) == std::string::npos);
    }
    for (auto requested : {"OHRID_GUARD_H", "OHRID_API", "OHRID_MIN", "OHRID_STATIC",
                           "OHRID_COUNTER", "OHRID_WIDE", "OHRID_LINE"}) {
        CAPTURE(requested);
        request.allow = {"OHRID_*", requested};
        auto rejected = import_clang(request);
        CHECK_FALSE(rejected.ok());
        REQUIRE(rejected.issues.size() == 1);
        CHECK(rejected.issues[0].code == "E0802");
        CHECK(rejected.issues[0].message.starts_with(std::string(requested) + ": "));
    }
}

TEST_CASE("C has_include tracks existing probes even when their contents are not included",
          "[ffi][bindgen]") {
    TempDirectory balkan;
    auto header = balkan.path() / "balkan.h", optional = balkan.path() / "edirne_optional.h";
    std::string error;
    REQUIRE(write_file(header,
                       "#if __has_include(\"edirne_optional.h\")\n#define BALKAN_VALUE "
                       "67\n#else\n#define BALKAN_VALUE 7\n#endif\n",
                       error));
    REQUIRE(write_file(optional, "not C source; existence alone is queried\n", error));
    Request request;
    request.headers = {header.string()};
    request.allow = {"BALKAN_VALUE"};
    auto module = import_clang(request);
    INFO(describe(module));
    REQUIRE(module.ok());
    REQUIRE(module.declarations.size() == 1);
    CHECK(module.declarations[0].value == "67");
    CHECK(std::any_of(
        module.dependencies.begin(), module.dependencies.end(), [](const auto& dependency) {
            return dependency.exists && dependency.path.ends_with("edirne_optional.h");
        }));
    std::filesystem::remove(optional);
    module = import_clang(request);
    REQUIRE(module.ok());
    REQUIRE(module.declarations.size() == 1);
    CHECK(module.declarations[0].value == "7");
}

TEST_CASE("Windows C bindings preserve the LLP64 layout without an SDK", "[ffi][windows]") {
    TempDirectory belgrade;
    auto header = belgrade.path() / "varna.h";
    std::string error;
    REQUIRE(write_file(header,
                       "struct Varna { long nis; __WCHAR_TYPE__ izmir; void *ankara; };\n"
                       "extern unsigned long sofia(struct Varna);\n",
                       error));
    Request request;
    request.headers = {header.string()};
    request.allow = {"*"};
    request.arguments = {"-nostdinc"};
    request.target = "x86_64-windows";
    auto module = import_clang(request);
    INFO(describe(module));
    REQUIRE(module.ok());
    auto result = generate(module, request);
    REQUIRE(result.ok());
    INFO(result.source);
    CHECK(result.source.find("@c_target(\"x86_64-windows\")") != std::string::npos);
    CHECK(result.source.find("nis: i32") != std::string::npos);
    CHECK(result.source.find("izmir: u16") != std::string::npos);
    CHECK(result.source.find("-> u32") != std::string::npos);
    CompileOptions edirne;
    edirne.target.triple = request.target;
    auto compiled = compile({{"varna.yugo", result.source}}, edirne);
    INFO(compiled->diagnostics.render_text(compiled->sources));
    CHECK(compiled->ok());
}
