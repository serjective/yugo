#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;
namespace {
struct Driven {
    int exit;
    std::string out, err;
};
Driven drive(std::vector<std::string> arguments) {
    arguments.push_back("--validation-cache=off");
    std::ostringstream out, err;
    int exit = run_driver(arguments, out, err);
    return {exit, out.str(), err.str()};
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
const char* const pijaca = R"(import carsija
/// A stall at the market.
/// Holds its rent.
public struct Tezga {
    /// Monthly rent.
    public let kirija: Int
    let tajna: Int
    /// Opens a stall.
    public static func otvori(_ kirija: Int) -> Tezga { return Tezga(kirija: kirija, tajna: 7) }
    func skriveno() -> Int { return self.tajna }
    package func zajedno() -> Int { return self.kirija + self.tajna }
}
public enum Roba { case voce(Int); case povrce }
public protocol Prodavac {
    /// Sells one item.
    func prodaj() -> Int
}
// Internal helper.
func pomoc() -> Int { return 1 }
package func cijena(_ roba: borrowing Roba) -> Int { return 60 }
public let radno_vrijeme: Int = 7
public let izmir: [[u8; 2];] = [[60, 7], [67, 0]]
private func sakriveno() -> Int { return 0 }
func main() -> Int { return carsija.kafa() + pomoc() + sakriveno() + 6 }
)";
}

TEST_CASE("the interface lists exported declarations without bodies", "[interface][driver]") {
    TempDirectory mostar;
    auto root = mostar.path();
    project_test::write(root / "pijaca.yugo", pijaca);
    project_test::write(root / "modules" / "carsija" / "c.yugo",
                        "/// Coffee for the bazaar.\npublic func kafa() -> Int { return 60 }\n"
                        "func soljica() -> Int { return 1 }\n");
    auto modules = (root / "modules").string(), file = (root / "pijaca.yugo").string();
    auto text = drive({"--emit-interface", "-I", modules, file});
    INFO(text.err);
    REQUIRE(text.exit == 0);
    CHECK(contains(text.out, "// Interface of module Main (public declarations; bodies omitted)"));
    CHECK(contains(text.out,
                   "/// A stall at the market.\n/// Holds its rent.\npublic struct Tezga {"));
    CHECK(contains(text.out, "    /// Monthly rent.\n    public let kirija: Int\n"));
    CHECK(contains(text.out, "    public static func otvori(_ kirija: Int) -> Tezga\n"));
    CHECK(contains(text.out, "public enum Roba {\n    case voce(Int)\n    case povrce\n}"));
    CHECK(contains(
        text.out,
        "public protocol Prodavac {\n    /// Sells one item.\n    func prodaj() -> Int\n}"));
    CHECK(contains(text.out, "public let radno_vrijeme: Int\n"));
    CHECK(contains(text.out, "public let izmir: [[u8; 2]; 2]\n"));
    for (auto hidden : {"tajna", "skriveno", "zajedno", "pomoc", "cijena", "sakriveno", "main",
                        "return", "= 7"}) {
        CAPTURE(hidden);
        CHECK_FALSE(contains(text.out, hidden));
    }
    auto package = drive({"--emit-interface", "--interface-access=package", "-I", modules, file});
    REQUIRE(package.exit == 0);
    CHECK(contains(package.out, "(package and public declarations; bodies omitted)"));
    CHECK(contains(package.out, "    package func zajedno() -> Int\n"));
    CHECK(contains(package.out, "package func cijena(_ roba: borrowing Roba) -> Int\n"));
    CHECK_FALSE(contains(package.out, "pomoc"));
    auto imported = drive({"--emit-interface=carsija", "-I", modules, file});
    REQUIRE(imported.exit == 0);
    CHECK(contains(imported.out, "/// Coffee for the bazaar.\npublic func kafa() -> Int\n"));
    CHECK_FALSE(contains(imported.out, "soljica"));
    auto standard = drive({"--emit-interface=core", "-I", modules, file});
    CHECK(standard.exit == 1);
    CHECK(contains(standard.err, "E0240"));
}

TEST_CASE("the JSON interface is structured for tools", "[interface][driver]") {
    TempDirectory mostar;
    auto root = mostar.path();
    project_test::write(root / "pijaca.yugo", pijaca);
    project_test::write(root / "modules" / "carsija" / "c.yugo",
                        "public func kafa() -> Int { return 60 }\n");
    auto run = drive({"--emit-interface", "--interface-format=json", "--interface-access=package",
                      "-I", (root / "modules").string(), (root / "pijaca.yugo").string()});
    INFO(run.err);
    REQUIRE(run.exit == 0);
    auto document = json::parse(run.out).value;
    REQUIRE(document);
    CHECK(document->find("schemaVersion")->integer() == 1);
    CHECK(document->find("kind")->string() == "yugo.interface");
    CHECK(document->find("module")->string() == "Main");
    CHECK(document->find("access")->string() == "package");
    CHECK_FALSE(document->find("truncated")->boolean());
    const auto& declarations = document->find("declarations")->items();
    REQUIRE(declarations.size() == 6);
    const auto& stall = declarations[0];
    CHECK(stall.find("kind")->string() == "struct");
    CHECK(stall.find("name")->string() == "Tezga");
    CHECK(stall.find("access")->string() == "public");
    CHECK(stall.find("signature")->string() == "public struct Tezga");
    CHECK(stall.find("documentation")->string() == "A stall at the market.\nHolds its rent.");
    CHECK(stall.find("line")->integer() == 4);
    CHECK(contains(stall.find("file")->string(), "pijaca.yugo"));
    std::vector<std::string> members;
    for (const auto& member : stall.find("members")->items()) {
        members.push_back(member.find("name")->string());
    }
    CHECK(members == std::vector<std::string>{"kirija", "otvori", "zajedno"});
    CHECK(stall.find("members")->items()[2].find("access")->string() == "package");
    CHECK(declarations[1].find("members")->items().size() == 2);
    CHECK(declarations[1].find("members")->items()[0].find("kind")->string() == "case");
    CHECK(declarations[3].find("name")->string() == "cijena");
    CHECK(declarations[3].find("access")->string() == "package");
    CHECK(declarations[3].find("kind")->string() == "function");
    CHECK(declarations[4].find("kind")->string() == "global");
    CHECK(declarations[5].find("signature")->string() == "public let izmir: [[u8; 2]; 2]");
    project_test::write(root / "pokvareno.yugo", "public func pazar() -> Int { return nema }\n");
    auto broken = drive({"--emit-interface", (root / "pokvareno.yugo").string()});
    CHECK(broken.exit == 1);
    CHECK(broken.out.empty());
    auto refused =
        drive({"--emit-interface", "--interface-format=xml", (root / "pijaca.yugo").string()});
    CHECK(refused.exit == 1);
    CHECK(contains(refused.err, "E0001"));
}
