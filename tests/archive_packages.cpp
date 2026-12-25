#include "project_support.h"
#include "yugo/project.h"
#include "yugo/sha256.h"
#include <sys/stat.h>

using namespace yugo;
using namespace yugo::project_test;

namespace {
std::string member(const std::string& name, const std::string& contents, char type = '0',
                   unsigned mode = 0644, const std::string& prefix = "") {
    std::string header(512, '\0');
    auto put = [&](size_t offset, const std::string& text) {
        std::copy(text.begin(), text.end(), header.begin() + long(offset));
    };
    auto octal = [](uint64_t value, size_t width) {
        std::string text(width - 1, '0');
        for (size_t i = width - 1; i-- > 0 && value;) {
            text[i] = char('0' + (value & 7));
            value >>= 3;
        }
        return text;
    };
    put(0, name.substr(0, 100));
    put(100, octal(mode, 8));
    put(108, octal(0, 8));
    put(116, octal(0, 8));
    put(124, octal(contents.size(), 12));
    put(136, octal(0, 12));
    header[156] = type;
    put(257, "ustar");
    put(263, "00");
    put(345, prefix);
    std::fill(header.begin() + 148, header.begin() + 156, ' ');
    unsigned sum = 0;
    for (unsigned char c : header) {
        sum += c;
    }
    put(148, octal(sum, 7) + std::string(1, '\0'));
    auto padded = contents;
    padded.resize((contents.size() + 511) / 512 * 512, '\0');
    return header + padded;
}
std::string pax(const std::string& key, const std::string& value) {
    auto body = " " + key + "=" + value + "\n";
    auto length = body.size() + 1;
    while (std::to_string(length).size() + body.size() != length) {
        ++length;
    }
    return member("PaxHeader", std::to_string(length) + body, 'x');
}
std::string archive(const std::vector<std::string>& members) {
    std::string result;
    for (const auto& item : members) {
        result += item;
    }
    return result + std::string(1024, '\0');
}
std::string package_archive(const std::string& year) {
    return archive({member("baklava-0.3.1/", "", '5', 0755),
                    member("baklava-0.3.1/yugo.toml", manifest("baklava", "", "0.3.1")),
                    member("baklava-0.3.1/src/baklava.yugo",
                           "public func year() -> Int { return " + year + " }\n")});
}
std::string tar_error(const std::string& image) {
    std::string error;
    return project::read_tar(image, error) ? "" : error;
}
}

TEST_CASE("the tar reader accepts files and directories with long names", "[packages]") {
    std::string long_directory(120, 'k');
    auto image = archive(
        {member("kotor-1.0.0/", "", '5', 0755), member("kotor-1.0.0/yugo.toml", "[package]\n"),
         member("kotor-1.0.0/bin/run.sh", "#!/bin/sh\n", '0', 0755),
         member("kotor.yugo", "x\n", '0', 0644, "kotor-1.0.0/src"),
         pax("path", "kotor-1.0.0/" + long_directory + "/deep.yugo"), member("ignored", "y\n"),
         member("././@LongLink", "kotor-1.0.0/gnu/" + long_directory + "\0", 'L'),
         member("ignored-too", "z\n"), member("kotor-1.0.0/data", std::string(1000, 'd'))});
    std::string error;
    auto files = project::read_tar(image, error);
    INFO(error);
    REQUIRE(files);
    std::vector<std::string> paths;
    for (const auto& file : *files) {
        paths.push_back(file.path);
    }
    CHECK(paths == std::vector<std::string>{"yugo.toml", "bin/run.sh", "src/kotor.yugo",
                                            long_directory + "/deep.yugo", "gnu/" + long_directory,
                                            "data"});
    CHECK(files->at(1).executable);
    CHECK_FALSE(files->at(0).executable);
    CHECK(files->at(3).contents == "y\n");
    CHECK(files->at(5).contents.size() == 1000);
    auto flat =
        project::read_tar(archive({member("yugo.toml", "a"), member("src/a.yugo", "b")}), error);
    REQUIRE(flat);
    CHECK(flat->at(1).path == "src/a.yugo");
}

TEST_CASE("the tar reader refuses unsafe archives", "[packages][diagnostics]") {
    auto code = [](const std::string& image) { return tar_error(image).substr(0, 5); };
    CHECK(code(archive({member("../escape", "x")})) == "E0555");
    CHECK(tar_error(archive({member("../escape", "x")})).find("unsafe path '../escape'") !=
          std::string::npos);
    CHECK(code(archive({member("/etc/passwd", "x")})) == "E0555");
    CHECK(code(archive({member("a/./b", "x")})) == "E0555");
    CHECK(code(archive({member("a\\b", "x")})) == "E0555");
    CHECK(tar_error(archive({member("link", "", '2')})).find("contains a link") !=
          std::string::npos);
    CHECK(code(archive({member("hard", "", '1')})) == "E0555");
    CHECK(tar_error(archive({member("device", "", '3')})).find("special file") !=
          std::string::npos);
    CHECK(code(archive({member("fifo", "", '6')})) == "E0555");
    CHECK(tar_error(archive({member("a.yugo", "1"), member("A.yugo", "2")}))
              .find("differ only in case") != std::string::npos);
    CHECK(code(archive({member("a", "1"), member("a/b", "2")})) == "E0555");
    CHECK(code(archive({member("pax", "", '0'), pax("path", "../x"), member("y", "z")})) ==
          "E0555");
    auto corrupt = archive({member("a", "x")});
    corrupt[0] = 'b';
    CHECK(tar_error(corrupt).find("bad header checksum") != std::string::npos);
    CHECK(code(member("a", std::string(600, 'x')).substr(0, 700)) == "E0555");
    auto large = member("large", "");
    std::string size = "00104000000";
    std::copy(size.begin(), size.end(), large.begin() + 124);
    std::fill(large.begin() + 148, large.begin() + 156, ' ');
    unsigned sum = 0;
    for (size_t i = 0; i < 512; ++i) {
        sum += static_cast<unsigned char>(large[i]);
    }
    char checksum[8];
    std::snprintf(checksum, sizeof checksum, "%06o", sum);
    std::copy(checksum, checksum + 7, large.begin() + 148);
    CHECK(code(large + std::string(1024, '\0')) == "E0556");
    std::vector<std::string> many;
    for (int i = 0; i < 10001; ++i) {
        many.push_back(member("f" + std::to_string(i), ""));
    }
    CHECK(tar_error(archive(many)).find("more than 10000 files") != std::string::npos);
}

TEST_CASE("archive dependencies are downloaded, verified and cached", "[packages]") {
    TempDirectory sarajevo;
    auto fixtures = sarajevo.path() / "fixtures";
    auto cache = sarajevo.path() / "cache";
    auto app = sarajevo.path() / "app";
    auto curl = sarajevo.path() / "curl";
    write(curl, "#!/bin/sh\nout=\"\"; url=\"\"; proto=\"\"\n"
                "while [ $# -gt 0 ]; do case \"$1\" in --output) out=\"$2\"; shift;; --url) "
                "url=\"$2\"; shift;; --proto) proto=\"$2\"; shift;; esac; shift; done\n"
                "[ \"$proto\" = \"=https\" ] || { echo 'not https-only' >&2; exit 99; }\n"
                "name=$(basename \"$url\")\n"
                "[ -f \"" +
                    fixtures.string() +
                    "/$name\" ] || { echo \"curl: (22) The requested URL returned error: 404\" "
                    ">&2; exit 22; }\n"
                    "cp \"" +
                    fixtures.string() + "/$name\" \"$out\"\n");
    chmod(curl.c_str(), 0755);
    write(fixtures / "baklava-0.3.1.tar", package_archive("67"));
    auto gzip =
        run_process({"/usr/bin/env", "gzip", "-c", (fixtures / "baklava-0.3.1.tar").string()}, 30);
    REQUIRE(gzip.ok());
    write(fixtures / "baklava-0.3.1.tar.gz", gzip.out);
    EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()}, {"YUGO_CURL", curl.string()}};
    auto use = [&](const std::string& file, const std::string& sha256) {
        write(app / "yugo.toml",
              manifest("app", "[dependencies]\nbaklava = { url = \"https://cdn.example/" + file +
                                  "\", sha256 = \"" + sha256 + "\" }\n"));
        write(app / "src" / "main.yugo",
              "import baklava\nfunc main() -> Int { return baklava.year() }\n");
    };
    auto digest = [&](const std::string& file) { return sha256_hex(read(fixtures / file)); };

    use("baklava-0.3.1.tar.gz", digest("baklava-0.3.1.tar.gz"));
    auto run = yugoc(app, {"run", "--interpret"}, 240, environment);
    CHECK(run.exit_code == 67);
    auto lock = read(app / "yugo.lock");
    CHECK(lock.find("source = \"archive+https://cdn.example/baklava-0.3.1.tar.gz\"") !=
          std::string::npos);
    CHECK(lock.find("sha256 = \"" + digest("baklava-0.3.1.tar.gz") + "\"") != std::string::npos);
    std::filesystem::remove(fixtures / "baklava-0.3.1.tar.gz");
    CHECK(yugoc(app, {"run", "--interpret", "--frozen"}, 240, environment).exit_code == 67);

    auto ohrid = read(app / "yugo.toml");
    ohrid.insert(ohrid.rfind('}'), ", patches = [\"edirne.patch\"]");
    write(app / "yugo.toml", ohrid);
    write(app / "edirne.patch", "--- a/src/baklava.yugo\n+++ b/src/baklava.yugo\n"
                                "@@ -1 +1 @@\n-public func year() -> Int { return 67 }\n"
                                "+public func year() -> Int { return 68 }\n");
    CHECK(yugoc(app, {"run", "--interpret", "--offline"}, 240, environment).exit_code == 68);

    use("baklava-0.3.1.tar", digest("baklava-0.3.1.tar"));
    CHECK(yugoc(app, {"run", "--interpret"}, 240, environment).exit_code == 67);
    auto offline_miss = [&] {
        use("baklava-0.3.1.tar", std::string(64, 'a'));
        return yugoc(app, {"check", "--offline"}, 240, environment);
    }();
    CHECK(offline_miss.err.find("error[E0554]") != std::string::npos);
    auto mismatch = yugoc(app, {"check"}, 240, environment);
    CHECK(mismatch.exit_code == 1);
    CHECK(mismatch.err.find("error[E0553]: cannot fetch https://cdn.example/baklava-0.3.1.tar: "
                            "the archive's SHA-256 is " +
                            digest("baklava-0.3.1.tar")) != std::string::npos);
    use("missing.tar", std::string(64, 'b'));
    CHECK(yugoc(app, {"check"}, 240, environment).err.find("error[E0551]") != std::string::npos);

    write(fixtures / "evil.tar",
          archive({member("yugo.toml", manifest("evil")), member("src/../../outside.yugo", "x")}));
    use("evil.tar", digest("evil.tar"));
    auto evil = yugoc(app, {"check"}, 240, environment);
    CHECK(evil.err.find("error[E0555]: cannot fetch https://cdn.example/evil.tar: "
                        "https://cdn.example/evil.tar: the archive contains an unsafe path") !=
          std::string::npos);
    CHECK_FALSE(std::filesystem::exists(sarajevo.path() / "outside.yugo"));

    write(
        fixtures / "local.tar",
        archive({member("yugo.toml", manifest("local", "[dependencies]\nx = { path = \"..\" }\n")),
                 member("src/local.yugo", "\n")}));
    use("local.tar", digest("local.tar"));
    CHECK(yugoc(app, {"check"}, 240, environment).err.find("error[E0542]") != std::string::npos);
}
