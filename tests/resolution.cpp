#include "project_support.h"
#include "yugo/project.h"
#include "yugo/sha256.h"
#include <atomic>
#include <map>

using namespace yugo;
using namespace yugo::project_test;

namespace {
class MemoryIndex final : public project::PackageIndex {
  public:
    explicit MemoryIndex(std::filesystem::path store) : store_(std::move(store)) {}
    void release(const std::string& url, const std::string& version, std::string dependencies = "",
                 std::string name = "") {
        auto commit = sha256_hex(url + version).substr(0, 40);
        if (name.empty()) {
            name = url.substr(url.rfind('/') + 1);
        }
        repositories_[url].push_back({*project::Version::parse(version), commit});
        manifests_[{url, commit}] =
            "[package]\nname = \"" + name + "\"\nversion = \"" + version + "\"\n" + dependencies;
        files_[{url, commit}] = {
            {"src/" + name + ".yugo", "public func version() -> Int { return " +
                                          std::to_string(repositories_[url].size()) + " }\n"}};
    }
    std::string commit_of(const std::string& url, const std::string& version) const {
        return sha256_hex(url + version).substr(0, 40);
    }
    std::optional<std::vector<Release>> releases(const std::string& url,
                                                 std::string& error) override {
        ++release_calls[url];
        auto found = repositories_.find(url);
        if (found == repositories_.end()) {
            error = "E0551: repository not found";
            return std::nullopt;
        }
        return found->second;
    }
    std::optional<std::string> commit(const std::string& url, const std::string& rev,
                                      std::string& error) override {
        for (const auto& release : repositories_[url]) {
            if (release.commit.starts_with(rev)) {
                return release.commit;
            }
        }
        error = "no commit starts with " + rev;
        return std::nullopt;
    }
    std::optional<std::string> manifest(const std::string& url, const std::string& commit,
                                        std::string& error) override {
        ++manifest_calls;
        auto found = manifests_.find({url, commit});
        if (found == manifests_.end()) {
            error = "no yugo.toml";
            return std::nullopt;
        }
        return found->second;
    }
    std::optional<Files> fetch(const std::string& url, const std::string& commit,
                               std::string& error) override {
        ++fetch_calls;
        auto root = store_ / sha256_hex(url + commit).substr(0, 16);
        write(root / "yugo.toml", manifests_.at({url, commit}));
        for (const auto& [path, text] : files_.at({url, commit})) {
            write(root / path, tampered_ ? text + "// changed\n" : text);
        }
        auto tree = project::tree_hash(root, error);
        if (!tree) {
            return std::nullopt;
        }
        return Files{root, *tree};
    }
    std::optional<Files> fetch_archive(const std::string&, const std::string&,
                                       std::string& error) override {
        error = "no archives here";
        return std::nullopt;
    }
    void retag(const std::string& url, const std::string& version) {
        for (auto& release : repositories_[url]) {
            if (release.version.text() == version) {
                release.commit = std::string(40, 'f');
                manifests_[{url, release.commit}] = manifests_.at({url, commit_of(url, version)});
            }
        }
    }
    void tamper() {
        tampered_ = true;
    }
    std::map<std::string, int> release_calls;
    int manifest_calls = 0;
    std::atomic<int> fetch_calls{0}; // fetch() runs on several threads.

  private:
    std::filesystem::path store_;
    std::map<std::string, std::vector<Release>> repositories_;
    std::map<std::pair<std::string, std::string>, std::string> manifests_;
    std::map<std::pair<std::string, std::string>, std::map<std::string, std::string>> files_;
    bool tampered_ = false;
};

struct Resolved {
    Sources sources;
    Diagnostics diagnostics{100};
    std::optional<project::Resolution> resolution;
    std::string text() const {
        return diagnostics.render_text(sources);
    }
    std::map<std::string, std::string> versions() const {
        std::map<std::string, std::string> result;
        for (size_t i = 1; i < resolution->graph.packages.size(); ++i) {
            const auto& package = resolution->graph.packages[i];
            result[package.key] = package.version.text();
        }
        return result;
    }
    std::string code() const {
        return diagnostics.all().empty() ? "" : diagnostics.all().front().code;
    }
};
struct Workspace {
    TempDirectory directory;
    MemoryIndex index{directory.path() / "store"};
    std::filesystem::path root = directory.path() / "ohrid";
    std::unique_ptr<Resolved> resolve(std::string dependencies,
                                      const std::optional<project::Lock>& lock = std::nullopt,
                                      project::ResolveOptions options = {}) {
        write(root / "yugo.toml", manifest("ohrid", dependencies));
        write(root / "src" / "main.yugo", "func main() {}\n");
        auto resolved = std::make_unique<Resolved>();
        auto parsed = project::read_manifest(root / "yugo.toml", project::ManifestRole::Root,
                                             resolved->sources, resolved->diagnostics);
        REQUIRE(parsed);
        std::string error;
        auto sources = project::list_sources(root, error);
        REQUIRE(sources);
        options.index = &index;
        resolved->resolution = project::resolve_packages(*parsed, *sources, lock, options,
                                                         resolved->sources, resolved->diagnostics);
        return resolved;
    }
};
const std::string a = "https://git.example/ana/a";
const std::string b = "https://git.example/ana/b";
const std::string c = "https://git.example/ana/c";
std::string git(const std::string& url, const std::string& version) {
    return "{ git = \"" + url + "\", version = \"" + version + "\" }";
}
}

TEST_CASE("minimal version selection takes the highest minimum asked for", "[packages]") {
    Workspace w;
    for (auto version : {"1.2.0", "1.3.0", "1.5.0", "1.6.0", "2.0.0"}) {
        w.index.release(a, version);
    }
    w.index.release(b, "1.0.0", "[dependencies]\nalpha = " + git(a, "1.5") + "\n");
    auto r = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\nb = " + git(b, "1") + "\n");
    INFO(r->text());
    REQUIRE(r->resolution);
    CHECK(r->versions() == std::map<std::string, std::string>{{"a", "1.5.0"}, {"b", "1.0.0"}});
    const auto& graph = r->resolution->graph;
    CHECK(graph.packages[2].dependencies.front().first == "alpha");
    CHECK(graph.packages[graph.packages[2].dependencies.front().second].version.text() == "1.5.0");
    const auto& locked = r->resolution->lock.packages;
    REQUIRE(locked.size() == 2);
    CHECK(locked[0].id == "a 1.5.0 git+" + a);
    CHECK(locked[0].commit == w.index.commit_of(a, "1.5.0"));
    CHECK(locked[0].tree.starts_with("yt1-sha256:"));
    auto again = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\nb = " + git(b, "1") + "\n");
    CHECK(again->resolution->lock.text() == r->resolution->lock.text());
}

TEST_CASE("requirements become the lowest release that satisfies them", "[packages]") {
    Workspace w;
    for (auto version : {"1.4.2", "1.4.5", "1.5.0-rc.1", "0.3.1", "0.3.4", "0.4.0"}) {
        w.index.release(a, version);
    }
    CHECK(w.resolve("[dependencies]\na = " + git(a, "1.4") + "\n")->versions().at("a") == "1.4.2");
    CHECK(w.resolve("[dependencies]\na = " + git(a, "1.4.3") + "\n")->versions().at("a") ==
          "1.4.5");
    CHECK(w.resolve("[dependencies]\na = " + git(a, "1.5.0-rc.1") + "\n")->versions().at("a") ==
          "1.5.0-rc.1");
    auto preview = w.resolve("[dependencies]\na = " + git(a, "1.4.6") + "\n");
    CHECK(preview->code() == "E0540");
    project::ResolveOptions pre;
    pre.prerelease = true;
    CHECK(w.resolve("[dependencies]\na = " + git(a, "1.4.6") + "\n", std::nullopt, pre)
              ->versions()
              .at("a") == "1.5.0-rc.1");
    w.index.release(b, "1.0.0", "[dependencies]\nold = " + git(a, "0.4") + "\n");
    auto split = w.resolve("[dependencies]\na = " + git(a, "0.3") + "\nb = " + git(b, "1") + "\n");
    INFO(split->text());
    REQUIRE(split->resolution);
    CHECK(split->versions() == std::map<std::string, std::string>{
                                   {"a@0-3", "0.3.1"}, {"a@0-4", "0.4.0"}, {"b", "1.0.0"}});
}

TEST_CASE("missing releases explain what exists", "[packages][diagnostics]") {
    Workspace w;
    w.index.release(a, "1.3.7");
    w.index.release(a, "2.0.0");
    auto newer = w.resolve("[dependencies]\na = " + git(a, "1.4") + "\n");
    REQUIRE_FALSE(newer->resolution);
    const auto& diagnostic = newer->diagnostics.all().front();
    CHECK(diagnostic.code == "E0540");
    CHECK(diagnostic.message == "no release of " + a + " satisfies \"1.4\"");
    CHECK(std::string(newer->sources.text(diagnostic.span)) == "\"1.4\"");
    CHECK(diagnostic.notes == std::vector<std::string>{"the newest release on line 1 is 1.3.7"});
    auto other = w.resolve("[dependencies]\na = " + git(a, "3") + "\n");
    CHECK(other->diagnostics.all().front().notes ==
          std::vector<std::string>{"it has releases on other lines: 1.3.7, 2.0.0"});
    auto absent = w.resolve("[dependencies]\nz = " + git("https://git.example/none/z", "1") + "\n");
    CHECK(absent->code() == "E0551");
    CHECK(absent->diagnostics.all().front().message.find("repository not found") !=
          std::string::npos);
}

TEST_CASE("constraints raise reached lines and replacements use local packages", "[packages]") {
    Workspace w;
    for (auto version : {"1.2.0", "1.6.0", "1.7.0"}) {
        w.index.release(a, version);
    }
    w.index.release(b, "1.0.0");
    auto raised = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\n[constraints]\n\"" + a +
                            ".git\" = \"1.6\"\n\"" + b + "\" = \"1\"\n");
    INFO(raised->text());
    REQUIRE(raised->resolution);
    CHECK(raised->versions() == std::map<std::string, std::string>{{"a", "1.6.0"}});
    CHECK(w.index.release_calls.count(b) == 0);

    write(w.directory.path() / "fork" / "yugo.toml", manifest("a", "", "1.9.0"));
    write(w.directory.path() / "fork" / "src" / "a.yugo", "\n");
    auto replaced = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\n[replace]\n\"" + a +
                              "\" = { path = \"../fork\" }\n");
    INFO(replaced->text());
    REQUIRE(replaced->resolution);
    CHECK(replaced->versions() == std::map<std::string, std::string>{{"a", "1.9.0"}});
    CHECK(replaced->resolution->lock.packages.front().source == "path+../fork");
}

TEST_CASE("revisions pin commits for the root package only", "[packages][diagnostics]") {
    Workspace w;
    w.index.release(a, "1.2.0");
    w.index.release(a, "1.3.0");
    auto commit = w.index.commit_of(a, "1.3.0");
    auto pinned = w.resolve("[dependencies]\na = { git = \"" + a + "\", rev = \"" +
                            commit.substr(0, 10) + "\" }\n");
    INFO(pinned->text());
    REQUIRE(pinned->resolution);
    const auto& package = pinned->resolution->lock.packages.front();
    CHECK(package.version.text() == "1.3.0");
    CHECK(package.commit == commit);
    CHECK(package.source == "git+" + a + "#" + commit);
    w.index.release(b, "1.0.0",
                    "[dependencies]\nalpha = { git = \"" + a + "\", rev = \"" + commit + "\" }\n");
    auto nested = w.resolve("[dependencies]\nb = " + git(b, "1") + "\n");
    CHECK(nested->code() == "E0541");
    w.index.release(c, "1.0.0", "[dependencies]\nlocal = { path = \"../x\" }\n");
    CHECK(w.resolve("[dependencies]\nc = " + git(c, "1") + "\n")->code() == "E0542");
    Workspace published;
    published.index.release(
        c, "1.0.0", "[dependencies]\nmine = " + git("file:///home/ayse/secret", "1") + "\n");
    auto reach = published.resolve("[dependencies]\nc = " + git(c, "1") + "\n");
    CHECK(reach->code() == "E0542");
    CHECK(reach->diagnostics.all().front().message ==
          "'c' is not a local package, so it cannot depend on a local repository");
}

TEST_CASE("the lock's selections are kept until they no longer satisfy", "[packages]") {
    Workspace w;
    for (auto version : {"1.2.0", "1.5.0", "1.6.0"}) {
        w.index.release(a, version);
    }
    w.index.release(b, "1.0.0", "[dependencies]\nalpha = " + git(a, "1.6") + "\n");
    auto first = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\nb = " + git(b, "1") + "\n");
    REQUIRE(first->resolution);
    CHECK(first->versions().at("a") == "1.6.0");
    auto lock = first->resolution->lock;
    w.index.release_calls.clear();
    auto kept = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\n", lock);
    REQUIRE(kept->resolution);
    CHECK(kept->versions().at("a") == "1.6.0");
    CHECK(w.index.release_calls.empty());
    project::ResolveOptions fresh;
    fresh.ignore_lock = true;
    CHECK(
        w.resolve("[dependencies]\na = " + git(a, "1.2") + "\n", lock, fresh)->versions().at("a") ==
        "1.2.0");
    w.index.release(a, "1.8.0");
    CHECK(w.resolve("[dependencies]\na = " + git(a, "1.7") + "\n", lock)->versions().at("a") ==
          "1.8.0");
}

TEST_CASE("moved tags and changed files are refused", "[packages][diagnostics]") {
    Workspace w;
    w.index.release(a, "1.2.0");
    w.index.release(a, "1.3.0");
    auto first = w.resolve("[dependencies]\na = " + git(a, "1.2") + "\n");
    REQUIRE(first->resolution);
    auto lock = first->resolution->lock;
    w.index.retag(a, "1.2.0");
    CHECK(w.resolve("[dependencies]\na = " + git(a, "1.2") + "\n", lock)->resolution);
    auto moved = w.resolve("[dependencies]\na = " + git(a, "1.3") + "\n", lock);
    CHECK(moved->code() == "E0552");
    CHECK(moved->diagnostics.all().front().message ==
          "the release tag v1.2.0 of " + a +
              " now names a different commit than yugo.lock records");

    Workspace changed;
    changed.index.release(a, "1.2.0");
    auto locked = changed.resolve("[dependencies]\na = " + git(a, "1.2") + "\n");
    REQUIRE(locked->resolution);
    changed.index.tamper();
    auto tampered =
        changed.resolve("[dependencies]\na = " + git(a, "1.2") + "\n", locked->resolution->lock);
    CHECK(tampered->code() == "E0557");
}

TEST_CASE("resolution is bounded and dependency manifests keep their ranges",
          "[packages][diagnostics]") {
    Workspace w;
    for (int i = 0; i < 20; ++i) {
        auto url = "https://git.example/chain/p" + std::to_string(i);
        auto next = "https://git.example/chain/p" + std::to_string(i + 1);
        w.index.release(url, "1.0.0",
                        i < 19 ? "[dependencies]\nnext = " + git(next, "1") + "\n" : "");
    }
    project::ResolveOptions small;
    small.max_visits = 10;
    auto bounded =
        w.resolve("[dependencies]\np0 = " + git("https://git.example/chain/p0", "1") + "\n",
                  std::nullopt, small);
    CHECK(bounded->code() == "E0543");
    auto whole =
        w.resolve("[dependencies]\np0 = " + git("https://git.example/chain/p0", "1") + "\n");
    REQUIRE(whole->resolution);
    CHECK(whole->resolution->graph.packages.size() == 21);

    w.index.release(c, "1.0.0",
                    "[dependencies]\nbad = { git = \"http://x.example/y\", version = \"1\" }\n");
    auto broken = w.resolve("[dependencies]\nc = " + git(c, "1") + "\n");
    REQUIRE_FALSE(broken->resolution);
    const auto& diagnostic = broken->diagnostics.all().front();
    CHECK(diagnostic.code == "E0514");
    CHECK(broken->sources.file(diagnostic.span.file).name == c + " v1.0.0/yugo.toml");
}
