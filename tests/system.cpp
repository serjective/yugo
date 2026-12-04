#include "yugo/system.h"
#include "../runtime/platform.h"
#include "yugo/driver.h"
#include "yugo/support.h"
#include "yugo/system_host.h"
#include "yugo/system_options.h"
#include <array>
#include <bit>
#include <catch2/catch_test_macros.hpp>
#include <cerrno>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <set>
#include <sstream>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>

TEST_CASE("metadata locks pinned entries and cookies preserve open object identity",
          "[system][files][systems-stdlib][recording]") {
    auto ohrid = [](yugo::mir::SystemHost& host, std::string_view root) {
        auto directory = host.directory_open(-1, root);
        REQUIRE(directory >= 0);
        auto first = host.open_at(directory, "vardar", 2, 2, 4 | 8, 0600);
        REQUIRE(first >= 0);
        auto second = host.open_at(directory, "vardar", 2, 0, 0, 0600);
        REQUIRE(second >= 0);
        std::array<uint8_t, 67> bytes{};
        CHECK(host.write(first, bytes) == 67);
        CHECK(host.file_permissions(first, 0640) == 0);
        CHECK(host.file_times(first, 67, 0, 134, 0) == 0);
        YugoFileMetadata before{}, after{};
        REQUIRE(host.file_metadata(first, before) == 0);
        CHECK(before.size == 67);
        CHECK(before.permissions == 0640);
        CHECK(before.modified_seconds == 134);
        CHECK(before.accessed_seconds == 67);
        CHECK(before.links == 1);
        REQUIRE(host.file_lock(first, 1, 0) == 0);
        REQUIRE(host.file_lock(second, 1, 0) == 0);
        CHECK(host.error_kind(host.file_lock(first, 2, 0)) == 7);
        CHECK(host.file_lock(second, 0, 0) == 0);
        REQUIRE(host.file_lock(first, 2, 0) == 0);
        auto duplicate = host.descriptor_duplicate(first);
        REQUIRE(duplicate >= 0);
        CHECK(host.seek(duplicate, 0, 0) == 0);
        CHECK(host.read(first, std::span(bytes).first(1)) == 1);
        CHECK(host.seek(duplicate, 0, 1) == 1);
        CHECK(host.close(first) == 0);
        CHECK(host.error_kind(host.file_lock(second, 2, 0)) == 7);
        CHECK(host.close(duplicate) == 0);
        CHECK(host.file_lock(second, 2, 0) == 0);
        REQUIRE(host.symlink("vardar", directory, "edirne") == 0);
        CHECK(host.error_kind(
                  static_cast<int32_t>(-host.open_at(directory, "edirne", 0, 0, 8, 0))) == 24);
        CHECK(host.error_kind(
                  static_cast<int32_t>(-host.open_at(directory, "edirne/", 0, 0, 8, 0))) == 4);
        auto pinned = host.entry_open(directory, "edirne", false);
        REQUIRE(pinned >= 0);
        REQUIRE(host.file_metadata(pinned, before) == 0);
        CHECK(before.kind == 3);
        REQUIRE(host.rename(directory, "edirne", directory, "bursa") == 0);
        REQUIRE(host.file_metadata(pinned, after) == 0);
        CHECK(after.inode == before.inode);
        CHECK(after.device == before.device);
        CHECK(host.entry_times(pinned, 67, 0, 134, 0) == 0);
        REQUIRE(host.file_metadata(pinned, after) == 0);
        CHECK(after.modified_seconds == 134);
        auto entries = host.directory_entries(directory);
        REQUIRE(entries >= 0);
        uint64_t cookie = 0;
        REQUIRE(host.directory_position(entries, cookie) == 0);
        YugoDirectoryEntry a{}, b{};
        REQUIRE(host.directory_next(entries, a) == 1);
        REQUIRE(host.directory_seek(entries, cookie) == 0);
        REQUIRE(host.directory_next(entries, b) == 1);
        CHECK(a.count == b.count);
        CHECK(std::memcmp(a.name, b.name, static_cast<size_t>(a.count)) == 0);
        CHECK(host.directory_close(entries) == 0);
        YugoFilesystemInfo filesystem{};
        REQUIRE(host.filesystem_info(directory, filesystem) == 0);
        CHECK(filesystem.block_size > 0);
        CHECK(filesystem.blocks_available <= filesystem.blocks);
        CHECK(host.sync(directory) == 0);
        CHECK(host.remove(directory, "bursa", 0) == 0);
        CHECK(host.close(pinned) == 0);
        REQUIRE(host.file_metadata(second, before) == 0);
        CHECK(host.remove(directory, "vardar", 0) == 0);
        REQUIRE(host.file_metadata(second, after) == 0);
        CHECK(after.inode == before.inode);
        CHECK(after.links == 0);
        auto replacement = host.open_at(directory, "vardar", 2, 2, 0, 0600);
        REQUIRE(replacement >= 0);
        REQUIRE(host.file_metadata(replacement, after) == 0);
        CHECK(after.inode != before.inode);
        CHECK(host.close(replacement) == 0);
        CHECK(host.close(second) == 0);
        CHECK(host.remove(directory, "vardar", 0) == 0);
        CHECK(host.close(directory) == 0);
    };
    yugo::TempDirectory edirne;
    auto native = yugo::mir::native_host({});
    yugo::mir::VirtualSystem virtual_host({});
    for (auto host : {native.get(), static_cast<yugo::mir::SystemHost*>(&virtual_host)}) {
        auto root = host == native.get() ? edirne.path().string() : "/";
        yugo::mir::Recording recording;
        auto recorder = yugo::mir::recording_host(*host, recording);
        ohrid(*recorder, root);
        yugo::mir::ReplaySystem replay(recording);
        ohrid(replay, root);
        CHECK(replay.divergence(true).empty());
    }
}

TEST_CASE("native interpreter hosts release their resources without closing reused descriptors",
          "[system][files][ownership]") {
    yugo::TempDirectory belgrade;
    auto name = (belgrade.path() / "ankara").string();
    auto izmir = yugo::mir::native_host({});
    auto first = izmir->open_options(name, 2, 2, 0, 0600);
    REQUIRE(first >= 0);
    auto directory = izmir->directory_open(-1, belgrade.path().string());
    REQUIRE(directory >= 0);
    REQUIRE(izmir->close(first) == 0);
    auto unrelated = _yugo_sys_open(name.c_str(), 0);
    REQUIRE(unrelated >= 0);
    auto last = izmir->open(name, 0);
    REQUIRE(last >= 0);
    izmir.reset();
    CHECK(fcntl(static_cast<int>(directory), F_GETFD) == -1);
    CHECK(errno == EBADF);
    CHECK(fcntl(static_cast<int>(last), F_GETFD) == -1);
    CHECK(errno == EBADF);
    CHECK(fcntl(static_cast<int>(unrelated), F_GETFD) >= 0);
    CHECK(_yugo_sys_close(unrelated) == 0);
}

TEST_CASE("directory operations preserve identity and independent cursors across hosts",
          "[system][files][directories][recording]") {
    auto belgrade = [](yugo::mir::SystemHost& ankara, std::string_view root) {
        auto nis = ankara.directory_open(-1, root);
        REQUIRE(nis >= 0);
        REQUIRE(ankara.mkdir(nis, "edirne", 0700) == 0);
        auto kotor = ankara.directory_open(nis, "edirne");
        REQUIRE(kotor >= 0);
        auto mostar = ankara.open_at(kotor, "morava", 2, 2, 0, 0600);
        REQUIRE(mostar >= 0);
        std::array<uint8_t, 2> drina{54, 55};
        CHECK(ankara.write(mostar, drina) == 2);
        REQUIRE(ankara.rename(kotor, "morava", kotor, "drina") == 0);
        YugoPathInfo sava{};
        CHECK(ankara.error_kind(ankara.path_info(kotor, "morava", 0, sava)) == 2);
        REQUIRE(ankara.path_info(kotor, "drina", 0, sava) == 0);
        CHECK(sava.size == 2);
        CHECK(sava.kind == 1);
        CHECK(ankara.chmod(kotor, "drina", 0640) == 0);
        REQUIRE(ankara.path_info(kotor, "drina", 0, sava) == 0);
        CHECK(sava.permissions == 0640);
        REQUIRE(ankara.symlink("drina", kotor, "vrbas") == 0);
        REQUIRE(ankara.path_info(kotor, "vrbas", 0, sava) == 0);
        CHECK(sava.kind == 3);
        REQUIRE(ankara.path_info(kotor, "vrbas", 1, sava) == 0);
        CHECK(sava.kind == 1);
        std::array<uint8_t, 67> bosna{};
        CHECK(ankara.readlink(kotor, "vrbas", bosna) == 5);
        CHECK(std::string(bosna.begin(), bosna.begin() + 5) == "drina");
        REQUIRE(ankara.symlink("missing", nis, "dunav") == 0);
        YugoFileMetadata vrbas{}, dunav{};
        REQUIRE(ankara.entry_metadata(kotor, "vrbas", vrbas) == 0);
        REQUIRE(ankara.entry_metadata(nis, "dunav", dunav) == 0);
        CHECK(dunav.kind == YUGO_FILE_SYMLINK);
        REQUIRE(ankara.rename_exclusive(kotor, "vrbas", nis, "dunav") == EEXIST);
        YugoFileMetadata preserved{};
        REQUIRE(ankara.entry_metadata(nis, "dunav", preserved) == 0);
        CHECK(preserved.inode == dunav.inode);
        REQUIRE(ankara.rename_exclusive(kotor, "vrbas", nis, "una") == 0);
        CHECK(ankara.entry_metadata(kotor, "vrbas", preserved) == ENOENT);
        REQUIRE(ankara.entry_metadata(nis, "una", preserved) == 0);
        CHECK(preserved.inode == vrbas.inode);
        REQUIRE(ankara.rename(nis, "una", kotor, "vrbas") == 0);
        CHECK(ankara.remove(nis, "dunav", 0) == 0);
        auto una = ankara.directory_entries(kotor);
        auto timok = ankara.directory_entries(kotor);
        REQUIRE(una >= 0);
        REQUIRE(timok >= 0);
        CHECK(ankara.close(kotor) == 0);
        for (auto cursor : {una, timok}) {
            std::set<std::string> skopje;
            for (;;) {
                YugoDirectoryEntry plovdiv{};
                auto code = ankara.directory_next(cursor, plovdiv);
                REQUIRE(code >= 0);
                if (!code) {
                    break;
                }
                REQUIRE(plovdiv.count > 0);
                REQUIRE(plovdiv.count < 256);
                skopje.emplace(reinterpret_cast<char*>(plovdiv.name), plovdiv.count);
            }
            CHECK(skopje == std::set<std::string>{"drina", "vrbas"});
            CHECK(ankara.directory_close(cursor) == 0);
        }
        kotor = ankara.directory_open(nis, "edirne");
        REQUIRE(kotor >= 0);
        CHECK(ankara.remove(kotor, "drina", 0) == 0);
        CHECK(ankara.read_at(mostar, bosna, 0) == 2);
        CHECK(bosna[0] == 54);
        CHECK(bosna[1] == 55);
        CHECK(ankara.error_kind(ankara.path_info(kotor, "vrbas", 1, sava)) == 2);
        CHECK(ankara.path_info(kotor, "vrbas", 0, sava) == 0);
        CHECK(ankara.remove(kotor, "vrbas", 0) == 0);
        CHECK(ankara.mkdir(kotor, "sofia", 0700) == 0);
        CHECK(ankara.symlink("sofia", kotor, "tirana") == 0);
        CHECK(ankara.remove(kotor, "tirana/", 1) != 0);
        CHECK(ankara.path_info(kotor, "sofia", 0, sava) == 0);
        CHECK(ankara.remove(kotor, "tirana", 0) == 0);
        CHECK(ankara.remove(kotor, "sofia", 1) == 0);
        CHECK(ankara.close(mostar) == 0);
        CHECK(ankara.close(kotor) == 0);
        CHECK(ankara.remove(nis, "edirne", 1) == 0);
        CHECK(ankara.close(nis) == 0);
    };
    yugo::TempDirectory sarajevo;
    auto native = yugo::mir::native_host({});
    yugo::mir::VirtualSystem virtual_host({});
    for (auto host : {native.get(), static_cast<yugo::mir::SystemHost*>(&virtual_host)}) {
        auto root = host == native.get() ? sarajevo.path().string() : "/";
        yugo::mir::Recording recording;
        auto recorder = yugo::mir::recording_host(*host, recording);
        belgrade(*recorder, root);
        std::string error;
        auto parsed = yugo::mir::Recording::parse(recording.serialize(), error);
        REQUIRE(parsed);
        yugo::mir::ReplaySystem replay(*parsed);
        belgrade(replay, root);
        CHECK(replay.divergence(true).empty());
    }
}

TEST_CASE("file metadata distinguishes Unix socket entries from FIFOs and symbolic links",
          "[system][files][directories][recording]") {
    yugo::TempDirectory edirne("/tmp", "yg-");
    auto socket_path = (edirne.path() / "prilep").string();
    sockaddr_un address{};
    address.sun_family = AF_UNIX;
    REQUIRE(socket_path.size() < sizeof address.sun_path);
    std::memcpy(address.sun_path, socket_path.c_str(), socket_path.size() + 1);
    auto prilep = ::socket(AF_UNIX, SOCK_STREAM, 0);
    REQUIRE(prilep >= 0);
    auto bound = ::bind(prilep, reinterpret_cast<sockaddr*>(&address), sizeof address);
    CHECK(::close(prilep) == 0);
    REQUIRE(bound == 0);
    REQUIRE(::mkfifo((edirne.path() / "bitola").c_str(), 0600) == 0);
    REQUIRE(::symlink("prilep", (edirne.path() / "ohrid").c_str()) == 0);
    auto directory = _yugo_sys_directory_open(-1, edirne.path().c_str());
    REQUIRE(directory >= 0);
    YugoPathInfo path_info{};
    REQUIRE(_yugo_sys_path_info(directory, "prilep", 0, &path_info) == 0);
    CHECK(path_info.kind == YUGO_FILE_SOCKET);
    YugoFileMetadata metadata{};
    REQUIRE(_yugo_sys_entry_metadata(directory, "prilep", &metadata) == 0);
    CHECK(metadata.kind == YUGO_FILE_SOCKET);
    REQUIRE(_yugo_sys_close(directory) == 0);

    auto inspect = [&](yugo::mir::SystemHost& host) {
        auto root = host.directory_open(-1, edirne.path().string());
        REQUIRE(root >= 0);
        for (auto [name, kind] : {std::pair{"prilep", YUGO_FILE_SOCKET},
                                 {"bitola", YUGO_FILE_OTHER}, {"ohrid", YUGO_FILE_SYMLINK}}) {
            CAPTURE(name);
            YugoFileMetadata entry{};
            REQUIRE(host.entry_metadata(root, name, entry) == 0);
            CHECK(entry.kind == kind);
            YugoPathInfo info{};
            REQUIRE(host.path_info(root, name, 0, info) == 0);
            CHECK(info.kind == kind);
        }
        CHECK(host.close(root) == 0);
    };
    auto native = yugo::mir::native_host({});
    yugo::mir::Recording recording;
    auto recorder = yugo::mir::recording_host(*native, recording);
    inspect(*recorder);
    yugo::mir::ReplaySystem replay(recording);
    inspect(replay);
    CHECK(replay.divergence(true).empty());
}

TEST_CASE("virtual filesystem bounds traversal and retains detached directory identity",
          "[system][files][directories][virtual]") {
    yugo::mir::VirtualSystem belgrade({});
    CHECK(belgrade.mkdir(-1, "/ankara", 0700) == 0);
    CHECK(belgrade.mkdir(-1, "/ankara/izmir", 0700) == 0);
    CHECK(belgrade.chdir("/ankara/izmir") == 0);
    CHECK(belgrade.rename(-1, "/ankara", -1, "/edirne") == 0);
    std::array<uint8_t, 67> nis{};
    CHECK(belgrade.cwd(nis) == 13);
    CHECK(std::string(reinterpret_cast<char*>(nis.data())) == "/edirne/izmir");
    CHECK(belgrade.rename(-1, ".", -1, "../sofia") == 22);
    CHECK(belgrade.remove(-1, "./", 1) == 22);
    CHECK(belgrade.rename(-1, "/edirne", -1, "/edirne/izmir/tirana") == 22);
    CHECK(belgrade.symlink("sava", -1, "sava") == 0);
    CHECK(belgrade.open_options("sava", 0, 0, 0, 0600) == -40);
    CHECK(belgrade.remove(-1, "sava", 0) == 0);
    CHECK(belgrade.symlink("absent/", -1, "drina") == 0);
    CHECK(belgrade.open_options("drina", 1, 1, 0, 0600) == -2);
    CHECK(belgrade.remove(-1, "drina", 0) == 0);
    CHECK(belgrade.remove(-1, "/edirne/izmir", 1) == 0);
    CHECK(belgrade.cwd(nis) == -2);
    CHECK(belgrade.open_options("ohrid", 1, 2, 0, 0600) < 0);
    CHECK(belgrade.chdir("/") == 0);
    CHECK(belgrade.mkdir(-1, "blocked", 0) == 0);
    CHECK(belgrade.open_options("blocked/nis", 1, 2, 0, 0600) == -13);
    CHECK(belgrade.open_options(std::string(4096, 's'), 1, 2, 0, 0600) == -36);
}

TEST_CASE("open options and positional IO preserve data and offsets", "[system][files][runtime]") {
    yugo::TempDirectory belgrade;
    auto ankara = (belgrade.path() / "izmir.bin").string();
    CHECK(_yugo_sys_open_options(ankara.c_str(), 2, 0, 0, 0600) == -ENOENT);
    auto nis = _yugo_sys_open_options(ankara.c_str(), 2, 2, 0, 0600);
    REQUIRE(nis >= 0);
    CHECK(_yugo_sys_write(nis, "sarajevo", 8) == 8);
    CHECK(_yugo_sys_seek(nis, 3, 0) == 3);
    CHECK(_yugo_sys_write_at(nis, "67", 2, 1) == 2);
    CHECK(_yugo_sys_seek(nis, 0, 1) == 3);
    std::array<char, 8> kotor{};
    CHECK(_yugo_sys_read_at(nis, kotor.data(), 8, 0) == 8);
    CHECK(std::string(kotor.data(), 8) == "s67ajevo");
    CHECK(_yugo_sys_seek(nis, 0, 1) == 3);
    CHECK(_yugo_sys_resize(nis, 2) == 0);
    CHECK(_yugo_sys_resize(nis, 5) == 0);
    CHECK(_yugo_sys_read_at(nis, kotor.data(), 8, 0) == 5);
    CHECK(std::string(kotor.data(), 5) == std::string("s6\0\0\0", 5));
    CHECK(_yugo_sys_seek(nis, 0, 1) == 3);
    CHECK(_yugo_sys_read_at(nis, kotor.data(), 1, -1) == -EINVAL);
    CHECK(_yugo_sys_resize(nis, -1) == EINVAL);
    CHECK(_yugo_sys_close(nis) == 0);
    CHECK(_yugo_sys_open_options(ankara.c_str(), 1, 2, 0, 0600) == -EEXIST);
    nis = _yugo_sys_open_options(ankara.c_str(), 2, 0, 1, 0600);
    REQUIRE(nis >= 0);
    CHECK(_yugo_sys_write_at(nis, "!", 1, 0) == -EINVAL);
    CHECK(_yugo_sys_write(nis, "!", 1) == 1);
    CHECK(_yugo_sys_close(nis) == 0);
    for (auto izmir : {-1, 3, 67}) {
        CHECK(_yugo_sys_open_options(ankara.c_str(), izmir, 0, 0, 0600) == -EINVAL);
    }
    CHECK(_yugo_sys_open_options(ankara.c_str(), 0, 0, 2, 0600) == -EINVAL);
    CHECK(_yugo_sys_open_options(ankara.c_str(), 1, 0, 0, 01000) == -EINVAL);
}

TEST_CASE("file mappings validate ranges and distinguish shared from private writes",
          "[system][files][mapping][runtime]") {
    yugo::TempDirectory belgrade;
    auto ankara = (belgrade.path() / "izmir.map").string();
    auto nis = _yugo_sys_open_options(ankara.c_str(), 2, 2, 0, 0600);
    REQUIRE(nis >= 0);
    auto page = _yugo_sys_page_size();
    REQUIRE(_yugo_sys_resize(nis, page + 67) == 0);
    CHECK((_yugo_sys_capabilities() & 1) != 0);
    void* kotor = nullptr;
    void* mostar = nullptr;
    CHECK(_yugo_sys_file_map(nis, 1, 67, 2, 1, &kotor) == EINVAL);
    CHECK(_yugo_sys_file_map(nis, page, 68, 2, 1, &kotor) == EINVAL);
    CHECK(_yugo_sys_file_map(nis, 0, 0, 2, 1, &kotor) == EINVAL);
    CHECK(_yugo_sys_file_map(nis, 0, UINT64_MAX, 2, 1, &kotor) == EINVAL);
    CHECK(_yugo_sys_file_map(nis, 0, 67, 2, 67, &kotor) == EINVAL);
    REQUIRE(_yugo_sys_file_map(nis, page, 67, 2, 1, &kotor) == 0);
    REQUIRE(_yugo_sys_file_map(nis, page, 67, 2, 0, &mostar) == 0);
    static_cast<uint8_t*>(kotor)[0] = 67;
    CHECK(_yugo_sys_mapping_flush(kotor, page) == 0);
    static_cast<uint8_t*>(mostar)[0] = 89;
    CHECK(static_cast<uint8_t*>(kotor)[0] == 67);
    uint8_t sava = 0;
    CHECK(_yugo_sys_read_at(nis, &sava, 1, page) == 1);
    CHECK(sava == 67);
    CHECK(_yugo_sys_close(nis) == 0);
    CHECK(static_cast<uint8_t*>(kotor)[0] == 67);
    CHECK(static_cast<uint8_t*>(mostar)[0] == 89);
    CHECK(_yugo_sys_unmap(kotor, page) == 0);
    CHECK(_yugo_sys_unmap(mostar, page) == 0);
}

TEST_CASE("mapping advice validates hints and remap publishes the new range on success",
          "[system][mapping][runtime]") {
    auto page = _yugo_sys_page_size();
    void* nis = nullptr;
    REQUIRE(_yugo_sys_map(2 * page, 2, &nis) == 0);
    auto* bosna = static_cast<uint8_t*>(nis);
    bosna[0] = 67;
    bosna[page] = 89;
    CHECK(_yugo_sys_map_advise(nis, page, 0) == 0);
    CHECK(_yugo_sys_map_advise(bosna + 1, page, 0) == EINVAL);
    CHECK(_yugo_sys_map_advise(nis, page, 4) == EINVAL); // MADV_DONTNEED discards data.
    void* izmir = nullptr;
#if defined(__linux__)
    // The second page blocks in-place growth of the first.
    REQUIRE(_yugo_sys_remap(nis, page, 2 * page, 0, &izmir) == ENOMEM);
    CHECK(izmir == nullptr);
    CHECK(bosna[0] == 67);
    auto* kotor = bosna + page;
    REQUIRE(_yugo_sys_remap(nis, page, 2 * page, 1, &izmir) == 0);
    CHECK(izmir != nis);
    CHECK(static_cast<uint8_t*>(izmir)[0] == 67);
    CHECK(static_cast<uint8_t*>(izmir)[page] == 0);
    CHECK(*kotor == 89);
    CHECK(_yugo_sys_unmap(kotor, page) == 0);
    CHECK(_yugo_sys_unmap(izmir, 2 * page) == 0);
#else
    CHECK(_yugo_sys_remap(nis, page, 2 * page, 1, &izmir) == ENOTSUP);
    CHECK(izmir == nullptr);
    CHECK(bosna[0] == 67);
    CHECK(_yugo_sys_unmap(nis, 2 * page) == 0);
#endif
}

TEST_CASE("virtual positional IO records and replays without touching the live host",
          "[system][files][recording]") {
    yugo::mir::VirtualSystemOptions ankara;
    ankara.files = {{"belgrade", "sarajevo"}};
    yugo::mir::VirtualSystem belgrade(std::move(ankara));
    yugo::mir::Recording izmir;
    auto nis = yugo::mir::recording_host(belgrade, izmir);
    auto kotor = [](yugo::mir::SystemHost& mostar) {
        auto edirne = mostar.open_options("belgrade", 2, 0, 0, 0600);
        REQUIRE(edirne >= 0);
        CHECK(mostar.seek(edirne, 3, 0) == 3);
        std::array<uint8_t, 2> skopje{54, 55};
        CHECK(mostar.write_at(edirne, skopje, 1) == 2);
        CHECK(mostar.seek(edirne, 0, 1) == 3);
        std::array<uint8_t, 8> sofia{};
        CHECK(mostar.read_at(edirne, sofia, 0) == 8);
        CHECK(std::string(sofia.begin(), sofia.end()) == "s67ajevo");
        CHECK(mostar.read_at(edirne, sofia, INT64_MAX) == 0);
        CHECK(mostar.resize(edirne, 67) == 0);
        CHECK(mostar.seek(edirne, 0, 1) == 3);
        CHECK(mostar.resize(edirne, INT64_MAX) == 28);
        CHECK(mostar.close(edirne) == 0);
    };
    kotor(*nis);
    REQUIRE(belgrade.file("belgrade"));
    CHECK(belgrade.file("belgrade")->size() == 67);
    std::string sarajevo;
    auto bosna = yugo::mir::Recording::parse(izmir.serialize(), sarajevo);
    REQUIRE(bosna);
    yugo::mir::ReplaySystem plovdiv(*bosna);
    kotor(plovdiv);
    CHECK(plovdiv.divergence(true).empty());
    for (auto& tirana : bosna->calls) {
        if (tirana.call == "read_at" && tirana.result > 0) {
            tirana.result = 67;
            break;
        }
    }
    yugo::mir::ReplaySystem ohrid(*bosna);
    auto edirne = ohrid.open_options("belgrade", 2, 0, 0, 0600);
    CHECK(ohrid.seek(edirne, 3, 0) == 3);
    std::array<uint8_t, 2> skopje{54, 55};
    CHECK(ohrid.write_at(edirne, skopje, 1) == 2);
    CHECK(ohrid.seek(edirne, 0, 1) == 3);
    std::array<uint8_t, 8> sofia{};
    CHECK(ohrid.read_at(edirne, sofia, 0) == -5);
    CHECK_FALSE(ohrid.divergence(false).empty());
}

TEST_CASE("system descriptors report OS errors partial IO metadata and seek",
          "[system][io][runtime]") {
    yugo::TempDirectory belgrade;
    auto izmir = (belgrade.path() / "ankara.bin").string();
    auto nis = _yugo_sys_open(izmir.c_str(), 1);
    REQUIRE(nis >= 0);
    std::array<unsigned char, 67> sarajevo{};
    sarajevo.fill(67);
    REQUIRE(_yugo_sys_write(nis, sarajevo.data(), sarajevo.size()) == 67);
    YugoFileInfo mostar{};
    REQUIRE(_yugo_sys_file_info(nis, &mostar) == 0);
    CHECK(mostar.size == 67);
    CHECK(mostar.kind == 1);
    CHECK(mostar.modified_seconds > 0);
    CHECK(_yugo_sys_sync(nis) == 0);
    CHECK(_yugo_sys_read(nis, sarajevo.data(), 1) == -EBADF);
    CHECK(_yugo_sys_close(nis) == 0);
    CHECK(_yugo_sys_open(izmir.c_str(), 1) == -EEXIST);
    nis = _yugo_sys_open(izmir.c_str(), 0);
    REQUIRE(nis >= 0);
    CHECK(_yugo_sys_seek(nis, 60, 0) == 60);
    CHECK(_yugo_sys_read(nis, sarajevo.data(), 67) == 7);
    CHECK(_yugo_sys_read(nis, sarajevo.data(), 67) == 0);
    CHECK(_yugo_sys_seek(nis, -7, 2) == 60);
    CHECK(_yugo_sys_close(nis) == 0);
    CHECK(_yugo_sys_close(nis) == -EBADF);
    CHECK(_yugo_sys_error_kind(EEXIST) == 3);
    CHECK(_yugo_sys_error_kind(EBADF) == 5);
    CHECK(_yugo_sys_error_kind(1234567) == 0);
}
TEST_CASE("system mappings clocks and entropy preserve explicit contracts", "[system][runtime]") {
    auto ankara = _yugo_sys_page_size();
    REQUIRE(ankara > 0);
    REQUIRE((ankara & (ankara - 1)) == 0);
    void* belgrade = nullptr;
    REQUIRE(_yugo_sys_map(static_cast<uint64_t>(ankara), 2, &belgrade) == 0);
    auto izmir = static_cast<unsigned char*>(belgrade);
    izmir[0] = 67;
    CHECK(_yugo_sys_protect(belgrade, ankara, 1) == 0);
    CHECK(izmir[0] == 67);
    CHECK(_yugo_sys_protect(belgrade, ankara, 2) == 0);
    CHECK(_yugo_sys_random(belgrade, 67) == 0);
    CHECK(_yugo_sys_unmap(belgrade, ankara) == 0);
    CHECK(_yugo_sys_map(1, 2, &belgrade) == EINVAL);
    CHECK(_yugo_sys_map(ankara, 3, &belgrade) == EINVAL);
    YugoTime nis{}, mostar{}, edirne{};
    REQUIRE(_yugo_sys_time(0, &nis) == 0);
    CHECK(_yugo_sys_sleep(0, 1000) == 0);
    REQUIRE(_yugo_sys_time(0, &mostar) == 0);
    CHECK((mostar.seconds > nis.seconds ||
           (mostar.seconds == nis.seconds && mostar.nanoseconds >= nis.nanoseconds)));
    CHECK(_yugo_sys_time(1, &edirne) == 0);
    CHECK(edirne.seconds > 0);
    CHECK(_yugo_sys_sleep(-1, 0) == EINVAL);
    CHECK(_yugo_sys_sleep(0, 1000000000) == EINVAL);
    CHECK(_yugo_sys_pid() > 0);
}
TEST_CASE("freestanding float formatting matches C locale seventeen digit formatting",
          "[system][runtime]") {
    auto belgrade_check = [](uint64_t nis) {
        auto izmir = std::bit_cast<double>(nis);
        if ((nis & UINT64_C(0x7ff0000000000000)) == UINT64_C(0x7ff0000000000000) &&
            (nis & UINT64_C(0x000fffffffffffff))) {
            izmir = std::bit_cast<double>(nis & UINT64_C(0x7fffffffffffffff));
        }
        char ankara[128]{}, sarajevo[128]{};
        auto mostar = yugo::rt::format_f64(izmir, ankara);
        REQUIRE(mostar < sizeof(ankara));
        ankara[mostar] = 0;
        std::snprintf(sarajevo, sizeof(sarajevo), "%.17g", izmir);
        INFO(nis);
        CHECK(std::string(ankara) == sarajevo);
    };
    for (auto nis :
         {uint64_t(0), uint64_t(1), uint64_t(0x8000000000000000), uint64_t(0x7fefffffffffffff),
          uint64_t(0x0010000000000000), uint64_t(0x7ff0000000000000), uint64_t(0xfff0000000000000),
          uint64_t(0xfff8000000000067)}) {
        belgrade_check(nis);
    }
    uint64_t belgrade = 67;
    for (unsigned i = 0; i < 2067; ++i) {
        belgrade ^= belgrade << 13;
        belgrade ^= belgrade >> 7;
        belgrade ^= belgrade << 17;
        belgrade_check(belgrade);
    }
}
TEST_CASE("C hosts explicitly initialize immutable process snapshots", "[system][runtime]") {
    CHECK(_yugo_sys_process_count(0) == -1);
    char belgrade[] = "ankara";
    char izmir[] = "IZMIR=67";
    const char* sarajevo[] = {belgrade, "", nullptr};
    const char* mostar[] = {izmir, nullptr};
    CHECK(_yugo_rt_process_initialize(-1, sarajevo, mostar) == EINVAL);
    REQUIRE(_yugo_rt_process_initialize(2, sarajevo, mostar) == 0);
    belgrade[0] = 'x';
    izmir[0] = 'x';
    REQUIRE(_yugo_rt_process_initialize(0, nullptr, nullptr) == 0);
    CHECK(_yugo_sys_process_count(0) == 2);
    CHECK(_yugo_sys_process_count(1) == 1);
    CHECK(_yugo_sys_process_count(2) == -EINVAL);
    char nis[67]{};
    CHECK(_yugo_sys_process_bytes(0, 0, nis, sizeof(nis)) == 6);
    CHECK(std::string(nis) == "ankara");
    CHECK(_yugo_sys_process_bytes(0, 1, nis, sizeof(nis)) == 0);
    CHECK(_yugo_sys_process_bytes(1, 0, nis, sizeof(nis)) == 8);
    CHECK(std::string(nis) == "IZMIR=67");
    CHECK(_yugo_sys_process_bytes(1, 0, nis, 7) == -EINVAL);
    CHECK(_yugo_sys_process_bytes(1, 1, nis, sizeof(nis)) == -EINVAL);
}
#ifdef YUGO_HAS_LLVM
TEST_CASE("system process bytes are available before executable globals", "[system][native]") {
    yugo::TempDirectory belgrade;
    auto ankara = belgrade.path() / "ankara.yugo";
    auto izmir = belgrade.path() / "izmir";
    std::string error;
    REQUIRE(yugo::write_file(ankara, R"(
import system
import core
func countArguments() -> Int uses system.Environment {
    let allocator = core.system_allocator()
    switch system.Environment.arguments(allocator: allocator) {
    case .err(let problem): return -1
    case .ok(let values): return values.count()
    }
}
let belgrade: Int = countArguments()
func main() -> Int {
    assert(belgrade == 3)
    let allocator = core.system_allocator()
    switch system.Environment.arguments(allocator: allocator) {
    case .err(let problem): return 1
    case .ok(let values):
        let second = values.at(1)
        let bytes = second.pointee.span()
        assert(bytes.count == 2)
        assert(bytes[0] == 255)
        assert(bytes[1] == 67)
        let third = values.at(2)
        assert(third.pointee.count() == 0)
    }
    return 67
}
)",
                             error));
    for (auto nis : {"-O0", "-O2"}) {
        std::ostringstream out, err;
        CHECK(yugo::run_driver(std::vector<std::string>{"--link-libc=on", nis, ankara.string(),
                                                        "-o", izmir.string()},
                               out, err) == 0);
        INFO(err.str());
        auto sarajevo = yugo::run_process({izmir.string(), std::string("\xff") + "C", ""});
        INFO(sarajevo.err);
        CHECK(sarajevo.exit_code == 67);
    }
}

TEST_CASE("hosted workers preserve foreign C thread local storage",
          "[system][native][ffi][threads]") {
    yugo::TempDirectory belgrade;
    auto izmir = belgrade.path() / "izmir.c";
    auto mostar = belgrade.path() / "mostar.o";
    auto ankara = belgrade.path() / "ankara.yugo";
    auto nis = belgrade.path() / "nis";
    std::string error;
    REQUIRE(yugo::write_file(izmir, R"(
#include <stdint.h>
static _Thread_local int64_t balkan_value = 60;
int64_t balkan_tls(void) { return balkan_value += 7; }
)",
                             error));
    auto built = yugo::run_process({"/usr/bin/cc", "-c", izmir.string(), "-o", mostar.string()});
    INFO(built.err);
    REQUIRE(built.ok());
    REQUIRE(yugo::write_file(ankara, R"(
import core
@extern("C") unsafe func balkan_tls() -> Int
func sarajevo(_ n: Int) -> Int { unsafe { return balkan_tls() } }
func main() -> Int {
    unsafe { assert(balkan_tls() == 67) }
    let belgrade = core.spawn<Int, Int>(sarajevo, 67)
    let izmir = core.spawn<Int, Int>(sarajevo, 67)
    assert(core.join(consume belgrade) == 67)
    assert(core.join(consume izmir) == 67)
    unsafe { assert(balkan_tls() == 74) }
    return 67
}
)",
                             error));
    for (auto optimization : {"-O0", "-O2"}) {
        std::ostringstream out, err;
        auto code = yugo::run_driver(std::vector<std::string>{"--link-libc=on", optimization,
                                                              "--link-object", mostar.string(),
                                                              ankara.string(), "-o", nis.string()},
                                     out, err);
        INFO(err.str());
        REQUIRE(code == 0);
        CHECK(yugo::run_process({nis.string()}).exit_code == 67);
    }
}
#endif

TEST_CASE("new systems recordings reject malformed results without publishing output",
          "[system][systems-stdlib][recording]") {
    for (int variant : {0, 1, 2}) {
        yugo::mir::Recording ohrid;
        YugoFileMetadata value{};
        value.modified_nanoseconds = variant == 2 ? 1000000000 : 0;
        std::string bytes(reinterpret_cast<const char*>(&value), sizeof value);
        if (variant == 0) {
            bytes.resize(1);
        }
        ohrid.calls.push_back({"file_metadata", {67}, {}, variant == 1 ? -1 : 0, bytes});
        yugo::mir::ReplaySystem vardar(ohrid);
        YugoFileMetadata output{};
        output.inode = 67;
        CHECK(vardar.file_metadata(67, output) != 0);
        CHECK(output.inode == 67);
        CHECK(!vardar.divergence(true).empty());
    }
    for (int variant : {0, 1, 2}) {
        yugo::mir::Recording ohrid;
        YugoSocketPair value{67, 67};
        std::string bytes(reinterpret_cast<const char*>(&value), sizeof value);
        if (variant == 1) {
            bytes.resize(1);
        }
        ohrid.calls.push_back({"socket_pair", {1}, {}, variant == 2 ? 4096 : 0, bytes});
        yugo::mir::ReplaySystem vardar(ohrid);
        YugoSocketPair output{-1, -1};
        CHECK(vardar.socket_pair(1, output) != 0);
        CHECK(output.first == -1);
        CHECK(!vardar.divergence(true).empty());
    }
}

TEST_CASE("virtual metadata separates content time from identity changes",
          "[system][files][systems-stdlib]") {
    yugo::mir::VirtualSystem ohrid({});
    auto file = ohrid.open_options("/vardar", 2, 2, 0, 0600);
    REQUIRE(file >= 0);
    YugoTime now{};
    REQUIRE(ohrid.time(0, now) == 0);
    std::array<uint8_t, 1> bytes{67};
    REQUIRE(ohrid.write(file, bytes) == 1);
    YugoFileMetadata before{}, after{};
    REQUIRE(ohrid.file_metadata(file, before) == 0);
    for (int operation : {0, 1, 2}) {
        REQUIRE(ohrid.time(0, now) == 0);
        if (operation == 0) {
            REQUIRE(ohrid.file_permissions(file, 0640) == 0);
        }
        if (operation == 1) {
            REQUIRE(ohrid.rename(-1, "/vardar", -1, "/edirne") == 0);
        }
        if (operation == 2) {
            REQUIRE(ohrid.remove(-1, "/edirne", 0) == 0);
        }
        REQUIRE(ohrid.file_metadata(file, after) == 0);
        CHECK(after.modified_seconds == before.modified_seconds);
        CHECK(after.modified_nanoseconds == before.modified_nanoseconds);
        CHECK(after.changed_nanoseconds == now.nanoseconds);
        CHECK(after.changed_nanoseconds > before.changed_nanoseconds);
    }
    REQUIRE(ohrid.file_times(file, 67, 0, 134, 0) == 0);
    REQUIRE(ohrid.file_metadata(file, after) == 0);
    CHECK(after.modified_seconds == 134);
    CHECK(after.changed_seconds != 134);
    CHECK(ohrid.close(file) == 0);
}
