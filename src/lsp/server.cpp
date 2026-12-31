#include "internal.h"
#include "yugo/project.h"
#include "yugo/threads.h"
#include <system_error>

namespace yugo::lsp {
namespace {
constexpr std::string_view server_version = "0.1.0";
const json::Value& empty_object() {
    static const json::Value empty = json::Value::object();
    return empty;
}
const json::Value& field(const json::Value& value, std::string_view key) {
    const auto* found = value.find(key);
    return found ? *found : empty_object();
}
const json::Value& yugo_section(const json::Value& value) {
    const auto* section = value.find("yugo");
    return section && section->is_object() ? *section : value;
}
json::Value capabilities(PositionEncoding encoding) {
    auto sync = json::Value::object();
    sync.set("openClose", true);
    sync.set("change", 2);
    auto save = json::Value::object();
    save.set("includeText", false);
    sync.set("save", std::move(save));
    auto result = json::Value::object();
    result.set("positionEncoding", std::string(encoding_name(encoding)));
    result.set("textDocumentSync", std::move(sync));
    for (auto provider :
         {"documentSymbolProvider", "hoverProvider", "definitionProvider", "declarationProvider",
          "typeDefinitionProvider", "referencesProvider", "documentHighlightProvider",
          "foldingRangeProvider", "selectionRangeProvider"}) {
        result.set(provider, true);
    }
    auto completion = json::Value::object();
    auto triggers = json::Value::array();
    triggers.push(".");
    completion.set("triggerCharacters", std::move(triggers));
    completion.set("resolveProvider", true);
    result.set("completionProvider", std::move(completion));
    auto signature = json::Value::object();
    auto opening = json::Value::array();
    opening.push("(");
    opening.push(",");
    signature.set("triggerCharacters", std::move(opening));
    result.set("signatureHelpProvider", std::move(signature));
    auto actions = json::Value::object();
    auto kinds = json::Value::array();
    kinds.push("quickfix");
    actions.set("codeActionKinds", std::move(kinds));
    result.set("codeActionProvider", std::move(actions));
    auto rename = json::Value::object();
    rename.set("prepareProvider", true);
    result.set("renameProvider", std::move(rename));
    result.set("inlayHintProvider", true);
    auto lenses = json::Value::object();
    lenses.set("resolveProvider", false);
    result.set("codeLensProvider", std::move(lenses));
    result.set("documentFormattingProvider", true);
    result.set("documentRangeFormattingProvider", true);
    result.set("workspaceSymbolProvider", true);
    auto tokens = json::Value::object();
    tokens.set("legend", semantic_tokens_legend());
    tokens.set("full", true);
    tokens.set("range", false);
    result.set("semanticTokensProvider", std::move(tokens));
    return result;
}
bool apply_change(std::string& text, const json::Value& change, PositionEncoding encoding) {
    auto replacement = change.string_field("text");
    if (!replacement) {
        return false;
    }
    const auto* range = change.find("range");
    if (!range) {
        text = std::string(*replacement);
        return true;
    }
    auto start = position_from_json(range->find("start"));
    auto end = position_from_json(range->find("end"));
    if (!start || !end) {
        return false;
    }
    auto lines = line_starts(text);
    auto clamp = [&](LineCharacter position) {
        return offset_at(text, lines, position, encoding)
            .value_or(static_cast<uint32_t>(text.size()));
    };
    auto begin = clamp(*start), finish = clamp(*end);
    if (finish < begin) {
        return false;
    }
    text.replace(begin, finish - begin, *replacement);
    return true;
}
}

void Server::State::send(const json::Value& message) {
    auto text = message.dump();
    if (text.size() > response_limit) {
        const auto* id = message.find("id");
        if (!id) {
            log("L0005: dropped a notification of " + std::to_string(text.size()) + " bytes");
            return;
        }
        text = error_response(*id, errors::request_failed,
                              "L0005: the response exceeds " + std::to_string(response_limit) +
                                  " bytes")
                   .dump();
    }
    std::lock_guard lock(write_mutex);
    write(rpc::frame(text));
}
void Server::State::log(std::string_view line) {
    if (options.log) {
        options.log(line);
    }
}
std::vector<std::filesystem::path> Server::State::roots_locked() const {
    auto roots = options.module_paths;
    roots.insert(roots.end(), settings.module_paths.begin(), settings.module_paths.end());
    return roots;
}
bool Server::State::has_documents_locked(const UnitKey& unit) const {
    for (const auto& [uri, document] : documents) {
        if (document.unit == unit) {
            return true;
        }
    }
    return false;
}

Server::Server(std::function<void(const std::string&)> write, ServerOptions options)
    : state_(std::make_unique<State>()) {
    state_->write = std::move(write);
    state_->options = std::move(options);
    if (state_->options.threaded) {
        auto error = start_compiler_worker(
            state_->worker,
            [](void* context) noexcept -> void* {
                static_cast<State*>(context)->run_worker();
                return nullptr;
            },
            state_.get());
        if (error != 0) {
            throw std::system_error(error, std::generic_category(), "start LSP analysis worker");
        }
    }
}
Server::~Server() {
    {
        std::lock_guard lock(state_->mutex);
        state_->stopping = true;
    }
    state_->cancel_build = true;
    state_->wake.notify_all();
    if (state_->options.threaded) {
        pthread_join(state_->worker, nullptr);
    }
}
bool Server::receive(std::string_view bytes) {
    auto& s = *state_;
    if (s.lifecycle == Lifecycle::Exited) {
        return false;
    }
    s.framer.append(bytes);
    std::string body;
    while (s.lifecycle != Lifecycle::Exited) {
        auto status = s.framer.next(body);
        if (status == rpc::FrameStatus::NeedMore) {
            break;
        }
        if (status == rpc::FrameStatus::Malformed) {
            // Framing cannot be resynchronized: report once and end the stream.
            s.send(error_response(nullptr, errors::parse, "L0001: " + s.framer.error()));
            s.log("L0001: " + s.framer.error());
            s.lifecycle = Lifecycle::Exited;
            break;
        }
        auto parsed = json::parse(body, {message_limit, 64});
        if (!parsed.value) {
            s.send(
                error_response(nullptr, errors::parse, "L0001: malformed JSON: " + parsed.error));
            continue;
        }
        try {
            s.dispatch(*parsed.value);
        } catch (const std::exception& error) {
            s.log(std::string("L0007: ") + error.what());
            if (const auto* id = parsed.value->find("id")) {
                s.send(error_response(*id, errors::internal,
                                      std::string("L0007: internal error: ") + error.what()));
            }
        }
    }
    if (!s.options.threaded) {
        while (s.step(true)) {
        }
    }
    return s.lifecycle != Lifecycle::Exited;
}
int Server::exit_code() const {
    return state_->lifecycle == Lifecycle::Exited && state_->shutdown ? 0 : 1;
}
void Server::wait_idle() {
    auto& s = *state_;
    if (!s.options.threaded) {
        return;
    }
    std::unique_lock lock(s.mutex);
    s.flush = true;
    s.wake.notify_all();
    s.idle.wait(lock, [&] { return s.stopping || (!s.busy && !s.pending_locked()); });
    s.flush = false;
}

void Server::State::dispatch(const json::Value& message) {
    if (!message.is_object()) {
        send(error_response(nullptr, errors::invalid_request,
                            "L0001: a message must be a JSON object"));
        return;
    }
    const auto* id = message.find("id");
    auto method = message.string_field("method");
    if (!method) {
        // Responses to server requests carry no method; the server sends none yet.
        if (!(id && (message.find("result") || message.find("error")))) {
            send(error_response(id ? *id : json::Value(nullptr), errors::invalid_request,
                                "L0001: a request or notification needs a method"));
        }
        return;
    }
    const auto& params = field(message, "params");
    if (!id) {
        notify(std::string(*method), params);
        return;
    }
    if (!id->is_string() && !id->integer()) {
        send(error_response(nullptr, errors::invalid_request,
                            "L0001: request ids are integers or strings"));
        return;
    }
    if (*method == "initialize") {
        if (lifecycle != Lifecycle::Uninitialized) {
            send(error_response(*id, errors::invalid_request,
                                "L0002: initialize was already received"));
            return;
        }
        if (auto root_uri = params.string_field("rootUri")) {
            root = path_from_uri(*root_uri).value_or(std::filesystem::path{});
        }
        if (const auto* folders = params.find("workspaceFolders");
            root.empty() && folders && folders->is_array() && folders->size()) {
            if (auto uri = folders->items().front().string_field("uri")) {
                root = path_from_uri(*uri).value_or(std::filesystem::path{});
            }
        }
        if (auto root_path = params.string_field("rootPath"); root.empty() && root_path) {
            root = std::string(*root_path);
        }
        if (auto dynamic =
                field(field(field(params, "capabilities"), "workspace"), "didChangeWatchedFiles")
                    .bool_field("dynamicRegistration")) {
            watch_files = *dynamic;
        }
        const auto* offered =
            field(field(params, "capabilities"), "general").find("positionEncodings");
        encoding = PositionEncoding::Utf16;
        if (offered && offered->is_array()) {
            bool chosen = false;
            for (auto preferred : {PositionEncoding::Utf8, PositionEncoding::Utf32}) {
                for (const auto& item : offered->items()) {
                    if (!chosen && item.is_string() && item.string() == encoding_name(preferred)) {
                        encoding = preferred;
                        chosen = true;
                    }
                }
            }
        }
        std::vector<std::string> problems;
        {
            std::lock_guard lock(mutex);
            if (const auto* options = params.find("initializationOptions")) {
                apply_settings(settings, yugo_section(*options), root, problems);
            }
            const auto& document = field(field(params, "capabilities"), "textDocument");
            const auto& tags = field(field(document, "publishDiagnostics"), "tagSupport");
            if (const auto* values = tags.find("valueSet"); values && values->is_array()) {
                for (const auto& value : values->items()) {
                    settings.unnecessary_tag |= value.integer() == 1;
                }
            }
        }
        lifecycle = Lifecycle::Running;
        auto info = json::Value::object();
        info.set("name", "yugo-lsp");
        info.set("version", std::string(server_version));
        auto result = json::Value::object();
        result.set("capabilities", capabilities(encoding));
        result.set("serverInfo", std::move(info));
        send(response(*id, std::move(result)));
        for (auto& problem : problems) {
            auto show = json::Value::object();
            show.set("type", 2);
            show.set("message", "L0008: " + problem);
            send(notification("window/showMessage", std::move(show)));
        }
        return;
    }
    if (lifecycle == Lifecycle::Uninitialized) {
        send(error_response(*id, errors::not_initialized, "L0002: the server is not initialized"));
        return;
    }
    if (lifecycle == Lifecycle::ShutDown) {
        send(error_response(*id, errors::invalid_request, "L0002: the server is shutting down"));
        return;
    }
    if (*method == "shutdown") {
        shutdown = true;
        lifecycle = Lifecycle::ShutDown;
        send(response(*id, nullptr));
        return;
    }
    if (request_handlers().contains(*method)) {
        std::lock_guard lock(mutex);
        requests.push_back({*id, std::string(*method), params});
        wake.notify_all();
        return;
    }
    send(error_response(*id, errors::method_not_found,
                        "L0003: unknown method '" + std::string(*method) + "'"));
}
void Server::State::notify(const std::string& method, const json::Value& params) {
    if (method == "exit") {
        lifecycle = Lifecycle::Exited;
        return;
    }
    // Before initialize and after shutdown, notifications are dropped.
    if (lifecycle != Lifecycle::Running) {
        return;
    }
    try {
        if (method == "initialized") {
            if (watch_files) {
                auto watchers = json::Value::array();
                for (auto glob :
                     {"**/yugo.toml", "**/yugo.lock", "**/vendor/yugo-vendor.toml", "**/*"}) {
                    auto watcher = json::Value::object();
                    watcher.set("globPattern", glob);
                    watchers.push(std::move(watcher));
                }
                auto options = json::Value::object();
                options.set("watchers", std::move(watchers));
                auto registration = json::Value::object();
                registration.set("id", "yugo-project-files");
                registration.set("method", "workspace/didChangeWatchedFiles");
                registration.set("registerOptions", std::move(options));
                auto registrations = json::Value::array();
                registrations.push(std::move(registration));
                auto request = json::Value::object();
                request.set("registrations", std::move(registrations));
                auto message = json::Value::object();
                message.set("jsonrpc", "2.0");
                message.set("id", "yugo-register-watchers");
                message.set("method", "client/registerCapability");
                message.set("params", std::move(request));
                send(message);
            }
        } else if (method == "workspace/didChangeWatchedFiles") {
            files_changed(params);
        } else if (method == "textDocument/didOpen") {
            open_document(params);
        } else if (method == "textDocument/didChange") {
            change_document(params);
        } else if (method == "textDocument/didClose") {
            close_document(params);
        } else if (method == "$/cancelRequest") {
            if (const auto* id = params.find("id")) {
                std::lock_guard lock(mutex);
                auto key = id->dump();
                // Only queued requests; a running request still answers normally.
                for (const auto& request : requests) {
                    if (request.id.dump() == key) {
                        cancelled.insert(key);
                    }
                }
            }
        } else if (method == "workspace/didChangeConfiguration") {
            std::vector<std::string> problems;
            std::lock_guard lock(mutex);
            apply_settings(settings, yugo_section(field(params, "settings")), root, problems);
            auto roots = roots_locked();
            for (auto& [uri, document] : documents) {
                document.unit = unit_of(document, roots, options);
                auto& unit = units[document.unit];
                unit.key = document.unit;
            }
            for (auto& [key, unit] : units) {
                ++unit.generation;
                unit.dirty = true;
                unit.changed = Clock::now();
            }
            cancel_build = true;
            wake.notify_all();
            for (auto& problem : problems) {
                auto show = json::Value::object();
                show.set("type", 2);
                show.set("message", "L0008: " + problem);
                send(notification("window/showMessage", std::move(show)));
            }
        }
    } catch (const RequestError& error) {
        log(error.message);
    }
}
void Server::State::invalidate_locked(const std::string& name, const std::optional<UnitKey>& own) {
    auto now = Clock::now();
    for (auto& [key, unit] : units) {
        if ((own && key == *own) || unit.loaded.contains(name)) {
            ++unit.generation;
            unit.dirty = true;
            unit.changed = now;
            if (building && *building == key) {
                cancel_build = true;
            }
        }
    }
    wake.notify_all();
}
void Server::State::files_changed(const json::Value& params) {
    const auto* changes = params.find("changes");
    if (!changes || !changes->is_array()) {
        return;
    }
    std::set<std::string> roots, changed_files;
    for (const auto& change : changes->items()) {
        auto uri = change.string_field("uri");
        auto path = uri ? path_from_uri(*uri) : std::nullopt;
        if (!path) {
            continue;
        }
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(*path, ec);
        auto file = ec ? *path : canonical;
        auto root = file.filename() == "yugo-vendor.toml" ? file.parent_path().parent_path()
                                                          : file.parent_path();
        if (file.extension() == ".h" || file.extension() == ".hpp" || file.extension() == ".inc" ||
            file.extension() == ".c" || file.extension() == ".patch" ||
            file.extension() == ".diff" || file.extension() == ".yugopatch") {
            if (auto manifest = project::find_manifest(file.parent_path())) {
                root = manifest->parent_path();
            }
        }
        roots.insert(root.string());
        changed_files.insert(file.string());
        changed_files.insert(path->lexically_normal().string());
        // A new source or subtree has no entry in the previous compilation.
        // Match its ancestors against the recursive directory inventory.
        if (file.extension() == ".yugo" || file.filename() == "yugo.toml" ||
            change.integer_field("type") != 2) {
            for (auto dir = file.parent_path(); !dir.empty() && dir != dir.root_path();
                 dir = dir.parent_path()) {
                changed_files.insert(dir.string());
                if (dir.filename() == "src") {
                    roots.insert(dir.parent_path().string());
                }
            }
        }
    }
    std::lock_guard lock(mutex);
    for (auto& [key, unit] : units) {
        bool dependency_changed =
            std::any_of(changed_files.begin(), changed_files.end(),
                        [&](const auto& file) { return unit.loaded.contains(file); });
        if ((key.project() && roots.contains(key.name)) || dependency_changed) {
            ++unit.generation;
            unit.dirty = true;
            unit.changed = Clock::now();
            if (building && *building == key) {
                cancel_build = true;
            }
        }
    }
    wake.notify_all();
}
void Server::State::open_document(const json::Value& params) {
    const auto& item = field(params, "textDocument");
    auto uri = item.string_field("uri");
    auto text = item.string_field("text");
    if (!uri || !text) {
        throw RequestError{errors::invalid_params, "L0004: didOpen needs a uri and text"};
    }
    Document document{std::string(*uri),  std::string(*uri),
                      std::nullopt,       item.integer_field("version").value_or(0),
                      std::string(*text), {}};
    if (auto path = path_from_uri(*uri)) {
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(*path, ec);
        document.path = ec ? *path : canonical;
        document.name = document.path->string();
    }
    std::lock_guard lock(mutex);
    document.unit = unit_of(document, roots_locked(), options);
    auto key = document.unit;
    auto name = document.name;
    documents[document.uri] = std::move(document);
    auto& unit = units[key];
    unit.key = key;
    invalidate_locked(name, key);
}
void Server::State::change_document(const json::Value& params) {
    const auto& item = field(params, "textDocument");
    auto uri = item.string_field("uri");
    const auto* changes = params.find("contentChanges");
    if (!uri || !changes || !changes->is_array()) {
        throw RequestError{errors::invalid_params, "L0004: didChange needs a uri and changes"};
    }
    std::lock_guard lock(mutex);
    auto found = documents.find(std::string(*uri));
    if (found == documents.end()) {
        throw RequestError{errors::invalid_params, "L0004: didChange for an unopened document"};
    }
    auto& document = found->second;
    for (const auto& change : changes->items()) {
        if (!apply_change(document.text, change, encoding)) {
            throw RequestError{errors::invalid_params, "L0004: invalid content change"};
        }
    }
    document.version = item.integer_field("version").value_or(document.version + 1);
    invalidate_locked(document.name, document.unit);
}
void Server::State::close_document(const json::Value& params) {
    auto uri = field(params, "textDocument").string_field("uri");
    if (!uri) {
        throw RequestError{errors::invalid_params, "L0004: didClose needs a uri"};
    }
    {
        std::lock_guard lock(mutex);
        auto found = documents.find(std::string(*uri));
        if (found == documents.end()) {
            return;
        }
        auto name = found->second.name;
        documents.erase(found);
        invalidate_locked(name, std::nullopt);
    }
    auto cleared = json::Value::object();
    cleared.set("uri", std::string(*uri));
    cleared.set("diagnostics", json::Value::array());
    send(notification("textDocument/publishDiagnostics", std::move(cleared)));
}

bool Server::State::pending_locked() const {
    if (!requests.empty()) {
        return true;
    }
    for (const auto& [key, unit] : units) {
        if (unit.dirty && has_documents_locked(key)) {
            return true;
        }
    }
    return false;
}
std::optional<Clock::time_point> Server::State::due_locked() const {
    std::optional<Clock::time_point> due;
    for (const auto& [key, unit] : units) {
        if (unit.dirty && has_documents_locked(key)) {
            auto at = unit.changed + std::chrono::milliseconds(settings.diagnostics_delay);
            if (!due || at < *due) {
                due = at;
            }
        }
    }
    return due;
}
std::optional<Server::State::Job> Server::State::pick_locked(bool ignore_delay) {
    if (!requests.empty()) {
        Job job{std::move(requests.front()), {}};
        requests.pop_front();
        return job;
    }
    auto now = Clock::now();
    const Unit* chosen = nullptr;
    for (const auto& [key, unit] : units) {
        if (!unit.dirty || !has_documents_locked(key)) {
            continue;
        }
        auto due = unit.changed + std::chrono::milliseconds(settings.diagnostics_delay);
        if ((ignore_delay || flush || due <= now) && (!chosen || unit.changed < chosen->changed)) {
            chosen = &unit;
        }
    }
    if (!chosen) {
        return std::nullopt;
    }
    return Job{std::nullopt, chosen->key};
}
void Server::State::run_worker() {
    std::unique_lock lock(mutex);
    while (!stopping) {
        auto job = pick_locked(false);
        if (!job) {
            busy = false;
            idle.notify_all();
            if (auto due = due_locked()) {
                wake.wait_until(lock, *due);
            } else {
                wake.wait(lock);
            }
            continue;
        }
        busy = true;
        lock.unlock();
        run(*job);
        lock.lock();
    }
    busy = false;
    idle.notify_all();
}
bool Server::State::step(bool ignore_delay) {
    std::optional<Job> job;
    {
        std::lock_guard lock(mutex);
        job = pick_locked(ignore_delay);
    }
    if (!job) {
        return false;
    }
    run(*job);
    return true;
}
void Server::State::run(const Job& job) {
    if (job.request) {
        answer(*job.request);
    } else {
        build(job.unit);
    }
}
std::shared_ptr<Analysis> Server::State::build(const UnitKey& key) {
    BuildInput input;
    {
        std::lock_guard lock(mutex);
        auto found = units.find(key);
        if (found == units.end()) {
            return nullptr;
        }
        found->second.dirty = false;
        input.unit = key;
        input.generation = found->second.generation;
        input.settings = settings;
        input.roots = roots_locked();
        input.documents = documents;
        building = key;
        cancel_build = false;
    }
    std::shared_ptr<Analysis> analysis;
    try {
        analysis = build_unit(input, options, cancel_build);
    } catch (const std::exception& error) {
        log(std::string("L0007: analysis failed: ") + error.what());
        analysis = failed_unit(input, error.what());
    } catch (...) {
        log("L0007: analysis failed");
        analysis = failed_unit(input, "unknown exception");
    }
    bool current = false;
    {
        std::lock_guard lock(mutex);
        building.reset();
        auto found = units.find(key);
        current = analysis && found != units.end() && found->second.generation == input.generation;
        if (current) {
            found->second.analysis = analysis;
            found->second.loaded = analysis->loaded;
            found->second.used = Clock::now();
        }
        // Keep the most recently used units; open documents always keep theirs.
        while (units.size() > retained_units) {
            auto victim = units.end();
            for (auto it = units.begin(); it != units.end(); ++it) {
                if (!has_documents_locked(it->first) &&
                    (victim == units.end() || it->second.used < victim->second.used)) {
                    victim = it;
                }
            }
            if (victim == units.end()) {
                break;
            }
            units.erase(victim);
        }
    }
    if (!current) {
        return nullptr;
    }
    log((key.kind == UnitKey::Kind::Program
             ? std::string("analyzed ")
             : "analyzed " + std::string(unit_kind_name(key.kind)) + " ") +
        key.name + " in " + std::to_string(static_cast<int64_t>(analysis->milliseconds)) + " ms");
    publish(*analysis);
    return analysis;
}
void Server::State::publish(const Analysis& analysis) {
    std::vector<Document> targets;
    std::map<std::string, std::string> uris;
    Settings current;
    {
        std::lock_guard lock(mutex);
        for (const auto& [uri, document] : documents) {
            uris[document.name] = uri;
            auto version = analysis.versions.find(uri);
            // Only documents whose current text this analysis used: a newer edit
            // republishes after its own build, so published versions only increase.
            if (document.unit == analysis.unit && version != analysis.versions.end() &&
                version->second == document.version) {
                targets.push_back(document);
            }
        }
        current = settings;
    }
    for (const auto& document : targets) {
        send(notification("textDocument/publishDiagnostics",
                          diagnostics_json(analysis, document, uris, encoding, current)));
    }
}
std::shared_ptr<Analysis> Server::State::ensure(const UnitKey& key) {
    {
        std::lock_guard lock(mutex);
        auto found = units.find(key);
        if (found == units.end()) {
            return nullptr;
        }
        if (!found->second.dirty && found->second.analysis) {
            found->second.used = Clock::now();
            return found->second.analysis;
        }
    }
    return build(key);
}
Target Server::State::target(const json::Value& params) {
    auto uri = field(params, "textDocument").string_field("uri");
    if (!uri) {
        throw RequestError{errors::invalid_params, "L0004: the request needs textDocument.uri"};
    }
    Target result;
    {
        std::lock_guard lock(mutex);
        auto found = documents.find(std::string(*uri));
        if (found == documents.end()) {
            throw RequestError{errors::invalid_params,
                               "L0004: the document is not open: " + std::string(*uri)};
        }
        result.document = found->second;
    }
    result.analysis = ensure(result.document.unit);
    if (!result.analysis) {
        throw RequestError{errors::content_modified, "L0006: the document changed"};
    }
    auto version = result.analysis->versions.find(result.document.uri);
    if (version == result.analysis->versions.end() || version->second != result.document.version) {
        throw RequestError{errors::content_modified, "L0006: the document changed"};
    }
    for (auto root : result.analysis->roots) {
        if (result.analysis->compilation().sources.file(root).name == result.document.name) {
            result.file = root;
        }
    }
    return result;
}
void Server::State::answer(const Request& request) {
    {
        std::lock_guard lock(mutex);
        if (cancelled.erase(request.id.dump())) {
            send(error_response(request.id, errors::request_cancelled,
                                "L0006: the request was cancelled"));
            return;
        }
    }
    auto handler = request_handlers().find(request.method);
    try {
        send(response(request.id, handler->second(*this, request)));
    } catch (const RequestError& error) {
        send(error_response(request.id, error.code, error.message));
    } catch (const std::exception& error) {
        log(std::string("L0007: ") + request.method + ": " + error.what());
        send(error_response(request.id, errors::internal,
                            std::string("L0007: internal error: ") + error.what()));
    }
}
}
