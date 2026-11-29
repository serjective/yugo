#ifndef YUGO_IDE_H
#define YUGO_IDE_H
#include "yugo/frontend.h"
#include "yugo/token.h"
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

// A Snapshot owns its Compilation and lazily builds unsynchronized indexes; use one
// thread at a time.
namespace yugo::ide {
enum class SymbolKind {
    Module,
    Type,
    Protocol,
    Function,
    Method,
    Field,
    Case,
    Local,
    Parameter,
    Capture,
    Global,
    Constant,
    GenericParameter,
    AssociatedType,
    TypeAlias,
    Attribute,
    Label,
};
// A declared entity, identified by its declaring syntax node. Compiler-provided
// entities (built-in types, intrinsics, Optional/Result cases) have none.
struct Symbol {
    SymbolKind kind = SymbolKind::Local;
    NodeId declaration;
    bool operator==(const Symbol& other) const {
        return kind == other.kind && declaration == other.declaration;
    }
};
struct Occurrence {
    NodeId node;
    SourceSpan span;
    Symbol symbol;
    bool declaration = false;
    bool write = false; // Assigned, passed inout or borrowed mutably.
    // An argument or parameter label: it names the parameter's label, which only equals
    // its name for `name: Type` parameters.
    bool label = false;
    // One name of a shorthand capture `[n]`, `[borrow n]`: the capture it declares and the
    // enclosing binding it reads share the token, so renaming either expands the capture.
    bool shorthand = false;
};
struct TypeTextOptions {
    FileId context;
    bool qualify = false;
};

struct Completion {
    enum class Kind { Symbol, Keyword, BuiltinType, Intrinsic, Module };
    Kind kind = Kind::Symbol;
    std::string label;
    Symbol symbol;
    std::string detail;
};
struct CompletionResult {
    std::vector<Completion> items;
    SourceSpan prefix;
    bool member = false;
    bool import_name = false; // After `import`.
    // The module path written before the name being completed: `host` in `import host.au`.
    std::string import_parent;
    bool truncated = false;
};
struct SignatureHelp {
    std::string label;
    std::vector<std::pair<uint32_t, uint32_t>> parameters;
    uint32_t active = 0;
    NodeId declaration;
};

class Snapshot {
  public:
    explicit Snapshot(std::unique_ptr<Compilation> compilation);
    ~Snapshot();
    Snapshot(const Snapshot&) = delete;
    Snapshot& operator=(const Snapshot&) = delete;
    const Compilation& compilation() const {
        return *compilation_;
    }
    FileId file(std::string_view name) const;

    const std::vector<NodeId>& roots(FileId file) const;
    NodeId parent(NodeId node) const;
    SourceSpan extent(NodeId node) const;
    std::optional<SourceSpan> name_span(NodeId node) const;
    SourceSpan label_span(NodeId loop) const;
    // Nodes whose extent contains `offset`, outermost first; a position right after a
    // token belongs to it.
    std::vector<NodeId> path_at(FileId file, uint32_t offset) const;
    NodeId node_at(FileId file, uint32_t offset) const;
    sem::FunctionId function_of(NodeId node) const;

    std::optional<Occurrence> occurrence_at(FileId file, uint32_t offset) const;
    std::optional<Symbol> symbol_of(NodeId node) const;
    std::optional<SourceSpan> definition(const Symbol& symbol) const;
    sem::TypeId type_of(const Symbol& symbol) const;
    // Every occurrence of a symbol in the compilation, the declaration included, in
    // source order per file. Bounded to `limit` occurrences.
    std::vector<Occurrence> references(const Symbol& symbol, size_t limit = 10000) const;
    const std::vector<Occurrence>& occurrences_in(FileId file) const;
    NodeId type_declaration(sem::TypeId type) const;

    const std::vector<Symbol>& declarations() const;
    // A symbol's qualified path, module first: `geometri.Vektor.duzina`. Members of an
    // extension are named through the extended type. Locals, parameters, captures and
    // generic parameters are named under their enclosing declaration; an import is its
    // module's name. Paths are not unique: same-named members of one type's extensions
    // in different modules share one.
    std::string path(const Symbol& symbol) const;
    std::vector<Symbol> find(std::string_view text, size_t limit = 64) const;
    std::vector<Symbol> members(const Symbol& type) const;
    std::optional<Symbol> enclosing(NodeId node) const;
    std::vector<std::string> conformances(const Symbol& type) const;
    // Locals, parameters and captures visible at a position: innermost scope first and,
    // within a block, the latest binding first, so the first of a name is the one in effect.
    std::vector<Symbol> bindings_at(FileId file, uint32_t offset) const;
    sem::TypeId expected_type(FileId file, uint32_t offset) const;
    std::string_view module_of(FileId file) const;
    std::vector<NodeId> handler_origins(FileId file, uint32_t offset, bool bindings) const;
    std::string handler_text(const std::vector<NodeId>& origins) const;

    CompletionResult completions(FileId file, uint32_t offset, size_t limit = 512) const;
    std::optional<SignatureHelp> signature_help(FileId file, uint32_t offset) const;

    std::string type_text(sem::TypeId type, const TypeTextOptions& options = {}) const;
    std::string declaration_text(NodeId declaration) const;
    // The `//` or `///` comment lines directly above a declaration, without markers.
    std::string documentation(NodeId declaration) const;
    const std::vector<SourceSpan>& comments(FileId file) const;
    // The file's tokens (lexed again, cached).
    const std::vector<Token>& tokens(FileId file) const;

  private:
    std::string synthesized_text(NodeId declaration) const;
    struct Index;
    void index_file(FileId file) const;
    void build_catalogue() const;
    std::optional<Symbol> lookup(std::string_view spelling, NodeId where) const;
    std::optional<Symbol> local_symbol(sem::FunctionId function, uint32_t local) const;
    std::optional<Symbol> reference(NodeId use) const;
    std::optional<Symbol> operator_symbol(NodeId use) const;
    std::optional<SourceSpan> operator_token(NodeId use) const;
    std::optional<Symbol> label(NodeId argument) const;
    std::optional<Symbol> builtin(NodeId use) const;
    std::optional<Symbol> scoped(NodeId use) const;
    std::vector<Occurrence> occurrences(NodeId node) const;
    std::unique_ptr<Compilation> compilation_;
    std::unique_ptr<Index> index_;
};
struct InterfaceOptions {
    bool json = false;
    bool package = false;
};
std::optional<std::string> module_interface(const Snapshot& snapshot, std::string_view module,
                                            const InterfaceOptions& options = {});
}
#endif
