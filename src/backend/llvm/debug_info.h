#ifndef YUGO_LLVM_DEBUG_INFO_H
#define YUGO_LLVM_DEBUG_INFO_H
#include "yugo/backend.h"
#include <llvm/IR/DIBuilder.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/Module.h>
#include <map>
#include <unordered_map>

namespace yugo::llvm_backend {
// Versioned DWARF encoding contract, recorded in the producer string. Debugger
// formatters key on these type shapes and names; change the version with them.
inline constexpr unsigned debug_info_version = 3;
// Debug types derive solely from MIR layout, never LLVM IR types, so debug information
// cannot change generated code.
class DebugEmitter {
  public:
    DebugEmitter(llvm::Module& module, const mir::Module& source, const Sources& sources,
                 mir::LayoutTable& layouts, DebugInfoLevel level, bool optimized, FileId root);
    bool full() const {
        return level_ == DebugInfoLevel::Full;
    }
    void describe(mir::FunctionId id, llvm::Function* target);
    bool begin(mir::FunctionId id);
    void end();
    llvm::DebugLoc location(mir::ScopeId scope, SourceSpan span);
    void declare(mir::LocalId local, llvm::Value* storage, llvm::ArrayRef<uint64_t> expression,
                 llvm::BasicBlock* block);
    void declare_live(mir::LocalId local, llvm::Value* storage, llvm::ArrayRef<uint64_t> expression,
                      llvm::BasicBlock* block);
    void describe_global(mir::GlobalId global, llvm::GlobalVariable* storage);
    llvm::DebugLoc artificial(llvm::Function* target);
    void finalize();

  private:
    struct Pending {
        mir::TypeId type;
        llvm::DICompositeType* placeholder = nullptr;
        bool control = false;
        mir::OwnerKind kind = {};
    };
    llvm::DIFile* file(FileId id);
    SourcePosition position(SourceSpan span);
    llvm::DIScope* namespace_for(const std::vector<std::string>& path);
    static std::vector<std::string> qualified(std::string_view name);
    llvm::DIScope* scope(mir::ScopeId id);
    llvm::DIType* type(mir::TypeId id);
    llvm::DIType* describe_type(mir::TypeId id);
    llvm::DIType* case_type(mir::TypeId id, std::string_view base, llvm::DIScope* scope);
    llvm::DIType* basic(std::string_view name, uint64_t bits, unsigned encoding);
    llvm::DIType* pointer_to(llvm::DIType* element);
    llvm::DIType* owner_control(mir::OwnerKind kind, mir::TypeId element);
    llvm::DICompositeType* placeholder(unsigned tag, std::string_view name, llvm::DIScope* scope,
                                       uint64_t size, uint32_t align);
    llvm::DIType* pair(std::string_view name, llvm::DIScope* scope, uint64_t size, uint32_t align,
                       llvm::DIType* first, std::string_view first_name, llvm::DIType* second,
                       std::string_view second_name, TypeLayout second_layout,
                       uint64_t second_offset);
    void complete(const Pending& pending);
    llvm::DIDerivedType* member(llvm::DIScope* scope, std::string_view name, llvm::DIType* type,
                                uint64_t offset_bytes, uint64_t size_bytes, uint32_t align_bytes,
                                llvm::DINode::DIFlags flags = llvm::DINode::FlagZero);
    llvm::DILocalVariable* variable(mir::LocalId local, bool live);

    llvm::Module& module_;
    const mir::Module& source_;
    const Sources& sources_;
    mir::LayoutTable& layouts_;
    DebugInfoLevel level_;
    bool optimized_;
    llvm::DIBuilder builder_;
    llvm::DICompileUnit* unit_ = nullptr;
    std::unordered_map<uint32_t, llvm::DIFile*> files_;
    std::map<std::vector<std::string>, llvm::DIScope*> namespaces_;
    // Tracking references follow placeholders when they are replaced.
    std::vector<llvm::TypedTrackingMDRef<llvm::DIType>> types_;
    std::vector<bool> described_;
    std::unordered_map<std::string, llvm::TypedTrackingMDRef<llvm::DIType>> controls_;
    std::unordered_map<std::string, llvm::DIType*> basics_;
    std::vector<Pending> pending_;
    unsigned depth_ = 0;
    std::vector<llvm::DISubprogram*> subprograms_;
    const mir::Function* function_ = nullptr;
    llvm::DISubprogram* subprogram_ = nullptr;
    std::vector<llvm::DIScope*> scopes_;
    std::unordered_map<uint64_t, SourcePosition> positions_;
};
}
#endif
