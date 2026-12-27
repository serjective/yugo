#include "program.h"
#include "collect/identities.h"
#include "yugo/cfg/initialization.h"
#include "yugo/cfg/layout.h"
#include "yugo/cfg/raw.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <functional>
#include <numeric>

namespace yugo::proof::exec {
std::string identifier(std::string_view name) {
    std::string result = "y_";
    constexpr auto hex = "0123456789abcdef";
    for (unsigned char c : name) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) {
            result += char(c);
        } else {
            result += '_';
            result += hex[c >> 4];
            result += hex[c & 15];
        }
    }
    return result;
}
std::vector<uint32_t> successors(const cfg::Block& block) {
    const auto& t = block.terminator;
    if (t.kind == cfg::TermKind::Jump) {
        return {t.first.value};
    }
    if (t.kind == cfg::TermKind::Branch) {
        return {t.first.value, t.second.value};
    }
    return {};
}
cfg::Place Program::resolve(const Function& f, cfg::Place place) const {
    std::set<uint32_t> seen;
    while (true) {
        if (place.base.is_global()) {
            throw Failure(f.body.span, "global storage is not exportable");
        }
        if (f.out_addresses.contains(place.base.value)) {
            throw Failure(f.body.span, "out address must be used as a call operand", "E0901");
        }
        auto it = f.addresses.find(place.base.value);
        if (it == f.addresses.end()) {
            return place;
        }
        if (!seen.insert(place.base.value).second || place.projections.empty() ||
            place.projections[0].kind != cfg::ProjectionKind::Dereference) {
            throw Failure(f.body.span, "reference must designate a statically resolved place");
        }
        auto next = it->second;
        next.projections.insert(next.projections.end(), place.projections.begin() + 1,
                                place.projections.end());
        place = std::move(next);
    }
}
TypeId Program::place_type(const Function& f, const cfg::Place& raw) const {
    const auto place = resolve(f, raw);
    auto id = f.body.locals.at(place.base.value).type;
    for (const auto& p : place.projections) {
        const auto& t = type(id);
        if (p.kind == cfg::ProjectionKind::Field &&
            (t.kind == TypeKind::Record || t.kind == TypeKind::SpanPair)) {
            id = t.fields.at(p.field).type;
        } else if ((p.kind == cfg::ProjectionKind::Index && t.kind == TypeKind::Array) ||
                   (p.kind == cfg::ProjectionKind::SpanIndex &&
                    (t.kind == TypeKind::ReadSpan || t.kind == TypeKind::WriteSpan))) {
            if (!p.index || p.index.value >= f.body.locals.size() ||
                type(f.body.locals[p.index.value].type).kind != TypeKind::Integer) {
                throw Failure(f.body.span, "malformed executable array index", "E0901");
            }
            id = t.element;
        } else if (p.kind == cfg::ProjectionKind::Dereference && t.kind == TypeKind::RegionLocal) {
            id = t.element;
        } else {
            throw Failure(f.body.span, "unsupported executable place projection");
        }
    }
    return id;
}
uint32_t Program::span_backing(const Function& f, uint32_t view) const {
    if (view < f.span_roots.size() && f.span_roots[view]) {
        return f.span_roots[view];
    }
    throw Failure(f.body.locals.at(view).span, "writable view needs a single known backing place");
}
namespace {
std::optional<RegionOperation> region_operation(std::string_view name) {
    if (name == "core.fixed_region") {
        return RegionOperation::Open;
    }
    if (name == "core.try_region") {
        return RegionOperation::TryOpen;
    }
    if (name == "core.FixedRegion.sub_region" || name == "core.SubRegion.sub_region") {
        return RegionOperation::OpenSub;
    }
    if (name == "core.FixedRegion.remaining") {
        return RegionOperation::Remaining;
    }
    if (name == "core.FixedRegion.try_new" || name == "core.SubRegion.try_new" ||
        name == "core.Region.try_new") {
        return RegionOperation::TryNew;
    }
    if (name == "core.FixedRegion.new" || name == "core.SubRegion.new" ||
        name == "core.Region.new") {
        return RegionOperation::New;
    }
    return std::nullopt;
}

class LocalOrigins {
  public:
    LocalOrigins(size_t count, std::string_view conflict)
        : sets_(count), origins_(count), conflict_(conflict) {
        std::iota(sets_.begin(), sets_.end(), 0);
    }
    uint32_t origin(uint32_t local) {
        return origins_[representative(local)];
    }
    void assign(uint32_t local, uint32_t origin, SourceSpan span) {
        auto& saved = origins_[representative(local)];
        if (saved && saved != origin) {
            throw Failure(span, std::string(conflict_));
        }
        saved = origin;
    }
    void connect(uint32_t left, uint32_t right, SourceSpan span) {
        left = representative(left);
        right = representative(right);
        if (left != right) {
            if (origins_[left]) {
                assign(right, origins_[left], span);
            }
            sets_[left] = right;
        }
    }

  private:
    uint32_t representative(uint32_t local) {
        while (sets_[local] != local) {
            sets_[local] = sets_[sets_[local]];
            local = sets_[local];
        }
        return local;
    }
    std::vector<uint32_t> sets_, origins_;
    std::string_view conflict_;
};

class Extractor {
  public:
    Extractor(Compilation& c, const ProofExportOptions& options) : c_(c), options_(options) {}
    Program run() {
        if (!c_.ok() || c_.cancelled || c_.options.depth != CheckDepth::Full ||
            !c_.options.borrow_check || !c_.module.borrow_checked) {
            throw Failure(
                {}, "proof export requires a successful full compilation with borrow checking");
        }
        if (c_.options.validation || c_.options.body_scope != BodyScope::All ||
            std::any_of(c_.trusted_modules.begin(), c_.trusted_modules.end(),
                        [](bool b) { return b; })) {
            throw Failure({}, "proof export requires uncached full frontend analysis");
        }
        if (options_.roots.empty()) {
            throw Failure({}, "proof export requires at least one executable root");
        }
        if (!options_.functions || options_.functions > 65536 || !options_.instructions ||
            options_.instructions > 1000000 || options_.bytes < 256 ||
            options_.bytes > (256u << 20)) {
            throw Failure({}, "invalid proof export resource limits", "E0401");
        }
        std::vector<std::pair<std::string, uint32_t>> roots;
        for (const auto& f : c_.semantics.functions) {
            if (f.syntax && !f.requirement && f.primitive == sem::Primitive::None) {
                ++name_counts_[f.qualified_name];
            }
        }
        for (const auto& root : options_.roots) {
            const auto name = root.ends_with(":asm") ? root.substr(0, root.size() - 4) : root;
            uint32_t found = 0;
            for (uint32_t i = 1; i < c_.semantics.functions.size(); ++i) {
                const auto& f = c_.semantics.functions[i];
                if (f.qualified_name != name || !f.syntax || f.requirement ||
                    f.primitive != sem::Primitive::None) {
                    continue;
                }
                if (found) {
                    throw Failure(f.span, "ambiguous proof root '" + name +
                                              "'; select an unambiguous wrapper function");
                }
                found = i;
            }
            if (!found) {
                throw Failure({}, "unknown executable proof root '" + name + "'");
            }
            roots.emplace_back(root, found);
        }
        std::sort(roots.begin(), roots.end());
        roots.erase(std::unique(roots.begin(), roots.end()), roots.end());
        for (const auto& [name, id] : roots) {
            const auto& def = c_.semantics.functions.at(id);
            const bool blocks = name.ends_with(":asm");
            const auto& source = c_.semantics.bodies.at(id);
            if (source.asm_blocks.empty() && !def.reference && !blocks) {
                p_.roots.push_back(function(id));
                continue;
            }
            const auto location =
                source.asm_blocks.empty() ? def.span : source.asm_blocks.front().template_span;
            if (options_.backend != Backend::Hol4 ||
                c_.module.target.architecture != Architecture::Arm64 ||
                !c_.module.target.layout.little_endian ||
                (c_.module.target.os != OperatingSystem::MacOS &&
                 c_.module.target.os != OperatingSystem::Linux)) {
                throw Failure(
                    location,
                    name +
                        ": asm proof export requires HOL4 and little-endian ARM64 macOS or Linux");
            }
            if (def.reference_active || def.unbuilt || !def.generics.empty() || !def.body_checked ||
                def.body_errors || def.poisoned || def.naked || def.external || def.staged ||
                source.asm_blocks.empty()) {
                throw Failure(location, name + ": expected a checked, concrete, active asm body");
            }
            if (p_.kernels.size() >= std::min<size_t>(options_.functions, 32)) {
                throw Failure(location, "machine export kernel budget exhausted", "E0900");
            }
            Kernel kernel{id, {}, {}, blocks};
            for (uint32_t i = 1; i < c_.module.functions.size(); ++i) {
                const auto& f = c_.module.functions[i];
                if (f.symbol == def.symbol && f.name == def.qualified_name && !f.external) {
                    if (kernel.machine) {
                        throw Failure(location, name + ": ambiguous ARM64 symbol");
                    }
                    kernel.machine = mir::FunctionId{i};
                }
            }
            if (!kernel.machine) {
                throw Failure(location, name + ": missing lowered ARM64 function");
            }
            if (!blocks && def.reference) {
                // A paired reference can carry the kernel's unsafe signature.
                // Its entire executable body still passes the ordinary operation checks.
                kernel.reference = function(def.reference.value, {}, {}, true);
                p_.roots.push_back(kernel.reference);
            }
            p_.kernels.push_back(kernel);
        }
        prepare_components();
        return std::move(p_);
    }

  private:
    Compilation& c_;
    const ProofExportOptions& options_;
    std::map<std::string, size_t> name_counts_;
    Program p_;
    std::map<uint32_t, TypeId> types_;
    std::map<TypeId, TypeId> option_types_;
    detail::TypeIdentities identities_{c_};
    std::map<std::string, cfg::FunctionId> functions_;
    std::set<uint32_t> active_types_;
    std::vector<std::string> chain_;
    std::vector<cfg::FunctionId> finished_;
    size_t instructions_ = 0;

    TypeId option_type(TypeId element) {
        if (const auto it = option_types_.find(element); it != option_types_.end()) {
            return it->second;
        }
        if (p_.types.size() > options_.instructions) {
            throw Failure({}, "proof export type budget exhausted", "E0900");
        }
        const auto id = TypeId{static_cast<uint32_t>(p_.types.size())};
        Type option;
        option.kind = TypeKind::Option;
        option.element = element;
        p_.types.push_back(std::move(option));
        option_types_.emplace(element, id);
        return id;
    }
    uint32_t out_local(Function& f, TypeId type, std::string name, SourceSpan span) {
        if (++instructions_ > options_.instructions) {
            throw Failure(span, "proof export instruction budget exhausted", "E0900");
        }
        const auto id = static_cast<uint32_t>(f.body.locals.size());
        cfg::Local<TypeId> storage;
        storage.type = option_type(type);
        storage.name = std::move(name);
        storage.span = span;
        f.body.locals.push_back(std::move(storage));
        return id;
    }

    TypeId type(sem::TypeId id) {
        if (auto it = types_.find(id.value); it != types_.end()) {
            return it->second;
        }
        if (p_.types.size() + active_types_.size() > options_.instructions) {
            throw Failure({}, "proof export type budget exhausted", "E0900");
        }
        if (active_types_.size() >= 128 || !active_types_.insert(id.value).second) {
            throw Failure({}, "recursive or excessively nested executable type");
        }
        const auto& source = c_.semantics.types[id];
        Type t;
        t.identity = source.name;
        using K = sem::TypeKind;
        if (id == sem::builtin(mir::Builtin::String) || id == sem::builtin(mir::Builtin::Bytes)) {
            t.kind = TypeKind::Bytes;
            t.element = type(sem::builtin(mir::Builtin::U8));
            t.identity = "bytes";
            t.name = "bytes";
            TypeId result{static_cast<uint32_t>(p_.types.size())};
            p_.types.push_back(std::move(t));
            types_[id.value] = result;
            active_types_.erase(id.value);
            return result;
        }
        switch (source.kind) {
        case K::Void:
            t.kind = TypeKind::Void;
            t.identity = "Void";
            break;
        case K::Bool:
            t.kind = TypeKind::Bool;
            t.identity = "Bool";
            break;
        case K::Integer: {
            t.kind = TypeKind::Integer;
            auto n = c_.semantics.types.numeric(id);
            t.bits = n.bits;
            t.is_signed = n.is_signed;
            if (!t.bits || t.bits > 64) {
                throw Failure({}, "unsupported integer width");
            }
            t.identity = std::string(t.is_signed ? "i" : "u") + std::to_string(t.bits);
            break;
        }
        case K::Record:
        case K::Tuple: {
            if (source.kind == K::Record &&
                (source.name == "core.FixedRegion" || source.name == "core.SubRegion")) {
                t.kind =
                    source.name == "core.FixedRegion" ? TypeKind::FixedRegion : TypeKind::SubRegion;
                t.plain_value = false;
                t.region_bound = true;
                break;
            }
            if (source.kind == K::Record && source.name == "core.Region") {
                t.kind = TypeKind::GrowableRegion;
                t.plain_value = false;
                t.region_bound = true;
                t.growable_bound = true;
                break;
            }
            t.kind = TypeKind::Record;
            const auto& record = c_.semantics.types.record(id);
            const bool span_pair = source.kind == K::Tuple && record.fields.size() == 2 &&
                                   record.fields[0].type == record.fields[1].type &&
                                   c_.semantics.types[record.fields[0].type].kind == K::Span &&
                                   c_.semantics.types.span(record.fields[0].type).writable;
            if (record.fields.size() > options_.instructions) {
                throw Failure({}, "proof export field budget exhausted", "E0900");
            }
            if (record.destructor || record.declared_destructor || record.union_layout ||
                (record.scoped && source.kind != K::Tuple) || record.simd || record.matrix ||
                record.group_block || record.closure || record.coroutine) {
                throw Failure(
                    {}, "record requires unsupported ownership, storage or execution semantics");
            }
            for (const auto& f : record.fields) {
                t.fields.push_back({f.name, type(f.type)});
                const auto kind = p_.type(t.fields.back().type).kind;
                if (kind == TypeKind::SubRegion) {
                    throw Failure({}, "subregions require whole local storage");
                }
                if (kind == TypeKind::Allocator) {
                    throw Failure({}, "allocator schedules require an ordinary input parameter");
                }
                t.plain_value &= p_.type(t.fields.back().type).plain_value;
                t.region_bound |= p_.type(t.fields.back().type).region_bound;
                t.growable_bound |= p_.type(t.fields.back().type).growable_bound;
                if (!span_pair && (kind == TypeKind::ReadSpan || writable_view(kind))) {
                    throw Failure({}, "stored span descriptors are not exportable");
                }
            }
            if ((record.scoped && !span_pair && !t.region_bound) ||
                (t.region_bound && source.kind != K::Tuple)) {
                throw Failure({}, "region handles must stay in local executable storage");
            }
            if (span_pair) {
                t.kind = TypeKind::SpanPair;
            }
            if (source.kind == K::Tuple) {
                t.identity = "tuple(";
                for (const auto& f : t.fields) {
                    t.identity += p_.type(f.type).identity + ";";
                }
                t.identity += ")";
            }
            break;
        }
        case K::Enum: {
            t.kind = TypeKind::Enum;
            const auto& enumeration = c_.semantics.types.enumeration(id);
            if (enumeration.variants.size() > options_.instructions) {
                throw Failure({}, "proof export variant budget exhausted", "E0900");
            }
            for (const auto& v : enumeration.variants) {
                auto payload = type(v.payload);
                const auto& payload_type = p_.type(payload);
                t.plain_value &= payload_type.plain_value;
                t.region_bound |= payload_type.region_bound;
                t.growable_bound |= payload_type.growable_bound;
                if (payload_type.region_bound) {
                    const auto expected = payload_type.growable_bound ? TypeKind::GrowableRegion
                                                                      : TypeKind::RegionLocal;
                    const bool result = expected == TypeKind::RegionLocal &&
                                        enumeration.family == mir::EnumFamily::Result &&
                                        t.variants.empty();
                    const bool optional = expected == TypeKind::GrowableRegion &&
                                          enumeration.family == mir::EnumFamily::Optional &&
                                          t.variants.size() == 1;
                    if ((!result && !optional) || payload_type.fields.size() != 1 ||
                        p_.type(payload_type.fields.front().type).kind != expected) {
                        throw Failure({}, "region values require a checked allocation result");
                    }
                }
                if (writable_view(payload_type.kind)) {
                    throw Failure({}, "stored span descriptors are not exportable");
                }
                t.variants.push_back({v.name, payload});
            }
            break;
        }
        case K::Array: {
            t.kind = TypeKind::Array;
            const auto a = c_.semantics.types.array(id);
            if (a.count.parameter) {
                throw Failure({}, "symbolic array lengths are not exportable");
            }
            t.count = a.count.value;
            t.element = type(a.element);
            t.plain_value = p_.type(t.element).plain_value;
            if (const auto kind = p_.type(t.element).kind;
                kind == TypeKind::ReadSpan || writable_view(kind) || kind == TypeKind::Allocator ||
                p_.type(t.element).region_bound) {
                throw Failure({}, "stored span descriptors are not exportable");
            }
            t.identity =
                "array(" + p_.type(t.element).identity + ";" + std::to_string(t.count) + ")";
            break;
        }
        case K::Span: {
            const auto span = c_.semantics.types.span(id);
            if (span.brand || c_.module.target.layout.integers.size_bits != 64) {
                throw Failure({}, "proof export needs an unbranded span on a 64-bit layout");
            }
            t.kind = span.writable ? TypeKind::WriteSpan : TypeKind::ReadSpan;
            t.plain_value = false;
            t.element = type(span.element);
            const auto element_kind = p_.type(t.element).kind;
            if (element_kind == TypeKind::ReadSpan || element_kind == TypeKind::Reference ||
                element_kind == TypeKind::Allocator || writable_view(element_kind) ||
                p_.type(t.element).region_bound) {
                throw Failure({}, "span elements must be plain values");
            }
            t.identity =
                (span.writable ? "writespan(" : "readspan(") + p_.type(t.element).identity + ")";
            break;
        }
        case K::Reference:
            t.kind = TypeKind::Reference;
            t.plain_value = false;
            if (const auto pointer = c_.semantics.types.pointer(id); pointer.owning) {
                t.element = type(pointer.element);
                if (!p_.type(t.element).plain_value ||
                    !c_.semantics.types.copyable(pointer.element) ||
                    c_.semantics.types.needs_drop(pointer.element)) {
                    throw Failure({}, "proof export needs a plain fixed-region payload");
                }
                t.kind = TypeKind::RegionLocal;
                t.region_bound = true;
            }
            // Only statically resolved Address instructions may produce reference locals.
            break;
        case K::Owner:
            if (c_.semantics.types.owner(id).kind != sem::OwnerKind::Allocator) {
                throw Failure({}, "type '" + source.name + "' has no executable proof model");
            }
            t.kind = TypeKind::Allocator;
            t.plain_value = false;
            break;
        default:
            throw Failure({}, "type '" + source.name + "' has no executable proof model");
        }
        t.name = identifier(t.identity);
        if (t.name.size() > 120) {
            t.name = "y_type_" + sha256_hex(t.identity).substr(0, 24);
        }
        TypeId result{static_cast<uint32_t>(p_.types.size())};
        p_.types.push_back(std::move(t));
        types_[id.value] = result;
        active_types_.erase(id.value);
        return result;
    }
    cfg::FunctionId function(uint32_t id, const std::vector<sem::Argument>& arguments = {},
                             SourceSpan call_span = {}, bool paired_reference = false) {
        const auto& definition = c_.semantics.functions.at(id);
        if (definition.generics.size() != arguments.size()) {
            throw Failure(call_span.file ? call_span : definition.span,
                          "generic export needs a nongeneric root and concrete call arguments");
        }
        sem::Substitution substitutions;
        std::string specialization;
        std::string key = std::to_string(id);
        for (size_t i = 0; i < arguments.size(); ++i) {
            const auto& argument = arguments[i];
            if (argument.type) {
                TypeId argument_type;
                try {
                    argument_type = type(argument.type);
                } catch (const Failure& failure) {
                    throw Failure(failure.span.file ? failure.span : call_span, failure.what(),
                                  failure.code);
                }
                if (p_.type(argument_type).kind == TypeKind::Reference ||
                    p_.type(argument_type).kind == TypeKind::Allocator ||
                    p_.type(argument_type).region_bound) {
                    throw Failure(call_span, "generic proof arguments must be executable values");
                }
            } else if (argument.size.parameter) {
                throw Failure(call_span, "generic proof arguments must have concrete sizes");
            }
            substitutions.emplace(definition.generics[i].value, argument);
            specialization += ":" + identities_.argument(argument);
            key += argument.type ? ":t" + std::to_string(argument.type.value)
                                 : ":n" + std::to_string(argument.size.value);
        }
        // A prior paired export must not authorize an unsafe helper in an
        // ordinary root, regardless of root order or cache hits.
        if (definition.staged || definition.dependent_metadata || definition.external ||
            definition.requirement || (definition.unsafe && !paired_reference) ||
            definition.gpu_entry || !definition.body_checked || definition.body_errors ||
            definition.poisoned) {
            throw Failure(
                call_span.file ? call_span : definition.span,
                "function is not a checked, safe executable definition with a direct body");
        }
        if (auto it = functions_.find(key); it != functions_.end()) {
            return it->second;
        }
        if (chain_.size() >= 128) {
            throw Failure(call_span, "proof export call graph depth exhausted", "E0900");
        }
        chain_.push_back(definition.qualified_name);
        try {
            if (p_.functions.size() > options_.functions) {
                throw Failure(definition.span, "proof export function budget exhausted", "E0900");
            }
            const auto& source = c_.semantics.bodies.at(id);
            if (source.locals.size() > options_.instructions * 4 ||
                source.blocks.size() > options_.instructions) {
                throw Failure(definition.span, "proof export CFG budget exhausted", "E0900");
            }
            size_t source_instructions = 0;
            for (const auto& block : source.blocks) {
                source_instructions += block.instructions.size();
                if (source_instructions > options_.instructions - instructions_) {
                    throw Failure(definition.span, "proof export instruction budget exhausted",
                                  "E0900");
                }
            }
            if (source.external || source.coroutine || source.blocks.size() < 2) {
                throw Failure(definition.span, "function has no ordinary executable body");
            }
            const cfg::FunctionId result{static_cast<uint32_t>(p_.functions.size())};
            auto& f = p_.functions.emplace_back();
            // Calls can refer back to this instance as soon as its signature is available.
            functions_.emplace(key, result);
            auto concrete = [&](sem::TypeId id) {
                return type(
                    substitutions.empty() ? id : c_.semantics.types.substitute(id, substitutions));
            };
            f.source_name = definition.qualified_name;
            f.body.name = source.name;
            f.body.span = source.span;
            const auto result_type = c_.semantics.types.substitute(source.result, substitutions);
            f.body.result = type(result_type);
            if (p_.type(f.body.result).kind == TypeKind::Allocator) {
                throw Failure(source.span, "allocator handles cannot be proof results");
            }
            if (p_.type(f.body.result).region_bound) {
                throw Failure(source.span,
                              "fixed-region values cannot be returned by proof functions");
            }
            f.identity = f.source_name + "(";
            for (const auto& input : source.parameters) {
                const auto native = c_.semantics.types.substitute(input.type, substitutions);
                auto t = type(native);
                if (p_.type(t).region_bound) {
                    throw Failure(source.span, "fixed-region values cannot be proof parameters");
                }
                if (input.convention == cfg::Convention::Out) {
                    if (!p_.type(t).plain_value || !c_.semantics.types.copyable(native) ||
                        c_.semantics.types.needs_drop(native)) {
                        throw Failure(source.span, "proof export needs a plain out parameter");
                    }
                    f.outs.emplace(uint32_t(f.body.parameters.size() + 1),
                                   OutParameter{option_type(t), {}});
                } else {
                    f.inputs.push_back(uint32_t(f.body.parameters.size() + 1));
                }
                if (p_.type(t).kind == TypeKind::Reference) {
                    throw Failure(source.span, "reference parameters are not exportable");
                }
                if (p_.type(t).kind == TypeKind::Allocator &&
                    input.convention == cfg::Convention::Inout) {
                    throw Failure(source.span, "allocator schedules require an ordinary input");
                }
                if (p_.type(t).kind == TypeKind::ReadSpan &&
                    input.convention == cfg::Convention::Inout) {
                    throw Failure(source.span, "inout span descriptors are not exportable");
                }
                if (p_.type(t).kind == TypeKind::SpanPair ||
                    (p_.type(t).kind == TypeKind::WriteSpan &&
                     input.convention != cfg::Convention::Owned)) {
                    throw Failure(source.span,
                                  "proof export requires a by-value writable span input");
                }
                f.body.parameters.push_back({input.name, input.label, t, input.convention});
                f.identity += std::to_string(static_cast<int>(input.convention)) + ":" +
                              p_.type(t).identity + ";";
                if (input.convention == cfg::Convention::Inout) {
                    f.inouts.push_back(uint32_t(f.body.parameters.size()));
                }
            }
            f.fallible_out =
                !f.outs.empty() && c_.semantics.types[result_type].kind == sem::TypeKind::Enum &&
                c_.semantics.types.enumeration(result_type).family == mir::EnumFamily::Result;
            if (writable_view(p_.type(f.body.result).kind)) {
                const auto& sources = source.borrow_contract.sources;
                if (sources.size() != 1 || !sources.front().path.empty() ||
                    sources.front().input >= f.body.parameters.size()) {
                    throw Failure(source.span,
                                  "writable view results need one whole input as backing");
                }
                f.returned_span_input = sources.front().input + 1;
                const auto& input = f.body.parameters[f.returned_span_input - 1];
                if (p_.type(input.type).kind != TypeKind::WriteSpan &&
                    !(input.convention == cfg::Convention::Inout &&
                      p_.type(input.type).kind == TypeKind::Array)) {
                    throw Failure(
                        source.span,
                        "writable view results need a writable span or inout array input");
                }
            }
            f.identity += ")->" + p_.type(f.body.result).identity + specialization;
            f.name = identifier(f.source_name) + "_" + sha256_hex(f.identity).substr(0, 12);
            f.interface_name = (specialization.empty() && name_counts_.at(f.source_name) == 1
                                    ? identifier(f.source_name)
                                    : f.name) +
                               "_exec";
            f.body.locals.clear();
            f.body.locals.emplace_back();
            std::set<uint32_t> out_address_locals;
            for (const auto& block : source.blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op == cfg::Op::OutAddress && in.result) {
                        out_address_locals.insert(in.result.value);
                    }
                }
            }
            for (size_t i = 1; i < source.locals.size(); ++i) {
                const auto& l = source.locals[i];
                cfg::Local<TypeId> local;
                // An OutAddress has no prover value. Keep its place separately.
                if (!out_address_locals.contains(uint32_t(i))) {
                    local.type = concrete(l.type);
                }
                local.name = l.name;
                local.span = l.span;
                local.origin = l.origin;
                local.convention = l.convention;
                f.body.locals.push_back(std::move(local));
            }
            for (auto& [input, out] : f.outs) {
                const auto& param = f.body.parameters[input - 1];
                const auto& t = p_.type(param.type);
                if (t.kind == TypeKind::Record && !t.fields.empty()) {
                    // Interning an option can grow the type table.
                    const auto fields = t.fields;
                    for (const auto& field : fields) {
                        out.slots.push_back(
                            out_local(f, field.type, param.name + "." + field.name, source.span));
                    }
                } else {
                    out.slots.push_back(out_local(f, param.type, param.name, source.span));
                }
                f.empty_out_slots.insert(out.slots.begin(), out.slots.end());
            }
            for (size_t i = 0; i < f.body.parameters.size(); ++i) {
                if (p_.type(f.body.parameters[i].type).kind != TypeKind::WriteSpan) {
                    continue;
                }
                const auto span = c_.semantics.types.span(
                    c_.semantics.types.substitute(source.parameters[i].type, substitutions));
                cfg::Local<TypeId> backing;
                backing.type = type(c_.semantics.types.span(span.element, false));
                backing.name = f.body.parameters[i].name + "_backing";
                backing.span = source.span;
                f.span_inputs.emplace(uint32_t(i + 1), uint32_t(f.body.locals.size()));
                f.body.locals.push_back(std::move(backing));
            }
            f.body.blocks = source.blocks;
            std::vector<cfg::Instruction> size_inputs;
            for (const auto& [local, parameter] : c_.semantics.body_scalar_inputs.at(id)) {
                auto value = c_.semantics.types.substitute(
                    sem::Argument{{}, sem::Size{0, parameter}}, substitutions);
                if (value.type || value.size.parameter) {
                    throw Failure(f.body.locals.at(local.value).span,
                                  "symbolic size input has no executable proof model");
                }
                cfg::Instruction constant;
                constant.op = cfg::Op::Constant;
                constant.result = local;
                constant.span = f.body.locals.at(local.value).span;
                constant.integer = value.size.value;
                size_inputs.push_back(std::move(constant));
            }
            auto& entry = f.body.blocks[1].instructions;
            entry.insert(entry.begin(), size_inputs.begin(), size_inputs.end());
            std::vector<uint32_t> pending{1};
            std::set<uint32_t> seen;
            while (!pending.empty()) {
                auto b = pending.back();
                pending.pop_back();
                if (!b || b >= f.body.blocks.size()) {
                    throw Failure(source.span, "malformed executable CFG edge", "E0901");
                }
                if (!seen.insert(b).second) {
                    continue;
                }
                f.blocks.push_back(b);
                for (auto next : successors(f.body.blocks[b])) {
                    pending.push_back(next);
                }
            }
            std::sort(f.blocks.begin(), f.blocks.end());
            for (auto b : f.blocks) {
                auto& block = f.body.blocks[b];
                if (block.instructions.size() > 1024) {
                    throw Failure(
                        definition.span,
                        "proof block exceeds 1024 instructions; extract a helper function",
                        "E0900");
                }
                for (auto& in : block.instructions) {
                    if (++instructions_ > options_.instructions) {
                        throw Failure(in.span, "proof export instruction budget exhausted",
                                      "E0900");
                    }
                    if (in.op == cfg::Op::Constant && in.blob) {
                        in.text = std::string(c_.metaprogramming.blobs.get(in.blob));
                        in.blob = {};
                    }
                    validate_instruction(f, in, substitutions, source);
                }
                const auto k = block.terminator.kind;
                if (k != cfg::TermKind::Jump && k != cfg::TermKind::Branch &&
                    k != cfg::TermKind::Return && k != cfg::TermKind::Unreachable) {
                    throw Failure(block.terminator.span, "unsupported executable terminator");
                }
            }
            validate_types(f);
            validate_region_backing(f);
            prepare_allocators(f);
            prepare_out_commits(f);
            prepare_span_roots(f);
            prepare_subregions(f);
            prepare(f);
            prepare_interface(f);
            finished_.push_back(result);
            chain_.pop_back();
            return result;
        } catch (const Failure& e) {
            const auto current = chain_.back();
            chain_.pop_back();
            if (current == "raw.read_value" && call_span.file && e.code == "E0408") {
                throw Failure(call_span,
                              current +
                                  " uses raw pointer access. For integers, use "
                                  "core.load_be or core.load_le with the intended byte order");
            }
            throw Failure(e.span.file ? e.span : definition.span, current + ": " + e.what(),
                          e.code);
        }
    }
    void prepare_components() {
        std::vector<std::vector<cfg::FunctionId>> callers(p_.functions.size());
        for (auto id : finished_) {
            for (auto dependency : p_.functions[id.value].dependencies) {
                callers[dependency.value].push_back(id);
            }
        }
        std::vector<bool> seen(p_.functions.size());
        for (auto it = finished_.rbegin(); it != finished_.rend(); ++it) {
            if (seen[it->value]) {
                continue;
            }
            std::vector<cfg::FunctionId> component;
            std::vector<cfg::FunctionId> pending{*it};
            seen[it->value] = true;
            while (!pending.empty()) {
                auto id = pending.back();
                pending.pop_back();
                component.push_back(id);
                for (auto next : callers[id.value]) {
                    if (!seen[next.value]) {
                        seen[next.value] = true;
                        pending.push_back(next);
                    }
                }
            }
            std::sort(component.begin(), component.end(), [&](auto a, auto b) {
                return p_.functions[a.value].identity < p_.functions[b.value].identity;
            });
            if (component.size() > 64) {
                throw Failure(p_.functions[component.front().value].body.span,
                              "recursive proof component exceeds 64 functions", "E0900");
            }
            p_.components.push_back(std::move(component));
        }
        std::reverse(p_.components.begin(), p_.components.end());
        for (size_t i = 0; i < p_.components.size(); ++i) {
            for (auto id : p_.components[i]) {
                p_.functions[id.value].component = i;
            }
        }
    }
    void record_region_call(Function& f, cfg::Instruction& in, RegionOperation op,
                            const cfg::Function<sem::TypeId>& source,
                            const sem::Substitution& substitutions) {
        const bool allocate = op == RegionOperation::TryNew || op == RegionOperation::New;
        const auto layout = c_.module.target.layout;
        auto& types = c_.semantics.types;
        if (!in.result ||
            in.operands.size() != (allocate || op == RegionOperation::TryOpen ? 2u : 1u)) {
            throw Failure(in.span, "malformed region call", "E0901");
        }
        if (layout.data_pointer != PointerLayout{} || layout.function_pointer != PointerLayout{} ||
            layout.integers.size_bits != 64 || layout.integers.default_bits != 64 ||
            layout.integer(64).alignment != 8) {
            throw Failure(in.span, "fixed-region export requires a 64-bit core layout");
        }
        RegionCall call{op};
        if (op == RegionOperation::Open || allocate) {
            auto native =
                types.substitute(source.locals.at(in.operands.back().value).type, substitutions);
            if (op == RegionOperation::Open) {
                if (types[native].kind != sem::TypeKind::Reference ||
                    !types.pointer(native).writable) {
                    throw Failure(in.span, "fixed-region backing needs a writable array");
                }
                native = types.pointer(native).element;
                if (types[native].kind != sem::TypeKind::Array ||
                    !types.integer(types.array(native).element)) {
                    throw Failure(in.span, "fixed-region backing needs a concrete integer array");
                }
            }
            cfg::LayoutQuery<sem::Types, sem::TypeId> layouts(types, layout);
            const auto storage = layouts.layout(native);
            if (!storage || storage->size > INT64_MAX) {
                throw Failure(in.span, "fixed-region export needs a concrete size and alignment");
            }
            call.size = storage->size;
            call.alignment = storage->alignment;
        }
        if (!f.region_calls.emplace(in.result.value, call).second) {
            throw Failure(in.span, "rebound fixed-region call result", "E0901");
        }
        in.callee = {};
    }

    void validate_instruction(Function& f, cfg::Instruction& in,
                              const sem::Substitution& substitutions,
                              const cfg::Function<sem::TypeId>& source) {
        auto local = [&](cfg::LocalId id) {
            if (!id || id.value >= f.body.locals.size()) {
                throw Failure(in.span, "malformed executable local", "E0901");
            }
        };
        if (in.result) {
            local(in.result);
        }
        for (auto id : in.operands) {
            local(id);
        }
        for (auto id : in.outputs) {
            local(id);
        }
        using enum cfg::Op;
        switch (in.op) {
        case Constant:
        case Load:
        case Move:
        case Store:
        case Drop:
        case Unary:
        case Binary:
        case Cast:
        case Assert:
        case Trap:
        case Construct:
        case ArrayRepeat:
        case Variant:
        case Tag:
        case PlaceTag:
        case ExtractPayload:
        case Unpack:
        case SpanCount:
        case SpanReborrow:
        case SpanFromArray:
        case SpanSplit:
        case SpanReadOnly:
        case OutCommit:
            break;
        case Raw: {
            if (in.raw == cfg::RawOp::SliceRead) {
                break;
            }
            const auto& contract = cfg::raw_contract(in.raw);
            if (!cfg::raw_bits(in.raw) && in.raw != cfg::RawOp::LoadBe &&
                in.raw != cfg::RawOp::LoadLe) {
                throw Failure(in.span,
                              std::string(contract.name) + " has no executable proof model");
            }
            // Check the concrete intrinsic signature before erasing semantic type IDs.
            auto& types = c_.semantics.types;
            sem::TypeId element{in.element_type.value};
            if (!types.valid(element) || in.target_type || !in.result ||
                in.operands.size() != contract.parameters.size()) {
                throw Failure(in.span, "malformed integer operation", "E0901");
            }
            element = types.substitute(element, substitutions);
            auto matches = [&](cfg::LocalId id, cfg::RawShape shape) {
                const auto actual =
                    types.substitute(source.locals.at(id.value).type, substitutions);
                return cfg::raw_matches(types, actual, shape, element, {});
            };
            if (!types.integer(element) || !matches(in.result, contract.result)) {
                throw Failure(in.span, "malformed integer operation result", "E0901");
            }
            for (size_t i = 0; i < in.operands.size(); ++i) {
                if (!matches(in.operands[i], contract.parameters[i])) {
                    throw Failure(in.span, "malformed integer operation operand", "E0901");
                }
            }
            break;
        }
        case Address:
            if (!in.result || !f.addresses.emplace(in.result.value, in.place).second) {
                throw Failure(in.span, "rebound executable reference");
            }
            break;
        case OutAddress: {
            if (!in.result || f.out_addresses.contains(in.result.value)) {
                throw Failure(in.span, "rebound out address", "E0901");
            }
            if (!in.place.base.is_local() ||
                (!in.place.projections.empty() &&
                 (!f.outs.contains(in.place.base.value) || in.place.projections.size() != 1 ||
                  in.place.projections.front().kind != cfg::ProjectionKind::Field))) {
                throw Failure(in.span, "proof export needs an out local or direct out field");
            }
            const auto t = p_.place_type(f, in.place);
            auto pending = out_local(f, t, "", in.span);
            f.out_addresses.emplace(in.result.value, OutArgument{in.place, pending});
            break;
        }
        case Call: {
            auto definition = c_.semantics.definition_of(in.callee);
            if (!definition) {
                throw Failure(in.span, "indirect executable call");
            }
            const auto& target = c_.semantics.functions.at(definition->value);
            if (auto op = region_operation(target.qualified_name)) {
                if (!target.body_checked || target.body_errors || target.external ||
                    target.unsafe) {
                    throw Failure(in.span, "fixed-region export requires checked core operations");
                }
                record_region_call(f, in, *op, source, substitutions);
                break;
            }
            std::vector<sem::Argument> arguments;
            if (auto found = c_.semantics.body_generic_calls.find(in.callee.value);
                found != c_.semantics.body_generic_calls.end()) {
                for (auto argument : c_.semantics.info[found->second.value].arguments) {
                    arguments.push_back(c_.semantics.types.substitute(argument, substitutions));
                }
            }
            auto callee = function(definition->value, arguments, in.span);
            const auto& parameters = p_.functions[callee.value].body.parameters;
            if (parameters.size() != in.operands.size()) {
                throw Failure(in.span, "malformed executable call arity", "E0901");
            }
            if (std::any_of(parameters.begin(), parameters.end(), [&](const auto& input) {
                    return p_.type(input.type).kind == TypeKind::Allocator;
                })) {
                throw Failure(in.span, "allocator parameters require an executable proof root");
            }
            in.callee = callee;
            f.dependencies.push_back(callee);
            break;
        }
        default:
            throw Failure(in.span, "runtime operation " +
                                       std::to_string(static_cast<unsigned>(in.op)) +
                                       " has no executable proof model");
        }
    }
    void validate_region_call(const Function& f, const cfg::Instruction& in, TypeId dest) const {
        const auto op = f.region_calls.at(in.result.value).op;
        const auto& result = p_.type(dest);
        if (op == RegionOperation::TryOpen) {
            const auto& capacity = p_.type(f.body.locals[in.operands[0].value].type);
            const auto& allocator = p_.type(f.body.locals[in.operands[1].value].type);
            if (capacity.kind != TypeKind::Integer || !capacity.is_signed || capacity.bits != 64 ||
                allocator.kind != TypeKind::Allocator || result.kind != TypeKind::Enum ||
                !result.growable_bound || result.variants.size() != 2) {
                throw Failure(in.span, "malformed growable-region open", "E0901");
            }
            return;
        }
        const auto actual = f.addresses.find(in.operands.front().value);
        if (actual == f.addresses.end()) {
            throw Failure(in.span, "fixed-region calls need a statically known place");
        }
        const auto place = p_.resolve(f, actual->second);
        const auto& receiver = p_.type(p_.place_type(f, place));
        if (!place.projections.empty()) {
            throw Failure(in.span, "fixed-region calls need a whole local place");
        }
        bool valid = false;
        if (op == RegionOperation::Open) {
            if (place.base.value <= f.body.parameters.size()) {
                throw Failure(in.span, "fixed-region proof backing must be a local array");
            }
            valid = receiver.kind == TypeKind::Array && result.kind == TypeKind::FixedRegion;
        } else if (receiver.kind == TypeKind::FixedRegion || receiver.kind == TypeKind::SubRegion ||
                   receiver.kind == TypeKind::GrowableRegion) {
            switch (op) {
            case RegionOperation::OpenSub:
                valid =
                    receiver.kind != TypeKind::GrowableRegion && result.kind == TypeKind::SubRegion;
                break;
            case RegionOperation::Remaining:
                valid = receiver.kind != TypeKind::GrowableRegion &&
                        result.kind == TypeKind::Integer && result.is_signed && result.bits == 64;
                break;
            case RegionOperation::New:
            case RegionOperation::TryNew: {
                const auto payload = f.body.locals.at(in.operands[1].value).type;
                auto local_for = [&](TypeId id) {
                    const auto& t = p_.type(id);
                    return t.kind == TypeKind::RegionLocal && t.element == payload;
                };
                if (op == RegionOperation::New) {
                    valid = local_for(dest);
                } else if (result.kind == TypeKind::Enum && result.region_bound &&
                           result.variants.size() == 2) {
                    const auto& ok = p_.type(result.variants[0].payload);
                    const auto& err = p_.type(result.variants[1].payload);
                    valid = ok.fields.size() == 1 && local_for(ok.fields.front().type) &&
                            err.fields.size() == 1 && err.fields.front().type == payload;
                }
                break;
            }
            case RegionOperation::Open:
            case RegionOperation::TryOpen:
                break;
            }
        }
        if (!valid) {
            throw Failure(in.span, "malformed fixed-region call types", "E0901");
        }
    }
    void validate_types(const Function& f) const {
        auto local = [&](cfg::LocalId id, SourceSpan span) {
            if (!id || id.value >= f.body.locals.size()) {
                throw Failure(span, "malformed executable local", "E0901");
            }
            return f.body.locals[id.value].type;
        };
        auto require = [](bool valid, SourceSpan span) {
            if (!valid) {
                throw Failure(span, "malformed executable instruction types or arity", "E0901");
            }
        };
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                if (in.op != cfg::Op::Call) {
                    for (auto operand : in.operands) {
                        require(!f.out_addresses.contains(operand.value), in.span);
                    }
                }
                auto operand = [&](size_t n) { return local(in.operands.at(n), in.span); };
                auto dest = in.result ? local(in.result, in.span) : TypeId{};
                auto arity = [&](size_t n) { require(in.operands.size() == n, in.span); };
                auto same_result = [&](TypeId expected) {
                    require(in.result && dest == expected, in.span);
                };
                auto signed_index = [&](TypeId id) {
                    const auto& t = p_.type(id);
                    return t.kind == TypeKind::Integer && t.is_signed && t.bits == 64;
                };
                auto check_write = [&](const cfg::Place& raw) {
                    const auto place = p_.resolve(f, raw);
                    if (place.projections.empty()) {
                        return;
                    }
                    auto kind = p_.type(local(cfg::LocalId{place.base.value}, in.span)).kind;
                    require(kind != TypeKind::ReadSpan, in.span);
                    if (writable_view(p_.type(p_.place_type(f, place)).kind)) {
                        throw Failure(
                            in.span,
                            "rebinding a writable view in a stored field is not exportable");
                    }
                };
                using enum cfg::Op;
                switch (in.op) {
                case Constant:
                    arity(0);
                    require(in.result && (p_.type(dest).kind == TypeKind::Integer ||
                                          p_.type(dest).kind == TypeKind::Bool ||
                                          p_.type(dest).kind == TypeKind::Void ||
                                          p_.type(dest).kind == TypeKind::Bytes),
                            in.span);
                    break;
                case Load:
                case Move:
                case PlaceTag:
                case Address: {
                    arity(0);
                    auto t = p_.place_type(f, in.place);
                    if (in.op == Address) {
                        require(in.result && p_.type(dest).kind == TypeKind::Reference, in.span);
                    } else if (in.op == PlaceTag) {
                        require(in.result && p_.type(t).kind == TypeKind::Enum &&
                                    p_.type(dest).kind == TypeKind::Integer,
                                in.span);
                    } else {
                        same_result(t);
                    }
                    break;
                }
                case Store:
                    arity(1);
                    check_write(in.place);
                    require(!in.result && operand(0) == p_.place_type(f, in.place), in.span);
                    break;
                case OutAddress:
                    arity(0);
                    require(in.result && f.out_addresses.contains(in.result.value), in.span);
                    break;
                case OutCommit:
                    require(!f.out_addresses.empty() && !in.result && in.operands.size() <= 1,
                            in.span);
                    (void)p_.place_type(f, in.place);
                    break;
                case SpanCount:
                case SpanReborrow: {
                    arity(0);
                    auto span = p_.place_type(f, in.place);
                    const auto kind = p_.type(span).kind;
                    require(kind == TypeKind::ReadSpan || kind == TypeKind::WriteSpan, in.span);
                    if (in.op == SpanCount) {
                        require(in.result && signed_index(dest), in.span);
                    } else {
                        same_result(span);
                    }
                    break;
                }
                case SpanFromArray: {
                    arity(1);
                    const auto source = f.addresses.find(in.operands.front().value);
                    require(source != f.addresses.end(), in.span);
                    const auto& array = p_.type(p_.place_type(f, source->second));
                    const auto& span = p_.type(dest);
                    require(
                        array.kind == TypeKind::Array &&
                            (span.kind == TypeKind::ReadSpan || span.kind == TypeKind::WriteSpan) &&
                            span.element == array.element && array.count <= INT64_MAX,
                        in.span);
                    break;
                }
                case SpanSplit: {
                    arity(2);
                    const auto& pair = p_.type(dest);
                    require(p_.type(operand(0)).kind == TypeKind::WriteSpan &&
                                signed_index(operand(1)) && pair.kind == TypeKind::SpanPair &&
                                pair.fields[0].type == operand(0),
                            in.span);
                    break;
                }
                case SpanReadOnly:
                    arity(1);
                    require(p_.type(operand(0)).kind == TypeKind::WriteSpan &&
                                p_.type(dest).kind == TypeKind::ReadSpan &&
                                p_.type(operand(0)).element == p_.type(dest).element,
                            in.span);
                    break;
                case Raw: {
                    if (in.raw != cfg::RawOp::SliceRead) {
                        break; // Integer operations were checked before type erasure.
                    }
                    arity(3);
                    const auto span = operand(0);
                    require(p_.type(span).kind == TypeKind::ReadSpan && signed_index(operand(1)) &&
                                signed_index(operand(2)),
                            in.span);
                    same_result(span);
                    break;
                }
                case Drop:
                    if (in.place.base.is_global()) {
                        throw Failure(in.span, "global storage is not exportable");
                    }
                    if (f.out_addresses.contains(in.place.base.value)) {
                        // The call-only address has no value in the proof model.
                        require(in.place.projections.empty(), in.span);
                        break;
                    }
                    if (in.place.base.value &&
                        p_.type(local(cfg::LocalId{in.place.base.value}, in.span)).kind !=
                            TypeKind::Reference) {
                        (void)p_.place_type(f, in.place);
                    }
                    if (f.outs.contains(in.place.base.value)) {
                        require(
                            in.drop_mode == cfg::DropMode::IfLive &&
                                (in.place.projections.empty() ||
                                 (in.place.projections.size() == 1 &&
                                  in.place.projections.front().kind == cfg::ProjectionKind::Field)),
                            in.span);
                    }
                    break;
                case Binary: {
                    arity(2);
                    const auto& a = p_.type(operand(0));
                    bool comparison =
                        in.binary == cfg::Binary::Equal || in.binary == cfg::Binary::NotEqual ||
                        in.binary == cfg::Binary::Less || in.binary == cfg::Binary::LessEqual ||
                        in.binary == cfg::Binary::Greater || in.binary == cfg::Binary::GreaterEqual;
                    bool shift =
                        in.binary == cfg::Binary::ShiftLeft || in.binary == cfg::Binary::ShiftRight;
                    require(a.kind == TypeKind::Integer || a.kind == TypeKind::Bool, in.span);
                    require(shift ? p_.type(operand(1)).kind == TypeKind::Integer
                                  : operand(0) == operand(1),
                            in.span);
                    if (comparison) {
                        require(in.result && p_.type(dest).kind == TypeKind::Bool, in.span);
                    } else {
                        same_result(operand(0));
                    }
                    break;
                }
                case Unary:
                    arity(1);
                    same_result(operand(0));
                    require(in.unary == cfg::Unary::Negate || in.unary == cfg::Unary::Not ||
                                in.unary == cfg::Unary::Complement,
                            in.span);
                    break;
                case Cast:
                    arity(1);
                    require(bool(in.result), in.span);
                    break;
                case Assert:
                    // Introspected comparisons retain lhs/rhs for trap diagnostics.
                    require(in.operands.size() == 1 || in.operands.size() == 3, in.span);
                    require(p_.type(operand(0)).kind == TypeKind::Bool, in.span);
                    break;
                case Trap:
                    arity(0);
                    break;
                case Construct:
                case Variant: {
                    require(bool(in.result), in.span);
                    const auto& t = p_.type(dest);
                    if (t.kind == TypeKind::Array) {
                        arity(t.count);
                        for (auto id : in.operands) {
                            require(local(id, in.span) == t.element, in.span);
                        }
                    } else {
                        const Type* record = &t;
                        if (in.op == Variant) {
                            require(t.kind == TypeKind::Enum && in.variant < t.variants.size(),
                                    in.span);
                            record = &p_.type(t.variants[in.variant].payload);
                        }
                        require(record->kind == TypeKind::Record ||
                                    (in.op == Construct && record->kind == TypeKind::SpanPair),
                                in.span);
                        arity(record->fields.size());
                        for (size_t i = 0; i < in.operands.size(); ++i) {
                            require(operand(i) == record->fields[i].type, in.span);
                        }
                    }
                    break;
                }
                case ArrayRepeat:
                    arity(1);
                    require(in.result && p_.type(dest).kind == TypeKind::Array &&
                                operand(0) == p_.type(dest).element,
                            in.span);
                    break;
                case Tag:
                case ExtractPayload: {
                    arity(1);
                    const auto& t = p_.type(operand(0));
                    require(t.kind == TypeKind::Enum && in.result, in.span);
                    if (in.op == Tag) {
                        require(p_.type(dest).kind == TypeKind::Integer, in.span);
                    } else {
                        require(in.variant < t.variants.size(), in.span);
                        same_result(t.variants[in.variant].payload);
                    }
                    break;
                }
                case Unpack: {
                    arity(1);
                    const auto& t = p_.type(operand(0));
                    require((t.kind == TypeKind::Record || t.kind == TypeKind::SpanPair) &&
                                t.fields.size() == in.outputs.size(),
                            in.span);
                    for (size_t i = 0; i < in.outputs.size(); ++i) {
                        require(local(in.outputs[i], in.span) == t.fields[i].type, in.span);
                    }
                    break;
                }
                case Call: {
                    if (!in.callee) {
                        validate_region_call(f, in, dest);
                        break;
                    }
                    const auto& callee = p_.functions.at(in.callee.value);
                    arity(callee.body.parameters.size());
                    for (size_t i = 0; i < in.operands.size(); ++i) {
                        auto t = operand(i);
                        const auto convention = callee.body.parameters[i].convention;
                        const auto out = f.out_addresses.find(in.operands[i].value);
                        require((convention == cfg::Convention::Out) ==
                                    (out != f.out_addresses.end()),
                                in.span);
                        if (convention == cfg::Convention::Out) {
                            t = p_.place_type(f, out->second.place);
                        } else if (convention != cfg::Convention::Owned) {
                            auto it = f.addresses.find(in.operands[i].value);
                            require(it != f.addresses.end(), in.span);
                            if (callee.body.parameters[i].convention == cfg::Convention::Inout) {
                                check_write(it->second);
                            }
                            t = p_.place_type(f, it->second);
                        }
                        require(t == callee.body.parameters[i].type, in.span);
                    }
                    if (in.result) {
                        same_result(callee.body.result);
                    }
                    break;
                }
                default:
                    throw Failure(in.span, "unsupported executable instruction");
                }
            }
            const auto& term = f.body.blocks[b].terminator;
            if (term.kind == cfg::TermKind::Branch) {
                require(p_.type(local(term.value, term.span)).kind == TypeKind::Bool, term.span);
            }
            if (term.kind == cfg::TermKind::Return &&
                p_.type(f.body.result).kind != TypeKind::Void) {
                require(local(term.value, term.span) == f.body.result, term.span);
            }
        }
    }
    void validate_region_backing(const Function& f) const {
        if (f.region_calls.empty()) {
            return;
        }
        std::set<uint32_t> storage, open_addresses;
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                if (in.op == cfg::Op::Call && !in.callee &&
                    f.region_calls.at(in.result.value).op == RegionOperation::Open) {
                    const auto address = in.operands.front().value;
                    storage.insert(p_.resolve(f, f.addresses.at(address)).base.value);
                    open_addresses.insert(address);
                }
            }
        }
        auto reject = [](SourceSpan span) {
            throw Failure(span, "fixed-region backing bytes cannot be observed by exported code");
        };
        // A fixed-region header contains native addresses. The model stores offsets and
        // payload values, so backing arrays must be private to the modeled region operations.
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                if (in.place.base.is_local() && storage.contains(in.place.base.value) &&
                    !(in.op == cfg::Op::Drop ||
                      (in.op == cfg::Op::Store && in.place.projections.empty()) ||
                      (in.op == cfg::Op::Address && open_addresses.contains(in.result.value)))) {
                    reject(in.span);
                }
                if (in.place.base.is_local() && open_addresses.contains(in.place.base.value) &&
                    (in.op != cfg::Op::Drop || !in.place.projections.empty())) {
                    reject(in.span);
                }
                for (auto operand : in.operands) {
                    const bool opens =
                        in.op == cfg::Op::Call && !in.callee &&
                        f.region_calls.at(in.result.value).op == RegionOperation::Open;
                    if (storage.contains(operand.value) ||
                        (open_addresses.contains(operand.value) && !opens)) {
                        reject(in.span);
                    }
                }
            }
            const auto& term = f.body.blocks[b].terminator;
            if (storage.contains(term.value.value) || open_addresses.contains(term.value.value)) {
                reject(term.span);
            }
        }
    }
    void prepare_allocators(Function& f) const {
        auto tracked = [&](uint32_t local) {
            const auto& t = p_.type(f.body.locals.at(local).type);
            return t.kind == TypeKind::Allocator || t.growable_bound;
        };
        if (std::none_of(f.body.locals.begin(), f.body.locals.end(), [&](const auto& local) {
                const auto& t = p_.type(local.type);
                return t.kind == TypeKind::Allocator || t.growable_bound;
            })) {
            return;
        }
        LocalOrigins origins(f.body.locals.size(),
                             "growable regions with different allocator inputs cannot join");
        for (auto input : f.inputs) {
            if (p_.type(f.body.parameters[input - 1].type).kind == TypeKind::Allocator) {
                origins.assign(input, input, f.body.span);
            }
        }
        // Optional<Region> and its success payload carry the same allocator as the region.
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                using enum cfg::Op;
                const auto dst = in.result.value;
                if (in.op == Store && tracked(in.operands.front().value)) {
                    origins.connect(p_.resolve(f, in.place).base.value, in.operands.front().value,
                                    in.span);
                } else if (in.op == Unpack && tracked(in.operands.front().value)) {
                    for (auto output : in.outputs) {
                        if (tracked(output.value)) {
                            origins.connect(output.value, in.operands.front().value, in.span);
                        }
                    }
                } else if (dst && tracked(dst)) {
                    switch (in.op) {
                    case Load:
                    case Move:
                        origins.connect(dst, p_.resolve(f, in.place).base.value, in.span);
                        break;
                    case Construct:
                    case Variant:
                    case ExtractPayload:
                        for (auto operand : in.operands) {
                            if (tracked(operand.value)) {
                                origins.connect(dst, operand.value, in.span);
                            }
                        }
                        break;
                    case Call:
                        if (!in.callee && f.region_calls.at(dst).op == RegionOperation::TryOpen) {
                            origins.connect(dst, in.operands[1].value, in.span);
                            break;
                        }
                        [[fallthrough]];
                    default:
                        throw Failure(in.span, "operation cannot establish allocator provenance");
                    }
                }
            }
        }
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                if (in.op != cfg::Op::Call || in.callee) {
                    continue;
                }
                auto& call = f.region_calls.at(in.result.value);
                if (call.op == RegionOperation::TryOpen) {
                    call.allocator = origins.origin(in.operands[1].value);
                } else if (call.op == RegionOperation::New || call.op == RegionOperation::TryNew) {
                    const auto place = p_.resolve(f, f.addresses.at(in.operands.front().value));
                    if (p_.type(f.body.locals[place.base.value].type).kind !=
                        TypeKind::GrowableRegion) {
                        continue;
                    }
                    call.allocator = origins.origin(place.base.value);
                } else {
                    continue;
                }
                if (!call.allocator) {
                    throw Failure(in.span, "growable-region requests need a known allocator input");
                }
            }
        }
    }
    void prepare_out_commits(Function& f) const {
        if (f.out_addresses.empty()) {
            return;
        }
        std::map<uint32_t, const cfg::Instruction*> result_calls;
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                if (in.op == cfg::Op::Call && in.callee && in.result &&
                    p_.functions.at(in.callee.value).fallible_out) {
                    if (!result_calls.emplace(in.result.value, &in).second) {
                        throw Failure(in.span, "out call result has multiple definitions", "E0901");
                    }
                }
            }
        }
        for (auto b : f.blocks) {
            const cfg::Instruction* preceding = nullptr;
            for (auto& in : f.body.blocks[b].instructions) {
                if (in.op != cfg::Op::OutCommit) {
                    preceding = in.op == cfg::Op::Call && in.callee ? &in : nullptr;
                    continue;
                }
                auto call = preceding;
                if (!in.operands.empty()) {
                    auto found = result_calls.find(in.operands.front().value);
                    call = found == result_calls.end() ? nullptr : found->second;
                }
                if (call) {
                    const auto& callee = p_.functions.at(call->callee.value);
                    if (callee.fallible_out == !in.operands.empty()) {
                        for (const auto& [input, out] : callee.outs) {
                            const auto& actual =
                                f.out_addresses.at(call->operands[input - 1].value);
                            if (cfg::same_place(actual.place, in.place)) {
                                in.operands = {cfg::LocalId{actual.pending}};
                                break;
                            }
                        }
                    }
                }
                if (in.operands.empty() ||
                    p_.type(f.body.locals[in.operands.front().value].type).kind !=
                        TypeKind::Option) {
                    throw Failure(in.span, "out commit has no pending value for its place",
                                  "E0901");
                }
            }
        }
    }
    void prepare_span_roots(Function& f) const {
        auto view = [&](uint32_t local) {
            return writable_view(p_.type(f.body.locals.at(local).type).kind);
        };
        if (std::none_of(f.body.locals.begin(), f.body.locals.end(), [&](const auto& local) {
                return writable_view(p_.type(local.type).kind);
            })) {
            return;
        }

        // A descriptor can change range along an edge, but each local (including a
        // split pair) refers to one backing place throughout the function.
        LocalOrigins roots(f.body.locals.size(),
                           "writable views with different backing places cannot join");
        auto array_root = [&](const cfg::Place& raw, SourceSpan span) {
            const auto place = p_.resolve(f, raw);
            if (!place.projections.empty()) {
                throw Failure(span, "writable views need a whole array as backing");
            }
            if (f.outs.contains(place.base.value)) {
                throw Failure(span, "writable views over an out parameter are not exportable");
            }
            return place.base.value;
        };
        for (const auto& [input, backing] : f.span_inputs) {
            roots.assign(input, backing, f.body.span);
        }
        for (auto block : f.blocks) {
            for (const auto& in : f.body.blocks[block].instructions) {
                using enum cfg::Op;
                const auto dst = in.result.value;
                if (in.op == Store && view(in.operands.front().value)) {
                    roots.connect(p_.resolve(f, in.place).base.value, in.operands.front().value,
                                  in.span);
                } else if (in.op == Unpack && view(in.operands.front().value)) {
                    for (auto output : in.outputs) {
                        roots.connect(output.value, in.operands.front().value, in.span);
                    }
                } else if (dst && view(dst)) {
                    switch (in.op) {
                    case Load:
                    case Move:
                    case SpanReborrow:
                        roots.connect(dst, p_.resolve(f, in.place).base.value, in.span);
                        break;
                    case SpanFromArray:
                        roots.assign(dst,
                                     array_root(f.addresses.at(in.operands.front().value), in.span),
                                     in.span);
                        break;
                    case SpanSplit:
                        roots.connect(dst, in.operands.front().value, in.span);
                        break;
                    case Construct:
                        for (auto field : in.operands) {
                            roots.connect(dst, field.value, in.span);
                        }
                        break;
                    case Call: {
                        const auto& callee = p_.functions.at(in.callee.value);
                        const auto input = callee.returned_span_input;
                        const auto actual = in.operands.at(input - 1).value;
                        if (callee.span_inputs.contains(input)) {
                            roots.connect(dst, actual, in.span);
                        } else {
                            roots.assign(dst, array_root(f.addresses.at(actual), in.span), in.span);
                        }
                        break;
                    }
                    default:
                        throw Failure(in.span,
                                      "operation does not establish writable view backing");
                    }
                }
            }
        }
        f.span_roots.resize(f.body.locals.size());
        for (uint32_t local = 1; local < f.body.locals.size(); ++local) {
            if (view(local)) {
                f.span_roots[local] = roots.origin(local);
            }
        }
        if (const auto input = f.returned_span_input) {
            const auto backing = f.span_inputs.contains(input) ? f.span_inputs.at(input) : input;
            for (auto block : f.blocks) {
                const auto& term = f.body.blocks[block].terminator;
                if (term.kind == cfg::TermKind::Return &&
                    p_.span_backing(f, term.value.value) != backing) {
                    throw Failure(term.span,
                                  "returned view does not use its declared input as backing");
                }
            }
        }
    }
    void prepare_subregions(Function& f) const {
        auto subregion = [&](uint32_t local) {
            return p_.type(f.body.locals.at(local).type).kind == TypeKind::SubRegion;
        };
        for (uint32_t l = 1; l < f.body.locals.size(); ++l) {
            if (subregion(l)) {
                f.region_defaults.insert(l);
            }
        }
        if (f.region_defaults.empty()) {
            return;
        }
        LocalOrigins parents(f.body.locals.size(),
                             "subregions with different parent places cannot join");
        auto whole = [&](const cfg::Place& raw, SourceSpan span) {
            const auto place = p_.resolve(f, raw);
            if (!place.projections.empty()) {
                throw Failure(span, "subregions require whole local storage");
            }
            return place.base.value;
        };
        for (auto b : f.blocks) {
            for (const auto& in : f.body.blocks[b].instructions) {
                using enum cfg::Op;
                if (in.op == Store && subregion(in.operands.front().value)) {
                    const auto dest = whole(in.place, in.span);
                    if (dest == in.operands.front().value) {
                        throw Failure(in.span, "subregion store needs a separate source", "E0901");
                    }
                    parents.connect(dest, in.operands.front().value, in.span);
                } else if (in.result && subregion(in.result.value)) {
                    if (in.op == Call && !in.callee &&
                        f.region_calls.at(in.result.value).op == RegionOperation::OpenSub) {
                        const auto parent =
                            whole(f.addresses.at(in.operands.front().value), in.span);
                        parents.assign(in.result.value, parent, in.span);
                    } else if (in.op == Move) {
                        const auto moved = whole(in.place, in.span);
                        if (moved == in.result.value) {
                            throw Failure(in.span, "subregion move needs a separate result",
                                          "E0901");
                        }
                        parents.connect(in.result.value, moved, in.span);
                    } else {
                        throw Failure(in.span, "unsupported operation producing a subregion");
                    }
                }
            }
        }
        f.subregion_parents.resize(f.body.locals.size());
        for (uint32_t l = 1; l < f.body.locals.size(); ++l) {
            if (subregion(l)) {
                const auto parent = parents.origin(l);
                if (parent == l) {
                    throw Failure(f.body.locals[l].span,
                                  "a subregion cannot use itself as a parent");
                }
                f.subregion_parents[l] = parent;
                if (parent) {
                    // A conditional drop can execute on a path that never opened this parent.
                    f.region_defaults.insert(parent);
                }
            }
        }
    }
    void prepare_interface(Function& f) {
        // Iterative DFS is linear and bounded by the already validated CFG. Every
        // cycle contains a backedge; stopping at its target makes rule expansion
        // acyclic, including for graphs that are not structured while loops.
        struct Frame {
            uint32_t block;
            std::vector<uint32_t> next;
            size_t index = 0;
        };
        std::vector<uint8_t> color(f.body.blocks.size());
        std::vector<uint32_t> order;
        std::set<uint32_t> headers;
        std::vector<Frame> pending{{1, successors(f.body.blocks[1])}};
        color[1] = 1;
        order.push_back(1);
        while (!pending.empty()) {
            auto& frame = pending.back();
            if (frame.index == frame.next.size()) {
                color[frame.block] = 2;
                pending.pop_back();
                continue;
            }
            const auto next = frame.next[frame.index++];
            if (color[next] == 1) {
                headers.insert(next);
            } else if (!color[next]) {
                color[next] = 1;
                order.push_back(next);
                pending.push_back({next, successors(f.body.blocks[next])});
            }
        }
        for (auto b : order) {
            if (headers.contains(b)) {
                f.loops.push_back(b);
            }
        }
        for (auto b : f.loops) {
            auto params = f.live.at(b);
            std::stable_sort(params.begin(), params.end(), [&](auto a, auto b) {
                const auto& x = f.body.locals[a];
                const auto& y = f.body.locals[b];
                return std::tie(x.name, x.span.begin) < std::tie(y.name, y.span.begin);
            });
            f.loop_parameters.emplace(b, std::move(params));
        }
    }
    void prepare(Function& f) {
        std::map<uint32_t, std::set<uint32_t>> uses, defs, live;
        auto value = [&](uint32_t l) {
            auto k = p_.type(f.body.locals.at(l).type).kind;
            return k != TypeKind::Void && k != TypeKind::Reference &&
                   (k != TypeKind::Allocator || l <= f.body.parameters.size());
        };
        for (const auto& [id, place] : f.addresses) {
            (void)p_.place_type(f, place);
        }
        for (auto b : f.blocks) {
            auto& use = uses[b];
            auto& def = defs[b];
            auto read = [&](uint32_t l) {
                if (value(l) && !def.contains(l)) {
                    use.insert(l);
                }
            };
            auto place_access = [&](const cfg::Place& raw, bool read_whole, bool update) {
                auto place = p_.resolve(f, raw);
                (void)p_.place_type(f, place);
                if (auto found = f.outs.find(place.base.value); found != f.outs.end()) {
                    const auto& slots = found->second.slots;
                    const bool field = !place.projections.empty() &&
                                       place.projections.front().kind == cfg::ProjectionKind::Field;
                    const size_t first = field ? place.projections.front().field : 0;
                    const size_t end = field ? first + 1 : slots.size();
                    for (size_t i = first; i < end; ++i) {
                        if (read_whole || place.projections.size() > size_t(field)) {
                            read(slots.at(i));
                        }
                        if (update) {
                            def.insert(slots.at(i));
                        }
                    }
                    for (const auto& projection : place.projections) {
                        if (projection.kind == cfg::ProjectionKind::Index) {
                            read(projection.index.value);
                        }
                    }
                    return;
                }
                auto backing = place.base.value;
                if (read_whole || !place.projections.empty()) {
                    read(place.base.value);
                }
                for (const auto& p : place.projections) {
                    if (p.kind == cfg::ProjectionKind::Index ||
                        p.kind == cfg::ProjectionKind::SpanIndex) {
                        read(p.index.value);
                    }
                    if (p.kind == cfg::ProjectionKind::SpanIndex &&
                        writable_view(p_.type(f.body.locals[place.base.value].type).kind)) {
                        backing = p_.span_backing(f, place.base.value);
                        read(backing);
                    }
                }
                if (update) {
                    def.insert(backing);
                }
            };
            for (const auto& in : f.body.blocks[b].instructions) {
                using enum cfg::Op;
                if (in.op == Load || in.op == Move || in.op == PlaceTag || in.op == Address ||
                    in.op == SpanCount || in.op == SpanReborrow) {
                    place_access(in.place, true, false);
                }
                if (in.op == SpanReadOnly) {
                    read(p_.span_backing(f, in.operands.front().value));
                }
                if (in.op != Address && in.op != Drop) {
                    for (auto operand : in.operands) {
                        auto it = f.addresses.find(operand.value);
                        if (it != f.addresses.end()) {
                            place_access(it->second, true, false);
                        } else {
                            read(operand.value);
                        }
                    }
                }
                if (in.op == Call && !in.callee) {
                    const auto& region = f.region_calls.at(in.result.value);
                    const auto op = region.op;
                    if (op == RegionOperation::New || op == RegionOperation::TryNew ||
                        op == RegionOperation::OpenSub) {
                        const auto& receiver = f.addresses.at(in.operands.front().value);
                        place_access(receiver, true, true);
                    }
                    if (region.allocator) {
                        read(region.allocator);
                        def.insert(region.allocator);
                    }
                } else if (in.op == Call) {
                    const auto& callee = p_.functions.at(in.callee.value);
                    for (auto input : callee.inouts) {
                        auto it = f.addresses.find(in.operands.at(input - 1).value);
                        if (it == f.addresses.end()) {
                            throw Failure(in.span, "inout argument has no resolved place");
                        }
                        place_access(it->second, true, true);
                    }
                    for (const auto& [input, backing] : callee.span_inputs) {
                        const auto root = p_.span_backing(f, in.operands.at(input - 1).value);
                        read(root);
                        def.insert(root);
                    }
                    for (const auto& [input, out] : callee.outs) {
                        def.insert(f.out_addresses.at(in.operands.at(input - 1).value).pending);
                    }
                }
                if (!f.subregion_parents.empty()) {
                    if (in.op == Drop || in.op == Store) {
                        const auto target = in.op == Drop ? in.place.base.value
                                                          : p_.resolve(f, in.place).base.value;
                        if (const auto parent = f.subregion_parents.at(target)) {
                            // Drop is conditional, so the old parent is also needed.
                            read(target);
                            read(parent);
                            def.insert(parent);
                            def.insert(target);
                        }
                    }
                    if (in.op == Store &&
                        p_.type(f.body.locals[in.operands.front().value].type).kind ==
                            TypeKind::SubRegion) {
                        def.insert(in.operands.front().value);
                    }
                    if (in.op == Move &&
                        p_.type(f.body.locals[in.result.value].type).kind == TypeKind::SubRegion) {
                        def.insert(p_.resolve(f, in.place).base.value);
                    }
                }
                if ((in.op == Store &&
                     p_.type(f.body.locals[in.operands.front().value].type).kind !=
                         TypeKind::Allocator) ||
                    in.op == OutCommit ||
                    (in.op == Drop && in.place.base.is_local() &&
                     f.outs.contains(in.place.base.value))) {
                    place_access(in.place, false, true);
                }
                if (in.result && value(in.result.value) &&
                    p_.type(f.body.locals[in.result.value].type).kind != TypeKind::Allocator) {
                    def.insert(in.result.value);
                }
                for (auto out : in.outputs) {
                    def.insert(out.value);
                }
            }
            const auto& term = f.body.blocks[b].terminator;
            if (term.value) {
                read(term.value.value);
            }
            if (term.kind == cfg::TermKind::Return) {
                for (auto l : f.inouts) {
                    read(l);
                }
                for (const auto& [input, backing] : f.span_inputs) {
                    read(backing);
                }
                for (const auto& [input, out] : f.outs) {
                    for (auto slot : out.slots) {
                        read(slot);
                    }
                }
            }
        }
        size_t work = 0;
        for (bool changed = true; changed;) {
            changed = false;
            for (auto it = f.blocks.rbegin(); it != f.blocks.rend(); ++it) {
                if (++work > options_.instructions * 32) {
                    throw Failure(f.body.span, "proof liveness budget exhausted", "E0900");
                }
                auto b = *it;
                auto now = uses[b];
                for (auto next : successors(f.body.blocks[b])) {
                    for (auto l : live[next]) {
                        if (!defs[b].contains(l)) {
                            now.insert(l);
                        }
                    }
                }
                if (now != live[b]) {
                    live[b] = std::move(now);
                    changed = true;
                }
            }
        }
        for (auto b : f.blocks) {
            f.live[b] = {live[b].begin(), live[b].end()};
        }
        for (auto l : f.live[1]) {
            if (f.outs.contains(l) ||
                (l > f.body.parameters.size() && !f.empty_out_slots.contains(l) &&
                 !f.region_defaults.contains(l) &&
                 std::none_of(f.span_inputs.begin(), f.span_inputs.end(),
                              [&](const auto& input) { return input.second == l; }))) {
                throw Failure(f.body.span, "executable local is read before initialization",
                              "E0901");
            }
        }
        std::sort(f.dependencies.begin(), f.dependencies.end());
        f.dependencies.erase(std::unique(f.dependencies.begin(), f.dependencies.end()),
                             f.dependencies.end());
    }
};
}
Program extract(Compilation& c, const ProofExportOptions& options) {
    return Extractor(c, options).run();
}
}
