#ifndef YUGO_CFG_BORROW_FACTS_H
#define YUGO_CFG_BORROW_FACTS_H
#include "yugo/cfg.h"
#include <deque>
#include <map>
#include <set>

namespace yugo::cfg::borrow {
using DefinitionId = Id<struct DefinitionTag>;
using LoanId = Id<struct LoanTag>;
using AuthorityId = Id<struct AuthorityTag>;
using PointId = Id<struct PointTag>;
using PartitionId = Id<struct PartitionTag>;
template <class Program> FunctionId definition(const Program& program, FunctionId id) {
    if constexpr (requires { program.definitions; }) {
        return program.definitions[id.value];
    } else {
        return id;
    }
}

struct Limits {
    size_t states = 32768;
    size_t cells = 4000000;
    size_t facts = 128;
    size_t loans = 131072;
    size_t work = 8000000;
    // A pass's budgets grow with the program it analyzes: the larger of the minimum and the
    // allowance per analyzed point (an instruction or block of a function with views), so
    // a module of many small functions never fails by its size alone while total work stays
    // linear in the program. Measured use is 70-300 work and about 120 cells per point.
    size_t total_work = 64000000;
    size_t total_cells = 32000000;
    size_t work_per_point = 1024;
    size_t cells_per_point = 512;
    const std::atomic<bool>* cancel = nullptr;
    // Indexed by FunctionId: the functions the pass analyzes (null or empty: all). The set
    // must be closed over direct calls, since a callee left out reads as having no summary.
    // Functions outside it still count toward the budgets, so they do not depend on it.
    const std::vector<bool>* scope = nullptr;
    unsigned jobs = 1;
    size_t parallel_functions = 64;
    bool* parallel_proof = nullptr;
    size_t access_work = 8000000;
    size_t summary_iterations = 8000000;
    size_t type_depth = 256;
    size_t origin_path = 256;
};
struct FunctionReport {
    FunctionId function;
    size_t states = 0, max_variants = 0, work = 0, cells = 0, loans = 0;
};
struct Report {
    size_t functions = 0, states = 0, cells = 0, loans = 0, work = 0;
    size_t precision_retries = 0;
    size_t max_facts = 0;
    size_t access_work = 0, access_regions = 0;
    bool detailed = false;
    std::vector<FunctionReport> per_function;
};
template <class T> void canonical(std::vector<T>& items) {
    if (std::adjacent_find(items.begin(), items.end(),
                           [](const T& a, const T& b) { return !(a < b); }) == items.end()) {
        return;
    }
    std::sort(items.begin(), items.end());
    items.erase(std::unique(items.begin(), items.end()), items.end());
}
template <class T> bool include(std::vector<T>& items, const std::vector<T>& added) {
    auto size = items.size();
    items.insert(items.end(), added.begin(), added.end());
    canonical(items);
    return size != items.size();
}
struct Term {
    enum class Kind { Unknown, Constant, Symbol } kind = Kind::Unknown;
    uint64_t value = 0;
    static Term constant(uint64_t value) {
        return {Kind::Constant, value};
    }
    static Term symbol(DefinitionId id) {
        return {Kind::Symbol, id.value};
    }
    bool known() const {
        return kind != Kind::Unknown;
    }
    auto operator<=>(const Term&) const = default;
};
struct Predicate {
    Term left, right;
    bool equal = true;
    auto operator<=>(const Predicate&) const = default;
};
struct Scalar {
    Term term;
    std::optional<Predicate> predicate;
    auto operator<=>(const Scalar&) const = default;
};
// `result == base + offset (mod 2^bits)`: an integer addition or subtraction of a
// constant, as its result symbol snapshots it. Wrapping and checked arithmetic agree
// on the value whenever the checked form produces one, so the relation needs no
// overflow assumption: s + c1 == s + c2 exactly when c1 == c2 modulo the width.
struct Affine {
    Term result, base;
    uint64_t offset = 0;
    uint8_t bits = 64;
    auto operator<=>(const Affine&) const = default;
};
struct Linear {
    Term base;
    uint64_t offset = 0;
    uint8_t bits = 0;
};
inline uint64_t width_mask(uint8_t bits) {
    return bits == 0 || bits >= 64 ? ~uint64_t{0} : (uint64_t{1} << bits) - 1;
}
// Equality classes are tiny and bounded. No ordering or overflow assumptions enter
// this domain; affine relations only identify constant offsets from one snapshot.
// Index terms are snapshots of value definitions.
struct Facts {
    std::vector<Predicate> relations;
    std::vector<Affine> affine = {};
    auto operator<=>(const Facts&) const = default;
    std::vector<Term> equals(Term term) const {
        std::vector<Term> seen{term};
        for (size_t i = 0; i < seen.size(); ++i) {
            for (auto relation : relations) {
                if (!relation.equal) {
                    continue;
                }
                if (relation.left == seen[i] &&
                    std::find(seen.begin(), seen.end(), relation.right) == seen.end()) {
                    seen.push_back(relation.right);
                }
                if (relation.right == seen[i] &&
                    std::find(seen.begin(), seen.end(), relation.left) == seen.end()) {
                    seen.push_back(relation.left);
                }
            }
        }
        return seen;
    }
    Term representative(Term term) const {
        if (!term.known()) {
            return term;
        }
        auto seen = equals(term);
        return *std::min_element(seen.begin(), seen.end());
    }
    Linear linear(Term term, size_t depth = 0) const {
        auto representative_term = relations.empty() ? term : representative(term);
        if (representative_term.kind == Term::Kind::Constant) {
            return {Term::constant(0), representative_term.value, 0};
        }
        if (!affine.empty() && depth <= affine.size()) {
            for (auto member : equals(term)) {
                for (const auto& relation : affine) {
                    if (relation.result != member) {
                        continue;
                    }
                    auto base = linear(relation.base, depth + 1);
                    if (base.bits && base.bits != relation.bits) {
                        return {representative(relation.base), relation.offset, relation.bits};
                    }
                    return {base.base, (base.offset + relation.offset) & width_mask(relation.bits),
                            relation.bits};
                }
            }
        }
        return {representative_term, 0, 0};
    }
    static std::optional<bool> decide(Linear x, Linear y) {
        if (x.bits && y.bits && x.bits != y.bits) {
            return {};
        }
        auto mask = width_mask(x.bits ? x.bits : y.bits);
        if (x.base == y.base) {
            return ((x.offset - y.offset) & mask) == 0;
        }
        return {};
    }
    std::optional<bool> compare(Term a, Term b) const {
        if (!a.known() || !b.known()) {
            return {};
        }
        auto x = linear(a), y = linear(b);
        if (auto decided = decide(x, y)) {
            return decided;
        }
        // An explicit inequality between two bases also separates equal shifts of
        // them: p + k != q + m implies (p + k + c) != (q + m + c).
        for (auto relation : relations) {
            if (relation.equal) {
                continue;
            }
            auto p = linear(relation.left), q = linear(relation.right);
            uint8_t bits = 0;
            bool compatible = true;
            for (auto candidate : {x.bits, y.bits, p.bits, q.bits}) {
                if (candidate) {
                    compatible = compatible && (!bits || bits == candidate);
                    bits = candidate;
                }
            }
            if (!compatible) {
                continue;
            }
            auto mask = width_mask(bits);
            if (x.base == p.base && y.base == q.base &&
                ((x.offset - y.offset - p.offset + q.offset) & mask) == 0) {
                return false;
            }
            if (x.base == q.base && y.base == p.base &&
                ((x.offset - y.offset - q.offset + p.offset) & mask) == 0) {
                return false;
            }
        }
        return {};
    }
    bool assume(Predicate predicate) {
        if (!predicate.left.known() || !predicate.right.known()) {
            return true;
        }
        if (auto result = compare(predicate.left, predicate.right)) {
            return *result == predicate.equal;
        }
        if (predicate.right < predicate.left) {
            std::swap(predicate.left, predicate.right);
        }
        relations.push_back(predicate);
        canonical(relations);
        // An equality can make an earlier inequality contradictory.
        for (auto relation : relations) {
            if (!relation.equal && decide(linear(relation.left), linear(relation.right)) ==
                                       std::optional<bool>{true}) {
                return false;
            }
        }
        return true;
    }
    // Records `result == base + offset (mod 2^bits)`, flattened to the first base.
    // Relations are optional precision: at `limit` a new one is simply not recorded.
    void define(Term result, Term base, uint64_t offset, uint8_t bits, size_t limit) {
        if (!result.known() || !base.known() || affine.size() >= limit) {
            return;
        }
        for (const auto& relation : affine) {
            if (relation.result == base && relation.bits == bits) {
                base = relation.base;
                offset += relation.offset;
                break;
            }
        }
        affine.push_back({result, base, offset & width_mask(bits), bits});
        canonical(affine);
    }
};
class Representatives {
    std::vector<std::pair<Term, Term>> classes_;

  public:
    explicit Representatives(const Facts& facts) {
        std::vector<Term> terms;
        for (const auto& relation : facts.relations) {
            if (relation.equal) {
                terms.push_back(relation.left);
                terms.push_back(relation.right);
            }
        }
        canonical(terms);
        std::vector<uint32_t> parent(terms.size());
        for (uint32_t i = 0; i < parent.size(); ++i) {
            parent[i] = i;
        }
        auto root = [&](uint32_t i) {
            while (parent[i] != i) {
                parent[i] = parent[parent[i]];
                i = parent[i];
            }
            return i;
        };
        auto index = [&](Term term) {
            return static_cast<uint32_t>(std::lower_bound(terms.begin(), terms.end(), term) -
                                         terms.begin());
        };
        for (const auto& relation : facts.relations) {
            if (relation.equal) {
                auto a = root(index(relation.left)), b = root(index(relation.right));
                parent[std::max(a, b)] = std::min(a, b);
            }
        }
        classes_.reserve(terms.size());
        for (uint32_t i = 0; i < terms.size(); ++i) {
            classes_.push_back({terms[i], terms[root(i)]});
        }
    }
    Term operator()(Term term) const {
        if (!term.known()) {
            return term;
        }
        auto found = std::lower_bound(
            classes_.begin(), classes_.end(), term,
            [](const std::pair<Term, Term>& entry, Term key) { return entry.first < key; });
        return found != classes_.end() && found->first == term ? found->second : term;
    }
};
// Deref steps from a reference or span to the scoped storage it designates: a
// reference value's own loan sits at its root and the loans of the views held by its
// pointee sit beneath [Deref]. In origins, a path through Deref names memory reached
// through a descriptor, never the descriptor's own storage.
struct Selector {
    enum class Kind { Field, Index, Union, Range, Deref } kind = Kind::Field;
    uint32_t field = 0;
    Term index;
    static Selector member(uint32_t field) {
        return {Kind::Field, field, {}};
    }
    static Selector element(Term index) {
        return {Kind::Index, 0, index};
    }
    static Selector opaque() {
        return {Kind::Union, 0, {}};
    }
    static Selector range(AuthorityId coordinate) {
        return {Kind::Range, coordinate.value, {}};
    }
    static Selector deref() {
        return {Kind::Deref, 0, {}};
    }
    auto operator<=>(const Selector&) const = default;
};
using Path = std::vector<Selector>;
inline bool selectors_overlap(Selector a, Selector b, const Facts& facts) {
    if (a.kind != b.kind || a.kind == Selector::Kind::Union || a.kind == Selector::Kind::Deref) {
        return true;
    }
    if (a.kind == Selector::Kind::Field) {
        return a.field == b.field;
    }
    auto same = facts.compare(a.index, b.index);
    return !same || *same;
}
inline bool selectors_must_equal(Selector a, Selector b, const Facts& facts) {
    if (a.kind != b.kind) {
        return false;
    }
    if (a.kind == Selector::Kind::Field) {
        return a.field == b.field;
    }
    if (a.kind == Selector::Kind::Index) {
        return facts.compare(a.index, b.index) == std::optional<bool>{true};
    }
    return a.kind == Selector::Kind::Deref;
}
inline bool has_deref(const Path& path, size_t from = 0) {
    return std::any_of(path.begin() + static_cast<ptrdiff_t>(std::min(from, path.size())),
                       path.end(),
                       [](Selector selector) { return selector.kind == Selector::Kind::Deref; });
}
inline bool unknown_index(const Path& path) {
    return std::any_of(path.begin(), path.end(), [](Selector selector) {
        return selector.kind == Selector::Kind::Index && !selector.index.known();
    });
}
inline bool paths_overlap(const Path& a, const Path& b, const Facts& facts) {
    for (size_t i = 0; i < std::min(a.size(), b.size()); ++i) {
        // Indices are comparable only within the same span coordinate system.
        // A subspan's index 0 may be its parent's index 67. Unknown/different
        // ranges stop numerical reasoning; checked partitions still apply.
        if (a[i].kind == Selector::Kind::Range || b[i].kind == Selector::Kind::Range) {
            if (a[i].kind != b[i].kind || !a[i].field || !b[i].field || a[i].field != b[i].field) {
                return true;
            }
            continue;
        }
        if (!selectors_overlap(a[i], b[i], facts)) {
            return false;
        }
    }
    return true;
}
// Detached: the storage a Local owns, apart from its region's own storage and from every
// other allocation; its root is the Local loan's authority.
enum class RootKind { Local, Input, Raw, Global, Detached };
struct Origin {
    RootKind kind = RootKind::Local;
    uint32_t root = 0;
    Path path;
    std::vector<std::pair<PartitionId, uint32_t>> partitions;
    // Storage borrowed for its lifetime only (a Local's region): loans holding it never
    // exclude one another, and accesses through them only read it. A write or lifetime end
    // still conflicts with each.
    bool shared = false;
    auto operator<=>(const Origin&) const = default;
};
// Memory reached through a descriptor (a Deref step) is disjoint from the storage
// that holds the descriptor, and from every other non-Deref component there. This
// relies on scoped storage never referring into itself (a checked obligation).
inline bool origin_paths_overlap(const Path& a, const Path& b, const Facts& facts) {
    auto common = std::min(a.size(), b.size());
    for (size_t i = 0; i < common; ++i) {
        bool deref_a = a[i].kind == Selector::Kind::Deref;
        bool deref_b = b[i].kind == Selector::Kind::Deref;
        if (deref_a != deref_b) {
            return false;
        }
        if (deref_a) {
            continue;
        }
        if (a[i].kind == Selector::Kind::Range || b[i].kind == Selector::Kind::Range) {
            if (a[i].kind != b[i].kind || !a[i].field || !b[i].field || a[i].field != b[i].field) {
                return true;
            }
            continue;
        }
        if (!selectors_overlap(a[i], b[i], facts)) {
            return false;
        }
    }
    const auto& longer = a.size() > b.size() ? a : b;
    return !has_deref(longer, common);
}
inline bool overlaps(const Origin& a, const Origin& b, const Facts& facts) {
    if (a.kind == RootKind::Raw || b.kind == RootKind::Raw || a.kind != b.kind ||
        a.root != b.root || !origin_paths_overlap(a.path, b.path, facts)) {
        return false;
    }
    for (auto [group, lane] : a.partitions) {
        for (auto [other, other_lane] : b.partitions) {
            if (group == other && lane != other_lane) {
                return false;
            }
        }
    }
    return true;
}
struct Loan {
    AuthorityId authority;
    bool writable = false, guard = false, span_view = false, thread = false, gpu = false,
         future = false;
    // A reference or span whose pointee holds views: its storage loan is distinct
    // from the loans nested beneath it.
    bool top = false;
    // A Local's loan (and a share of one): it borrows its origins (the region) for their
    // lifetime only, shared with every other allocation, and holds the storage rooted at its
    // authority (RootKind::Detached), exclusively when writable.
    bool detached = false;
    SourceSpan span;
    std::vector<Origin> origins;
    std::vector<AuthorityId> parents;
    CallAccess call_access = {};
    auto operator<=>(const Loan&) const = default;
};
struct Edge {
    Path path;
    LoanId loan;
    auto operator<=>(const Edge&) const = default;
};
using Edges = std::vector<Edge>;
inline bool matches(const Edges& edges, const Edge& edge, const Path& request, const Facts& facts) {
    if (!paths_overlap(edge.path, request, facts)) {
        return false;
    }
    auto imprecise = [&](size_t i) {
        return i < request.size() && edge.path[i].kind == Selector::Kind::Index &&
               request[i].kind == Selector::Kind::Index && request[i].index.known() &&
               facts.compare(edge.path[i].index, request[i].index) != std::optional<bool>{true};
    };
    bool any = false;
    for (size_t i = 0; i < edge.path.size() && !any; ++i) {
        any = imprecise(i);
    }
    if (!any) {
        return true;
    }
    // A component certainly at the selected index replaces imprecise ones for that
    // selection: weak stores also update every concrete element they may reach, and
    // later certain stores replace it. An unknown selection still includes every
    // possible case.
    for (const auto& candidate : edges) {
        if (candidate.path.size() != edge.path.size()) {
            continue;
        }
        bool covers = true, more_precise = false;
        for (size_t i = 0; i < edge.path.size(); ++i) {
            if (edge.path[i] == candidate.path[i]) {
                continue;
            }
            if (!imprecise(i) || candidate.path[i].kind != Selector::Kind::Index ||
                facts.compare(candidate.path[i].index, request[i].index) !=
                    std::optional<bool>{true}) {
                covers = false;
                break;
            }
            more_precise = true;
        }
        if (covers && more_precise) {
            return false;
        }
    }
    return true;
}
struct Datum {
    Path path;
    Scalar scalar;
    auto operator<=>(const Datum&) const = default;
};
struct Value {
    Edges views;
    std::vector<Datum> scalars, tags;
    auto operator<=>(const Value&) const = default;
};
// Values are shared: an engine interns each distinct Value once (ValueTable) and states hold
// their ids, so copying, comparing and storing a state at every point touches only ids.
using ValueId = Id<struct ValueTag>; // 0 is the empty value.
inline uint64_t hash_mix(uint64_t hash, uint64_t value) {
    return hash ^ (value + 0x9e3779b97f4a7c15ull + (hash << 6) + (hash >> 2));
}
inline uint64_t hash_term(uint64_t hash, Term term) {
    return hash_mix(hash_mix(hash, static_cast<uint64_t>(term.kind)), term.value);
}
inline uint64_t hash_path(uint64_t hash, const Path& path) {
    hash = hash_mix(hash, path.size());
    for (const auto& selector : path) {
        hash = hash_mix(hash, (static_cast<uint64_t>(selector.kind) << 32) | selector.field);
        hash = hash_term(hash, selector.index);
    }
    return hash;
}
inline uint64_t hash_data(uint64_t hash, const std::vector<Datum>& data) {
    hash = hash_mix(hash, data.size());
    for (const auto& datum : data) {
        hash = hash_term(hash_path(hash, datum.path), datum.scalar.term);
        if (datum.scalar.predicate) {
            hash = hash_term(hash_term(hash_mix(hash, datum.scalar.predicate->equal ? 3 : 2),
                                       datum.scalar.predicate->left),
                             datum.scalar.predicate->right);
        }
    }
    return hash;
}
inline uint64_t hash_value(const Value& value) {
    uint64_t hash = hash_mix(0, value.views.size());
    for (const auto& edge : value.views) {
        hash = hash_mix(hash_path(hash, edge.path), edge.loan.value);
    }
    hash = hash_data(hash_data(hash, value.scalars), value.tags);
    hash ^= hash >> 33;
    hash *= 0xff51afd7ed558ccdull;
    return hash ^ (hash >> 33);
}
// One engine's distinct values. Ids are dense and stable, and a deque keeps references to
// stored values valid while new ones are interned.
class ValueTable {
    std::deque<Value> values_{Value{}};
    std::vector<uint64_t> hashes_{0};
    std::vector<uint32_t> slots_ = std::vector<uint32_t>(16); // Open addressing; 0 is free.

    void grow() {
        std::vector<uint32_t> slots(slots_.size() * 2);
        auto mask = slots.size() - 1;
        for (uint32_t id = 1; id < values_.size(); ++id) {
            auto i = hashes_[id] & mask;
            while (slots[i]) {
                i = (i + 1) & mask;
            }
            slots[i] = id;
        }
        slots_.swap(slots);
    }

  public:
    const Value& operator[](ValueId id) const {
        return values_[id.value];
    }
    size_t size() const {
        return values_.size();
    }
    ValueId intern(Value value) {
        if (value.views.empty() && value.scalars.empty() && value.tags.empty()) {
            return {};
        }
        auto hash = hash_value(value);
        auto mask = slots_.size() - 1;
        for (auto i = hash & mask;; i = (i + 1) & mask) {
            auto id = slots_[i];
            if (!id) {
                id = static_cast<uint32_t>(values_.size());
                values_.push_back(std::move(value));
                hashes_.push_back(hash);
                slots_[i] = id;
                if (2 * values_.size() > slots_.size()) {
                    grow();
                }
                return ValueId{id};
            }
            if (hashes_[id] == hash && values_[id] == value) {
                return ValueId{id};
            }
        }
    }
};
// Only locals with relevant descriptors/scalar facts occupy value cells.
// Ownership presence is a separate bitmap; a scalar's eventual cleanup does not
// retain its dead value in every intervening analysis state.
// Entries are sorted by local in one vector of (local, value id) pairs, so they order and
// compare as a map would; equal ids are equal values. Reading an absent local gives the
// empty value without inserting it; edit() inserts.
struct Values {
    std::vector<std::pair<uint32_t, ValueId>> entries;
    ValueId& edit(uint32_t local) {
        auto position = find(local);
        if (position == entries.end() || position->first != local) {
            position = entries.insert(position, {local, ValueId{}});
        }
        return position->second;
    }
    ValueId operator[](uint32_t local) const {
        auto position = find(local);
        return position == entries.end() || position->first != local ? ValueId{} : position->second;
    }
    bool contains(uint32_t local) const {
        auto position = find(local);
        return position != entries.end() && position->first == local;
    }
    void erase(uint32_t local) {
        auto position = find(local);
        if (position != entries.end() && position->first == local) {
            entries.erase(position);
        }
    }
    auto operator<=>(const Values&) const = default;

  private:
    using Entry = std::pair<uint32_t, ValueId>;
    std::vector<Entry>::iterator find(uint32_t local) {
        return std::lower_bound(entries.begin(), entries.end(), local,
                                [](const Entry& entry, uint32_t key) { return entry.first < key; });
    }
    std::vector<Entry>::const_iterator find(uint32_t local) const {
        return std::lower_bound(entries.begin(), entries.end(), local,
                                [](const Entry& entry, uint32_t key) { return entry.first < key; });
    }
};
// A fixed-size bit set stored in words, for per-local flags that every point copies,
// masks and compares. Bits past size() stay zero, so equal sets compare equal.
class Bits {
    std::vector<uint64_t> words_;
    size_t size_ = 0;

  public:
    class Reference {
        uint64_t& word_;
        uint64_t mask_;

      public:
        Reference(uint64_t& word, uint64_t mask) : word_(word), mask_(mask) {}
        operator bool() const {
            return word_ & mask_;
        }
        Reference& operator=(bool value) {
            word_ = value ? word_ | mask_ : word_ & ~mask_;
            return *this;
        }
    };
    Bits() = default;
    explicit Bits(size_t size) : words_((size + 63) / 64), size_(size) {}
    size_t size() const {
        return size_;
    }
    void resize(size_t size) {
        words_.resize((size + 63) / 64);
        if (size < size_ && size % 64) {
            words_.back() &= (uint64_t{1} << (size % 64)) - 1;
        }
        size_ = size;
    }
    bool operator[](size_t i) const {
        return words_[i / 64] >> (i % 64) & 1;
    }
    Reference operator[](size_t i) {
        return {words_[i / 64], uint64_t{1} << (i % 64)};
    }
    void intersect(const Bits& other) {
        for (size_t i = 0; i < words_.size(); ++i) {
            words_[i] &= other.words_[i];
        }
    }
    void unite(const Bits& other) {
        for (size_t i = 0; i < words_.size(); ++i) {
            words_[i] |= other.words_[i];
        }
    }
    auto operator<=>(const Bits&) const = default;
};
struct State {
    Values values;
    Bits alive;
    Facts facts;
    auto operator<=>(const State&) const = default;
};
struct Access {
    std::vector<Origin> origins;
    std::vector<AuthorityId> through;
};
struct Slot {
    LocalId local;
    Path path;
    auto operator<=>(const Slot&) const = default;
};
// The views still needed after a point: slots in order, each with the use that keeps it
// live. A sorted vector (one allocation per set) with a map's semantics: a use recorded at
// a point replaces the one a later point supplied, so the witness is the nearest use; in a
// union an existing slot keeps its use.
class Live {
  public:
    using Entry = std::pair<Slot, SourceSpan>;
    std::vector<Entry>::const_iterator begin() const {
        return entries_.begin();
    }
    std::vector<Entry>::const_iterator end() const {
        return entries_.end();
    }
    size_t size() const {
        return entries_.size();
    }
    bool contains(const Slot& slot) const {
        auto position = find(slot);
        return position != entries_.end() && position->first == slot;
    }
    void record(Slot slot, SourceSpan span) {
        auto position =
            std::lower_bound(entries_.begin(), entries_.end(), slot,
                             [](const Entry& entry, const Slot& key) { return entry.first < key; });
        if (position == entries_.end() || position->first != slot) {
            entries_.insert(position, {std::move(slot), span});
        } else {
            position->second = span;
        }
    }
    void unite(const Live& other) {
        if (other.entries_.empty()) {
            return;
        }
        if (entries_.empty()) {
            entries_ = other.entries_;
            return;
        }
        std::vector<Entry> merged;
        merged.reserve(entries_.size() + other.entries_.size());
        auto a = entries_.begin();
        auto b = other.entries_.begin();
        while (a != entries_.end() || b != other.entries_.end()) {
            if (b == other.entries_.end() || (a != entries_.end() && a->first < b->first)) {
                merged.push_back(std::move(*a++));
            } else if (a == entries_.end() || b->first < a->first) {
                merged.push_back(*b++);
            } else {
                merged.push_back(std::move(*a++));
                ++b;
            }
        }
        entries_ = std::move(merged);
    }
    template <class Predicate> void erase_if(Predicate predicate) {
        std::erase_if(entries_, predicate);
    }

  private:
    std::vector<Entry> entries_;
    std::vector<Entry>::const_iterator find(const Slot& slot) const {
        return std::lower_bound(
            entries_.begin(), entries_.end(), slot,
            [](const Entry& entry, const Slot& key) { return entry.first < key; });
    }
};
struct SplitPair {
    Path first, second;
    auto operator<=>(const SplitPair&) const = default;
};
using Summary = std::vector<SplitPair>;
// May-retain relation, separate from call access and returned-loan disjointness.
// Unknown permits every input-to-target transfer. A known empty relation proves
// that no input views are stored in externally reachable writable input storage.
// Parameters are deliberately whole: projections must never erase a dependency.
struct RetentionPair {
    uint32_t target = 0, source = 0;
    auto operator<=>(const RetentionPair&) const = default;
};
struct RetentionSummary {
    bool known = false;
    std::vector<RetentionPair> pairs;
    auto operator<=>(const RetentionSummary&) const = default;
    bool retains(uint32_t target, uint32_t source) const {
        return !known ||
               std::binary_search(pairs.begin(), pairs.end(), RetentionPair{target, source});
    }
};
} // namespace yugo::cfg::borrow
#endif
