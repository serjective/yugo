#ifndef YUGO_VERIFY_RUNS_H
#define YUGO_VERIFY_RUNS_H
#include "yugo/frontend.h"
#include <map>
#include <optional>
#include <set>

namespace yugo::proof::runs {
struct Shape {
    // Opaque: a result the driver does not print (private fields, views, allocators); its
    // runs check traps and writes, not the postconditions.
    enum class Kind {
        Unit,
        Bool,
        Integer,
        Char,
        Record,
        Enum,
        Array,
        Span,
        Buffer,
        Allocator,
        Opaque
    };
    Kind kind = Kind::Unit;
    sem::TypeId type;
    unsigned bits = 0;
    bool is_signed = false;
    std::vector<Shape> fields;
    std::vector<std::vector<Shape>> variants;
    uint64_t extent = 0;
    sem::ParameterId size;
    bool writable = false;
    bool tuple = false;
};
struct Parameter {
    Shape shape;
    std::string label, name;
    mir::Convention convention = mir::Convention::Owned;
};
struct Signature {
    std::vector<Parameter> parameters;
    Shape result;
    std::vector<sem::ParameterId> sizes;
};
struct Concrete {
    std::string integer;
    bool boolean = false;
    uint32_t variant = 0;
    std::vector<Concrete> elements;
    uint64_t capacity = 0;
    bool operator==(const Concrete&) const = default;
};
struct Step {
    enum class Kind { Field, Element, Payload, Tag, Capacity } kind = Kind::Field;
    uint32_t index = 0, variant = 0;
    bool operator==(const Step&) const = default;
};
struct Leaf {
    uint32_t parameter = 0;
    std::vector<Step> path;
    Shape::Kind kind = Shape::Kind::Integer;
    unsigned bits = 0;
    bool is_signed = false;
};
struct Extents {
    std::vector<uint64_t> counts;
    std::map<uint32_t, uint64_t> sizes;
};
struct Input {
    std::vector<Concrete> arguments;
    std::map<uint32_t, uint64_t> sizes;
};
struct Observation {
    enum class Outcome { Returned, Trap, Inconclusive } outcome = Outcome::Inconclusive;
    Input input;
    Concrete result;
    std::map<uint32_t, Concrete> finals;
    std::string detail;
    SourceSpan span;
};
std::optional<Shape> shape(Compilation& compilation, sem::TypeId type, bool top, std::string& why,
                           unsigned depth = 0, bool output = false);
Extents extents(const Signature& signature, const Input& input);
struct Target {
    FunctionId function;
    std::set<uint32_t> recursive, proved;
    size_t report = 0;
};
void execute(Compilation& compilation, VerificationReport& report,
             const std::vector<Target>& targets, const VerificationOptions& options,
             const std::map<uint32_t, uint32_t>& spec_groups, VerificationSolver& solver);
}
#endif
