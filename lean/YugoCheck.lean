import Lean
open Lean

/-!
Checks compiled proof modules against compiler-generated goals.

Usage: `lean --run YugoCheck.lean module… -- theorem goal goalModule native …`

For every request the theorem must exist as a non-universe-polymorphic theorem whose
type is exactly the goal constant, the goal must be a definition imported from the named
statement module, and every axiom it reaches must be standard (or, when `native` is 1,
a native-computation axiom). Axioms are recomputed by walking declarations, never read
from an imported module's precomputed tables, which a proof module could have written.
Kernel soundness of the declarations themselves is checked separately by `leanchecker`.
Initializers in imported modules are never executed.

Output: one line per request, `checked\tname\taxioms\tdigest` (a structural hash of the
theorem's type, for pinning reviewed statements) or `failed\tname\treason`.
-/

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def nativeAxiom (n : Name) : Bool := (n.toString.splitOn "._native.").length > 1

/-- Axioms reachable from `root`, recomputed from the imported declarations. -/
def reachableAxioms (env : Environment) (root : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo : Array Name := #[root]
  let mut found : NameSet := {}
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let deps : Array Expr := match env.find? c with
      | some (.axiomInfo v) => #[v.type]
      | some (.defnInfo v) => #[v.type, v.value]
      | some (.thmInfo v) => #[v.type, v.value]
      | some (.opaqueInfo v) => #[v.type, v.value]
      | some (.ctorInfo v) => #[v.type]
      | some (.recInfo v) => #[v.type]
      | some (.inductInfo v) => #[v.type] ++ v.ctors.toArray.map mkConst
      | _ => #[]
    if let some (.axiomInfo _) := env.find? c then found := found.insert c
    for e in deps do
      for d in e.getUsedConstants do
        unless seen.contains d do todo := todo.push d
  return found.toArray.qsort Name.lt

structure Request where
  theorem_ : Name
  goal : Name
  goalModule : Name
  native : Bool
  /-- No goal: a theorem stated by its author. -/
  free : Bool

/-- A goal of `-` checks a theorem stated by its author (about translated definitions):
no goal identity, but the same axiom and kernel checks. -/
def check (env : Environment) (r : Request) : Except String (List Name × UInt64) := do
  let some info := env.find? r.theorem_ | throw s!"missing theorem {r.theorem_}"
  let .thmInfo thm := info | throw s!"{r.theorem_} is not a theorem"
  unless thm.levelParams.isEmpty do throw "universe-polymorphic theorem"
  if r.free then
    let axioms := (reachableAxioms env r.theorem_).toList
    let bad := axioms.filter fun a => !standardAxioms.contains a
    unless bad.isEmpty do throw s!"disallowed axioms {bad}"
    return (axioms, thm.type.hash)
  unless thm.type == mkConst r.goal do throw s!"type is not exactly {r.goal}"
  let some (.defnInfo goal) := env.find? r.goal | throw s!"goal {r.goal} is not a definition"
  unless goal.levelParams.isEmpty do throw "universe-polymorphic goal"
  let some idx := env.getModuleIdxFor? r.goal | throw s!"goal {r.goal} is not imported"
  unless env.header.moduleNames[idx.toNat]! == r.goalModule do
    throw s!"goal {r.goal} is not from {r.goalModule}"
  let axioms := (reachableAxioms env r.theorem_).toList
  let bad := axioms.filter fun a => !standardAxioms.contains a && !(r.native && nativeAxiom a)
  unless bad.isEmpty do throw s!"disallowed axioms {bad}"
  return (axioms, thm.type.hash)

def parseRequests : List String → Except String (List Request)
  | [] => .ok []
  | t :: g :: m :: n :: more => do
    let rest ← parseRequests more
    return { theorem_ := t.toName, goal := g.toName, goalModule := m.toName,
             native := n == "1", free := g == "-" } :: rest
  | _ => .error "requests are theorem goal goalModule native quadruples"

def main (args : List String) : IO UInt32 := do
  let project := args.head? == some "--project"
  let args := if project then args.drop 1 else args
  let (mods, rest) := args.span (· != "--")
  let requests ← match parseRequests (rest.drop 1) with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
    (trustLevel := 0)
  if project then
    for mod in env.header.moduleNames do
      IO.println s!"module\t{mod}\t{← findOLean mod}"
  let mut ok := true
  for r in requests do
    match check env r with
    | .ok (axioms, digest) =>
      let digest := if project && !r.free then
        match env.find? r.goal with
        | some (.defnInfo goal) => goal.value.hash
        | _ => digest
        else digest
      IO.println s!"checked\t{r.theorem_}\t{String.intercalate "," (axioms.map toString)}\t{digest}"
    | .error reason =>
      ok := false
      IO.println s!"failed\t{r.theorem_}\t{reason}"
  return if ok then 0 else 1
