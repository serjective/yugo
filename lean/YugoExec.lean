import Yugo.Machine

/-! Executable export semantics. Exhaustion is absence of an evaluation result,
not a runtime trap and not evidence of divergence. Fuel bounds evaluation depth. -/
namespace YugoExec
inductive Result (α : Type) where
  | ok (value : α)
  | trap (reason : Nat)
  | exhausted
  deriving DecidableEq, Repr

def bind (r : Result α) (k : α → Result β) : Result β :=
  match r with
  | .ok a => k a
  | .trap t => .trap t
  | .exhausted => .exhausted

def initialized (slot : Option α) : Result α :=
  match slot with
  | some value => .ok value
  | none => .trap 9

def trapCode : Yugo.Trap → Nat
  | .overflow => 1 | .divideByZero => 2 | .conversion => 3 | .shift => 4
  | .bounds => 5 | .assertion => 6 | .variant => 7 | .explicit => 8
  | .unreachable => 9 | .nontermination => 10

def lift : Except Yugo.Trap α → Result α
  | .ok a => .ok a
  | .error t => .trap (trapCode t)

def get (xs : List α) (i : Int) : Result α :=
  if i < 0 then .trap 5 else
  match xs[i.toNat]? with
  | some x => .ok x
  | none => .trap 5

def set (xs : List α) (i : Int) (x : α) : Result (List α) :=
  if 0 ≤ i ∧ i < xs.length then .ok (xs.set i.toNat x) else .trap 5

def spanCount (xs : List α) : BitVec 64 := BitVec.ofNat 64 xs.length

def leadingZeros (x : BitVec w) : Nat := x.clz.toNat
def trailingZeros (x : BitVec w) : Nat := x.ctz.toNat
def countOnes (x : BitVec w) : Nat := x.cpop.toNat

def bytesWord (w : Nat) (bs : List (BitVec 8)) : BitVec w :=
  BitVec.ofNat w (bs.foldl (fun n b => n * 256 + b.toNat) 0)

def byteSwap (x : BitVec w) : BitVec w :=
  bytesWord w ((List.range (w / 8)).map (fun i => BitVec.ofNat 8 (x.toNat >>> (8 * i))))

def loadBytes (w : Nat) (big : Bool) (xs : List (BitVec 8)) (offset : Int) :
    Result (BitVec w) :=
  let n := w / 8
  if 0 ≤ offset ∧ offset + (n : Int) ≤ xs.length then
    let bs := (xs.drop offset.toNat).take n
    .ok (bytesWord w (if big then bs else bs.reverse))
  else .trap 5

def sliceRead (xs : List α) (start count : Int) : Result (List α) :=
  if 0 ≤ start ∧ start ≤ xs.length ∧ 0 ≤ count ∧ count ≤ (xs.length : Int) - start then
    .ok ((xs.drop start.toNat).take count.toNat)
  else .trap 5

abbrev SpanRange := Nat × Nat

def spanRange (xs : List α) : SpanRange := (0, xs.length)

def spanRangeCount (range : SpanRange) : BitVec 64 := BitVec.ofNat 64 range.2

def spanIndex (range : SpanRange) (index : Int) : Result Int :=
  if 0 ≤ index ∧ index < range.2 then .ok ((range.1 : Int) + index) else .trap 5

def splitSpan (range : SpanRange) (index : Int) : Result (SpanRange × SpanRange) :=
  if 0 ≤ index ∧ index ≤ range.2 then
    .ok ((range.1, index.toNat), (range.1 + index.toNat, range.2 - index.toNat))
  else .trap 5

def spanContents (xs : List α) (range : SpanRange) : List α :=
  (xs.drop range.1).take range.2

def writeSpan (xs : List α) (range : SpanRange) (ys : List α) : List α :=
  xs.take range.1 ++ ys ++ xs.drop (range.1 + range.2)

def shiftSpan (base range : SpanRange) : SpanRange := (base.1 + range.1, range.2)

/-- Cursor, limit and backing alignment in bytes. Zero alignment disables allocation. -/
abbrev FixedRegion := Nat × Nat × Nat

def fixedRegion (size alignment : Nat) : FixedRegion :=
  if 32 ≤ size ∧ 8 ≤ alignment then (32, size, alignment) else (0, 0, 0)

def fixedRemaining (region : FixedRegion) : BitVec 64 :=
  BitVec.ofNat 64 (region.2.1 - region.1)

def fixedAllocate (region : FixedRegion) (size alignment : Nat) : FixedRegion × Bool :=
  let start := (region.1 + alignment - 1) / alignment * alignment
  let next := start + size
  if 0 < alignment ∧ alignment ≤ region.2.2 ∧ next ≤ region.2.1 then
    ((next, region.2.1, region.2.2), true)
  else (region, false)

/-- A live scratch owner stores its chunk and the parent's pre-open chunk. -/
abbrev SubRegion := Option (FixedRegion × FixedRegion)

def fixedFrozen (region : FixedRegion) : Bool :=
  region.2.1 == 0 && region.2.2 != 0

def fixedFreeze (region : FixedRegion) : FixedRegion := (region.1, 0, region.2.2)

def fixedSubRegion (parent : FixedRegion) : SubRegion :=
  let (scratch, fits) := fixedAllocate parent 64 8
  some (if fits then scratch else (0, 0, 0), parent)

def subRegionChunk (owner : SubRegion) : FixedRegion :=
  match owner with
  | some (chunk, _) => chunk
  | none => (0, 0, 0)

def subRegionWithChunk (owner : SubRegion) (chunk : FixedRegion) : SubRegion :=
  match owner with
  | some (_, saved) => some (chunk, saved)
  | none => none

def fixedCloseSubRegion (parent : FixedRegion) (owner : SubRegion) : FixedRegion :=
  match owner with
  | some (_, saved) => saved
  | none => parent

/-- Current chunk and the next capacity requested by the growth policy. -/
abbrev GrowableRegion := FixedRegion × Nat

def takeAllocation (outcomes : List Bool) : Bool × List Bool :=
  match outcomes with
  | [] => (false, [])
  | allowed :: rest => (allowed, rest)

def tryGrowableRegion (requested : Int) (outcomes : List Bool) :
    Option GrowableRegion × List Bool :=
  if requested > 4611686018427387903 then (none, outcomes)
  else
    let capacity := max requested.toNat 64
    let (allowed, rest) := takeAllocation outcomes
    (if allowed then some ((64, capacity + 64, 16), capacity * 2) else none, rest)

def growableAllocate (region : GrowableRegion) (size alignment : Nat)
    (outcomes : List Bool) : GrowableRegion × Bool × List Bool :=
  let (within, fits) := fixedAllocate region.1 size alignment
  if fits then ((within, region.2), true, outcomes)
  else
    let capacity := max size region.2
    let chunkAlignment := max alignment 16
    if size ≤ 4611686018427387904 ∧ capacity + max 32 chunkAlignment ≤ 9223372036854775807 then
      let (allowed, rest) := takeAllocation outcomes
      if allowed then
        let next := if region.2 < 1048576 then region.2 * 2 else region.2
        (((size, capacity, chunkAlignment), next), true, rest)
      else (region, false, rest)
    else (region, false, outcomes)

/-- Completed evaluations are stable when the evaluation depth is increased. -/
def Monotone (f : Nat → Result α) : Prop :=
  ∀ n m, n ≤ m → ∀ r, r ≠ .exhausted → f n = r → f m = r

def Approx (a b : Result α) : Prop := a = .exhausted ∨ a = b

theorem approx_refl (a : Result α) : Approx a a := Or.inr rfl

theorem approx_bind {a b : Result α} {k l : α → Result β}
    (h : Approx a b) (hk : ∀ x, Approx (k x) (l x)) :
    Approx (bind a k) (bind b l) := by
  rcases h with h | h
  · subst a; exact Or.inl rfl
  · subst b
    cases a with
    | ok x => exact hk x
    | trap t => exact approx_refl _
    | exhausted => exact approx_refl _

theorem monotone_of_approx {f : Nat → Result α}
    (h : ∀ n m, n ≤ m → Approx (f n) (f m)) : Monotone f := by
  intro n m le r hr e
  rcases h n m le with exhausted | same
  · exact False.elim (hr (e.symm.trans exhausted))
  · exact same.symm.trans e

open Lean Elab Tactic in
/-- Select an induction/callee rule by its syntactic head before unification.
This avoids unfolding a large block while trying an inapplicable rule. -/
elab "yugo_exec_apply " head:ident " using " proof:term : tactic => do
  let target := (← getMainTarget).consumeMData
  unless target.isAppOfArity ``Approx 3 do throwError "expected approximation"
  unless target.getAppArgs[1]!.isAppOf head.getId do throwError "different evaluator"
  evalTactic (← `(tactic| apply $proof))

open Lean Elab Tactic in
elab "yugo_exec_refl" : tactic => do
  let target := (← getMainTarget).consumeMData
  unless target.isAppOfArity ``Approx 3 do throwError "expected approximation"
  let args := target.getAppArgs
  unless args[1]! == args[2]! do throwError "different expressions"
  evalTactic (← `(tactic| exact approx_refl _))

open Lean Elab Term Meta in
/-- The type of a generated proof, used to publish it as an opaque theorem.
The kernel checks both the inferred proof and the published theorem. -/
elab "yugo_exec_type% " proof:term : term => do
  let value ← elabTerm proof none
  let type ← inferType value
  unless ← isProp type do throwError "expected a generated proof"
  return type

def Runs (f : Nat → Result α) (a : α) : Prop := ∃ n, f n = .ok a

def TotalRefines (f : Nat → ι → Result α) (pre : ι → Prop)
    (post : ι → α → Prop) : Prop :=
  ∀ i, pre i → ∃ a, Runs (fun n => f n i) a ∧ post i a

theorem runs_deterministic {f : Nat → Result α} (h : Monotone f)
    (ha : Runs f a) (hb : Runs f b) : a = b := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have hn' := h n (max n m) (Nat.le_max_left _ _) (.ok a) (by intro e; cases e) hn
  have hm' := h m (max n m) (Nat.le_max_right _ _) (.ok b) (by intro e; cases e) hm
  cases hn'.symm.trans hm'
  rfl

theorem bind_ok (a : α) (k : α → Result β) : bind (.ok a) k = k a := rfl
theorem bind_trap (t : Nat) (k : α → Result β) : bind (.trap t) k = .trap t := rfl
theorem bind_exhausted (k : α → Result β) : bind .exhausted k = .exhausted := rfl

/-- Completion rules hide evaluation depth without treating exhaustion as success. -/
theorem runs_const (r : Result α) (a : α) : Runs (fun _ => r) a ↔ r = .ok a := by
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem runs_succ (f : Nat → Result α) (a : α) (hzero : f 0 = .exhausted) :
    Runs f a ↔ Runs (fun n => f (n + 1)) a := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => simp [hzero] at h
    | succ n => exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, h⟩

theorem runs_bind (f : Nat → Result α) (g : Nat → α → Result β) (b : β)
    (hf : Monotone f) (hg : ∀ a, Monotone (fun n => g n a)) :
    Runs (fun n => bind (f n) (g n)) b ↔
      ∃ a, Runs f a ∧ Runs (fun n => g n a) b := by
  constructor
  · rintro ⟨n, h⟩
    cases he : f n with
    | ok a => exact ⟨a, ⟨n, he⟩, ⟨n, by simpa [he, bind] using h⟩⟩
    | trap t => simp [he, bind] at h
    | exhausted => simp [he, bind] at h
  · rintro ⟨a, ⟨n, hn⟩, ⟨m, hm⟩⟩
    have hn' := hf n (max n m) (Nat.le_max_left _ _) (.ok a) (by intro e; cases e) hn
    have hm' := hg a m (max n m) (Nat.le_max_right _ _) (.ok b) (by intro e; cases e) hm
    exact ⟨max n m, by simp [hn', hm', bind]⟩

theorem runs_if (c : Bool) (f g : Nat → Result α) (a : α) :
    Runs (fun n => if c then f n else g n) a ↔
      if c then Runs f a else Runs g a := by
  cases c <;> rfl
end YugoExec
