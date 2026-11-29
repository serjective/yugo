import Yugo.Machine
import Yugo.Masks

/-!
Reasoning about translated Yugo code (`YugoExport`).

The `yugo_exec` lemmas rewrite a checked machine operation to `.ok` of its plain BitVec
result under a side condition read through `toNat`, and step the `Except` monad, so a
translated function body unfolds to the final state:

    simp (disch := yugo_side) only [Main.f, yugo_exec, …]

`yugo_side` discharges the side conditions; `yugo_fields` then compares registers and
flags of the result through `toNat`. Facts the automation cannot find (a product bound,
say) are given as instances: `Yugo.mul_unsigned_ok _ _ h`.

The monad lemmas are deliberately not `rfl` lemmas: simp would use those definitionally,
leaving the kernel to re-check the whole unfolded body by evaluation.
-/

set_option linter.deprecated false

namespace Yugo

/-- Relates `Int` powers of two to `Nat` ones, which omega treats as different atoms. -/
theorem int_two_pow (w : Nat) : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp

@[yugo_exec] theorem convert_unsigned_ok {w : Nat} (w' : Nat) (x : BitVec w)
    (h : x.toNat < 2 ^ w') : convert false false w' x = .ok (x.setWidth w') := by
  have hfit : fits false w' (x.toNat : Int) = true := by
    simp only [fits, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have := int_two_pow w'
    omega
  simp only [convert, value, Bool.false_eq_true, ↓reduceIte, hfit]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

@[yugo_exec] theorem add_unsigned_ok {w : Nat} (a b : BitVec w)
    (h : a.toNat + b.toNat < 2 ^ w) : add false a b = .ok (a + b) := by
  have hfit : fits false w ((a.toNat : Int) + (b.toNat : Int)) = true := by
    simp only [fits, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have := int_two_pow w
    omega
  simp [add, checked, value, hfit]

@[yugo_exec] theorem mul_unsigned_ok {w : Nat} (a b : BitVec w)
    (h : a.toNat * b.toNat < 2 ^ w) : mul false a b = .ok (a * b) := by
  have hfit : fits false w ((a.toNat : Int) * (b.toNat : Int)) = true := by
    simp only [fits, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · have : ((a.toNat * b.toNat : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr h
      simpa using this
  simp [mul, checked, value, hfit]

/-- Multiplying widened unsigned operands is total when their combined widths fit.
This lets generated refinement proofs discharge the arithmetic bound structurally. -/
@[yugo_exec] theorem mul_widen_unsigned_ok {a b w : Nat} (x : BitVec a) (y : BitVec b)
    (h : a + b ≤ w) :
    mul false (x.setWidth w) (y.setWidth w) = .ok (x.setWidth w * y.setWidth w) := by
  apply mul_unsigned_ok
  rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega)]
  have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hxy : x.toNat * y.toNat < 2 ^ a * 2 ^ b :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt y.isLt))
      (Nat.mul_lt_mul_of_pos_right x.isLt hp)
  rw [← Nat.pow_add] at hxy
  exact Nat.lt_of_lt_of_le hxy (Nat.pow_le_pow_right (by decide) h)

@[yugo_exec] theorem shr_unsigned_ok {w v : Nat} (a : BitVec w) (n : BitVec v)
    (h : n.toNat < w) : shr false false a n = .ok (a >>> n.toNat) := by
  simp [shr, shiftCount, value, h, Functor.map, Except.map]

theorem quotient_fits {w : Nat} (a b : BitVec w) :
    fits false w (((a.toNat : Int)).tdiv (b.toNat : Int)) = true := by
  simp only [fits, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  rw [Int.natCast_tdiv_eq_ediv]
  have h0 := Int.ediv_nonneg (Int.natCast_nonneg a.toNat) (Int.natCast_nonneg b.toNat)
  have h1 := Int.ediv_le_self (b.toNat : Int) (Int.natCast_nonneg a.toNat)
  have h2 := a.isLt
  have := int_two_pow w
  omega

@[yugo_exec] theorem div_unsigned_ok {w : Nat} (a b : BitVec w) (h : b ≠ 0) :
    div false a b = .ok (a / b) := by
  unfold div
  rw [if_neg h]
  simp only [value, Bool.false_eq_true, ↓reduceIte]
  rw [if_pos (quotient_fits a b)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [Int.natCast_tdiv_eq_ediv, BitVec.toNat_udiv, ← Int.natCast_ediv, BitVec.toNat_ofInt]
  have hq : a.toNat / b.toNat < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hq), Int.toNat_natCast]

@[yugo_exec] theorem rem_unsigned_ok {w : Nat} (a b : BitVec w) (h : b ≠ 0) :
    rem false a b = .ok (a % b) := by
  unfold rem
  rw [if_neg h]
  simp only [value, Bool.false_eq_true, ↓reduceIte]
  rw [if_pos (quotient_fits a b)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), BitVec.toNat_umod, ← Int.natCast_emod,
    BitVec.toNat_ofInt]
  have hr : a.toNat % b.toNat < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr), Int.toNat_natCast]

@[yugo_exec] theorem ok_bind {ε α β : Type} (v : α) (f : α → Except ε β) :
    ((Except.ok v : Except ε α) >>= f) = f v := by
  simp only [bind, Except.bind]

@[yugo_exec] theorem pure_eq_ok {ε α : Type} (v : α) : (pure v : Except ε α) = .ok v := by
  simp only [pure, Except.pure]

@[yugo_exec] theorem map_ok {ε α β : Type} (f : α → β) (v : α) :
    (Except.ok v : Except ε α).map f = .ok (f v) := by
  simp only [Except.map]

attribute [yugo_exec] Bool.false_eq_true Except.ok.injEq

open Lean Elab Tactic in
/-- Side conditions of the `yugo_exec` lemmas, read through `toNat`. Simp tries them under
binders first, where they fail; a failed attempt leaves no message. -/
elab "yugo_side" : tactic => do
  let saved ← saveState
  try
    evalTactic (← `(tactic| ((try simp only [BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, yugo_masks, ne_eq, BitVec.toNat_eq, Nat.reducePow,
      Nat.reduceMod]) <;> omega)))
  catch e =>
    saved.restore
    throw e

/-- Splits a conjunction of register and flag equalities and closes each by reading the
BitVec values as natural numbers. -/
macro "yugo_fields" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> (try trivial) <;> (try rw [Bool.eq_iff_iff]) <;>
             (try simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.toNat_eq,
               BitVec.toNat_setWidth_of_le, BitVec.toNat_setWidth, BitVec.toNat_add,
               Nat.zero_mod, BitVec.toNat_ofNat, BitVec.toNat_and, BitVec.toNat_mul,
               BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv,
               BitVec.toNat_umod, yugo_masks, Nat.reducePow, Nat.reduceMod]) <;>
             first | omega | trivial))

-- The lemmas on concrete operands.
example (x : BitVec 8) : convert false false 16 x = .ok (x.setWidth 16) :=
  convert_unsigned_ok 16 x (Nat.lt_of_lt_of_le x.isLt (by decide))
example : div false (7#8) (2#8) = .ok (3#8) := by
  rw [div_unsigned_ok _ _ (by decide)]; decide

end Yugo
