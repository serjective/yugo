import Yugo.Machine
import Yugo.Smt
import Std.Tactic.BVDecide

/-!
`yugo_auto` closes routine bit-level and arithmetic goals about Yugo machine integers
(flags, masks, shifts, checked arithmetic) with kernel-checked automation only.
`yugo_auto_native` may also call `bv_decide`, whose proofs trust the Lean compiler;
the verifier accepts it only in compiler-generated proofs with --verify-trust-native.
-/

namespace Yugo

/-- Lemma statements spell machine literals as `BitVec.ofInt w k`; this turns them into
numerals, masks into remainders and truncating division of naturals into Euclidean
division, so omega sees plain arithmetic. -/
macro "yugo_literals" : tactic =>
  `(tactic| simp only [BitVec.ofInt_ofNat, BitVec.toNat_ofNat, BitVec.toNat_and,
      Nat.reducePow, Nat.reduceMod, yugo_masks, Int.natCast_tdiv_eq_ediv,
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] at *)

macro "yugo_auto" : tactic =>
  `(tactic| first
    | ((repeat intro); grind)
    | ((repeat intro); (try yugo_literals); bv_omega)
    | ((repeat intro); (try yugo_literals); omega)
    | (simp only [yugo_simp, yugo_bits, yugo_masks] at * <;> bv_omega)
    | (simp_all [yugo_simp] <;> grind))

macro "yugo_auto_native" : tactic => `(tactic| first | yugo_auto | bv_decide)

/-- Generated certificates with --verify-trust-native: `yugo_cert`, then `bv_decide` on
what is left. Its proofs depend on native-computation axioms, which the checker accepts
only in compiler-generated modules and only with that flag. -/
macro "yugo_cert_native" : tactic => `(tactic| first | yugo_cert | (intros; bv_decide))

open Lean Elab Tactic in
/-- As `yugo_cert_or_admit`, with `yugo_cert_native`. -/
elab "yugo_cert_or_admit_native" : tactic => do
  let saved ← saveState
  tryCatchRuntimeEx (evalTactic (← `(tactic| (yugo_cert_native; done)))) fun e => do
    saved.restore
    withCurrHeartbeats do
      logWarning m!"yugo-certificate-failed: {e.toMessageData}"
      evalTactic (← `(tactic| sorry))

-- Flag and mask facts of the kind emulator lemmas need.
example (q : BitVec 8) : (q &&& 1#8).toNat = q.toNat % 2 := by yugo_auto
example (q : BitVec 8) : (q >>> 1).toNat = q.toNat / 2 := by yugo_auto
example (s : BitVec 16) (h : s.toNat ≤ 511) : ((s >>> 8) ≠ 0#16) ↔ s.toNat ≥ 256 := by yugo_auto
-- As lemma statements spell them; `intro` also unfolds a goal definition.
example : ∀ (s : BitVec 16), ((s.toNat : Int) ≤ 511) →
    ((s >>> (BitVec.ofInt 16 8).toNat ≠ BitVec.ofInt 16 0) ↔ ((s.toNat : Int) ≥ 256)) := by
  yugo_auto
example : ∀ (q : BitVec 8),
    (((q &&& BitVec.ofInt 8 1).toNat : Int) = Int.tmod (q.toNat : Int) 2) := by
  yugo_auto

end Yugo
