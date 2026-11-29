import RefinementGoals
open YugoExport Yugo
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384
namespace Vardar
theorem model_agrees : ModelAgrees := by
  intro before after i h
  have ha := before.a.isLt
  have hb := before.b.isLt
  have hab : before.a.toNat * before.b.toNat < 65536 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
    omega
  have hmod : before.a.toNat * before.b.toNat % 65536 = before.a.toNat * before.b.toNat := Nat.mod_eq_of_lt hab
  have ha16 : before.a.toNat % 65536 = before.a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb16 : before.b.toNat % 65536 = before.b.toNat := Nat.mod_eq_of_lt (by omega)
  cases hc : before.carry <;> cases i <;>
    simp (disch := omega) only [YugoModel.vardar8.Vardar.step, YugoModel.vardar8.Vardar.adc,
      YugoModel.vardar8.Vardar.mask, YugoModel.vardar8.Vardar.lsr, YugoModel.vardar8.Vardar.mul,
      YugoModel.vardar8.Vardar.inc, YugoModel.vardar8.Vardar.jmp, YugoModel.vardar8.carry_in,
      hc, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true,
      true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false,
      decide_eq_true_eq, ↓reduceIte, BitVec.ofInt_ofNat,
      Int.tmod_eq_emod_of_nonneg] at h <;>
    simp only [absModel, absOp, Spec.step, Spec.State.mk.injEq, hc, Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' apply And.intro) <;> (try rw [Bool.eq_iff_iff]) <;>
    simp_all only [beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq,
      BitVec.toNat_setWidth_of_le, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_and,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_udiv,
      BitVec.toNat_umod, Nat.shiftRight_eq_div_pow, yugo_masks, Nat.reducePow, Nat.reduceMod,
      Int.natCast_emod, Int.natCast_add, ha16, hb16, hmod] <;> omega
end Vardar
