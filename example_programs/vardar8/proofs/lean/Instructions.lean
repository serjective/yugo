import Goals
import Yugo.Auto

namespace Vardar
set_option maxRecDepth 16384
set_option maxHeartbeats 60000
set_option linter.unusedSimpArgs false

@[simp] private theorem except_map_ok (f : α → β) (a : α) :
    f <$> (Except.ok a : Except ε α) = Except.ok (f a) := rfl

theorem jmp_refines : JmpRefines := by
  intro c value
  cases c
  dsimp +instances [Refines, abs, Spec.step]
  simp +instances [JmpRefines, Refines, y_vardar8_2ejmp_16270ea83af1, y_vardar8_2ejmp_16270ea83af1_eval_succ, y_vardar8_2ejmp_16270ea83af1_eval_step,
    YugoExec.bind, YugoExec.lift, Yugo.value, abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2, y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4,
    BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Spec.State.mk.injEq,
    beq_iff_eq, decide_eq_true_eq] <;>
    (apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; omega)

theorem inc_refines : IncRefines := by
  intro c
  cases c
  dsimp +instances [Refines, abs, Spec.step]
  simp +instances [IncRefines, Refines, y_vardar8_2einc_03e21a55b56a, y_vardar8_2einc_03e21a55b56a_eval_succ, y_vardar8_2einc_03e21a55b56a_eval_step,
    YugoExec.bind, YugoExec.lift, Yugo.value, abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2, y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4,
    BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Spec.State.mk.injEq,
    beq_iff_eq, decide_eq_true_eq] <;>
    (apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; omega)

theorem mask_refines : MaskRefines := by
  intro c value
  cases c
  dsimp +instances [Refines, abs, Spec.step]
  simp +instances [MaskRefines, Refines, y_vardar8_2emask_e709a2db3403, y_vardar8_2emask_e709a2db3403_eval_succ, y_vardar8_2emask_e709a2db3403_eval_step,
    YugoExec.bind, YugoExec.lift, Yugo.value, abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2, y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4,
    BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Spec.State.mk.injEq,
    beq_iff_eq, decide_eq_true_eq] <;>
    (apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; omega)


theorem lsr_refines : LsrRefines := by
  intro c
  cases c with
  | mk a b carry zero pc =>
    have ha := a.isLt
    have hb := b.isLt
    have ha16 : (a.toNat : Int) < 65536 := by omega
    have hb16 : (b.toNat : Int) < 65536 := by omega
    have hdiv : 0 ≤ (a.toNat : Int) / 2 ∧ (a.toNat : Int) / 2 < 256 := by omega
    have hab : a.toNat * b.toNat < 65536 := by
      have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
      omega
    cases carry <;>
      dsimp +instances [Refines, abs, Spec.step]
    all_goals
      simp +instances (disch := omega) [LsrRefines, Refines, y_vardar8_2elsr_42b838c099b9, y_vardar8_2elsr_42b838c099b9_eval_succ, y_vardar8_2elsr_42b838c099b9_eval_step,
        ha16, hb16, hdiv, Nat.mod_eq_of_lt, ite_eq_left, ite_eq_right,
        BitVec.toNat_setWidth, Except.map,
        YugoExec.bind, YugoExec.lift, Yugo.value, Yugo.convert, Yugo.fits,
        Yugo.div, Yugo.rem, Yugo.add, Yugo.mul, Yugo.checked, Yugo.shr, Yugo.shiftCount,
        abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2,
        y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, BitVec.ofInt_ofNat, Spec.State.mk.injEq,
        beq_iff_eq, decide_eq_true_eq, Int.natCast_tdiv_eq_ediv,
        Int.tmod_eq_emod_of_nonneg, ← Int.natCast_mul, ← Int.natCast_add,
        ← Int.natCast_emod, ← Int.natCast_ediv, yugo_masks] <;>
        (try (repeat' apply And.intro)) <;>
        (try apply Bool.eq_iff_iff.mpr) <;>
        (try simp only [beq_iff_eq, bne, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]) <;> omega


theorem mul_refines : MulRefines := by
  intro c
  cases c with
  | mk a b carry zero pc =>
    have ha := a.isLt
    have hb := b.isLt
    have ha16 : (a.toNat : Int) < 65536 := by omega
    have hb16 : (b.toNat : Int) < 65536 := by omega
    have hdiv : 0 ≤ (a.toNat : Int) / 2 ∧ (a.toNat : Int) / 2 < 256 := by omega
    have hab : a.toNat * b.toNat < 65536 := by
      have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
      omega
    cases carry <;>
      dsimp +instances [Refines, abs, Spec.step]
    all_goals
      simp +instances (disch := omega) [MulRefines, Refines, y_vardar8_2emul_0707ac3347ab, y_vardar8_2emul_0707ac3347ab_eval_succ, y_vardar8_2emul_0707ac3347ab_eval_step,
        ha16, hb16, hdiv, Nat.mod_eq_of_lt, ite_eq_left, ite_eq_right,
        BitVec.toNat_setWidth, Except.map,
        YugoExec.bind, YugoExec.lift, Yugo.value, Yugo.convert, Yugo.fits,
        Yugo.div, Yugo.rem, Yugo.add, Yugo.mul, Yugo.checked, Yugo.shr, Yugo.shiftCount,
        abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2,
        y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, BitVec.ofInt_ofNat, Spec.State.mk.injEq,
        beq_iff_eq, decide_eq_true_eq, Int.natCast_tdiv_eq_ediv,
        Int.tmod_eq_emod_of_nonneg, ← Int.natCast_mul, ← Int.natCast_add,
        ← Int.natCast_emod, ← Int.natCast_ediv, yugo_masks] <;>
        (try (repeat' apply And.intro)) <;>
        (try apply Bool.eq_iff_iff.mpr) <;>
        (try simp only [beq_iff_eq, bne, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]) <;> omega


private theorem adc_false (a b : BitVec 8) (zero : Bool) (pc : BitVec 16) (operand : BitVec 8) :
    Refines (y_vardar8_2eadc_64f2fa20a3a2 8 (.mk a b false zero pc) operand)
      (Spec.step (abs (.mk a b false zero pc)) (.adc operand.toNat)) := by
  have ha := a.isLt
  have hv := operand.isLt
  have ha16 : (a.toNat : Int) < 65536 := by omega
  have hb16 : (operand.toNat : Int) < 65536 := by omega
  dsimp +instances [Refines, abs, Spec.step,
    y_vardar8_2eadc_64f2fa20a3a2, y_vardar8_2eadc_64f2fa20a3a2_eval_succ, y_vardar8_2eadc_64f2fa20a3a2_eval_step,
    YugoExec.bind, YugoExec.lift,
    y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2,
    y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4]
  simp +instances (disch := omega) [AdcRefines, Refines, y_vardar8_2eadc_64f2fa20a3a2, y_vardar8_2eadc_64f2fa20a3a2_eval_succ, y_vardar8_2eadc_64f2fa20a3a2_eval_step,
    ha16, hb16, Nat.mod_eq_of_lt, ite_eq_left, ite_eq_right,
    BitVec.toNat_setWidth, Except.map,
    YugoExec.bind, YugoExec.lift, Yugo.value, Yugo.convert, Yugo.fits,
    Yugo.div, Yugo.rem, Yugo.add, Yugo.mul, Yugo.checked, Yugo.shr, Yugo.shiftCount,
    abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2,
    y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.ofInt_ofNat, Spec.State.mk.injEq,
    beq_iff_eq, decide_eq_true_eq, Int.natCast_tdiv_eq_ediv,
    Int.tmod_eq_emod_of_nonneg, ← Int.natCast_mul, ← Int.natCast_add,
    ← Int.natCast_emod, ← Int.natCast_ediv, yugo_masks] <;>
    (try (repeat' apply And.intro)) <;>
    (try apply Bool.eq_iff_iff.mpr) <;>
    (try simp only [beq_iff_eq, bne, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]) <;> omega



private theorem adc_true (a b : BitVec 8) (zero : Bool) (pc : BitVec 16) (operand : BitVec 8) :
    Refines (y_vardar8_2eadc_64f2fa20a3a2 8 (.mk a b true zero pc) operand)
      (Spec.step (abs (.mk a b true zero pc)) (.adc operand.toNat)) := by
  have ha := a.isLt
  have hv := operand.isLt
  have ha16 : (a.toNat : Int) < 65536 := by omega
  have hb16 : (operand.toNat : Int) < 65536 := by omega
  dsimp +instances [Refines, abs, Spec.step,
    y_vardar8_2eadc_64f2fa20a3a2, y_vardar8_2eadc_64f2fa20a3a2_eval_succ, y_vardar8_2eadc_64f2fa20a3a2_eval_step,
    YugoExec.bind, YugoExec.lift,
    y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2,
    y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4]
  simp +instances (disch := omega) [AdcRefines, Refines, y_vardar8_2eadc_64f2fa20a3a2, y_vardar8_2eadc_64f2fa20a3a2_eval_succ, y_vardar8_2eadc_64f2fa20a3a2_eval_step,
    ha16, hb16, Nat.mod_eq_of_lt, ite_eq_left, ite_eq_right,
    BitVec.toNat_setWidth, Except.map,
    YugoExec.bind, YugoExec.lift, Yugo.value, Yugo.convert, Yugo.fits,
    Yugo.div, Yugo.rem, Yugo.add, Yugo.mul, Yugo.checked, Yugo.shr, Yugo.shiftCount,
    abs, Spec.step, y_vardar8_2eCpu_f0, y_vardar8_2eCpu_f1, y_vardar8_2eCpu_f2,
    y_vardar8_2eCpu_f3, y_vardar8_2eCpu_f4, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.ofInt_ofNat, Spec.State.mk.injEq,
    beq_iff_eq, decide_eq_true_eq, Int.natCast_tdiv_eq_ediv,
    Int.tmod_eq_emod_of_nonneg, ← Int.natCast_mul, ← Int.natCast_add,
    ← Int.natCast_emod, ← Int.natCast_ediv, yugo_masks] <;>
    (try (repeat' apply And.intro)) <;>
    (try apply Bool.eq_iff_iff.mpr) <;>
    (try simp only [beq_iff_eq, bne, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]) <;> omega



theorem adc_refines : AdcRefines := by
  intro c operand
  cases c with
  | mk a b carry zero pc =>
    cases carry
    · exact adc_false a b zero pc operand
    · exact adc_true a b zero pc operand

end Vardar
