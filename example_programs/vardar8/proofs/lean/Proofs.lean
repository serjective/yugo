import Instructions
namespace Vardar
set_option maxRecDepth 16384
set_option maxHeartbeats 60000
set_option linter.unusedSimpArgs false

private theorem bind_id (r : YugoExec.Result α) :
    YugoExec.bind r YugoExec.Result.ok = r := by cases r <;> rfl

theorem refines_mono {f : Nat → YugoExec.Result Cpu} {n m : Nat} {s : Spec.State}
    (hm : YugoExec.Monotone f) (hle : n ≤ m) (h : Refines (f n) s) : Refines (f m) s := by
  obtain ⟨final, he, hs⟩ := h
  exact ⟨final, hm n m hle (.ok final) (by intro e; cases e) he, hs⟩

theorem step_refines : StepRefines := by
  intro c i
  cases i <;>
    simp only [y_vardar8_2estep_da6f76fd5cfa, y_vardar8_2estep_da6f76fd5cfa_eval_succ, y_vardar8_2estep_da6f76fd5cfa_eval_step,
      YugoExec.bind_ok, Yugo.value, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Int.reduceEq, BEq.beq,
      y_tuple_28u8_3b_29_f0, y_tuple_28u16_3b_29_f0, bind_id, absOp]
  all_goals simp
  case c0 operand => exact refines_mono (y_vardar8_2eadc_64f2fa20a3a2_monotone c operand) (show 8 ≤ 28 by decide) (adc_refines c operand)
  case c1 operand => exact refines_mono (y_vardar8_2emask_e709a2db3403_monotone c operand) (show 8 ≤ 27 by decide) (mask_refines c operand)
  case c2 => exact refines_mono (y_vardar8_2elsr_42b838c099b9_monotone c) (show 8 ≤ 26 by decide) (lsr_refines c)
  case c3 =>
    exact @refines_mono (fun n => y_vardar8_2emul_0707ac3347ab n c) 8 25
      (Spec.step (abs c) .mul) (y_vardar8_2emul_0707ac3347ab_monotone c)
      (by decide) (mul_refines c)
  case c4 => exact refines_mono (y_vardar8_2einc_03e21a55b56a_monotone c) (show 8 ≤ 24 by decide) (inc_refines c)
  case c5 operand => exact refines_mono (y_vardar8_2ejmp_16270ea83af1_monotone c operand) (show 8 ≤ 23 by decide) (jmp_refines c operand)

theorem run_refines : RunRefines := by
  intro c program
  induction program generalizing c with
  | nil => exact ⟨c, rfl, rfl⟩
  | cons i rest ih =>
    obtain ⟨next, he, hs⟩ := step_refines c i
    obtain ⟨final, hf, hr⟩ := ih next
    refine ⟨final, ?_, ?_⟩
    · simpa only [runImpl, he, YugoExec.bind_ok] using hf
    · simpa only [List.map_cons, Spec.run, ← hs] using hr

end Vardar
