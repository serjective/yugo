open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory integerTheory integer_wordTheory;
open listTheory alignmentTheory wordsLib arm8Theory arm8_stepTheory;
open YugoExportTheory YugoExecTheory YugoArm8Theory YugoArm8StepsTheory;
val _ = new_theory "Proofs";

Theorem varna_reference:
  !x k. y_varna_2eportable_exec_runs x k (word_ror x (w2n k))
Proof
  simp [y_varna_2eportable_exec_runs_eq, ygx_cast_def, ygx_value_def, i2w_def,
        y_core_2erotate_5fright_ac33f8256b1c_exec_runs_eq, ygx_bind_def]
QED

Theorem varna_rotation:
  y_varna_2erotated_arm8_equiv
Proof
  rw [y_varna_2erotated_arm8_equiv_def, ym_environment_def,
      y_varna_2erotated_arm8_code_def, ym_word_def, y_varna_2erotated_arm8_returns_def] >>
  `aligned 2 (4w:word64) /\ aligned 2 (8w:word64)` by
    simp [aligned_w2n, dimword_def, dimindex_64] >>
  `aligned 2 (s.PC + 4w) /\ aligned 2 (s.PC + 8w)` by simp [aligned_add_sub] >>
  `s.PC <> s.PC + 8w /\ s.PC + 4w <> s.PC + 8w` by
    (ONCE_REWRITE_TAC [EQ_SYM_EQ] >> simp [WORD_ADD_INV_0_EQ, n2w_11, dimword_def, dimindex_64]) >>
  qexists_tac `SUC (SUC (SUC 0))` >>
  fs [INT_LT, ym_steps_def, ym_word_def, ym_preserved_def,
      ym_step_9ac12c08, ym_step_aa0803e0, ym_step_d65f03c0,
      varna_reference, MOD_LESS, combinTheory.UPDATE_def]
QED
val _ = export_theory();
