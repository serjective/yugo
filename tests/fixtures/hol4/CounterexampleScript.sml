open HolKernel Parse boolLib bossLib wordsTheory wordsLib arithmeticTheory listTheory;
open alignmentTheory arm8Theory arm8_stepTheory YugoArm8Theory YugoArm8StepsTheory;
val _ = new_theory "Counterexample";

Definition ohrid_def:
  ohrid = (ARB:arm8_state) with
    <| PC := 0w; SP_EL0 := 0w; exception := NoException;
       PSTATE := (ARB:ProcState) with EL := 0w;
       SCTLR_EL1 := (ARB:SCTLRType) with <| E0E := F; SA0 := F |>;
       TCR_EL1 := (ARB:TCR_EL1) with <| TBI0 := F; TBI1 := F |>;
       REG := (\r. if r = 19w then 67w else 0w);
       MEM := (\a. EL (w2n a) [0xf3w;3w;0w;0xaaw;0xc0w;3w;0x5fw;0xd6w]) |>
End

Theorem ohrid_input:
  ym_environment ohrid /\
  EVERY (ym_word ohrid.MEM ohrid.PC) y_Main_2erotated_arm8_code /\
  w2n ohrid.PC + 8 <= 2 ** 64
Proof
  simp [ym_environment_def, ohrid_def, ym_word_def, y_Main_2erotated_arm8_code_def,
        aligned_w2n] >> EVAL_TAC
QED

Theorem ohrid_counterexample:
  ~y_Main_2erotated_arm8_equiv
Proof
  DISCH_THEN (mp_tac o Q.SPECL [`ohrid`, `ohrid.REG 0w`] o
              REWRITE_RULE [y_Main_2erotated_arm8_equiv_def]) >>
  simp (CONJUNCTS ohrid_input @ CONJUNCTS (CONJUNCT2 ohrid_input)) >>
  strip_tac >>
  Cases_on `n` >> fs [ym_steps_def] >>
  Cases_on `n'` >>
  fs [ym_steps_def, y_Main_2erotated_arm8_returns_def, ohrid_def,
      ym_preserved_def, ym_step_aa0003f3, ym_step_d65f03c0,
      aligned_w2n, combinTheory.UPDATE_def]
QED
val _ = export_theory();
