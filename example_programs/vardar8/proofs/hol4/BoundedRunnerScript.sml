open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory integer_wordTheory;
open ImplementationTheory YugoExecTheory SpecTheory GoalsTheory;
open ProofsTheory;
val _ = new_theory "BoundedRunner";
Theorem eval_stop:
  !n c edirne_program edirne_count edirne_index. w2n edirne_count <= w2n edirne_index ==>
    runner_eval (SUC (SUC n))
      (runner_loop_state c edirne_program edirne_count edirne_index) = YgxOk c
Proof
  simp [runner_exec_eval_def, ygx_bind_def, ygx_value_def]
QED
Theorem eval_next:
  !n c next edirne_program edirne_count edirne_index.
    w2n edirne_index < w2n edirne_count /\ w2n edirne_index < 67 /\ w2n edirne_index < LENGTH edirne_program /\
    step_exec n c (EL (w2n edirne_index) edirne_program) = YgxOk next ==>
    runner_eval (SUC (SUC n))
      (runner_loop_state c edirne_program edirne_count edirne_index) =
    runner_eval n
      (runner_loop_state next edirne_program edirne_count (n2w (w2n edirne_index + 1)))
Proof
  rpt strip_tac >>
  simp [runner_exec_eval_def, ygx_bind_def, index_cast,
    REWRITE_RULE [ygx_value_def] index_value, increment_index, ygx_get_def, ygx_value_def]
QED
Theorem step_wide:
  !n c i. 32 <= n ==> vardar_refines (step_exec n c i)
    (step (vardar_abs c) (abs_op i))
Proof
  rpt strip_tac >> ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. step_exec k c i`, `32`, `n`,
      `step (vardar_abs c) (abs_op i)`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`, `i`] step_exec_monotone,
      ASSUME ``32 <= (n:num)``,
      Q.SPECL [`c`, `i`] (REWRITE_RULE [step_refines_goal_def] step_refines)]))
QED
Theorem loop_refines:
  !edirne_remaining c edirne_program edirne_count edirne_index.
    LENGTH edirne_program = 67 /\ w2n edirne_count <= 67 /\ w2n edirne_index + edirne_remaining = w2n edirne_count ==>
    vardar_refines (runner_eval (2*edirne_remaining+34)
      (runner_loop_state c edirne_program edirne_count edirne_index))
      (run (vardar_abs c) (MAP abs_op (TAKE edirne_remaining (DROP (w2n edirne_index) edirne_program))))
Proof
  Induct_on `edirne_remaining` >-
    (rpt strip_tac >> PURE_REWRITE_TAC [vardar_refines_def] >> qexists_tac `c` >> simp [run_def] >>
     match_mp_tac (SIMP_RULE arith_ss [] (Q.SPEC `32` eval_stop)) >> decide_tac) >>
  rpt strip_tac >>
  `w2n edirne_index < w2n edirne_count /\ w2n edirne_index < 67 /\ w2n edirne_index < LENGTH edirne_program` by decide_tac >>
  `w2n (n2w (w2n edirne_index+1):word8) = w2n edirne_index+1` by
    simp [w2n_n2w, dimword_def, dimindex_8] >>
  `32 <= 2*edirne_remaining+34` by decide_tac >>
  mp_tac (Q.SPECL [`2*edirne_remaining+34`, `c`, `EL (w2n (edirne_index:word8)) edirne_program`] step_wide) >>
  asm_simp_tac (srw_ss()) [vardar_refines_def] >>
  disch_then (qx_choose_then `next` strip_assume_tac) >>
  qpat_x_assum `!c edirne_program edirne_count edirne_index. _` (qspecl_then
    [`next`, `edirne_program`, `edirne_count`, `n2w (w2n edirne_index+1):word8`] mp_tac) >>
  `w2n edirne_index + 1 + edirne_remaining = w2n edirne_count` by decide_tac >>
  `runner_eval (2*SUC edirne_remaining+34)
      (runner_loop_state c edirne_program edirne_count edirne_index) =
    runner_eval (2*edirne_remaining+34)
      (runner_loop_state next edirne_program edirne_count
        (n2w (w2n edirne_index+1)))` by
    (mp_tac (Q.SPECL [`2*edirne_remaining+34`, `c`, `next`, `edirne_program`,
       `edirne_count`, `edirne_index`] eval_next) >>
     PURE_REWRITE_TAC [DECIDE ``!n:num. 2*SUC n+34 = SUC (SUC (2*n+34))``] >>
     asm_simp_tac arith_ss []) >>
  `DROP (w2n edirne_index) edirne_program = EL (w2n edirne_index) edirne_program :: DROP (SUC (w2n edirne_index)) edirne_program`
    by (irule drop_at >> decide_tac) >>
  asm_simp_tac (srw_ss()) [vardar_refines_def, run_def, TAKE_def, ADD1]
QED

Theorem eval_monotone:
  !s. ygx_monotone (\n. runner_eval n s)
Proof
  gen_tac >> irule ygx_monotone_of_approx >>
  simp [runner_eval_approx]
QED
Theorem eval_start:
  !n c edirne_program edirne_count. w2n edirne_count <= 67 ==>
    runner_exec (SUC n) c edirne_program edirne_count =
    runner_eval n
      (runner_loop_state c edirne_program edirne_count 0w)
Proof
  simp [runner_exec_def, runner_exec_eval_def,
    ygx_bind_def, ygx_value_def, w2n_n2w, dimword_def, dimindex_8]
QED
Theorem runner_refines: runner_refines_goal
Proof
  PURE_REWRITE_TAC [runner_refines_goal_def] >>
  map_every qx_gen_tac [`c`, `edirne_program`, `edirne_count`] >> strip_tac >>
  mp_tac (Q.SPECL [`w2n (edirne_count:word8)`, `c`, `edirne_program`,
    `edirne_count:word8`, `0w:word8`] loop_refines) >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >>
  `runner_exec 256 c edirne_program edirne_count =
    runner_eval 255
      (runner_loop_state c edirne_program edirne_count 0w)` by
    (irule (SIMP_RULE arith_ss [] (Q.SPEC `255` eval_start)) >> simp []) >>
  asm_simp_tac (srw_ss()) [] >>
  match_mp_tac (BETA_RULE (Q.SPECL [
    `\n. runner_eval n
      (runner_loop_state c edirne_program (edirne_count:word8) 0w)`,
    `2*w2n (edirne_count:word8)+34`, `255`,
    `run (vardar_abs c) (MAP abs_op (TAKE (w2n (edirne_count:word8)) edirne_program))`]
    refines_mono)) >>
  asm_simp_tac (srw_ss()) [eval_monotone] >> decide_tac
QED
val _ = export_theory();
