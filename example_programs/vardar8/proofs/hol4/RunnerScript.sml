open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory;
open ImplementationTheory YugoExecTheory SpecTheory GoalsTheory ProofsTheory;
val _ = new_theory "Runner";

Theorem step_completes:
  !c i. ?next. step_runs c i next /\
    vardar_abs next = step (vardar_abs c) (abs_op i)
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`c`, `i`] (REWRITE_RULE [step_refines_goal_def, vardar_refines_def] step_refines)) >>
  rw [] >> qexists_tac `final` >>
  ASM_SIMP_TAC (srw_ss()) [step_runs_def, ygx_runs_def] >>
  qexists_tac `32` >> ASM_REWRITE_TAC []
QED

Theorem loop_completes:
  !edirne_remaining c edirne_program edirne_count edirne_index.
    LENGTH edirne_program = 67 /\ w2n edirne_count <= 67 /\ w2n edirne_index + edirne_remaining = w2n edirne_count ==>
    ?final. runner_loop edirne_count c edirne_index edirne_program final /\
      vardar_abs final = run (vardar_abs c) (MAP abs_op (TAKE edirne_remaining (DROP (w2n edirne_index) edirne_program)))
Proof
  Induct_on `edirne_remaining` >-
    (rpt strip_tac >> fs [] >> qexists_tac `c` >>
     ONCE_REWRITE_TAC [runner_loop_eq] >>
     ASM_SIMP_TAC (srw_ss()) [ygx_value_def, run_def]) >>
  rpt strip_tac >>
  `w2n edirne_index < w2n edirne_count /\ w2n edirne_index < 67 /\ w2n edirne_index < LENGTH edirne_program` by decide_tac >>
  `w2n (n2w (w2n edirne_index+1):word8) = w2n edirne_index+1` by
    simp [w2n_n2w, dimword_def, dimindex_8] >>
  mp_tac (Q.SPECL [`c`, `EL (w2n (edirne_index:word8)) edirne_program`] step_completes) >>
  disch_then (qx_choose_then `next` strip_assume_tac) >>
  qpat_x_assum `!c edirne_program edirne_count edirne_index. _` (qspecl_then
    [`next`, `edirne_program`, `edirne_count`, `n2w (w2n edirne_index+1):word8`] mp_tac) >>
  `w2n edirne_index + 1 + edirne_remaining = w2n edirne_count` by decide_tac >>
  ASM_SIMP_TAC (srw_ss()) [] >>
  disch_then (qx_choose_then `final` strip_assume_tac) >>
  qexists_tac `final` >> conj_tac >-
    (ONCE_REWRITE_TAC [runner_loop_eq] >>
     ASM_SIMP_TAC (srw_ss()) [index_cast, REWRITE_RULE [ygx_value_def] index_value, increment_index, ygx_get_def, ygx_value_def, ygx_bind_def] >>
     qexists_tac `next` >> ASM_REWRITE_TAC []) >>
  `DROP (w2n edirne_index) edirne_program = EL (w2n edirne_index) edirne_program :: DROP (SUC (w2n edirne_index)) edirne_program`
    by (irule drop_at >> decide_tac) >>
  ASM_SIMP_TAC (srw_ss()) [run_def, TAKE_def, ADD1]
QED

Theorem runner_completes: runner_completes_goal
Proof
  rw [runner_completes_goal_def] >>
  mp_tac (Q.SPECL [`w2n (edirne_count:word8)`, `c`, `edirne_program`, `edirne_count:word8`, `0w:word8`] loop_completes) >>
  ASM_SIMP_TAC (srw_ss()) [runner_runs_eq, ygx_value_def, dimword_def, dimindex_8]
QED
val _ = export_theory();
