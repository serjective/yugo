open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
open YugoExecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem assemble_refines: assemble_refines_goal
Proof
  SIMP_TAC (srw_ss() ++ wordsLib.WORD_ss ++ intReduce.INT_REDUCE_ss) [assemble_refines_goal_def,
    y_dobruca_2edobruca_exec_runs_eq, y_dobruca_2eizmir_exec_runs_eq,
    y_dobruca_2eassemble_exec_runs_eq, LET_DEF, ygx_initialized_def, ygx_bind_def,
    ygx_bool_not_def, ygx_value_def,
    y_tuple_28u8_3b_29_field_0_def, y_tuple_28u8_3b_29_f0_def]
QED

val _ = export_theory();
