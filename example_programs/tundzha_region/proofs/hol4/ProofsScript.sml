open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
open YugoExecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem measure_refines: measure_refines_goal
Proof
  SIMP_TAC (srw_ss() ++ numSimps.REDUCE_ss ++ wordsLib.WORD_ss ++ intReduce.INT_REDUCE_ss)
   [measure_refines_goal_def,
    y_tundzha_2emeasure_exec_runs_eq, LET_DEF, ygx_bind_def, ygx_value_def,
    ygx_fixed_region_def, ygx_fixed_remaining_def, ygx_fixed_allocate_def,
    y_tuple_28Local_3cu8_3e_3b_29_field_0_def, y_tuple_28Local_3cu8_3e_3b_29_f0_def,
    y_tuple_28Local_3cu64_3e_3b_29_field_0_def, y_tuple_28Local_3cu64_3e_3b_29_f0_def,
    y_tuple_28u64_3b_29_field_0_def, y_tuple_28u64_3b_29_f0_def]
QED

val _ = export_theory();
