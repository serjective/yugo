open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
open YugoExecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem reclaim_refines: reclaim_refines_goal
Proof
  SIMP_TAC (srw_ss() ++ numSimps.REDUCE_ss ++ wordsLib.WORD_ss ++ intReduce.INT_REDUCE_ss)
   [reclaim_refines_goal_def, y_struma_2ereclaim_exec_runs_eq, LET_DEF, ygx_bind_def,
    ygx_value_def, ygx_get_def, integer_wordTheory.w2i_n2w_pos, wordsTheory.INT_MIN_def, dimindex_64,
    ygx_fixed_region_def, ygx_fixed_remaining_def, ygx_fixed_allocate_def,
    ygx_fixed_frozen_def, ygx_fixed_freeze_def, ygx_fixed_sub_region_def,
    ygx_sub_region_chunk_def, ygx_sub_region_with_chunk_def, ygx_fixed_close_sub_region_def,
    rich_listTheory.LENGTH_REPLICATE, rich_listTheory.EL_REPLICATE,
    y_tuple_28Local_3cu64_3e_3b_29_field_0_def, y_tuple_28Local_3cu64_3e_3b_29_f0_def,
    y_tuple_28Local_3c_5bu64_3b_209_5d_3e_3b_29_field_0_def,
    y_tuple_28Local_3c_5bu64_3b_209_5d_3e_3b_29_f0_def]
QED

val _ = export_theory();
