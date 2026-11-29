open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
open YugoExecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem region_steps:
  (ygx_try_growable_region 64 (T::rest) = (SOME ((64,128,16),128),rest)) /\
  (ygx_try_growable_region 64 (F::rest) = (NONE,rest)) /\
  (ygx_growable_allocate ((64,128,16),128) 8 8 rest = (((72,128,16),128),T,rest)) /\
  (ygx_growable_allocate ((72,128,16),128) 128 8 (T::rest) = (((128,128,16),256),T,rest)) /\
  (ygx_growable_allocate ((72,128,16),128) 128 8 (F::rest) = (((72,128,16),128),F,rest)) /\
  (ygx_growable_allocate ((72,128,16),128) 56 8 rest = (((128,128,16),128),T,rest))
Proof
  SIMP_TAC (srw_ss() ++ numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss)
    [LET_DEF, ygx_take_allocation_def, ygx_try_growable_region_def, ygx_fixed_allocate_def,
     ygx_growable_allocate_def, arithmeticTheory.MAX_DEF]
QED

Theorem reserve_refines: reserve_refines_goal
Proof
  SIMP_TAC (srw_ss() ++ numSimps.REDUCE_ss ++ wordsLib.WORD_ss ++ intReduce.INT_REDUCE_ss)
   [reserve_refines_goal_def, y_morava_2ereserve_exec_runs_eq, LET_DEF, ygx_bind_def,
    ygx_value_def, ygx_get_def, integer_wordTheory.w2i_n2w_pos, wordsTheory.INT_MIN_def, dimindex_64,
    region_steps,
    rich_listTheory.LENGTH_REPLICATE, rich_listTheory.EL_REPLICATE,
    y_tuple_28core_2eRegion_3b_29_field_0_def, y_tuple_28core_2eRegion_3b_29_f0_def,
    y_tuple_28array_28u64_3b16_29_3b_29_field_0_def, y_tuple_28array_28u64_3b16_29_3b_29_f0_def,
    y_tuple_28Local_3c_5bu64_3b_2016_5d_3e_3b_29_field_0_def,
    y_tuple_28Local_3c_5bu64_3b_2016_5d_3e_3b_29_f0_def,
    y_tuple_28Local_3c_5bu64_3b_207_5d_3e_3b_29_field_0_def,
    y_tuple_28Local_3c_5bu64_3b_207_5d_3e_3b_29_f0_def]
QED

val _ = export_theory();
