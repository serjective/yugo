open HolKernel Parse boolLib bossLib listTheory wordsTheory integerTheory integer_wordTheory;
open YugoExportTheory YugoExecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem fill_refines: fill_refines_goal
Proof
  SIMP_TAC (srw_ss() ++ intReduce.INT_REDUCE_ss) [fill_refines_goal_def,
    y_maritsa_2efill_5fright_exec_runs_eq, y_maritsa_2eedirne_exec_runs_eq,
    y_core_2ewrite_5fspan_f17e75ed18aa_exec_runs_eq, y_core_2esplit_5fwrite_7f4ee482f9a3_exec_runs_eq,
    ygx_span_range_def, ygx_span_index_def, ygx_split_span_def, ygx_span_contents_def,
    ygx_write_span_def, ygx_shift_span_def, ygx_get_def, ygx_set_def, ygx_bind_def,
    ygx_value_def, w2i_n2w_pos, wordsTheory.INT_MIN_def, dimindex_64, LUPDATE_compute]
QED

val _ = export_theory();
