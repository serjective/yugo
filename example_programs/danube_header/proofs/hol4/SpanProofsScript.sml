open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory integer_wordTheory;
open YugoExportTheory YugoExecTheory YugoTypesTheory SpecTheory GoalsTheory ProofsTheory;
val _ = new_theory "SpanProofs";

Theorem span_count:
  !bytes:word8 list. LENGTH bytes < 9223372036854775808 ==>
      ygx_value T (ygx_span_count bytes) = &(LENGTH bytes)
Proof
  rw [ygx_value_def, ygx_span_count_def] >>
  irule w2i_n2w_pos >> fs [wordsTheory.INT_MIN_def, dimindex_64]
QED

Theorem short_header:
  !bytes. LENGTH bytes < 4 ==>
    y_danube_2edecode_5fspan_exec_runs bytes
      (y_tuple_28danube_2eDecoded_3bu8_3b_29_mk y_danube_2eDecoded_c0 0w)
Proof
  rpt strip_tac >>
  `LENGTH bytes < 9223372036854775808` by decide_tac >>
  simp [y_danube_2edecode_5fspan_exec_runs_eq, ygx_bind_def, span_count, ygx_value_def,
        dimindex_64, w2i_n2w_pos, wordsTheory.INT_MIN_def, INT_LT]
QED

Theorem span_run:
  !magic flags high low rest header.
    LENGTH (magic::flags::high::low::rest) < 9223372036854775808 /\
    y_danube_2edecode_exec_runs [magic;flags;high;low] 4w header ==>
    y_danube_2edecode_5fspan_exec_runs (magic::flags::high::low::rest)
        (y_tuple_28danube_2eDecoded_3bu8_3b_29_mk header (danube_consumed (danube_abs header)))
Proof
  rpt strip_tac >>
  drule span_count >> strip_tac >>
  Cases_on `header` >>
  fs [y_danube_2edecode_5fspan_exec_runs_eq, ygx_bind_def, ygx_get_def, ygx_value_def,
      dimindex_64, dimindex_32, dimindex_8, w2i_n2w_pos, dimword_def, wordsTheory.INT_MIN_def,
      INT_LT, INT_LE, danube_consumed_def, danube_abs_def] >>
  first_assum (fn th =>
    let val (head, args) = strip_comb (concl th) in
      if aconv head ``y_danube_2edecode_exec_runs``
      then EXISTS_TAC (List.last args) else NO_TAC
    end) >>
  fs [ygx_value_def, dimindex_32, dimword_def]
QED

Theorem full_header:
  !magic flags high low rest.
    LENGTH (magic::flags::high::low::rest) < 9223372036854775808 ==>
    ?header. y_danube_2edecode_5fspan_exec_runs (magic::flags::high::low::rest)
        (y_tuple_28danube_2eDecoded_3bu8_3b_29_mk header
          (danube_consumed (danube_span_spec (magic::flags::high::low::rest)))) /\
      danube_abs header = danube_span_spec (magic::flags::high::low::rest)
Proof
  rpt strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [decode_refines_goal_def] decode_refines) >>
  disch_then (qspecl_then [`magic`, `flags`, `high`, `low`, `4w`] strip_assume_tac) >>
  `danube_abs result = danube_span_spec (magic::flags::high::low::rest)` by
    fs [danube_span_spec_def, w2n_n2w, dimword_def, dimindex_8] >>
  qexists_tac `result` >> metis_tac [span_run]
QED

Theorem decode_span_refines: decode_span_refines_goal
Proof
  rw [decode_span_refines_goal_def] >>
  Cases_on `bytes` >- (qexists_tac `y_danube_2eDecoded_c0` >>
    simp [danube_abs_def, danube_span_spec_def, danube_consumed_def, short_header]) >>
  Cases_on `t` >- (qexists_tac `y_danube_2eDecoded_c0` >>
    simp [danube_abs_def, danube_span_spec_def, danube_consumed_def, short_header]) >>
  Cases_on `t'` >- (qexists_tac `y_danube_2eDecoded_c0` >>
    simp [danube_abs_def, danube_span_spec_def, danube_consumed_def, short_header]) >>
  Cases_on `t` >- (qexists_tac `y_danube_2eDecoded_c0` >>
    simp [danube_abs_def, danube_span_spec_def, danube_consumed_def, short_header]) >>
  irule full_header >> fs []
QED

Theorem decode_window_refines: decode_window_refines_goal
Proof
  rw [decode_window_refines_goal_def] >>
  mp_tac (SIMP_RULE (srw_ss()) [decode_span_refines_goal_def] decode_span_refines) >>
  disch_then (qspec_then `[magic;flags;high;low]` mp_tac) >>
  simp [] >> strip_tac >> qexists_tac `header` >>
  ASM_SIMP_TAC (srw_ss() ++ intReduce.INT_REDUCE_ss) [y_danube_2edecode_5fwindow_exec_runs_eq,
    y_core_2eread_5fspan_8419311ef0aa_exec_runs_eq, ygx_slice_read_def, ygx_bind_def,
    ygx_value_def, ygx_sub_def, ygx_checked_def, i2w_pos, w2i_n2w_pos,
    wordsTheory.INT_MIN_def, dimindex_64]
QED

val _ = export_theory();
