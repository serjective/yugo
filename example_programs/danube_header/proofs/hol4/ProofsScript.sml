open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory integer_wordTheory;
open YugoExportTheory YugoExecTheory YugoTypesTheory SpecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem be16_runs:
  !high low:word8. y_danube_2ebe16_exec_runs high low (n2w (w2n high * 256 + w2n low):word16)
Proof
  rpt gen_tac >>
  `w2n high < 256 /\ w2n low < 256` by
    (mp_tac (Q.ISPEC `high:word8` w2n_lt) >> mp_tac (Q.ISPEC `low:word8` w2n_lt) >>
     simp [dimword_def, dimindex_8]) >>
  `w2n high < 65536 /\ w2n low < 65536 /\ w2n high * 256 < 65536 /\ w2n high * 256 + w2n low < 65536` by decide_tac >>
  ONCE_REWRITE_TAC [y_danube_2ebe16_exec_runs_eq] >>
  ASM_SIMP_TAC (srw_ss()) [boolTheory.LET_DEF, ygx_bind_def, ygx_cast_def, ygx_value_def, ygx_fits_def,
    ygx_mul_def, ygx_add_def, ygx_checked_def, dimindex_16, dimword_def, dimindex_8,
    i2w_pos, w2w_def, w2n_n2w, INT_MUL, INT_ADD]
QED
Theorem decode_refines: decode_refines_goal
Proof
  rw [decode_refines_goal_def] >>
  Cases_on `w2n available < 4` >-
    (qexists_tac `y_danube_2eDecoded_c0` >>
     ASM_SIMP_TAC (srw_ss()) [y_danube_2edecode_exec_runs_eq, ygx_value_def,
       danube_abs_def, decode_spec_def, dimword_def, dimindex_8]) >>
  Cases_on `w2n magic = 67` >-
    (Cases_on `1 < w2n flags` >-
      (qexists_tac `y_danube_2eDecoded_c2` >>
       ASM_SIMP_TAC (srw_ss()) [y_danube_2edecode_exec_runs_eq, ygx_value_def, ygx_get_def, int_gt,
         ygx_bind_def, danube_abs_def, decode_spec_def, dimword_def, dimindex_8, dimindex_64, w2i_n2w_pos, wordsTheory.INT_MIN_def]) >>
     qexists_tac `y_danube_2eDecoded_c3 (y_danube_2eHeader_mk
       (n2w (w2n high * 256 + w2n low)) (w2n flags = 1))` >>
     `w2n high < 256 /\ w2n low < 256` by
       (mp_tac (Q.ISPEC `high:word8` w2n_lt) >> mp_tac (Q.ISPEC `low:word8` w2n_lt) >>
        simp [dimword_def, dimindex_8]) >>
     `w2n high * 256 + w2n low < 65536` by decide_tac >>
     ASM_SIMP_TAC (srw_ss()) [y_danube_2edecode_exec_runs_eq, ygx_value_def, ygx_get_def, int_gt,
       ygx_bind_def, danube_abs_def, decode_spec_def, dimword_def, dimindex_8, dimindex_64, w2i_n2w_pos, wordsTheory.INT_MIN_def,
       y_danube_2eHeader_field_length_def, y_danube_2eHeader_field_urgent_def,
       y_danube_2eHeader_f0_def, y_danube_2eHeader_f1_def, w2n_n2w, dimindex_16, be16_runs]) >>
  qexists_tac `y_danube_2eDecoded_c1` >>
  ASM_SIMP_TAC (srw_ss()) [y_danube_2edecode_exec_runs_eq, ygx_value_def, ygx_get_def, int_gt,
    ygx_bind_def, danube_abs_def, decode_spec_def, dimword_def, dimindex_8, dimindex_64, w2i_n2w_pos, wordsTheory.INT_MIN_def]
QED
val _ = export_theory();
