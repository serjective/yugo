open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory integer_wordTheory;
open YugoExportTheory YugoExecTheory YugoExecLibTheory SpecTheory GoalsTheory;
val _ = new_theory "Proofs";

Theorem nis_load:
  !pre a b c d e f g h rest.
    LENGTH pre < 9223372036854775808 ==>
    y_core_2eload_5fbe_3d53dcbc481b_exec_runs (pre ++ a::b::c::d::e::f::g::h::rest)
      (n2w (LENGTH pre)) (nis_window a b c d e f g h)
Proof
  rpt strip_tac >>
  `w2i (n2w (LENGTH pre):word64) = &(LENGTH pre)` by
     (irule w2i_n2w_pos >> fs [wordsTheory.INT_MIN_def, dimindex_64]) >>
  `(ygx_load_bytes T (pre ++ a::b::c::d::e::f::g::h::rest) (&(LENGTH pre)):word64 ygx_result) =
     ygx_load_bytes T (a::b::c::d::e::f::g::h::rest) 0` by
    simp [ygx_load_bytes_def, dimindex_64, INT_ADD, INT_LE, DROP_APPEND] >>
  simp [y_core_2eload_5fbe_3d53dcbc481b_exec_runs_eq, ygx_value_def,
        ygx_load_be64_concat, nis_window_def, ygx_bind_def]
QED

Theorem nis_bit:
  !x:word64. !i. word_bit i x <=> i <= 63 /\ bit$BIT i (w2n x)
Proof
  Cases >> simp [word_bit_n2w, dimindex_64]
QED

Theorem nis_leading:
  !x. nis_prefix x (ygx_leading_zeros x)
Proof
  gen_tac >> Cases_on `x = 0w` >-
    simp [nis_prefix_def, ygx_leading_zeros_zero, dimindex_64] >>
  drule LOG2_w2n_lt >> simp [dimindex_64] >> strip_tac >>
  `w2n x <> 0` by simp [w2n_eq_0] >>
  `63 - (63 - bit$LOG2 (w2n x)) = bit$LOG2 (w2n x)` by decide_tac >>
  `!i. i < 63 - bit$LOG2 (w2n x) ==> ~word_bit (63 - i) x` by
    (rpt strip_tac >>
     `bit$LOG2 (w2n x) < 63 - i` by decide_tac >>
     metis_tac [nis_bit, bitTheory.NOT_BIT_GT_LOG2]) >>
  simp [nis_prefix_def, ygx_leading_zeros_def, dimindex_64] >>
  simp [nis_bit, bitTheory.BIT_LOG2] >> decide_tac
QED

Theorem prefix_refines:
  prefix_goal
Proof
  rw [prefix_goal_def] >>
  qexists_tac `ygx_leading_zeros (nis_window a b c d e f g h)` >>
  simp [nis_leading, y_nis_2eprefix_exec_runs_eq] >>
  qexists_tac `nis_window a b c d e f g h` >>
  simp [nis_load, y_core_2eleading_5fzeros_e8e996a40b23_exec_runs_eq, ygx_bind_def]
QED

Theorem nis_bits:
  !a b c d e f g h n. n < 8 ==>
    (nis_window a b c d e f g h << n) >>> 56 = nis_peek a b n
Proof
  rpt strip_tac >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7` by decide_tac >>
  pop_assum strip_assume_tac >>
  fs [nis_window_def, nis_peek_def] >> blastLib.BBLAST_TAC
QED

Theorem peek_refines:
  peek_goal
Proof
  rw [peek_goal_def] >>
  `w2n (n2w n:word64) = n` by
    (simp [w2n_n2w, dimword_def, dimindex_64] >> decide_tac) >>
  simp [y_nis_2epeek_exec_runs_eq, ygx_value_def, INT_LT, dimindex_64, dimword_def] >>
  qexists_tac `nis_window a b c d e f g h` >>
  simp [nis_load, ygx_shift_def, ygx_value_def, ygx_bind_def, dimindex_64, dimword_def,
        nis_bits, INT_LT]
QED
val _ = export_theory();
