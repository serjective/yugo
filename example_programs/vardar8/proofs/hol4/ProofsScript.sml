open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory integerTheory integer_wordTheory;
open ImplementationTheory YugoExecTheory SpecTheory GoalsTheory;
val _ = new_theory "Proofs";
Theorem jmp_refines: jmp_refines_goal
Proof
  rw [jmp_refines_goal_def] >> Cases_on `c` >>
  PURE_REWRITE_TAC [numLib.num_CONV ``8:num``, jmp_exec_def,
    jmp_exec_eval_def, ygx_bind_def] >>
  simp [vardar_refines_def, vardar_abs_def, step_def, ygx_bind_def,
    ygx_add_def, ygx_checked_def, ygx_value_def,
    cpu_a_def, cpu_b_def, cpu_carry_def,
    cpu_zero_def, cpu_pc_def, word_add_n2w, w2n_n2w, INT_ADD, i2w_pos, n2w_11, dimword_def, dimindex_8, dimindex_16]
QED
Theorem inc_refines: inc_refines_goal
Proof
  rw [inc_refines_goal_def] >> Cases_on `c` >>
  PURE_REWRITE_TAC [numLib.num_CONV ``8:num``, inc_exec_def,
    inc_exec_eval_def, ygx_bind_def] >>
  simp [vardar_refines_def, vardar_abs_def, step_def, ygx_bind_def,
    ygx_add_def, ygx_checked_def, ygx_value_def,
    cpu_a_def, cpu_b_def, cpu_carry_def,
    cpu_zero_def, cpu_pc_def, word_add_n2w, w2n_n2w, INT_ADD, i2w_pos, n2w_11, dimword_def, dimindex_8, dimindex_16]
QED
Theorem word_and_value:
  !a b:word8. w2n (a && b) = BITWISE 8 ( /\ ) (w2n a) (w2n b)
Proof
  rpt gen_tac >>
  CONV_TAC (LAND_CONV (RAND_CONV (BINOP_CONV (REWR_CONV (GSYM n2w_w2n))))) >>
  PURE_REWRITE_TAC [word_and_n2w] >>
  simp [word_and_n2w, w2n_n2w, dimword_def, dimindex_8, bitTheory.BITWISE_LT_2EXP, LESS_MOD] >>
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.SPEC `8` bitTheory.BITWISE_LT_2EXP))
QED
Theorem mask_refines: mask_refines_goal
Proof
  rw [mask_refines_goal_def] >> Cases_on `c` >>
  PURE_REWRITE_TAC [numLib.num_CONV ``8:num``, mask_exec_def,
    mask_exec_eval_def, ygx_bind_def] >>
  simp [vardar_refines_def, vardar_abs_def, step_def, ygx_bind_def,
    ygx_add_def, ygx_checked_def, ygx_value_def,
    cpu_a_def, cpu_b_def, cpu_carry_def,
    word_and_value, cpu_zero_def, cpu_pc_def, word_add_n2w, w2n_n2w, INT_ADD, i2w_pos, n2w_11, dimword_def, dimindex_8, dimindex_16] >> metis_tac [word_and_value, w2n_eq_0]
QED
Theorem divrem_two:
  !remainder (a:word8). ygx_divrem remainder F a (2w:word8) =
    YgxOk (n2w (if remainder then w2n a MOD 2 else w2n a DIV 2):word8)
Proof
  rpt gen_tac >>
  `w2n a < 256` by (mp_tac (Q.ISPEC `a:word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  `w2n a DIV 2 < 256` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n a` >> simp [DIV_LESS_EQ]) >>
  `w2n a = w2n a DIV 2 * 2 + w2n a MOD 2` by
    metis_tac [DIVISION, DECIDE ``0 < 2:num``] >>
  pop_assum (mp_tac o AP_TERM ``\n:num. (&n:int)``) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [GSYM INT_ADD, GSYM INT_MUL] >>
  DISCH_TAC >>
  `(&(w2n a):int) - &(w2n a DIV 2)*2 = &(w2n a MOD 2)` by intLib.ARITH_TAC >>
  qpat_x_assum `(&(w2n a):int) = _` kall_tac >>
  Cases_on `remainder` >>
  simp [ygx_divrem_def, ygx_value_def, ygx_quot_def, ygx_fits_def,
    w2n_n2w, dimword_def, dimindex_8, INT_ABS_NUM, i2w_pos]
QED
Theorem lsr_refines: lsr_refines_goal
Proof
  rw [lsr_refines_goal_def] >> Cases_on `c` >>
  PURE_REWRITE_TAC [numLib.num_CONV ``8:num``, lsr_exec_def,
    lsr_exec_eval_def, ygx_bind_def] >>
  simp [divrem_two, vardar_refines_def, vardar_abs_def, step_def, ygx_bind_def,
    ygx_add_def, ygx_checked_def, ygx_value_def,
    cpu_a_def, cpu_b_def, cpu_carry_def,
    cpu_zero_def, cpu_pc_def, word_add_n2w, w2n_n2w,
    INT_ADD, i2w_pos, n2w_11, dimword_def, dimindex_8, dimindex_16] >>
  `w2n c' < 256` by (mp_tac (Q.ISPEC `c':word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  `w2n c' DIV 2 < 256` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n c'` >> simp [DIV_LESS_EQ]) >>
  `w2n c' MOD 2 < 2` by simp [] >> simp []
QED
Theorem cast8_16:
  !a:word8. (ygx_cast F F T a : word16 ygx_result) = YgxOk (n2w (w2n a))
Proof
  gen_tac >>
  `w2n a < 256` by (mp_tac (Q.ISPEC `a:word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  simp [ygx_cast_def, ygx_value_def, ygx_fits_def, dimindex_16, i2w_pos, w2w_def]
QED
Theorem cast16_8:
  !a:word16. w2n a < 256 ==>
    (ygx_cast F F T a : word8 ygx_result) = YgxOk (n2w (w2n a))
Proof
  rw [ygx_cast_def, ygx_value_def, ygx_fits_def, dimindex_8, i2w_pos, w2w_def]
QED
Theorem mul16_small:
  !a b. a < 256 /\ b < 256 ==>
    ygx_mul F T (n2w a:word16) (n2w b) = YgxOk (n2w (a*b))
Proof
  rpt strip_tac >>
  `a*b <= 255*255` by (irule LESS_MONO_MULT2 >> simp []) >>
  simp [ygx_mul_def, ygx_checked_def, ygx_value_def, ygx_fits_def,
    w2n_n2w, dimword_def, dimindex_16, INT_MUL, i2w_pos]
QED
Theorem mask16_byte:
  !n. (n2w n:word16) && 255w = n2w (n MOD 256)
Proof
  gen_tac >>
  ACCEPT_TAC (SIMP_RULE arith_ss []
    (Q.SPECL [`8`, `n`] (INST_TYPE [alpha |-> ``:16``] WORD_AND_EXP_SUB1)))
QED
Theorem shift16_eight:
  !a:word16. ygx_shift T F F a (8w:word16) = YgxOk (a >>> 8)
Proof
  simp [ygx_shift_def, ygx_value_def, w2n_n2w, dimword_def, dimindex_16]
QED
Theorem cast16_low:
  !n. (ygx_cast F F T (n2w (n MOD 256):word16) : word8 ygx_result) =
    YgxOk (n2w (n MOD 256))
Proof
  gen_tac >> `n MOD 256 < 256` by simp [] >>
  `n MOD 256 < 65536` by decide_tac >>
  simp [cast16_8, w2n_n2w, dimword_def, dimindex_16]
QED
Theorem cast16_high:
  !n. n < 65536 ==>
    (ygx_cast F F T ((n2w n:word16) >>> 8) : word8 ygx_result) = YgxOk (n2w (n DIV 256))
Proof
  rpt strip_tac >> `n DIV 256 < 256` by simp [DIV_LT_X] >>
  simp [cast16_8, w2n_lsr, w2n_n2w, dimword_def, dimindex_16]
QED
Theorem mul_refines: mul_refines_goal
Proof
  rw [mul_refines_goal_def] >> Cases_on `c` >>
  `w2n c' < 256` by (mp_tac (Q.ISPEC `c':word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  `w2n c0 < 256` by (mp_tac (Q.ISPEC `c0:word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  `w2n c' * w2n c0 <= 255*255` by (irule LESS_MONO_MULT2 >> simp []) >>
  `w2n c' * w2n c0 DIV 256 < 256` by simp [DIV_LT_X] >>
  PURE_REWRITE_TAC [numLib.num_CONV ``8:num``, mul_exec_def,
    mul_exec_eval_def, ygx_bind_def] >>
  simp [cast8_16, cast16_low, cast16_high, mul16_small, mask16_byte, shift16_eight, w2n_lsr,
    vardar_refines_def, vardar_abs_def, step_def, ygx_bind_def,
    ygx_add_def, ygx_checked_def, ygx_value_def,
    cpu_a_def, cpu_b_def, cpu_carry_def,
    cpu_zero_def, cpu_pc_def, word_add_n2w, w2n_n2w,
    INT_ADD, i2w_pos, n2w_11, dimword_def, dimindex_8, dimindex_16]
QED
Theorem add16_small:
  !a b. a < 65536 /\ b < 65536 /\ a+b < 65536 ==>
    ygx_add F T (n2w a:word16) (n2w b) = YgxOk (n2w (a+b))
Proof
  simp [ygx_add_def, ygx_checked_def, ygx_value_def, ygx_fits_def,
    w2n_n2w, dimword_def, dimindex_16, INT_ADD, i2w_pos]
QED
Theorem shift16_carry:
  !n. n < 65536 ==> (~((n2w n:word16) >>> 8 = 0w) <=> 256 <= n)
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [GSYM w2n_eq_0] >>
  PURE_REWRITE_TAC [w2n_lsr] >>
  simp [ w2n_n2w, dimword_def, dimindex_16, DIV_EQ_0]
QED
Theorem add16_wrap:
  !a b:word16. ygx_add F F a b = YgxOk (n2w (w2n a + w2n b))
Proof
  simp [ygx_add_def, ygx_checked_def, ygx_value_def, INT_ADD, i2w_pos]
QED
Theorem adc_refines: adc_refines_goal
Proof
  rw [adc_refines_goal_def] >> Cases_on `c` >>
  `w2n c' < 256` by (mp_tac (Q.ISPEC `c':word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  `w2n v < 256` by (mp_tac (Q.ISPEC `v:word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  Cases_on `b` >>
  simp [numLib.SUC_RULE adc_exec_eval_def,
    adc_exec_def, cast8_16, cast16_low, add16_small,
    mask16_byte, shift16_eight, shift16_carry,
    vardar_refines_def, vardar_abs_def, step_def, ygx_bind_def,
    add16_wrap, ygx_value_def,
    cpu_a_def, cpu_b_def, cpu_carry_def,
    cpu_zero_def, cpu_pc_def, word_add_n2w, w2n_n2w,
    INT_ADD, i2w_pos, n2w_11, dimword_def, dimindex_8, dimindex_16]
QED

Theorem refines_mono:
  !f n m s. ygx_monotone f /\ n <= m /\ vardar_refines (f n) s ==>
    vardar_refines (f m) s
Proof
  rw [ygx_monotone_def, vardar_refines_def] >>
  metis_tac [DB.fetch "YugoExec" "ygx_result_distinct"]
QED
Theorem bind_id:
  !r:'a ygx_result. ygx_bind r YgxOk = r
Proof
  Cases >> simp [ygx_bind_def]
QED
Theorem adc_wide:
  !n c v. 8 <= n ==> vardar_refines (adc_exec n c v) (step (vardar_abs c) (Adc (w2n v)))
Proof
  rpt strip_tac >>
  ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. adc_exec k c v`, `8`, `n`, `step (vardar_abs c) (Adc (w2n v))`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`, `v`] adc_exec_monotone,
      ASSUME ``8 <= (n:num)``,
      Q.SPECL [`c`, `v`] (REWRITE_RULE [adc_refines_goal_def] adc_refines)]))
QED
Theorem mask_wide:
  !n c v. 8 <= n ==> vardar_refines (mask_exec n c v) (step (vardar_abs c) (Mask (w2n v)))
Proof
  rpt strip_tac >>
  ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. mask_exec k c v`, `8`, `n`, `step (vardar_abs c) (Mask (w2n v))`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`, `v`] mask_exec_monotone,
      ASSUME ``8 <= (n:num)``,
      Q.SPECL [`c`, `v`] (REWRITE_RULE [mask_refines_goal_def] mask_refines)]))
QED
Theorem lsr_wide:
  !n c. 8 <= n ==> vardar_refines (lsr_exec n c) (step (vardar_abs c) (Lsr))
Proof
  rpt strip_tac >>
  ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. lsr_exec k c`, `8`, `n`, `step (vardar_abs c) (Lsr)`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`] lsr_exec_monotone,
      ASSUME ``8 <= (n:num)``,
      Q.SPECL [`c`] (REWRITE_RULE [lsr_refines_goal_def] lsr_refines)]))
QED
Theorem mul_wide:
  !n c. 8 <= n ==> vardar_refines (mul_exec n c) (step (vardar_abs c) (Mul))
Proof
  rpt strip_tac >>
  ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. mul_exec k c`, `8`, `n`, `step (vardar_abs c) (Mul)`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`] mul_exec_monotone,
      ASSUME ``8 <= (n:num)``,
      Q.SPECL [`c`] (REWRITE_RULE [mul_refines_goal_def] mul_refines)]))
QED
Theorem inc_wide:
  !n c. 8 <= n ==> vardar_refines (inc_exec n c) (step (vardar_abs c) (Inc))
Proof
  rpt strip_tac >>
  ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. inc_exec k c`, `8`, `n`, `step (vardar_abs c) (Inc)`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`] inc_exec_monotone,
      ASSUME ``8 <= (n:num)``,
      Q.SPECL [`c`] (REWRITE_RULE [inc_refines_goal_def] inc_refines)]))
QED
Theorem jmp_wide:
  !n c v. 8 <= n ==> vardar_refines (jmp_exec n c v) (step (vardar_abs c) (Jmp (w2n v)))
Proof
  rpt strip_tac >>
  ACCEPT_TAC (MATCH_MP
    (BETA_RULE (Q.SPECL [`\k. jmp_exec k c v`, `8`, `n`, `step (vardar_abs c) (Jmp (w2n v))`] refines_mono))
    (LIST_CONJ [Q.SPECL [`c`, `v`] jmp_exec_monotone,
      ASSUME ``8 <= (n:num)``,
      Q.SPECL [`c`, `v`] (REWRITE_RULE [jmp_refines_goal_def] jmp_refines)]))
QED
Theorem step_refines: step_refines_goal
Proof
  rw [step_refines_goal_def] >> Cases_on `i` >>
  simp [step_exec_def,
    numLib.SUC_RULE step_exec_eval_def,
    ygx_bind_def, ygx_value_def, abs_op_def,
    operand8_def, operand16_def,
    w2n_n2w, dimword_def, dimindex_32, REWRITE_RULE [ygx_bind_def] bind_id,
    adc_wide, mask_wide, lsr_wide, mul_wide, inc_wide, jmp_wide]
QED
Theorem run_refines: run_refines_goal
Proof
  rw [run_refines_goal_def] >> qid_spec_tac `c` >> Induct_on `program` >-
    simp [run_impl_def, run_def, vardar_refines_def] >>
  rpt gen_tac >>
  mp_tac (Q.SPECL [`c`, `h`] (REWRITE_RULE [step_refines_goal_def, vardar_refines_def] step_refines)) >>
  disch_then (qx_choose_then `next` strip_assume_tac) >>
  first_x_assum (qspec_then `next` mp_tac) >>
  simp [run_impl_def, run_def, ygx_bind_def, vardar_refines_def]
QED

Theorem index_cast:
  !i:word8. (ygx_cast F T T i : word64 ygx_result) = YgxOk (n2w (w2n i))
Proof
  gen_tac >>
  `w2n i < 256` by (mp_tac (Q.ISPEC `i:word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  simp [ygx_cast_def, ygx_value_def, ygx_fits_def, dimindex_64, i2w_pos, w2w_def]
QED
Theorem index_value:
  !i:word8. ygx_value T (n2w (w2n i):word64) = &(w2n i)
Proof
  gen_tac >>
  `w2n i < 256` by (mp_tac (Q.ISPEC `i:word8` w2n_lt) >> simp [dimword_def, dimindex_8]) >>
  simp [ygx_value_def, w2i_n2w_pos, wordsTheory.INT_MIN_def, dimindex_64]
QED
Theorem increment_index:
  !i:word8. w2n i < 67 ==> ygx_add F T i (1w:word8) = YgxOk (n2w (w2n i + 1))
Proof
  simp [ygx_add_def, ygx_value_def, ygx_checked_def, ygx_fits_def,
    w2n_n2w, dimword_def, dimindex_8, INT_ADD, i2w_pos]
QED
Theorem drop_at:
  !xs n. n < LENGTH xs ==> DROP n xs = EL n xs :: DROP (SUC n) xs
Proof
  Induct_on `xs` >> Cases_on `n` >> simp []
QED
val _ = export_theory();
