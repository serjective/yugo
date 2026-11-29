(* Definitions and tactics loaded only from the compiler-owned library. *)
open HolKernel Parse boolLib bossLib;
val _ = load "integerTheory";
val _ = load "Omega";
val _ = load "wordsTheory";
val _ = load "wordsLib";
val _ = load "integer_wordTheory";
open arithmeticTheory integerTheory wordsTheory integer_wordTheory;
val _ = new_theory "Yugo";
val yugo_div_def = Define `yugo_div zero (a:int) b =
  if b = 0 then zero a else if b < 0 then -(a / (-b)) else a / b`;
val yugo_mod_def = Define `yugo_mod zero (a:int) b =
  if b = 0 then zero a else a % ABS b`;
val yugo_and_def = Define `yugo_and (a:'a word) b = word_and a b`;
val yugo_or_def = Define `yugo_or (a:'a word) b = word_or a b`;
val yugo_xor_def = Define `yugo_xor (a:'a word) b = word_xor a b`;
val yugo_shl_def = Define `yugo_shl (a:'a word) b = a << w2n b`;
val yugo_lshr_def = Define `yugo_lshr (a:'a word) b = a >>> w2n b`;
val yugo_ashr_def = Define `yugo_ashr (a:'a word) b = a >> w2n b`;
(* Bridges from machine words to integer arithmetic, proved when the library is built. *)
val yugo_mod_mul = store_thm ("yugo_mod_mul",
  ``!a k m. 0 < k /\ 0 < m ==> ((a % &(k * m)) % &k = a % &k)``,
  rpt strip_tac >>
  `&(k * m) <> (0:int) /\ &k <> (0:int)` by simp [] >>
  qspec_then `&(k * m)` mp_tac INT_DIVISION >> asm_rewrite_tac [] >>
  disch_then (qspec_then `a` (strip_assume_tac o CONJUNCT1)) >>
  qpat_x_assum `a = _` (fn th => CONV_TAC (RAND_CONV (LAND_CONV (REWR_CONV th)))) >>
  `a / &(k * m) * &(k * m) = (a / &(k * m) * &m) * &k` by
     (rewrite_tac [GSYM INT_MUL, GSYM INT_MUL_ASSOC] >> AP_TERM_TAC >>
      MATCH_ACCEPT_TAC INT_MUL_COMM) >>
  pop_assum SUBST1_TAC >> asm_simp_tac bool_ss [INT_MOD_ADD_MULTIPLES]);
val yugo_i2w_n2w = store_thm ("yugo_i2w_n2w",
  ``!a. (i2w a : 'a word) = n2w (Num (a % &dimword(:'a)))``,
  rpt gen_tac >> simp_tac std_ss [GSYM w2n_11, w2n_n2w] >>
  `0 <= a % &dimword(:'a) /\ a % &dimword(:'a) < &dimword(:'a)` by
     (mp_tac (Q.SPECL [`a`, `&dimword(:'a)`] INT_MOD_BOUNDS) >> simp [ZERO_LT_dimword]) >>
  `&w2n (i2w a : 'a word) = a % &dimword(:'a)` by simp [w2n_i2w] >>
  `?n. a % &dimword(:'a) = &n` by metis_tac [NUM_POSINT_EXISTS] >>
  fs [NUM_OF_INT]);
val yugo_w2n_i2w_num = store_thm ("yugo_w2n_i2w_num",
  ``!a. w2n (i2w a : 'a word) = Num (a % &dimword(:'a))``,
  rpt gen_tac >> CONV_TAC (LAND_CONV (REWR_CONV (GSYM NUM_OF_INT))) >>
  AP_TERM_TAC >> MATCH_ACCEPT_TAC w2n_i2w);
(* A mask of k low bits keeps the integer residue modulo 2^k. *)
val yugo_and_mask = store_thm ("yugo_and_mask",
  ``!a k. k <= dimindex(:'a) ==>
     (&w2n (word_and (i2w a : 'a word) (n2w (2 ** k - 1))) = a % &(2 ** k))``,
  rpt strip_tac >>
  rewrite_tac [yugo_i2w_n2w, WORD_AND_EXP_SUB1, w2n_n2w] >>
  `0 < 2 ** k` by simp [] >>
  `2 ** k <= dimword(:'a)` by simp [dimword_def, EXP_BASE_LE_MONO] >>
  `0 <= a % &dimword(:'a)` by
     (mp_tac (Q.SPECL [`a`, `&dimword(:'a)`] INT_MOD_BOUNDS) >> simp [ZERO_LT_dimword]) >>
  `?n. a % &dimword(:'a) = &n` by metis_tac [NUM_POSINT_EXISTS] >>
  asm_rewrite_tac [NUM_OF_INT] >>
  `n MOD 2 ** k < dimword(:'a)` by
     (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** k` >> asm_simp_tac std_ss [MOD_LESS]) >>
  asm_simp_tac bool_ss [LESS_MOD] >>
  `(2 ** k <> 0) /\ (&(n MOD 2 ** k) = &n % &(2 ** k))` by simp [INT_MOD] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `a % _ = &n` (SUBST1_TAC o SYM) >>
  `dimword(:'a) = 2 ** k * 2 ** (dimindex(:'a) - k)` by simp [dimword_def, GSYM EXP_ADD] >>
  pop_assum SUBST1_TAC >> irule yugo_mod_mul >> simp []);
(* A proposition behaves like an integer flag in {0, 1}: linear arithmetic decides it. *)
val yugo_bool_flag = store_thm ("yugo_bool_flag",
  ``!P. (!v:int. 0 <= v /\ v <= 1 ==> P (v = 1)) ==> !p:bool. P p``,
  rpt strip_tac >> first_x_assum (qspec_then `if p then 1 else 0` mp_tac) >>
  Cases_on `p` >> simp []);
val yugo_lshr_w2n = store_thm ("yugo_lshr_w2n",
  ``!(w:'a word) n. &w2n (w >>> n) = &w2n w / &(2 ** n)``,
  rw [w2n_lsr, INT_DIV]);
(* Statements of the bit-vector encoding (portable/printer.cpp). *)
(* SMT-LIB division: by zero, udiv is all ones and urem the dividend; signed division
   follows the standard's definitions through the unsigned ones. *)
val yugo_bvudiv_def = Define `yugo_bvudiv (a:'a word) b = if b = 0w then UINT_MAXw else word_div a b`;
val yugo_bvurem_def = Define `yugo_bvurem (a:'a word) b = if b = 0w then a else word_mod a b`;
val yugo_bvsdiv_def = Define `yugo_bvsdiv (a:'a word) b =
  if word_msb a then (if word_msb b then yugo_bvudiv (-a) (-b) else -(yugo_bvudiv (-a) b))
  else (if word_msb b then -(yugo_bvudiv a (-b)) else yugo_bvudiv a b)`;
val yugo_bvsrem_def = Define `yugo_bvsrem (a:'a word) b =
  if word_msb a then (if word_msb b then -(yugo_bvurem (-a) (-b)) else -(yugo_bvurem (-a) b))
  else (if word_msb b then yugo_bvurem a (-b) else yugo_bvurem a b)`;
(* Overflow: the wrapped result is not the exact one. *)
val yugo_bvuaddo_def = Define `yugo_bvuaddo (a:'a word) b = (w2n (a + b) <> w2n a + w2n b)`;
val yugo_bvsaddo_def = Define `yugo_bvsaddo (a:'a word) b = (w2i (a + b) <> w2i a + w2i b)`;
val yugo_bvusubo_def = Define `yugo_bvusubo (a:'a word) b = (w2n a < w2n b)`;
val yugo_bvssubo_def = Define `yugo_bvssubo (a:'a word) b = (w2i (a - b) <> w2i a - w2i b)`;
val yugo_bvumulo_def = Define `yugo_bvumulo (a:'a word) b = (w2n (a * b) <> w2n a * w2n b)`;
val yugo_bvsmulo_def = Define `yugo_bvsmulo (a:'a word) b = (w2i (a * b) <> w2i a * w2i b)`;
val yugo_bvsdivo_def = Define `yugo_bvsdivo (a:'a word) b = (a = INT_MINw /\ b = UINT_MAXw)`;
val yugo_bvnego_def = Define `yugo_bvnego (a:'a word) = (a = INT_MINw)`;
(* Bit-level forms of the overflow predicates and shifts, for bit-blasting. *)
val yugo_bvuaddo_bits = store_thm ("yugo_bvuaddo_bits",
  ``!a b:'a word. yugo_bvuaddo a b <=> a + b <+ a``,
  Cases >> Cases >> rw [yugo_bvuaddo_def, word_add_n2w, WORD_LO] >>
  Cases_on `n + n' < dimword(:'a)` >> fs [] >>
  `(n + n') MOD dimword(:'a) = n + n' - dimword(:'a)` by (
     `(n + n' - dimword(:'a)) MOD dimword(:'a) = (n + n') MOD dimword(:'a)` by
       (irule SUB_MOD >> simp []) >>
     pop_assum (SUBST1_TAC o SYM) >> irule LESS_MOD >> simp []) >>
  simp []);
val yugo_bvsaddo_bits = store_thm ("yugo_bvsaddo_bits",
  ``!a b:'a word. yugo_bvsaddo a b <=> (word_msb a <=> word_msb b) /\ (word_msb a <=> ~word_msb (a + b))``,
  rw [yugo_bvsaddo_def, overflow] >> metis_tac []);
val yugo_bvusubo_bits = store_thm ("yugo_bvusubo_bits",
  ``!a b:'a word. yugo_bvusubo a b <=> a <+ b``, rw [yugo_bvusubo_def, WORD_LO]);
val yugo_bvssubo_bits = store_thm ("yugo_bvssubo_bits",
  ``!a b:'a word. yugo_bvssubo a b <=> (word_msb a <=> ~word_msb b) /\ (word_msb a <=> ~word_msb (a - b))``,
  rw [yugo_bvssubo_def, sub_overflow] >> metis_tac []);
(* Unsigned multiplication overflows when the exact product, in a type at least twice as
   wide, has a bit above the low half. *)
val yugo_bvumulo_bits = store_thm ("yugo_bvumulo_bits",
  ``!(a:'a word) (b:'a word). dimindex(:'a) + dimindex(:'a) <= dimindex(:'b) ==>
      (yugo_bvumulo a b <=> ((w2w a * w2w b) : 'b word) >>> dimindex(:'a) <> 0w)``,
  rpt strip_tac >>
  `dimword(:'a) * dimword(:'a) <= dimword(:'b)` by
    (REWRITE_TAC [dimword_def, GSYM EXP_ADD] >> irule bitTheory.TWOEXP_MONO2 >> simp []) >>
  assume_tac (ISPEC ``a:'a word`` w2n_lt) >> assume_tac (ISPEC ``b:'a word`` w2n_lt) >>
  `w2n a * w2n b <= w2n a * dimword(:'a)` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  `w2n a * dimword(:'a) < dimword(:'a) * dimword(:'a)` by
    (irule (iffRL LT_MULT_RCANCEL) >> simp_tac (srw_ss ()) [] >> first_assum ACCEPT_TAC) >>
  `w2n a * w2n b < dimword(:'b)` by decide_tac >>
  `dimindex(:'a) <= dimindex(:'b)` by decide_tac >>
  REWRITE_TAC [yugo_bvumulo_def, word_mul_def, w2n_n2w] >>
  ONCE_REWRITE_TAC [GSYM w2n_11] >>
  asm_rewrite_tac [w2n_lsr, word_0_n2w] >> REWRITE_TAC [w2n_n2w, ZERO_LT_dimword, LESS_MOD, ZERO_MOD] >>
  `w2n (w2w a : 'b word) = w2n a` by (REWRITE_TAC [w2n_w2w] >> asm_rewrite_tac []) >>
  pop_assum SUBST1_TAC >>
  `w2n (w2w b : 'b word) = w2n b` by (REWRITE_TAC [w2n_w2w] >> asm_rewrite_tac []) >>
  pop_assum SUBST1_TAC >>
  `(w2n a * w2n b) MOD dimword(:'b) = w2n a * w2n b` by (irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >>
  REWRITE_TAC [GSYM dimword_def] >>
  `0 < dimword(:'a)` by REWRITE_TAC [ZERO_LT_dimword] >>
  `((w2n a * w2n b) MOD dimword(:'a) = w2n a * w2n b) <=> w2n a * w2n b < dimword(:'a)` by
     (eq_tac >> strip_tac
      >- (pop_assum (SUBST1_TAC o SYM) >> irule MOD_LESS >> first_assum ACCEPT_TAC)
      >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  `(w2n a * w2n b) DIV dimword(:'a) = 0 <=> w2n a * w2n b < dimword(:'a)` by
     (irule DIV_EQ_0 >> REWRITE_TAC [ONE_LT_dimword]) >>
  pop_assum (fn th => REWRITE_TAC [th]));
val yugo_shl_bits = store_thm ("yugo_shl_bits", ``!(a:'a word) (b:'a word). a << w2n b = a <<~ b``, rw [word_lsl_bv_def]);
val yugo_lshr_bits = store_thm ("yugo_lshr_bits", ``!(a:'a word) (b:'a word). a >>> w2n b = a >>>~ b``, rw [word_lsr_bv_def]);
val yugo_ashr_bits = store_thm ("yugo_ashr_bits", ``!(a:'a word) (b:'a word). a >> w2n b = a >>~ b``, rw [word_asr_bv_def]);
val _ = export_theory();
(* OMEGA_TAC is a conversion on the conclusion. Move arithmetic hypotheses into
   that conclusion; discard unrelated hypotheses only to prove a stronger goal. *)
fun yugo_omega_tac g =
  (POP_ASSUM_LIST (fn ths => MAP_EVERY MP_TAC
     (List.filter (fn th => List.all (fn v => type_of v = ``:int``)
                                    (free_vars (concl th))) ths)) >>
   Omega.OMEGA_TAC) g;
(* The original certificate chain. YugoTactics.sml makes it the last of the alternatives
   of yugo_cert_tac; replay uses it alone for facts whose histories the heap omitted. *)
fun yugo_legacy_cert_tac g =
  (* Substitute each DAG equation before stripping Boolean equivalences. *)
  (rpt (gen_tac ORELSE (disch_then assume_tac >> fs [])) >>
   fs [yugo_div_def, yugo_mod_def, yugo_and_def, yugo_or_def, yugo_xor_def,
       yugo_shl_def, yugo_lshr_def, yugo_ashr_def] >>
   TRY (CCONTR_TAC >> fs []) >>
   rpt strip_tac >> TRY (BasicProvers.EVERY_CASE_TAC >> fs []) >>
   TRY yugo_omega_tac >>
   TRY wordsLib.WORD_DECIDE_TAC >> TRY (metis_tac [])) g;
val yugo_cert_tac = yugo_legacy_cert_tac;
