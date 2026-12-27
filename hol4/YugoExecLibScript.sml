(* When a checked machine operation of the exported evaluator succeeds, and what it
   returns: the HOL4 counterparts of the Lean library's Yugo.Exec lemmas. Handwritten
   proofs rewrite with these after discharging the side conditions. *)
open HolKernel Parse boolLib bossLib;
open arithmeticTheory listTheory integerTheory wordsTheory integer_wordTheory YugoExecTheory;
val _ = new_theory "YugoExecLib";

val ygx_bind_trap = store_thm ("ygx_bind_trap",
    ``!t k. ygx_bind (YgxTrap t) k = YgxTrap t``, simp [ygx_bind_def]);
val ygx_bind_exhausted = store_thm ("ygx_bind_exhausted",
    ``!k. ygx_bind YgxExhausted k = YgxExhausted``, simp [ygx_bind_def]);

val ygx_unsigned_fits = store_thm ("ygx_unsigned_fits",
    ``!n. ygx_fits F (dimindex(:'a)) (&n) <=> n < dimword(:'a)``,
    simp [ygx_fits_def, dimword_def]);
val ygx_value_unsigned = store_thm ("ygx_value_unsigned",
    ``!a:'a word. ygx_value F a = &w2n a``, simp [ygx_value_def]);

val ygx_add_unsigned_ok = store_thm ("ygx_add_unsigned_ok",
    ``!c (a:'a word) b. ~c \/ w2n a + w2n b < dimword(:'a) ==>
        ygx_add F c a b = YgxOk (a + b)``,
    rw [ygx_add_def, ygx_checked_def, ygx_value_def, INT_ADD, ygx_unsigned_fits,
        i2w_pos, word_add_def]);
val ygx_sub_unsigned_ok = store_thm ("ygx_sub_unsigned_ok",
    ``!c (a:'a word) b. w2n b <= w2n a ==> ygx_sub F c a b = YgxOk (a - b)``,
    rpt strip_tac >>
    `(&w2n a - &w2n b : int) = &(w2n a - w2n b)` by simp [INT_SUB] >>
    `w2n a - w2n b < dimword(:'a)` by
      (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n a` >> simp [w2n_lt]) >>
    simp [ygx_sub_def, ygx_checked_def, ygx_value_def, ygx_unsigned_fits, i2w_pos,
          n2w_sub, n2w_w2n]);
val ygx_mul_unsigned_ok = store_thm ("ygx_mul_unsigned_ok",
    ``!c (a:'a word) b. ~c \/ w2n a * w2n b < dimword(:'a) ==>
        ygx_mul F c a b = YgxOk (a * b)``,
    rw [ygx_mul_def, ygx_checked_def, ygx_value_def, INT_MUL, ygx_unsigned_fits,
        i2w_pos, word_mul_def]);
val ygx_cast_unsigned_ok = store_thm ("ygx_cast_unsigned_ok",
    ``!c (a:'a word). ~c \/ w2n a < dimword(:'b) ==>
        (ygx_cast F F c a : 'b word ygx_result) = YgxOk (n2w (w2n a))``,
    rw [ygx_cast_def, ygx_value_def, ygx_unsigned_fits, i2w_pos, w2w_def]);
val ygx_shift_lsr_ok = store_thm ("ygx_shift_lsr_ok",
    ``!(a:'a word) (b:'b word). w2n b < dimindex(:'a) ==>
        ygx_shift T F F a b = YgxOk (a >>> w2n b)``,
    rw [ygx_shift_def, ygx_value_def]);
val ygx_shift_lsl_ok = store_thm ("ygx_shift_lsl_ok",
    ``!(a:'a word) (b:'b word). w2n b < dimindex(:'a) ==>
        ygx_shift F F F a b = YgxOk (a << w2n b)``,
    rw [ygx_shift_def, ygx_value_def]);
val ygx_divrem_unsigned_ok = store_thm ("ygx_divrem_unsigned_ok",
    ``!r (a:'a word) b. w2n b <> 0 ==>
        ygx_divrem r F a b =
        YgxOk (n2w (if r then w2n a MOD w2n b else w2n a DIV w2n b))``,
    rpt strip_tac >>
    `0 < w2n b` by simp [] >>
    `w2n a DIV w2n b <= w2n a` by simp [DIV_LESS_EQ] >>
    `w2n a DIV w2n b < dimword(:'a)` by
      (irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n a` >> simp [w2n_lt]) >>
    `(&(w2n a):int) - &(w2n a DIV w2n b) * &(w2n b) = &(w2n a MOD w2n b)` by
      (simp [INT_EQ_SUB_RADD, INT_MUL, INT_ADD] >> metis_tac [DIVISION, MULT_COMM]) >>
    Cases_on `r` >>
    simp [ygx_divrem_def, ygx_value_def, ygx_quot_def, ygx_unsigned_fits, INT_ABS_NUM,
          i2w_pos]);
(* A checked step either succeeds with its value or traps: success means the check held. *)
val ygx_if_ok = store_thm ("ygx_if_ok",
    ``!c (a:'a) t b. ((if c then YgxOk a else YgxTrap t) = YgxOk b) <=> c /\ (a = b)``,
    rw [] >> metis_tac []);
val ygx_if_ok_flip = store_thm ("ygx_if_ok_flip",
    ``!c (a:'a) t b. ((if c then YgxTrap t else YgxOk a) = YgxOk b) <=> ~c /\ (a = b)``,
    rw [] >> metis_tac []);
(* Low-bit masks and products of bounded values, for natural-number reasoning. *)
val ygx_w2n_mask = store_thm ("ygx_w2n_mask",
    ``!k (x:'a word). w2n (x && n2w (2 ** k - 1)) = w2n x MOD 2 ** k``,
    rpt gen_tac >> Cases_on `x` >> simp [WORD_AND_EXP_SUB1] >>
    irule LESS_EQ_LESS_TRANS >> qexists_tac `n` >> simp [MOD_LESS_EQ]);
val ygx_mul_bound = store_thm ("ygx_mul_bound",
    ``!a b m n. a < m /\ b < n ==> a * b <= (m - 1) * (n - 1n)``,
    rpt strip_tac >> irule LESS_MONO_MULT2 >> simp []);
(* The value of a word converted from any integer, for natural-number reasoning. *)
val ygx_w2n_i2w = store_thm ("ygx_w2n_i2w",
    ``!n. w2n (i2w n : 'a word) = Num (n % &dimword(:'a))``,
    gen_tac >> CONV_TAC (LHS_CONV (REWR_CONV (GSYM NUM_OF_INT))) >> REWRITE_TAC [w2n_i2w]);
val ygx_get_ok = store_thm ("ygx_get_ok",
    ``!xs i. i < LENGTH xs ==> ygx_get xs (&i) = YgxOk (EL i xs)``,
    rw [ygx_get_def]);
val ygx_set_ok = store_thm ("ygx_set_ok",
    ``!xs i x. i < LENGTH xs ==> ygx_set xs (&i) x = YgxOk (LUPDATE x i xs)``,
    rw [ygx_set_def]);
Theorem ygx_leading_zeros_zero:
  ygx_leading_zeros (0w:'a word) = dimindex(:'a)
Proof
  simp [ygx_leading_zeros_def]
QED

Theorem ygx_leading_zeros_bound:
  !x:'a word. ygx_leading_zeros x <= dimindex(:'a) /\
    (x <> 0w ==> ygx_leading_zeros x < dimindex(:'a))
Proof
  gen_tac >> mp_tac (INST_TYPE [alpha |-> ``:'a``] fcpTheory.DIMINDEX_GT_0) >>
  rw [ygx_leading_zeros_def] >> decide_tac
QED

Theorem ygx_leading_zeros_msb:
  !x:'a word. x <> 0w ==> word_msb (x << ygx_leading_zeros x)
Proof
  rpt strip_tac >> drule LOG2_w2n_lt >> strip_tac >>
  `dimindex(:'a) - 1 - (dimindex(:'a) - 1 - bit$LOG2 (w2n x)) = bit$LOG2 (w2n x)`
    by decide_tac >>
  simp [ygx_leading_zeros_def, word_msb_def, word_lsl_def, fcpTheory.FCP_BETA,
        fcpTheory.DIMINDEX_GT_0] >>
  `w2n x <> 0` by simp [w2n_eq_0] >>
  Cases_on `x` >> fs [word_index, bitTheory.BIT_LOG2]
QED

Theorem ygx_load_bytes_ok:
  !big xs i. i + dimindex(:'a) DIV 8 <= LENGTH xs ==>
    (ygx_load_bytes big xs (&i) : 'a word ygx_result) =
      YgxOk (let bs = TAKE (dimindex(:'a) DIV 8) (DROP i xs) in
             ygx_bytes_word (if big then bs else REVERSE bs))
Proof
  simp [ygx_load_bytes_def, INT_ADD, INT_LE]
QED

Theorem ygx_load_be64_concat:
  !a b c d e f g h rest.
    ygx_load_bytes T (a::b::c::d::e::f::g::h::rest) 0 =
      YgxOk (word_concat
        (word_concat (word_concat a b:word16) (word_concat c d:word16):word32)
        (word_concat (word_concat e f:word16) (word_concat g h:word16):word32):word64)
Proof
  simp [ygx_load_bytes_def, dimindex_64, ygx_bytes_word_def] >> blastLib.BBLAST_TAC
QED
val _ = export_theory();
