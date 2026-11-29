(* HOL4 proof of vardar8.shift_add (src/cpu.yugo); the Lean proof is in Vardar.lean.
   The generated statement quantifies the specification functions and their defining
   equations. On natural numbers, shr divides by a power of two, pow2 is that power and
   bit is the low bit of the shifted value; the product identity then follows by induction
   on the cycle count. *)
val _ = load "intLib";
open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory YugoGoalsVardar;
val _ = new_theory "Vardar";

val pred = intLib.ARITH_PROVE ``!m. &SUC m - 1 = (&m : int)``;
val shr_nat = store_thm ("shr_nat",
  ``!shr : int -> int -> int.
      (!c k. 0 <= c ==> shr c k = if k <= 0 then c else shr (c / 2) (k - 1)) ==>
      !m k. shr (&k) (&m) = &(k DIV 2 ** m)``,
  gen_tac >> disch_then (fn hs =>
    Induct >> gen_tac >> asm_simp_tac (srw_ss ()) [Once hs, INT_DIV, pred, EXP, DIV_DIV_DIV_MULT]));
val pow2_nat = store_thm ("pow2_nat",
  ``!pow2 : int -> int.
      (!k. pow2 k = if k <= 0 then 1 else 2 * pow2 (k - 1)) ==> !m. pow2 (&m) = &(2 ** m)``,
  gen_tac >> disch_then (fn hp => Induct >> asm_simp_tac (srw_ss ()) [Once hp, pred, EXP, INT_MUL]));
val bit_nat = store_thm ("bit_nat",
  ``!(shr : int -> int -> int) (bit : int -> int -> int).
      (!m k. shr (&k) (&m) = &(k DIV 2 ** m)) /\
      (!c k. 0 <= shr c k ==> bit c k = shr c k - shr c k / 2 * 2) ==>
      !m k. bit (&k) (&m) = &((k DIV 2 ** m) MOD 2)``,
  rpt gen_tac >> disch_then (fn th =>
    let val (shr_eq, hb) = CONJ_PAIR th
        val shr_pos = prove (``!m k. 0 <= (shr : int -> int -> int) (&k) (&m)``, simp [shr_eq])
    in rpt gen_tac >> simp_tac (srw_ss ()) [MATCH_MP hb (SPEC_ALL shr_pos), shr_eq, INT_DIV] >>
       qabbrev_tac `q = k DIV 2 ** m` >> intLib.ARITH_TAC end));
val split = prove (``!q. (&q : int) = &(q DIV 2) * 2 + &(q MOD 2)``, gen_tac >> intLib.ARITH_TAC);
val pow2_suc = prove (``!m. (&(2 ** SUC m) : int) = 2 * &(2 ** m)``, simp [EXP, INT_MUL]);
val halve = prove (``!m k. k DIV 2 ** SUC m = (k DIV 2 ** m) DIV 2``, simp [EXP, DIV_DIV_DIV_MULT]);
val pp_nat = store_thm ("pp_nat",
  ``!(pp : int -> int -> int -> int) (bit : int -> int -> int) (pow2 : int -> int).
      (!m k. bit (&k) (&m) = &((k DIV 2 ** m) MOD 2)) /\ (!m. pow2 (&m) = &(2 ** m)) /\
      (!a b k. pp a b k = if k <= 0 then 0 else pp a b (k - 1) + bit b (k - 1) * a * pow2 (k - 1)) ==>
      !m k a. pp a (&k) (&m) + a * &(2 ** m) * &(k DIV 2 ** m) = a * &k``,
  rpt gen_tac >> disch_then (fn th =>
    let val (bit_eq, rest) = CONJ_PAIR th
        val (pow2_eq, hpp) = CONJ_PAIR rest
    in Induct >| [
         simp_tac (srw_ss ()) [Once hpp],
         rpt gen_tac >> simp_tac (srw_ss ()) [Once hpp, pred, bit_eq, pow2_eq, halve] >>
         first_x_assum (qspecl_then [`k`, `a`] (SUBST1_TAC o SYM)) >>
         REWRITE_TAC [pow2_suc, SPEC ``k DIV 2 ** m`` split] >> intLib.INT_RING_TAC] end));
val product_bound = prove (``!k m. (&(k DIV 2 ** m) : int) * &(2 ** m) <= &k``,
  rpt gen_tac >> simp [INT_MUL] >> `0 < 2n ** m` by simp [] >>
  drule_then (qspecl_then [`k DIV 2 ** m`, `k`] (simp o single o GSYM)) X_LE_DIV);
val shift_add_core = store_thm ("shift_add_core",
  ``!(shr : int -> int -> int) (pow2 : int -> int) (pp : int -> int -> int -> int)
     (bit : int -> int -> int).
      (!c k. 0 <= c ==> shr c k = if k <= 0 then c else shr (c / 2) (k - 1)) /\
      (!k. pow2 k = if k <= 0 then 1 else 2 * pow2 (k - 1)) /\
      (!c k. 0 <= shr c k ==> bit c k = shr c k - shr c k / 2 * 2) /\
      (!a b k. pp a b k = if k <= 0 then 0 else pp a b (k - 1) + bit b (k - 1) * a * pow2 (k - 1)) ==>
      !a b n. 0 <= b /\ 0 <= n ==>
        pp a b n + a * pow2 n * shr b n = a * b /\ 0 <= shr b n /\ shr b n * pow2 n <= b``,
  rpt gen_tac >> disch_then (fn th =>
    let
      val (hs, rest) = CONJ_PAIR th
      val (hp, rest) = CONJ_PAIR rest
      val (hb, hpp) = CONJ_PAIR rest
      val shr_eq = MATCH_MP shr_nat hs
      val pow2_eq = MATCH_MP pow2_nat hp
      val bit_eq = MATCH_MP bit_nat (CONJ shr_eq hb)
      val pp_eq = MATCH_MP pp_nat (LIST_CONJ [bit_eq, pow2_eq, hpp])
    in
      rpt gen_tac >> strip_tac >>
      `?k. b = &k` by metis_tac [NUM_POSINT_EXISTS] >>
      `?m. n = &m` by metis_tac [NUM_POSINT_EXISTS] >>
      rpt BasicProvers.VAR_EQ_TAC >> REWRITE_TAC [shr_eq, pow2_eq] >>
      REWRITE_TAC [pp_eq, product_bound, INT_POS]
    end));
(* Unfolds the zero-fuel specification term once: fuel irrelevance turns it into the
   successor-fuel term, whose defining equation then applies. *)
fun unfold irrelevance recursion args =
  qpat_assum irrelevance (fn th =>
    ONCE_REWRITE_TAC [GSYM (Q.SPECL (`y_fuel_5fsucc y_fuel_5fzero` :: args) th)]) >>
  qpat_assum recursion (strip_assume_tac o Q.SPECL (`y_fuel_5fzero` :: args));
val main_tac =
  rpt (gen_tac ORELSE disch_then SUBST_ALL_TAC) >> strip_tac >>
  qspecl_then [`y_spec11 y_fuel_5fzero`, `y_spec10 y_fuel_5fzero`, `y_spec13 y_fuel_5fzero`,
               `y_spec12`] mp_tac shift_add_core >>
  impl_tac >- (
    rpt conj_tac >> rpt gen_tac >| [
      strip_tac >> `~(c < 0)` by asm_rewrite_tac [INT_NOT_LT] >>
      unfold `!f s s'. y_spec11 f s s' = _` `!f s s'. (_ ==> y_spec11 (y_fuel_5fsucc f) s s' = _) /\ _`
             [`c`, `k`] >>
      Cases_on `k <= 0` >> fs [yugo_div_def],
      unfold `!f s. y_spec10 f s = _` `!f s. (_ ==> y_spec10 (y_fuel_5fsucc f) s = _) /\ _` [`k`] >>
      Cases_on `k <= 0` >> fs [],
      strip_tac >> `~(y_spec11 y_fuel_5fzero c k < 0)` by asm_rewrite_tac [INT_NOT_LT] >>
      fs [yugo_div_def],
      unfold `!f a b c. y_spec13 f a b c = _`
             `!f a b c. (_ ==> y_spec13 (y_fuel_5fsucc f) a b c = _) /\ _` [`a`, `b`, `k`] >>
      Cases_on `k <= 0` >> fs []]) >>
  disch_then (qspecl_then [`y_input_5fa_5f1`, `y_input_5fb_5f2`, `y_input_5fn_5f3`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `~(_ /\ _)` mp_tac >>
  qpat_assum `!f s s'. y_spec11 f s s' = _`
    (fn th => REWRITE_TAC [Q.SPEC `y_fuel_5fsucc y_fuel_5fzero` th]) >>
  qpat_assum `!f s. y_spec10 f s = _`
    (fn th => REWRITE_TAC [Q.SPEC `y_fuel_5fsucc y_fuel_5fzero` th]) >>
  qpat_assum `!f a b c. y_spec13 f a b c = _`
    (fn th => REWRITE_TAC [Q.SPEC `y_fuel_5fsucc y_fuel_5fzero` th]) >>
  tautLib.TAUT_TAC;
val y_vardar8_2eshift_5fadd = store_thm ("y_vardar8_2eshift_5fadd",
  YugoGoalsVardar.y_vardar8_2eshift_5fadd, main_tac);
val _ = export_theory ();
