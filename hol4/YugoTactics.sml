(* Certificate automation, loaded into the compiler-owned library after Yugo.sml.
   yugo_cert_tac tries fixed alternatives, each from the original goal on its own share
   of the goal's budget; the first that closes the goal wins. Every alternative is an
   ordinary HOL4 tactic, so only kernel inferences reach the article. *)
val _ = load "Timeout";
val _ = load "integer_wordSyntax";
val _ = load "blastLib";
val _ = load "intSimps";
(* Milliseconds for the current goal, shared by its alternatives; batches set it. *)
val yugo_goal_budget = ref 120000;
val yugo_goal_stop = ref (NONE : Time.time option);
val yugo_word_ss = srw_ss () ++ wordsLib.SIZES_ss;

(* &w2n (i2w a && n2w m) and w2n (i2w a && n2w m), m = 2^k - 1 a literal mask, either
   operand order: the integer residue a % 2^k. *)
fun yugo_exact_log2 n =
  let fun go k p = if Arbnum.< (n, p) then NONE else if p = n then SOME k
                   else go (k + 1) (Arbnum.* (p, Arbnum.two))
  in go 0 Arbnum.one end;
fun yugo_mask_conv tm =
  let
    val (amp, arg) = dest_comb tm
    val _ = if same_const amp intSyntax.int_injection then () else raise UNCHANGED
    val (w2n_c, word) = dest_comb arg
    val _ = if same_const w2n_c wordsSyntax.w2n_tm then () else raise UNCHANGED
    val (x, y) = wordsSyntax.dest_word_and word
    val (x, y, comm) = if wordsSyntax.is_n2w y then (x, y, false) else (y, x, true)
    val m = numSyntax.dest_numeral (fst (wordsSyntax.dest_n2w y))
    val a = fst (integer_wordSyntax.dest_i2w x)
    val k = case yugo_exact_log2 (Arbnum.+ (m, Arbnum.one)) of
                SOME k => k
              | NONE => raise UNCHANGED
    val th0 = INST_TYPE [alpha |-> wordsSyntax.dim_of x] yugo_and_mask
              |> SPECL [a, numSyntax.term_of_int k]
    val th1 = MP th0 (EQT_ELIM (EVAL (fst (dest_imp (concl th0)))))
    val pow = numSyntax.mk_exp (numSyntax.term_of_int 2, numSyntax.term_of_int k)
    val th2 = PURE_REWRITE_RULE
                [numLib.REDUCE_CONV (numSyntax.mk_minus (pow, numSyntax.term_of_int 1)),
                 numLib.REDUCE_CONV pow] th1
    val th3 = if comm then ONCE_REWRITE_RULE [WORD_AND_COMM] th2 else th2
  in
    if aconv (lhs (concl th3)) tm then th3 else raise UNCHANGED
  end
  handle HOL_ERR _ => raise UNCHANGED;
fun yugo_mask_num_conv tm =
  let
    val (w2n_c, word) = dest_comb tm
    val _ = if same_const w2n_c wordsSyntax.w2n_tm then () else raise UNCHANGED
    val th = yugo_mask_conv (mk_comb (intSyntax.int_injection, tm))
  in
    CONV_RULE (LAND_CONV (REWR_CONV NUM_OF_INT)) (AP_TERM intSyntax.Num_tm th)
  end
  handle HOL_ERR _ => raise UNCHANGED;
val yugo_masks_conv =
  DEPTH_CONV (fn t => yugo_mask_conv t handle UNCHANGED => yugo_mask_num_conv t);
val yugo_word_rules = [yugo_lshr_w2n, w2n_lsr, w2n_i2w, yugo_w2n_i2w_num, w2n_n2w];

(* Linear arithmetic over int and num. Other integer and natural-number subterms (field
   selections, specification applications, array reads) become variables; other
   propositions become integer flags in {0, 1}. Facts that still mention a bound
   non-arithmetic subterm are left out, which only strengthens the goal. *)
local
  open intSyntax
  val num_ty = numSyntax.num
  fun is_lit t = is_int_literal t orelse numSyntax.is_numeral t
  fun arithmetic t = type_of t = int_ty orelse type_of t = num_ty
  fun ops t =
    is_plus t orelse is_minus t orelse is_mult t orelse is_negated t orelse
    (is_div t andalso is_lit (rand t)) orelse (is_mod t andalso is_lit (rand t)) orelse
    numSyntax.is_plus t orelse numSyntax.is_minus t orelse numSyntax.is_mult t orelse
    numSyntax.is_suc t orelse
    ((numSyntax.is_div t orelse numSyntax.is_mod t) andalso numSyntax.is_numeral (rand t))
  fun relation t =
    is_less t orelse is_leq t orelse is_greater t orelse is_geq t orelse
    numSyntax.is_less t orelse numSyntax.is_leq t orelse numSyntax.is_greater t orelse
    numSyntax.is_geq t orelse (is_eq t andalso arithmetic (lhs t))
  fun term t (acc as (ts, bs)) =
    if is_var t orelse is_lit t then acc
    else if is_cond t then
      let val (c, x, y) = dest_cond t in term y (term x (formula c acc)) end
    else if ops t then List.foldl (fn (x, a) => term x a) acc (snd (strip_comb t))
    else if is_injected t orelse is_Num t then term (rand t) acc
    else (t :: ts, bs)
  and formula f (acc as (ts, bs)) =
    if f ~~ boolSyntax.T orelse f ~~ boolSyntax.F then acc
    else if is_neg f then formula (dest_neg f) acc
    else if is_conj f orelse is_disj f orelse is_imp_only f orelse
            (is_eq f andalso type_of (lhs f) = bool) then
      formula (rand f) (formula (rand (rator f)) acc)
    else if is_cond f then
      let val (c, x, y) = dest_cond f in formula y (formula x (formula c acc)) end
    else if relation f then term (rand f) (term (rand (rator f)) acc)
    else if is_forall f orelse is_exists f then
      formula (snd (if is_forall f then dest_forall f else dest_exists f)) acc
    else (ts, f :: bs)
in
fun yugo_atoms c =
  let val (ts, bs) = formula c ([], [])
      val free = List.filter (fn a => free_in a c)
  in (free (Lib.op_mk_set aconv ts), free (Lib.op_mk_set aconv bs)) end
fun yugo_linear_formula f =
  let val (ts, bs) = formula f ([], []) in null ts andalso null bs end
end;
(* Atoms are found once, largest first; a smaller one inside a generalized atom is gone.
   A proposition p becomes the flag v = 1 by the instance of yugo_bool_flag for the
   conclusion itself, so no higher-order matching is needed on large goals. *)
fun yugo_generalize_tac (g as (_, c)) =
  let
    fun larger a b = term_size a >= term_size b
    fun terms [] g = ALL_TAC g
      | terms (a :: rest) (g as (_, c)) =
          if free_in a c then (SPEC_TAC (a, genvar (type_of a)) >> terms rest) g
          else terms rest g
    fun flags [] g = ALL_TAC g
      | flags (b :: rest) (g as (_, c)) =
          if free_in b c then
            let
              val p = genvar bool
              val body = subst [b |-> p] c
              val th = BETA_RULE (ISPEC (mk_abs (p, body)) yugo_bool_flag)
            in (SPEC_TAC (b, p) >> MATCH_MP_TAC th >> flags rest) g end
          else flags rest g
    fun bools (g as (_, c)) = flags (Lib.sort larger (snd (yugo_atoms c))) g
  in
    (terms (Lib.sort larger (fst (yugo_atoms c))) >> bools) g
  end;
(* Facts that share no variables cannot contradict each other, and proof size grows with
   the problem: decide each group of connected facts on its own, smallest first. *)
fun yugo_components ths =
  let
    fun vars th = free_vars (concl th)
    fun shares vs th = List.exists (fn v => List.exists (fn w => v ~~ w) vs) (vars th)
    fun grow (group, vs) rest =
      case List.partition (shares vs) rest of
          ([], rest) => (group, rest)
        | (joined, rest) =>
            grow (group @ joined, vs @ List.concat (map vars joined)) rest
    fun split [] = []
      | split (th :: rest) =
          let val (group, rest) = grow ([th], vars th) rest in group :: split rest end
  in
    Lib.sort (fn a => fn b => length a <= length b) (split ths)
  end;
(* A bound of one variable by a constant of 2^32 or more: a machine range, rarely needed,
   and expensive for Omega's numeral arithmetic and for the proof article. *)
fun yugo_wide_bound th =
  let
    val t = concl th
    val t = if is_neg t then dest_neg t else t
    fun wide c = intSyntax.is_int_literal c andalso
                 Arbint.>= (Arbint.abs (intSyntax.int_of_term c), Arbint.fromString "4294967296")
  in
    (intSyntax.is_less t orelse intSyntax.is_leq t) andalso
    ((is_var (rand (rator t)) andalso wide (rand t)) orelse
     (wide (rand (rator t)) andalso is_var (rand t)))
  end;
(* A residue t % m modulo a wide literal is t itself when the facts bound t to [0, m):
   decide that small question first, so Omega never eliminates a 2^64 modulus. *)
fun yugo_unwrap_tac (g as (hs, c)) =
  let
    val big = Arbint.fromString "4294967296"
    fun wide t = intSyntax.is_int_literal t andalso Arbint.>= (intSyntax.int_of_term t, big)
    val mods = Lib.op_mk_set aconv (List.concat (map (find_terms (fn t =>
                 intSyntax.is_mod t andalso wide (rand t) andalso null (List.filter (fn v => not (List.exists (fn h => free_in v h) hs)) (free_vars t)))) hs))
    val facts = List.filter (fn h => yugo_linear_formula h andalso
                   null (find_terms intSyntax.is_mod h)) hs
    fun bound t =
      let
        val (x, m) = intSyntax.dest_mod t
        val goal = mk_conj (intSyntax.mk_leq (intSyntax.zero_tm, x), intSyntax.mk_less (x, m))
        val th = Timeout.apply (Time.fromMilliseconds 2000)
                   (fn () => TAC_PROOF ((facts, goal), POP_ASSUM_LIST (fn ths => MAP_EVERY MP_TAC ths) >> Omega.OMEGA_TAC)) ()
      in SOME (MATCH_MP INT_LESS_MOD th) end
      handle _ => NONE
    val rewrites = List.mapPartial bound mods
  in
    if null rewrites then ALL_TAC g
    else (RULE_ASSUM_TAC (PURE_REWRITE_RULE rewrites) >> PURE_REWRITE_TAC rewrites) g
  end;
fun yugo_linear_tac g =
  (POP_ASSUM_LIST (fn ths => MAP_EVERY MP_TAC ths) >>
   yugo_generalize_tac >> rpt strip_tac >> yugo_unwrap_tac >>
   POP_ASSUM_LIST (fn ths =>
     let
       val linear = List.filter (fn th => yugo_linear_formula (concl th)) ths
       val narrow = List.filter (not o yugo_wide_bound) linear
       fun decide facts = MAP_EVERY MP_TAC facts >> Omega.OMEGA_TAC
     in
       FIRST (map decide (yugo_components narrow) @ map decide (yugo_components linear))
     end)) g;

(* Splits on at most four free Boolean variables that are conditions of `if`s. *)
fun yugo_conditions (hs, c) =
  let
    fun walk t acc =
      if is_cond t then
        let val (b, x, y) = dest_cond t
        in walk x (walk y (if is_var b then b :: acc else walk b acc)) end
      else if is_comb t then walk (rator t) (walk (rand t) acc)
      else if is_abs t then walk (body t) acc
      else acc
    val all = Lib.op_mk_set aconv (List.foldl (fn (t, a) => walk t a) [] (c :: hs))
  in List.take (all, Int.min (4, length all)) end;
fun yugo_bool_cases_tac g =
  case yugo_conditions g of
      [] => ALL_TAC g
    | b :: _ => (BOOL_CASES_TAC b >> gvs [] >> yugo_bool_cases_tac) g;

(* Substitutes the statement's definitions, refutes its negation, and moves masks and
   shifts into integer arithmetic before any simplification can reshape them. *)
val yugo_words_tac =
  rpt (gen_tac ORELSE (disch_then assume_tac >> fs [])) >>
  fs [yugo_div_def, yugo_mod_def, yugo_and_def, yugo_or_def, yugo_xor_def,
      yugo_shl_def, yugo_lshr_def, yugo_ashr_def] >>
  TRY (CCONTR_TAC >> fs []) >> rpt strip_tac >> gvs [] >>
  RULE_ASSUM_TAC (REWRITE_RULE [i2w_pos]) >> REWRITE_TAC [i2w_pos] >>
  RULE_ASSUM_TAC (CONV_RULE yugo_masks_conv) >> CONV_TAC yugo_masks_conv >>
  RULE_ASSUM_TAC (SIMP_RULE yugo_word_ss yugo_word_rules) >>
  SIMP_TAC yugo_word_ss yugo_word_rules;

(* Substitutes Boolean and word definitions; integer and natural-number definitions stay
   as linear equations, so shared subterms never grow into exponentially large trees.
   Conjunctions are split and negated quantifiers become witnesses. *)
fun yugo_substitutable v =
  type_of v = bool orelse wordsSyntax.is_word_type (type_of v);
val yugo_defs_tac =
  rpt (gen_tac ORELSE disch_then (fn th =>
         if is_eq (concl th) andalso is_var (lhs (concl th)) andalso
            (yugo_substitutable (lhs (concl th)) orelse null (free_vars (rhs (concl th))))
         then SUBST1_TAC th else ASSUME_TAC th)) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [yugo_div_def, yugo_mod_def, yugo_and_def, yugo_or_def,
                    yugo_xor_def, yugo_shl_def, yugo_lshr_def, yugo_ashr_def, i2w_pos]) >>
  PURE_REWRITE_TAC [yugo_div_def, yugo_mod_def, yugo_and_def, yugo_or_def, yugo_xor_def,
                    yugo_shl_def, yugo_lshr_def, yugo_ashr_def, i2w_pos] >>
  rpt strip_tac >>
  RULE_ASSUM_TAC (CONV_RULE yugo_masks_conv) >>
  RULE_ASSUM_TAC (SIMP_RULE yugo_word_ss yugo_word_rules) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [NOT_FORALL_THM, NOT_IMP, DE_MORGAN_THM, NOT_CLAUSES]) >>
  rpt (FIRST_X_ASSUM (fn th =>
         if is_conj (concl th) orelse is_exists (concl th) then strip_assume_tac th
         else NO_TAC));

(* Instantiates facts quantified over integers where one of their reads (an application of
   a free function to an integer index) matches a ground read elsewhere in the goal: the
   indices the goal actually reads. Two-variable facts take pairs of matched reads. *)
fun yugo_reads t =
  find_terms (fn x => is_comb x andalso is_var (rator x) andalso
                      type_of (rand x) = intSyntax.int_ty) t;
fun yugo_matching_instances_tac (g as (hs, c)) =
  let
    val int_ty = intSyntax.int_ty
    val ground = Lib.op_mk_set aconv (List.concat (map (fn h =>
                   List.filter (fn r => List.all (fn v => free_in v h) (free_vars r))
                     (yugo_reads h)) (c :: hs)))
    fun bindings th =
      let
        val (vs, body) = strip_forall (concl th)
        val ok = not (null vs) andalso length vs <= 2 andalso
                 List.all (fn v => type_of v = int_ty) vs
        val triggers = if ok then List.filter (fn r => List.exists (fn v => free_in v r) vs)
                                     (yugo_reads body) else []
        fun match tr gr =
          let
            val fixed = HOLset.addList (empty_tmset,
                          List.filter (fn v => not (List.exists (fn w => w ~~ v) vs)) (free_vars tr))
            val (sub, _) = match_terml [] fixed tr gr
          in SOME sub end handle HOL_ERR _ => NONE
        val subs = List.mapPartial (fn (tr, gr) => match tr gr)
                     (List.concat (map (fn tr => map (fn gr => (tr, gr)) ground) triggers))
        fun value sub v = Option.map #residue (List.find (fn {redex, ...} => redex ~~ v) sub)
        fun either s1 s2 v = case value s1 v of SOME x => SOME x | NONE => value s2 v
        (* Each matched read binds some of the variables; two reads together may bind both. *)
        val combined = List.concat (map (fn s1 => map (fn s2 => map (either s1 s2) vs) subs) subs)
        val complete = List.mapPartial (fn xs =>
                         if List.all isSome xs then SOME (map valOf xs) else NONE)
                         (map (fn s => map (value s) vs) subs @ combined)
      in map (fn xs => SPECL xs th) complete end
  in
    ASSUM_LIST (fn ths =>
      let
        val new = List.concat (map bindings ths)
        val new = Lib.op_mk_set (fn a => fn b => aconv (concl a) (concl b)) new
      in MAP_EVERY ASSUME_TAC (List.take (new, Int.min (64, length new))) end) g
  end;

fun yugo_closes tac g =
  let val result as (goals, _) = tac g
  in if null goals then result else raise mk_HOL_ERR "Yugo" "yugo_closes" "unsolved goals" end;

(* A refuted existential `?x. P x` arrives as a fact `!x. ~P x` over a datatype. Contracts
   such as `exists (frozen) { result == .ok(frozen) && ... }` name their witness only inside
   other terms, so each fact is instantiated with each closed term of its type (smallest
   first, at most eight) in turn, and simplification must close the goal with it. Facts
   `!x. f x = ...` are specification definitions, not refuted existentials. A witness
   chosen by a branch (`if allocated then .some(...) else .none`) needs the branches split
   first; a branch with no candidate must close by simplification alone. *)
fun yugo_witnesses ty (hs, c) =
  let
    val fvs = free_varsl (c :: hs)
    fun closed t = List.all (fn v => tmem v fvs) (free_vars t)
    val found = Lib.op_mk_set aconv
                  (List.concat (map (find_terms (fn t => type_of t = ty andalso closed t)) (c :: hs)))
    val found = Lib.sort (fn a => fn b => term_size a <= term_size b) found
  in List.take (found, Int.min (8, length found)) end;
fun yugo_open_fact h =
  is_forall h andalso
  let
    val (x, body) = dest_forall h
    val ty = type_of x
    val definition = is_eq body andalso is_comb (lhs body) andalso
                     is_var (fst (strip_comb (lhs body)))
  in
    not (ty = intSyntax.int_ty orelse ty = numSyntax.num orelse ty = bool orelse
         can dom_rng ty orelse wordsSyntax.is_word_type ty orelse definition)
  end;
fun yugo_exists_tac (g as (hs, _)) =
  let
    val pairs = List.concat (map (fn h =>
                  map (fn w => (h, w)) (yugo_witnesses (type_of (fst (dest_forall h))) g))
                  (List.filter yugo_open_fact hs))
    fun attempt (h, w) = yugo_closes (ASSUME_TAC (SPEC w (ASSUME h)) >> gvs [])
  in
    if null pairs then raise mk_HOL_ERR "Yugo" "yugo_exists_tac" "no witness candidates"
    else FIRST (map attempt (List.take (pairs, Int.min (16, length pairs)))) g
  end;
val yugo_witnesses_tac =
  yugo_defs_tac >> (fn (g as (hs, _)) =>
    if not (List.exists yugo_open_fact hs)
    then raise mk_HOL_ERR "Yugo" "yugo_witnesses_tac" "no refuted existential"
    else FIRST [yugo_exists_tac,
                BasicProvers.EVERY_CASE_TAC >>
                FIRST [yugo_exists_tac, yugo_closes (gvs [])]] g);
(* name, percentage of the goal's budget, cap in milliseconds (0: none), tactic. Cheap
   and specific first, each capped, then the original chain with everything left, so a
   goal it proved still has most of the budget. *)
val yugo_alternatives = [
  ("linear", 15, 10000, yugo_words_tac >> yugo_linear_tac),
  ("instances", 50, 75000, yugo_defs_tac >> yugo_matching_instances_tac >> yugo_linear_tac),
  ("linear-cases", 10, 15000, yugo_words_tac >> yugo_bool_cases_tac >> yugo_linear_tac),
  ("witnesses", 15, 15000, yugo_witnesses_tac),
  ("legacy", 100, 0, yugo_legacy_cert_tac)];
(* No alternative proved the goal and at least one ran out of its share of the budget: a
   larger budget may still prove it, so certification reports a timeout, not a failure. *)
exception YugoExhausted of string;
fun yugo_run_alternatives tactic alternatives g =
  let
    val total = !yugo_goal_budget
    val stop = case !yugo_goal_stop of
                   SOME t => t
                 | NONE => Time.+ (Time.now (), Time.fromMilliseconds (LargeInt.fromInt total))
    fun attempt [] failures =
          let
            val message = tactic ^ ": no alternative proved the goal (" ^
                          String.concatWith ", " (rev failures) ^ ")"
            val timed = List.exists (fn f => String.isSuffix ": timeout" f orelse
                                             String.isSuffix ": no time left" f) failures
          in
            if timed then raise YugoExhausted message
            else raise mk_HOL_ERR "Yugo" tactic message
          end
      | attempt ((name, share, cap, tac) :: rest) failures =
          let
            val now = Time.now ()
            val left = if Time.< (now, stop)
                       then LargeInt.toInt (Time.toMilliseconds (Time.- (stop, now))) else 0
            val ms = Int.min (left, Int.max (100, total * share div 100))
            val ms = if cap > 0 then Int.min (ms, cap) else ms
          in
            if ms < 50 then attempt [] ((name ^ ": no time left") :: failures)
            else Timeout.apply (Time.fromMilliseconds (LargeInt.fromInt ms)) (yugo_closes tac) g
                 handle Timeout.TIMEOUT _ => attempt rest ((name ^ ": timeout") :: failures)
                      | Interrupt => attempt rest ((name ^ ": timeout") :: failures)
                      | _ => attempt rest ((name ^ ": failed") :: failures)
          end
  in attempt alternatives [] end;
fun yugo_cert_tac g = yugo_run_alternatives "yugo_cert_tac" yugo_alternatives g;
(* An allocation case puts path facts in the hypotheses. The arithmetic
   conclusion often depends on only a few of them, even with a large region state. *)
fun yugo_allocation_linear_tac g =
  (rpt (gen_tac ORELSE (fn (goal as (_, c)) =>
                           if is_imp_only c then DISCH_TAC goal else NO_TAC goal) ORELSE CONJ_TAC) >>
   POP_ASSUM_LIST (fn facts =>
     fn (g as (_, c)) =>
       let
         val vars = map (fn th => (th, free_vars (concl th))) facts
         fun expand current =
           let
             val used = List.filter
               (fn (_, vs) => null vs orelse List.exists (fn v => tmem v current) vs) vars
             val next = Lib.op_mk_set aconv (current @ List.concat (map #2 used))
           in (map #1 used, next) end
         val (near, more) = expand (free_vars c)
         val (middle, far) = expand more
         val (outer, _) = expand far
         fun decide ths =
           MAP_EVERY MP_TAC (List.filter (not o yugo_wide_bound) ths) >>
           SIMP_TAC (srw_ss () ++ intSimps.INT_REDUCE_ss) [] >>
           TRY (CCONTR_TAC >> fs []) >> yugo_linear_tac
       in FIRST (map (yugo_closes o decide) [near, middle, outer]) g end)) g;
fun yugo_allocation_tac g =
  yugo_run_alternatives "yugo_allocation_tac"
    (("relevant arithmetic", 15, 1500, yugo_allocation_linear_tac) :: yugo_alternatives) g;
(* Statements of the bit-vector encoding: the compiler's wrappers become HOL4 word
   operations (shifts by words, overflow by sign and carry bits, multiplication overflow in
   double width), constant comparisons are evaluated, and bit-blasting decides the goal;
   word decision and the integer alternatives follow. *)
fun yugo_umulo_conv t =
  let
    val (f, args) = strip_comb t
    val _ = (is_const f andalso fst (dest_const f) = "yugo_bvumulo" andalso length args = 2)
            orelse raise UNCHANGED
    val dim = wordsSyntax.dim_of (hd args)
    val wide = fcpSyntax.mk_numeric_type (Arbnum.* (fcpSyntax.dest_numeric_type dim, Arbnum.two))
    val th = SPECL args (INST_TYPE [alpha |-> dim, beta |-> wide] yugo_bvumulo_bits)
    val side = EQT_ELIM (SIMP_CONV (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) []
                           (fst (dest_imp (concl th))))
  in CONV_RULE (RAND_CONV (SIMP_CONV (bool_ss ++ wordsLib.SIZES_ss) [])) (MP th side) end
  handle HOL_ERR _ => raise UNCHANGED;
val yugo_bits_rules = [yugo_and_def, yugo_or_def, yugo_xor_def, yugo_shl_def, yugo_lshr_def,
  yugo_ashr_def, yugo_shl_bits, yugo_lshr_bits, yugo_ashr_bits, yugo_bvuaddo_bits,
  yugo_bvsaddo_bits, yugo_bvusubo_bits, yugo_bvssubo_bits, yugo_bvsdivo_def, yugo_bvnego_def];
val yugo_bits_unfold_tac =
  CONV_TAC (DEPTH_CONV yugo_umulo_conv) >>
  SIMP_TAC (bool_ss ++ intSimps.INT_REDUCE_ss ++ numSimps.REDUCE_ss) yugo_bits_rules;
(* A word variable bounded by a small constant and used in a shift amount takes each of
   its values in turn: shifts by constants blast quickly, symbolic ones do not. *)
fun yugo_shift_amounts t =
  List.concat (map (fn s => free_vars (rand s))
    (find_terms (fn x => wordsSyntax.is_word_lsl_bv x orelse wordsSyntax.is_word_lsr_bv x orelse
                         wordsSyntax.is_word_asr_bv x) t));
fun yugo_small_bounds t =
  let val amounts = yugo_shift_amounts t in
    List.mapPartial (fn b =>
      let
        val (x, k, strict) =
          case total wordsSyntax.dest_word_ls b of
              SOME (x, k) => (x, k, false)
            | NONE => let val (x, k) = wordsSyntax.dest_word_lo b in (x, k, true) end
        val bound = numSyntax.dest_numeral (fst (wordsSyntax.dest_n2w k))
        val top = if strict then Arbnum.- (bound, Arbnum.one) else bound
      in
        if is_var x andalso tmem x amounts andalso Arbnum.<= (top, Arbnum.fromInt 63) andalso
           (not strict orelse Arbnum.< (Arbnum.zero, bound))
        then SOME (b, x, Arbnum.toInt top) else NONE
      end handle HOL_ERR _ => NONE)
      (find_terms (fn x => wordsSyntax.is_word_ls x orelse wordsSyntax.is_word_lo x) t)
  end;
fun yugo_enumerate_tac (g as (_, c)) =
  case yugo_small_bounds c of
      [] => raise mk_HOL_ERR "Yugo" "yugo_enumerate_tac" "no small bounded shift amount"
    | (bound, x, k) :: _ =>
      let
        val values = List.tabulate (k + 1, fn i =>
          mk_eq (x, wordsSyntax.mk_n2w (numSyntax.term_of_int i, wordsSyntax.dim_of x)))
        val cases = blastLib.BBLAST_PROVE (mk_imp (bound, list_mk_disj values))
      in
        (ASM_CASES_TAC bound >> asm_rewrite_tac [] >>
         TRY (first_x_assum (strip_assume_tac o MATCH_MP cases)) >>
         rpt BasicProvers.VAR_EQ_TAC) g
      end;
val yugo_bits_alternatives = [
  ("blast", 25, 30000, yugo_bits_unfold_tac >> blastLib.BBLAST_TAC),
  ("blast-cases", 40, 60000,
   yugo_bits_unfold_tac >> rpt gen_tac >> yugo_enumerate_tac >> TRY yugo_enumerate_tac >>
   blastLib.BBLAST_TAC),
  ("words", 10, 10000, yugo_bits_unfold_tac >> wordsLib.WORD_DECIDE_TAC)] @ yugo_alternatives;
fun yugo_bits_tac g = yugo_run_alternatives "yugo_bits_tac" yugo_bits_alternatives g;
(* For handwritten proofs: the same automation on routine word, flag and range facts. *)
val yugo_auto_tac = yugo_cert_tac;
