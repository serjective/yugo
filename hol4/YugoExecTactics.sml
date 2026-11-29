(* Proof automation for theorems about exported functions: the generated refinement
   proofs (src/verify/export/refinements.cpp) and handwritten theorem files open it.
   Inputs split into constructors, completion rules unfold once, checked operations whose
   success is evident become word operations, results chosen by conditionals split, and
   what remains is decided as natural-number arithmetic, by word decision or by
   bit-blasting. Every theorem still goes through the kernel and is replayed. *)
structure YugoExecTactics = struct
(* Opened locally: opening HolKernel here would re-export its new_theory and export_theory
   and hide the logging kernel's from every script that opens this structure. *)
local open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory wordsTheory
           integer_wordTheory YugoExecTheory YugoExecLibTheory in
(* Splits the inputs of record and enum type into their constructors. *)
fun yugo_inputs_tac (g as (hs, c)) =
  let val vs = List.filter (fn v => type_of v <> bool andalso
                              not (wordsSyntax.is_word_type (type_of v)) andalso
                              can TypeBase.nchotomy_of (type_of v)) (free_varsl (c :: hs))
  in MAP_EVERY (fn v => BasicProvers.tmCases_on v []) vs g end;
(* Every machine word is below its modulus. *)
fun yugo_bounds_tac (g as (hs, c)) =
  let val vs = List.filter (wordsSyntax.is_word_type o type_of) (free_varsl (c :: hs))
  in MAP_EVERY (fn v => ASSUME_TAC (SIMP_RULE (srw_ss () ++ wordsLib.SIZES_ss) []
                                      (ISPEC v w2n_lt))) vs g end;
val yugo_machine_rules = [PULL_EXISTS, LET_THM, ygx_add_def, ygx_sub_def, ygx_mul_def,
  ygx_neg_def, ygx_checked_def, ygx_value_def, ygx_fits_def, ygx_cast_def, ygx_shift_def,
  ygx_divrem_def, ygx_quot_def, ygx_bind_def, ygx_bool_eq_def, ygx_bool_xor_def,
  ygx_bool_and_def, ygx_bool_or_def, ygx_bool_not_def, ygx_get_def, ygx_set_def];
(* Operations whose success is evident (unchecked, or within range) first become plain word
   operations; only the rest unfold to their integer definitions. *)
val yugo_success_rules = [PULL_EXISTS, LET_THM, ygx_if_ok, ygx_if_ok_flip, w2n_w2w,
  ygx_add_unsigned_ok, ygx_sub_unsigned_ok,
  ygx_mul_unsigned_ok, ygx_cast_unsigned_ok, ygx_shift_lsr_ok, ygx_shift_lsl_ok,
  ygx_divrem_unsigned_ok, ygx_get_ok, ygx_set_ok, ygx_bind_trap, ygx_bind_exhausted,
  ygx_value_unsigned, ygx_bool_eq_def, ygx_bool_xor_def, ygx_bool_and_def, ygx_bool_or_def,
  ygx_bool_not_def];
val yugo_word_ss = srw_ss () ++ wordsLib.SIZES_ss;
fun yugo_log2 n =
  let fun go k p = if Arbnum.< (p, n) then go (k + 1) (Arbnum.* (p, Arbnum.two))
                   else if p = n then SOME k else NONE
  in go 0 Arbnum.one end;
fun yugo_mask_bits t =
  yugo_log2 (Arbnum.+ (numSyntax.dest_numeral (fst (wordsSyntax.dest_n2w t)), Arbnum.one))
  handle HOL_ERR _ => NONE;
(* w2n (x && n2w (2 ** k - 1)) = w2n x MOD 2 ** k, with the mask on either side. *)
fun yugo_mask_conv t =
  let
    val (a, b) = wordsSyntax.dest_word_and (wordsSyntax.dest_w2n t)
    fun mask x k =
      CONV_RULE (LAND_CONV (RAND_CONV (RAND_CONV (RAND_CONV numLib.REDUCE_CONV))) THENC
                 RAND_CONV (RAND_CONV numLib.REDUCE_CONV))
        (ISPECL [numSyntax.term_of_int k, x] ygx_w2n_mask)
  in
    case yugo_mask_bits b of
        SOME k => REWR_CONV (mask a k) t
      | NONE => (case yugo_mask_bits a of
                     SOME k => (RAND_CONV (REWR_CONV WORD_AND_COMM) THENC REWR_CONV (mask b k)) t
                   | NONE => raise UNCHANGED)
  end handle HOL_ERR _ => raise UNCHANGED;
(* Word equalities become equalities of their values. *)
fun yugo_word_eq_conv t =
  if is_eq t andalso wordsSyntax.is_word_type (type_of (lhs t)) then REWR_CONV (GSYM w2n_11) t
  else raise UNCHANGED;
(* A product of two word values is at most the product of their maxima. *)
fun yugo_products_tac (g as (hs, c)) =
  let
    fun is_product t = numSyntax.is_mult t andalso
                       wordsSyntax.is_w2n (fst (numSyntax.dest_mult t)) andalso
                       wordsSyntax.is_w2n (snd (numSyntax.dest_mult t))
    val products = HOLset.listItems (List.foldl (fn (t, s) => HOLset.addList (s, find_terms is_product t))
                                                empty_tmset (c :: hs))
    fun bound p =
      let val (x, y) = numSyntax.dest_mult p
      in numLib.REDUCE_RULE (SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss) []
           (MATCH_MP ygx_mul_bound (CONJ (ISPEC (rand x) w2n_lt) (ISPEC (rand y) w2n_lt)))) end
  in MAP_EVERY (ASSUME_TAC o bound) products g end;
(* Machine words and integers of word values become natural-number arithmetic with
   constant moduli, which Omega decides. *)
val yugo_nat_rules = [w2w_def, w2n_lsr, word_add_def, word_mul_def, word_div_def, word_mod_def,
  i2w_pos, ygx_w2n_i2w, INT_ADD, INT_MUL, INT_LT, INT_LE, INT_INJ, int_ge, int_gt, INT_REM, INT_MOD, INT_DIV,
  INT_QUOT, Excl "w2n_11"];
(* Omega reads only arithmetic: a fact or goal mentioning a Boolean or word variable
   outside w2n is not. A goal that is not arithmetic is proved by contradiction from the
   facts that are. *)
fun yugo_arithmetic t =
  let val values = find_terms wordsSyntax.is_w2n t
      val opened = subst (map (fn v => v |-> genvar numSyntax.num) values) t
  in List.all (fn v => let val ty = type_of v in ty = numSyntax.num orelse ty = intSyntax.int_ty end)
       (free_vars opened) end;
fun yugo_arith_tac (g as (_, c)) =
  ((if yugo_arithmetic c then ALL_TAC else CCONTR_TAC) >>
   POP_ASSUM_LIST (fn ths => MAP_EVERY ASSUME_TAC (List.filter (yugo_arithmetic o concl) ths)) >>
   intLib.ARITH_TAC) g;
val yugo_nat_tac =
  CONV_TAC (DEPTH_CONV yugo_word_eq_conv) >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV yugo_word_eq_conv)) >>
  NTAC 8 (TRY (CHANGED_TAC (fs yugo_nat_rules) ORELSE
               CHANGED_TAC (CONV_TAC (DEPTH_CONV yugo_mask_conv)) ORELSE
               CHANGED_TAC (RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV yugo_mask_conv))))) >>
  yugo_products_tac >> yugo_arith_tac;
(* Each remaining goal is closed by one decision procedure or left unproved. *)
val yugo_close_tac =
  TRY (FIRST (map (fn tac => tac >> NO_TAC)
    [yugo_nat_tac, wordsLib.WORD_DECIDE_TAC, intLib.ARITH_TAC, metis_tac [], blastLib.BBLAST_TAC]));
(* Splits on a conditional of the conclusion whose condition mentions no bound variable:
   a result an `if` chooses becomes one witness per branch. *)
fun yugo_cond_cases_tac (g as (hs, c)) =
  let
    val frees = free_varsl (c :: hs)
    val conditions = find_terms (fn t => is_cond t andalso
                       List.all (fn v => tmem v frees) (free_vars (#1 (dest_cond t)))) c
  in
    case conditions of
        [] => raise mk_HOL_ERR "YugoExecTactics" "yugo_cond_cases_tac" "no conditional"
      | t :: _ => (ASM_CASES_TAC (#1 (dest_cond t)) >> asm_simp_tac bool_ss []) g
  end;
fun yugo_types () = map #2 (DB.definitions "YugoTypes");
fun yugo_refinement_tac runs callees defs =
  rpt strip_tac >> yugo_inputs_tac >> ONCE_REWRITE_TAC runs >>
  NTAC 4 (TRY (CHANGED_TAC (ONCE_REWRITE_TAC callees))) >> yugo_bounds_tac >>
  asm_simp_tac yugo_word_ss (yugo_success_rules @ defs @ yugo_types ()) >>
  asm_simp_tac yugo_word_ss (yugo_success_rules @ yugo_machine_rules @
                             [word_add_i2w_w2n, word_sub_i2w_w2n, word_mul_i2w_w2n,
                              word_div_def, word_mod_def]) >>
  rw [] >> fs (defs @ yugo_types ()) >>
  NTAC 8 (TRY yugo_cond_cases_tac) >> rw [] >> fs (defs @ yugo_types ()) >> yugo_close_tac;
(* For theorem files over the export: a goal about exported functions, given the
   definitions of its own constants. Every exported completion rule is unfolded. *)
fun yugo_exported_runs () =
  List.mapPartial (fn (name, th) => if String.isSuffix "_runs_eq" name then SOME th else NONE)
    (DB.theorems "YugoExport");
fun yugo_exec_tac defs = yugo_refinement_tac [] (yugo_exported_runs ()) defs;
(* Each claim has its own budget in milliseconds, so one unproved claim leaves the others to
   be checked: a proof that fails or runs out of time stores nothing and fails alone. *)
fun yugo_claim ms name goal tac =
  ignore (Timeout.apply (Time.fromMilliseconds (LargeInt.fromInt ms))
                        (fn () => store_thm (name, goal, tac)) ())
  handle Timeout.TIMEOUT _ => print ("Refinement proof " ^ name ^ " ran out of time\n")
       | e => print ("Refinement proof " ^ name ^ " failed: " ^ General.exnMessage e ^ "\n");
fun yugo_valid_definitions () =
  List.concat (map (fn thy => map #2 (List.filter (fn (n, _) => String.isSuffix "_valid_def" n)
    (DB.definitions thy))) (List.filter (String.isPrefix "Yugo") (ancestry "-")));
fun yugo_trace_tac goal_def runs_def steps_def project_def step_def step =
  let val single = SIMP_RULE (srw_ss ()) (GSYM project_def :: yugo_valid_definitions ())
                     (REWRITE_RULE [step_def] step)
  in rw [goal_def] >> qid_spec_tac `c` >> Induct_on `program` >>
     rw [runs_def, steps_def] >> metis_tac [single] end;
end
end
