(* Structural proof automation; every resulting theorem goes through the kernel. *)
structure YugoExecMono = struct
open HolKernel boolLib bossLib YugoExecTheory;
fun tac rules goal =
  let
    fun go g =
      FIRST [
        MATCH_ACCEPT_TAC ygx_approx_refl,
        FIRST (map (fn th => MATCH_MP_TAC th >> ASM_REWRITE_TAC [])
                   (rules @ map ASSUME (#1 g))),
        MATCH_MP_TAC ygx_approx_bind >> CONJ_TAC >-
          go >> GEN_TAC >> BETA_TAC >> go,
        (fn g =>
          let val (a,b) = dest_binop ``ygx_approx`` (Fail "expected approximation") (#2 g)
              val (condition,_,_) = dest_cond a
          in (ASM_CASES_TAC condition >> ASM_REWRITE_TAC [] >> go) g end)
      ] g
  in (PURE_REWRITE_TAC [boolTheory.LET_DEF] >> BETA_TAC >> go) goal end;

fun group_tac rules (goal as (assumptions, _)) =
  tac (rules @ List.concat (map (IMP_CANON o ASSUME) assumptions)) goal;

(* Derive equations from the evaluator, rather than trusting a second translation.
   Conditional bind rewriting asks the structural tactic to certify monotonicity. *)
fun completion eval_def rules evaluator result =
  let
    val shifted = ISPECL [evaluator, result] ygx_runs_succ
    val zero = prove (fst (dest_imp (concl shifted)), simp [eval_def])
    val mono = simpLib.std_conv_ss {
      name = "yugo_completion_monotonicity",
      pats = [``ygx_monotone f``],
      conv = fn tm => EQT_INTRO (prove (tm,
        match_mp_tac ygx_monotone_of_approx >> rpt strip_tac >> tac rules))}
  in CONV_RULE (RHS_CONV (SIMP_CONV (bool_ss ++ mono)
       [eval_def, boolTheory.LET_DEF, ygx_bind_ok,
        ygx_runs_const, ygx_runs_bind, ygx_runs_if]))
       (MP shifted zero) end;

fun finish lhs definitions equation folds =
  let
    val named = CONV_RULE (RHS_CONV (PURE_REWRITE_CONV folds)) equation
    val left = prove (mk_eq (lhs, lhand (concl named)), simp definitions)
  in GEN_ALL (TRANS left named) end;

fun finish_entry lhs definitions equation folds =
  let
    val left = SIMP_CONV bool_ss definitions lhs
    val instance = PART_MATCH lhand equation (rand (concl left))
  in finish lhs definitions instance folds end;
end;
