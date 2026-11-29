open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory;
open ImplementationTheory YugoExecTheory SpecTheory;
val _ = new_theory "Goals";
Definition vardar_abs_def:
  vardar_abs (cpu_mk a b carry zero pc) = State (w2n a) (w2n b) carry zero (w2n pc)
End
Definition abs_op_def:
  (abs_op (op_adc v) = Adc (w2n v)) /\
  (abs_op (op_mask v) = Mask (w2n v)) /\
  (abs_op op_lsr = Lsr) /\
  (abs_op op_mul = Mul) /\
  (abs_op op_inc = Inc) /\
  (abs_op (op_jmp v) = Jmp (w2n v))
End
Definition vardar_refines_def:
  vardar_refines r s <=> ?final. r = YgxOk final /\ vardar_abs final = s
End
Definition adc_refines_goal_def:
  adc_refines_goal <=> !c v. vardar_refines (adc_exec 8 c v) (step (vardar_abs c) (Adc (w2n v)))
End
Definition mask_refines_goal_def:
  mask_refines_goal <=> !c v. vardar_refines (mask_exec 8 c v) (step (vardar_abs c) (Mask (w2n v)))
End
Definition lsr_refines_goal_def:
  lsr_refines_goal <=> !c. vardar_refines (lsr_exec 8 c) (step (vardar_abs c) (Lsr))
End
Definition mul_refines_goal_def:
  mul_refines_goal <=> !c. vardar_refines (mul_exec 8 c) (step (vardar_abs c) (Mul))
End
Definition inc_refines_goal_def:
  inc_refines_goal <=> !c. vardar_refines (inc_exec 8 c) (step (vardar_abs c) (Inc))
End
Definition jmp_refines_goal_def:
  jmp_refines_goal <=> !c v. vardar_refines (jmp_exec 8 c v) (step (vardar_abs c) (Jmp (w2n v)))
End
Definition step_refines_goal_def:
  step_refines_goal <=> !c i. vardar_refines (step_exec 32 c i) (step (vardar_abs c) (abs_op i))
End
Definition run_impl_def:
  (run_impl c [] = YgxOk c) /\
  (run_impl c (i::rest) = ygx_bind (step_exec 32 c i) (\next. run_impl next rest))
End
Definition run_refines_goal_def:
  run_refines_goal <=> !c program. vardar_refines (run_impl c program) (run (vardar_abs c) (MAP abs_op program))
End
Definition runner_refines_goal_def:
  runner_refines_goal <=> !c program count.
    LENGTH program = 67 /\ w2n count <= 67 ==>
    vardar_refines (runner_exec 256 c program count)
      (run (vardar_abs c) (MAP abs_op (TAKE (w2n count) program)))
End
(* Completion interface; runner_refines_goal separately retains the depth bound. *)
Definition runner_completes_goal_def:
  runner_completes_goal <=> !c edirne_program edirne_count.
    LENGTH edirne_program = 67 /\ w2n edirne_count <= 67 ==>
    ?final. runner_runs c edirne_program edirne_count final /\
      vardar_abs final = run (vardar_abs c) (MAP abs_op (TAKE (w2n edirne_count) edirne_program))
End
val _ = export_theory();
