(* Handwritten bindings to the generated implementation. Keep generated names here.
   Overloads are exported notation for the original HOL constants; save_thm
   exports existing kernel theorems under author-owned names. No axioms or
   replacement semantics are introduced. See the Vardar README for pin review. *)
open HolKernel Parse boolLib bossLib;
open YugoExportTheory YugoExecTheory YugoTypesTheory;
open YugoF64f2fa20a3a219c008e1062aTheory;
open YugoFe709a2db3403f543824d1defTheory;
open YugoF42b838c099b9e68bb62650feTheory;
open YugoF0707ac3347ab434eac345f04Theory;
open YugoF03e21a55b56aebc7a5f30961Theory;
open YugoF16270ea83af135cd393d62dfTheory;
open YugoFda6f76fd5cfa80083b89eac2Theory;
open YugoF281e55f4b7670b7b23d70322Theory;
val _ = new_theory "Implementation";

(* Representation bindings used by the abstraction relation. *)
Overload cpu_mk = ``y_vardar8_2eCpu_mk``;
Overload op_adc = ``y_vardar8_2eInstruction_c0``;
Overload op_mask = ``y_vardar8_2eInstruction_c1``;
Overload op_lsr = ``y_vardar8_2eInstruction_c2``;
Overload op_mul = ``y_vardar8_2eInstruction_c3``;
Overload op_inc = ``y_vardar8_2eInstruction_c4``;
Overload op_jmp = ``y_vardar8_2eInstruction_c5``;
val cpu_a_def = save_thm ("cpu_a_def", y_vardar8_2eCpu_f0_def);
val cpu_b_def = save_thm ("cpu_b_def", y_vardar8_2eCpu_f1_def);
val cpu_carry_def = save_thm ("cpu_carry_def", y_vardar8_2eCpu_f2_def);
val cpu_zero_def = save_thm ("cpu_zero_def", y_vardar8_2eCpu_f3_def);
val cpu_pc_def = save_thm ("cpu_pc_def", y_vardar8_2eCpu_f4_def);
val operand8_def = save_thm ("operand8_def", y_tuple_28u8_3b_29_f0_def);
val operand16_def = save_thm ("operand16_def", y_tuple_28u16_3b_29_f0_def);

(* Depth-indexed execution and its existing reduction/monotonicity rules. *)
Overload adc_exec = ``y_vardar8_2eadc_64f2fa20a3a2``;
val adc_exec_def = save_thm ("adc_exec_def", y_vardar8_2eadc_64f2fa20a3a2_def);
val adc_exec_eval_def = save_thm ("adc_exec_eval_def", y_vardar8_2eadc_64f2fa20a3a2_eval_def);
val adc_exec_monotone = save_thm ("adc_exec_monotone", y_vardar8_2eadc_64f2fa20a3a2_monotone);

Overload mask_exec = ``y_vardar8_2emask_e709a2db3403``;
val mask_exec_def = save_thm ("mask_exec_def", y_vardar8_2emask_e709a2db3403_def);
val mask_exec_eval_def = save_thm ("mask_exec_eval_def", y_vardar8_2emask_e709a2db3403_eval_def);
val mask_exec_monotone = save_thm ("mask_exec_monotone", y_vardar8_2emask_e709a2db3403_monotone);

Overload lsr_exec = ``y_vardar8_2elsr_42b838c099b9``;
val lsr_exec_def = save_thm ("lsr_exec_def", y_vardar8_2elsr_42b838c099b9_def);
val lsr_exec_eval_def = save_thm ("lsr_exec_eval_def", y_vardar8_2elsr_42b838c099b9_eval_def);
val lsr_exec_monotone = save_thm ("lsr_exec_monotone", y_vardar8_2elsr_42b838c099b9_monotone);

Overload mul_exec = ``y_vardar8_2emul_0707ac3347ab``;
val mul_exec_def = save_thm ("mul_exec_def", y_vardar8_2emul_0707ac3347ab_def);
val mul_exec_eval_def = save_thm ("mul_exec_eval_def", y_vardar8_2emul_0707ac3347ab_eval_def);
val mul_exec_monotone = save_thm ("mul_exec_monotone", y_vardar8_2emul_0707ac3347ab_monotone);

Overload inc_exec = ``y_vardar8_2einc_03e21a55b56a``;
val inc_exec_def = save_thm ("inc_exec_def", y_vardar8_2einc_03e21a55b56a_def);
val inc_exec_eval_def = save_thm ("inc_exec_eval_def", y_vardar8_2einc_03e21a55b56a_eval_def);
val inc_exec_monotone = save_thm ("inc_exec_monotone", y_vardar8_2einc_03e21a55b56a_monotone);

Overload jmp_exec = ``y_vardar8_2ejmp_16270ea83af1``;
val jmp_exec_def = save_thm ("jmp_exec_def", y_vardar8_2ejmp_16270ea83af1_def);
val jmp_exec_eval_def = save_thm ("jmp_exec_eval_def", y_vardar8_2ejmp_16270ea83af1_eval_def);
val jmp_exec_monotone = save_thm ("jmp_exec_monotone", y_vardar8_2ejmp_16270ea83af1_monotone);

Overload step_exec = ``y_vardar8_2estep_da6f76fd5cfa``;
val step_exec_def = save_thm ("step_exec_def", y_vardar8_2estep_da6f76fd5cfa_def);
val step_exec_eval_def = save_thm ("step_exec_eval_def", y_vardar8_2estep_da6f76fd5cfa_eval_def);
val step_exec_monotone = save_thm ("step_exec_monotone", y_vardar8_2estep_da6f76fd5cfa_monotone);

Overload runner_exec = ``y_vardar8_2erun67_281e55f4b767``;
val runner_exec_def = save_thm ("runner_exec_def", y_vardar8_2erun67_281e55f4b767_def);
val runner_exec_eval_def = save_thm ("runner_exec_eval_def", y_vardar8_2erun67_281e55f4b767_eval_def);
val runner_exec_monotone = save_thm ("runner_exec_monotone", y_vardar8_2erun67_281e55f4b767_monotone);

(* The resource proof also exposes the current loop state and evaluator.
   These bindings may need more than a rename after a CFG/depth change. *)
Overload runner_eval = ``y_vardar8_2erun67_281e55f4b767_eval``;
Overload runner_loop_state = ``y_vardar8_2erun67_281e55f4b767_b2``;
val runner_eval_approx = save_thm ("runner_eval_approx", y_vardar8_2erun67_281e55f4b767_eval_approx);

(* Fuel-independent completion interface used by Runner. *)
Overload step_runs = ``y_vardar8_2estep_exec_runs``;
val step_runs_def = save_thm ("step_runs_def", y_vardar8_2estep_exec_runs_def);
val step_runs_eq = save_thm ("step_runs_eq", y_vardar8_2estep_exec_runs_eq);
Overload runner_runs = ``y_vardar8_2erun67_exec_runs``;
val runner_runs_def = save_thm ("runner_runs_def", y_vardar8_2erun67_exec_runs_def);
val runner_runs_eq = save_thm ("runner_runs_eq", y_vardar8_2erun67_exec_runs_eq);
Overload runner_loop = ``y_vardar8_2erun67_exec_loop_1``;
val runner_loop_def = save_thm ("runner_loop_def", y_vardar8_2erun67_exec_loop_1_def);
val runner_loop_eq = save_thm ("runner_loop_eq", y_vardar8_2erun67_exec_loop_1_eq);

val _ = export_theory();
