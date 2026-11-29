open HolKernel Parse boolLib bossLib wordsTheory;
open YugoExportTheory;
val _ = new_theory "Goals";

Definition fill_refines_goal_def:
  fill_refines_goal <=> !first second third fourth byte.
    y_maritsa_2efill_5fright_exec_runs [first;second;third;fourth] byte
      (first, [first;second;byte;byte])
End

val _ = export_theory();
