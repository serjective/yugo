open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
val _ = new_theory "Goals";

Definition measure_refines_goal_def:
  measure_refines_goal <=> !byte word denied.
    y_tundzha_2emeasure_exec_runs byte word denied
      (y_Result_3ctundzha_2eEdirne_2c_20u8_3e_c0
        (y_tundzha_2eEdirne_mk 16w 15w 0w 0w byte word denied))
End

val _ = export_theory();
