open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
val _ = new_theory "Goals";

Definition reclaim_refines_goal_def:
  reclaim_refines_goal <=> !kept temporary reuse.
    y_struma_2ereclaim_exec_runs kept temporary reuse
      (y_Result_3cstruma_2ePetrich_2c_20u8_3e_c0
        (y_struma_2ePetrich_mk 72w 72w 0w kept temporary reuse))
End

val _ = export_theory();
