open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
val _ = new_theory "Goals";

Definition reserve_refines_goal_def:
  reserve_refines_goal <=> !kept requested reuse rest.
    y_morava_2ereserve_exec_runs (T::T::rest) kept requested reuse
      (y_Result_3cmorava_2eNis_2c_20u8_3e_c0 (y_morava_2eNis_mk T kept requested 0w)) /\
    y_morava_2ereserve_exec_runs (T::F::rest) kept requested reuse
      (y_Result_3cmorava_2eNis_2c_20u8_3e_c0 (y_morava_2eNis_mk F kept requested reuse)) /\
    y_morava_2ereserve_exec_runs (F::rest) kept requested reuse
      (y_Result_3cmorava_2eNis_2c_20u8_3e_c1 1w)
End

val _ = export_theory();
