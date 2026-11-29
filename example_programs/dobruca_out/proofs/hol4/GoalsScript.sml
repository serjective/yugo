open HolKernel Parse boolLib bossLib wordsTheory YugoTypesTheory YugoExportTheory;
val _ = new_theory "Goals";

Definition assemble_refines_goal_def:
  assemble_refines_goal <=> !first second.
    let kopru = y_dobruca_2eKopru_mk first second in
    y_dobruca_2edobruca_exec_runs T first second
      (y_Result_3c_28_29_2c_20u8_3e_c0 y_tuple_28_29_mk, SOME kopru) /\
    y_dobruca_2edobruca_exec_runs F first second
      (y_Result_3c_28_29_2c_20u8_3e_c1 first, NONE) /\
    y_dobruca_2eassemble_exec_runs T first second
      (y_Result_3cdobruca_2eKopru_2c_20u8_3e_c0 kopru) /\
    y_dobruca_2eassemble_exec_runs F first second
      (y_Result_3cdobruca_2eKopru_2c_20u8_3e_c1 first)
End

val _ = export_theory();
