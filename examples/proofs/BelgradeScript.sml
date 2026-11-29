open HolKernel Parse boolLib bossLib YugoGoalsBelgrade;
val _ = new_theory "Belgrade";
val y_Main_2ebelgrade = store_thm
  ("y_Main_2ebelgrade", YugoGoalsBelgrade.y_Main_2ebelgrade, yugo_cert_tac);
val _ = export_theory();
