open HolKernel Parse boolLib bossLib wordsTheory listTheory;
open YugoExportTheory SpecTheory;
val _ = new_theory "Goals";

Definition prefix_goal_def:
  prefix_goal <=> !pre a b c d e f g h rest.
    LENGTH pre + 8 + LENGTH rest < 9223372036854775808 ==>
    ?k. y_nis_2eprefix_exec_runs (pre ++ a::b::c::d::e::f::g::h::rest)
          (n2w (LENGTH pre)) (n2w k) /\
        nis_prefix (nis_window a b c d e f g h) k
End

Definition peek_goal_def:
  peek_goal <=> !pre a b c d e f g h rest n.
    LENGTH pre + 8 + LENGTH rest < 9223372036854775808 /\ n < 8 ==>
    y_nis_2epeek_exec_runs (pre ++ a::b::c::d::e::f::g::h::rest)
      (n2w (LENGTH pre)) (n2w n) (nis_peek a b n)
End
val _ = export_theory();
