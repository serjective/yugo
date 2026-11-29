open HolKernel Parse boolLib bossLib wordsTheory;
open YugoExportTheory YugoTypesTheory SpecTheory;
val _ = new_theory "Goals";
Definition danube_abs_def:
  (danube_abs y_danube_2eDecoded_c0 = Truncated) /\
  (danube_abs y_danube_2eDecoded_c1 = BadMagic) /\
  (danube_abs y_danube_2eDecoded_c2 = BadFlags) /\
  (danube_abs (y_danube_2eDecoded_c3 header) =
    Ok (w2n (y_danube_2eHeader_field_length header)) (y_danube_2eHeader_field_urgent header))
End

Definition danube_span_spec_def:
  (danube_span_spec (magic::flags::high::low::rest) =
     decode_spec (w2n magic) (w2n flags) (w2n high) (w2n low) 4) /\
  (danube_span_spec [magic;flags;high] = Truncated) /\
  (danube_span_spec [magic;flags] = Truncated) /\
  (danube_span_spec [magic] = Truncated) /\
  (danube_span_spec [] = Truncated)
End

Definition danube_consumed_def:
  danube_consumed header : word8 = case header of Ok _ _ => 4w | _ => 0w
End
Definition decode_refines_goal_def:
  decode_refines_goal <=> !magic flags high low available.
    ?result. y_danube_2edecode_exec_runs [magic;flags;high;low] available result /\
      danube_abs result = decode_spec (w2n magic) (w2n flags) (w2n high) (w2n low) (w2n available)
End

Definition decode_span_refines_goal_def:
  decode_span_refines_goal <=> !bytes. LENGTH bytes < 9223372036854775808 ==>
    ?header. y_danube_2edecode_5fspan_exec_runs bytes
        (y_tuple_28danube_2eDecoded_3bu8_3b_29_mk header
          (danube_consumed (danube_span_spec bytes))) /\
      danube_abs header = danube_span_spec bytes
End

Definition decode_window_refines_goal_def:
  decode_window_refines_goal <=> !prefix magic flags high low suffix.
    ?header. y_danube_2edecode_5fwindow_exec_runs [prefix;magic;flags;high;low;suffix]
        (y_tuple_28danube_2eDecoded_3bu8_3b_29_mk header
          (danube_consumed (danube_span_spec [magic;flags;high;low]))) /\
      danube_abs header = danube_span_spec [magic;flags;high;low]
End
val _ = export_theory();
