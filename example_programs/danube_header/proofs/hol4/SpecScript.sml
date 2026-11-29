open HolKernel Parse boolLib bossLib arithmeticTheory;
val _ = new_theory "Spec";
(* Independent natural-number format; no generated imports. *)
Datatype:
  Decoded = Truncated | BadMagic | BadFlags | Ok num bool
End
Definition decode_spec_def:
  decode_spec magic flags high low available =
    if available < 4 then Truncated
    else if magic <> 67 then BadMagic
    else if 1 < flags then BadFlags
    else Ok (high * 256 + low) (flags = 1)
End
val _ = export_theory();
