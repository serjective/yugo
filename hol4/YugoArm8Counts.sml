(* Reject a stale installation even if the two faulty rules round-trip.
   Check the loaded theory, including in the independent replay directory. *)
val _ =
  let
    val cs = arm8Lib.arm8_compset []
    val _ = bitstringLib.add_bitstring_compset cs
    val evaluate = computeLib.CBV_CONV cs THENC
                   DEPTH_CONV bitstringLib.v2w_n2w_CONV THENC EVAL
    fun require tm =
      if rhs (concl (evaluate tm)) ~~ T then ()
      else raise Fail "ARMv8 CLZ/CLS mismatch: run scripts/tools/prepare_hol4.py and rebuild arm8_stepLib.uo"
  in
    app require [
      ``Decode 0xdac0122fw = Data (CountLeading@64 (1w,T,17w,15w))``,
      ``Decode 0xdac0162fw = Data (CountLeading@64 (1w,F,17w,15w))``,
      ``Decode 0x5ac0122fw = Data (CountLeading@32 (0w,T,17w,15w))``,
      ``Decode 0x5ac0162fw = Data (CountLeading@32 (0w,F,17w,15w))``,
      ``Encode (Data (CountLeading@64 (1w,T,17w,15w))) = ARM8 0xdac0122fw``,
      ``Encode (Data (CountLeading@64 (1w,F,17w,15w))) = ARM8 0xdac0162fw``,
      ``Encode (Data (CountLeading@32 (0w,T,17w,15w))) = ARM8 0x5ac0122fw``,
      ``Encode (Data (CountLeading@32 (0w,F,17w,15w))) = ARM8 0x5ac0162fw``]
  end;
