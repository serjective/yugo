(* Compare the native observations in arm64_model.cpp with arm8_step_hex.
   The initial data window is disjoint from the two words at the real PC. *)
open HolKernel Parse boolLib bossLib wordsTheory arm8Theory arm8_stepTheory;

val cs = arm8Lib.arm8_compset [];
val _ = (bitstringLib.add_bitstring_compset cs;
         integer_wordLib.add_integer_word_compset cs;
         intReduce.add_int_compset cs);
val reduce = EVAL THENC computeLib.CBV_CONV cs THENC
             DEPTH_CONV bitstringLib.v2w_n2w_CONV THENC EVAL;
fun check tm =
  let val eq = reduce tm
  in if rhs (concl eq) ~~ T then EQT_ELIM eq
     else raise Fail ("expected true, got " ^ term_to_string (rhs (concl eq))) end;

fun initial pc code a b base =
  ``(ARB:arm8_state) with
    <| PC := ^pc; exception := NoException;
       PSTATE := (ARB:ProcState) with <| EL := 0w; N := F; Z := T; C := T; V := F |>;
       SCTLR_EL1 := (ARB:SCTLRType) with <| E0E := F; SA0 := F; A := F |>;
       TCR_EL1 := (ARB:TCR_EL1) with <| TBI0 := F; TBI1 := F |>;
       REG := (\r. if r = 17w then ^a else if r = 16w then ^b else
                   if r = 15w then 67w else if r = 14w then 37w else
                   if r = 13w then ^base else if r = 12w \/ r = 30w then ^pc + 8w else 0w);
       MEM := (\p. let i = w2n (p - ^pc); j = w2n (p - ^base) in
               if i < 8 then w2w (^code >>> (8*i))
               else if j < 8 then w2w ((0xfedcba988765fedcw:word64) >>> (8*j))
               else if j < 16 then w2w ((0x1020304050607080w:word64) >>> (8*(j-8)))
               else ARB) |>``;

(* Resolve concrete masks such as SOME (3w,3w) = SOME (imm,x). Check every
   hypothesis, including fetched bytes, alignment, and branch conditions. *)
fun specialize state th =
  let
    fun mask (tm,t) =
      case total dest_eq tm of
        SOME (l,r) => if null (free_vars l) andalso not (null (free_vars r))
                       then INST_TY_TERM (match_term r l) t else t
      | NONE => t
    val step = INST [``s:arm8_state`` |-> state] (List.foldl mask th (hyp th))
    fun discharge (p,t) =
       let val proof = reduce p
       in if rhs (concl proof) ~~ F then raise Match
          else PROVE_HYP (EQT_ELIM proof) t end
  in SOME (List.foldl discharge step (hyp step)) handle Match => NONE end;

fun word64 hex = Parse.Term [QUOTE ("0x" ^ hex ^ "w:word64")];
fun compare (hex,[pc,code,a,b,base,delta,rd,second,ptr,link,flags,lo,hi]) =
  let
    val state = initial pc code a b base
    val cases = List.mapPartial (specialize state) (arm8_stepLib.arm8_step_hex hex)
    val step = case cases of [th] => th | _ => raise Fail "expected exactly one applicable step"
    val _ = if null (hyp step) andalso lhs (concl step) ~~ ``NextStateARM8 ^state``
            then () else raise Fail "incomplete step"
    val u = optionSyntax.dest_some (rhs (concl step))
    val _ = check ``(^u).PC = ^pc + ^delta /\ (^u).exception = NoException /\
                    (^u).REG 15w = ^rd /\ (^u).REG 14w = ^second /\
                    (^u).REG 13w = ^ptr /\ (^u).REG 30w = ^link /\
                    ((^u).PSTATE.N = word_bit 3 ^flags) /\
                    ((^u).PSTATE.Z = word_bit 2 ^flags) /\
                    ((^u).PSTATE.C = word_bit 1 ^flags) /\
                    ((^u).PSTATE.V = word_bit 0 ^flags)``
    val _ = if lo ~~ ``0xfedcba988765fedcw:word64`` andalso hi ~~ ``0x1020304050607080w:word64``
            then check ``(^u).MEM = (^state).MEM``
            else check ``GENLIST (\i. (^u).MEM (^base + n2w i)) 16 =
                         GENLIST (\i. w2w ((if i < 8 then ^lo else ^hi) >>> (8*(i MOD 8)))) 16``
  in () end
  | compare _ = raise Fail "malformed CPU sample";

fun read_samples path =
  let val stream = TextIO.openIn path
      val lines = String.tokens (fn c => c = #"\n") (TextIO.inputAll stream)
      val _ = TextIO.closeIn stream
  in map (fn line => let val cols = String.tokens Char.isSpace line
                     in (hd cols,List.take(tl cols,13),line) end) lines end;

fun compare_all path =
  let
    val rows = read_samples path
    fun pattern (hex,_,_) =
      arm8_stepLib.arm8_instruction (bitstringSyntax.bitstring_of_hexstring hex)
    val covered = List.mapPartial pattern rows
    val missing = List.filter (fn s => not (mem s covered)) arm8_stepLib.arm8_names
    (* Six prefetch encodings have a decoder but no step theorem. Any
       newly modelled pattern must have a native witness in the matrix. *)
    fun prefetch name =
      let val dec = arm8_stepLib.arm8_decode_instruction name
          val bits = valOf (arm8_stepLib.arm8_pattern name)
      in can (find_term (aconv ``MemOp_PREFETCH``)) (concl dec) andalso
         null (arm8_stepLib.arm8_step bits) end
    val uncovered = List.filter (not o prefetch) missing
    val _ = if null uncovered then () else
              raise Fail ("missing native coverage for " ^ String.concatWith " " uncovered)
    val _ = if arm8AssemblerLib.arm8_code
                 `clz x15, x17
                  cls x15, x17
                  clz w15, w17
                  cls w15, w17` = ["DAC0122F","DAC0162F","5AC0122F","5AC0162F"]
            then () else raise Fail "CLZ/CLS assembler encoding mismatch"
    fun run (hex,fields,line) =
      (compare (hex,map word64 fields) handle ex =>
        (print ("Failed " ^ line ^ "\n" ^ General.exnMessage ex ^ "\n"); raise ex))
    val _ = app run rows
  in print ("CPU PASS " ^ Int.toString (length rows) ^ "\n") end;
