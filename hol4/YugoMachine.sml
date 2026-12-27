(* Included in YugoArm8 only. Execution uses the installed ARMv8 model's
   instruction fetch and exception handling at every step. *)
Definition ym_environment_def:
  ym_environment (s:arm8_state) <=>
    s.exception = NoException /\ s.PSTATE.EL = 0w /\ aligned 2 s.PC /\
    ~s.SCTLR_EL1.E0E /\ ~s.SCTLR_EL1.SA0 /\
    ~s.TCR_EL1.TBI0 /\ ~s.TCR_EL1.TBI1
End

Definition ym_word_def:
  ym_word (m:word64 -> word8) p (off:num,w:word32) <=>
    m (p + n2w off) = w2w w /\
    m (p + n2w off + 1w) = w2w (w >>> 8) /\
    m (p + n2w off + 2w) = w2w (w >>> 16) /\
    m (p + n2w off + 3w) = w2w (w >>> 24)
End

(* Count every instruction including RET. Stop on the first return, reject
   faults and execution outside the image, and recheck the fetched bytes. *)
Definition ym_steps_def:
  (ym_steps code exits pc 0 (s:arm8_state) (t:arm8_state) <=> F) /\
  (ym_steps code exits pc (SUC n) s t <=>
    EXISTS (\iw. s.PC = pc + n2w (FST iw) /\ ym_word s.MEM pc iw) code /\
    case NextStateARM8 s of
      NONE => F
    | SOME u => if EXISTS (\off. s.PC = pc + n2w off) exits
                then n = 0 /\ t = u
                else ym_steps code exits pc n u t)
End

Definition ym_region_def:
  ym_region (p:word64) n (a:word64) <=> w2n (a - p) < n
End

Definition ym_separate_def:
  ym_separate (a:word64) n (b:word64) m <=>
    n = 0 \/ m = 0 \/ w2n a + n <= w2n b \/ w2n b + m <= w2n a
End

Definition ym_view_def:
  ym_view (m:word64 -> word8) p (xs:'a word list) <=>
    !i. i < LENGTH xs ==>
      EL i xs = ygx_bytes_word
        (REVERSE (GENLIST (\j. m (p + n2w (i * (dimindex(:'a) DIV 8) + j)))
                          (dimindex(:'a) DIV 8)))
End
