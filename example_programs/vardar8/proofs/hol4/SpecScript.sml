open HolKernel Parse boolLib bossLib arithmeticTheory listTheory bitTheory;
val _ = new_theory "Spec";
(* Independent natural-number architecture; no generated implementation imports. *)
Datatype:
  State = State num num bool bool num
End
Datatype:
  Op = Adc num | Mask num | Lsr | Mul | Inc | Jmp num
End
Definition step_def:
  (step (State a b carry zero pc) (Adc v) =
    let sum = a + v + (if carry then 1 else 0) in
      State (sum MOD 256) b (256 <= sum) (sum MOD 256 = 0) ((pc + 2) MOD 65536)) /\
  (step (State a b carry zero pc) (Mask v) =
    let value = BITWISE 8 ( /\ ) a v in
      State value b F (value = 0) ((pc + 2) MOD 65536)) /\
  (step (State a b carry zero pc) Lsr =
    State (a DIV 2) b (a MOD 2 = 1) (a DIV 2 = 0) ((pc + 1) MOD 65536)) /\
  (step (State a b carry zero pc) Mul =
    State ((a * b) MOD 256) ((a * b) DIV 256) carry (a * b = 0) ((pc + 1) MOD 65536)) /\
  (step (State a b carry zero pc) Inc =
    State ((a + 1) MOD 256) b carry ((a + 1) MOD 256 = 0) ((pc + 1) MOD 65536)) /\
  (step (State a b carry zero pc) (Jmp target) = State a b carry zero target)
End
Definition run_def:
  (run s [] = s) /\ (run s (i::rest) = run (step s i) rest)
End
val _ = export_theory();
