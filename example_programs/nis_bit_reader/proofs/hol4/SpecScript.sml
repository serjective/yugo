open HolKernel Parse boolLib bossLib wordsTheory;
val _ = new_theory "Spec";

(* The reference window is a concatenation, most significant byte first. *)
Definition nis_window_def:
  nis_window (a:word8) (b:word8) (c:word8) (d:word8)
             (e:word8) (f:word8) (g:word8) (h:word8) : word64 =
    word_concat
      (word_concat (word_concat a b:word16) (word_concat c d:word16):word32)
      (word_concat (word_concat e f:word16) (word_concat g h:word16):word32)
End

(* k is the length of the initial zero run, possibly the whole window. *)
Definition nis_prefix_def:
  nis_prefix (x:word64) k <=>
    k <= 64 /\ (!i. i < k ==> ~word_bit (63 - i) x) /\
    (k < 64 ==> word_bit (63 - k) x)
End

(* A peek uses just two adjacent bytes, for every bit offset from 0 through 7. *)
Definition nis_peek_def:
  nis_peek (a:word8) (b:word8) n : word64 =
    word_extract (15 - n) (8 - n) (word_concat a b:word16)
End
val _ = export_theory();
