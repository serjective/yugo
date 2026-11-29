import Proofs
namespace Vardar
set_option maxRecDepth 16384
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

private theorem index_cast (i : BitVec 8) :
    Yugo.convert false true 64 i = .ok (BitVec.ofInt 64 i.toNat) := by
  have hi := i.isLt
  simp [Yugo.convert, Yugo.value, Yugo.fits, show (i.toNat : Int) < 2^63 by omega] <;> omega

private theorem index_value (i : BitVec 8) :
    Yugo.value true (BitVec.ofInt 64 i.toNat) = (i.toNat : Int) := by
  have hi := i.isLt
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem get_index (xs : List α) (i : BitVec 8) (h : i.toNat < xs.length) :
    YugoExec.get xs i.toNat = .ok xs[i.toNat] := by
  simp [YugoExec.get, List.getElem?_eq_getElem h]

private theorem increment_index (i : BitVec 8) (h : i.toNat < 67) :
    Yugo.add false i 1#8 = .ok (i + 1#8) := by
  simp [Yugo.add, Yugo.checked, Yugo.value, Yugo.fits,
    show (i.toNat : Int) + 1 < 256 by omega, show 0 ≤ (i.toNat : Int) + 1 by omega]

private abbrev eval := y_vardar8_2erun67_281e55f4b767_eval

private theorem eval_stop (n : Nat) (c : Cpu) (program : List Instruction)
    (count index : BitVec 8) (h : ¬ index.toNat < count.toNat) :
    eval (n+2) (.b2 c program count index) = .ok c := by
  dsimp only [eval]
  rw [y_vardar8_2erun67_281e55f4b767_eval_succ, y_vardar8_2erun67_281e55f4b767_eval_step]
  have hi : ¬ (index.toNat : Int) < count.toNat := by omega
  simp only [YugoExec.bind_ok, Yugo.value, Bool.false_eq_true, ↓reduceIte, hi, decide_false]
  rw [y_vardar8_2erun67_281e55f4b767_eval_succ, y_vardar8_2erun67_281e55f4b767_eval_step]

private theorem body_shape (n : Nat) (c : Cpu) (program : List Instruction)
    (count index : BitVec 8) :
    eval (n+1) (.b3 c program count index) =
      YugoExec.bind (YugoExec.lift (Yugo.convert false true 64 index)) (fun converted =>
        YugoExec.bind (YugoExec.bind (YugoExec.get program (Yugo.value true converted)) YugoExec.Result.ok)
          (fun instruction => YugoExec.bind (y_vardar8_2estep_da6f76fd5cfa n c instruction)
            (fun next => YugoExec.bind (YugoExec.lift (Yugo.add false index 1#8))
              (fun nextIndex => eval n (.b2 next program count nextIndex))))) := by
  simpa only [y_vardar8_2erun67_281e55f4b767_eval_step, YugoExec.bind_ok] using
    y_vardar8_2erun67_281e55f4b767_eval_succ n (.b3 c program count index)

private theorem eval_body (n : Nat) (c next : Cpu) (program : List Instruction)
    (count index nextIndex : BitVec 8) (converted : BitVec 64) (instruction : Instruction)
    (hc : Yugo.convert false true 64 index = .ok converted)
    (hg : YugoExec.get program (Yugo.value true converted) = .ok instruction)
    (hs : y_vardar8_2estep_da6f76fd5cfa n c instruction = .ok next)
    (hi : Yugo.add false index 1#8 = .ok nextIndex) :
    eval (n+1) (.b3 c program count index) = eval n (.b2 next program count nextIndex) := by
  rw [body_shape]
  rw [hc]
  simp only [YugoExec.lift, YugoExec.bind_ok]
  rw [hg]
  simp only [YugoExec.bind_ok]
  rw [hs]
  simp only [YugoExec.bind_ok]
  rw [hi]
  rfl

private theorem eval_next (n : Nat) (c next : Cpu) (program : List Instruction)
    (count index : BitVec 8) (hi : index.toNat < count.toNat)
    (hi67 : index.toNat < 67) (hget : index.toNat < program.length)
    (he : y_vardar8_2estep_da6f76fd5cfa n c program[index.toNat] = .ok next) :
    eval (n+2) (.b2 c program count index) =
      eval n (.b2 next program count (index + 1#8)) := by
  dsimp only [eval]
  rw [y_vardar8_2erun67_281e55f4b767_eval_succ]
  simp only [y_vardar8_2erun67_281e55f4b767_eval_step, YugoExec.bind_ok, Yugo.value,
    Bool.false_eq_true, ↓reduceIte,
    show (index.toNat : Int) < count.toNat by omega, decide_true]
  apply eval_body n c next program count index (index + 1#8)
    (BitVec.ofInt 64 index.toNat) program[index.toNat]
  · exact index_cast index
  · rw [index_value, get_index program index hget]
  · exact he
  · exact increment_index index hi67

private theorem eval_start (n : Nat) (c : Cpu) (program : List Instruction)
    (count : BitVec 8) (hcount : count.toNat ≤ 67) :
    y_vardar8_2erun67_281e55f4b767 (n+1) c program count =
      eval n (.b2 c program count 0#8) := by
  dsimp only [y_vardar8_2erun67_281e55f4b767]
  rw [y_vardar8_2erun67_281e55f4b767_eval_succ, y_vardar8_2erun67_281e55f4b767_eval_step]
  have hc : (count.toNat : Int) ≤ 67 := by omega
  simp [YugoExec.bind, Yugo.value, hc]

private theorem loop_refines (remaining : Nat) (c : Cpu) (program : List Instruction)
    (count index : BitVec 8) (hlen : program.length = 67) (hcount : count.toNat ≤ 67)
    (hremaining : index.toNat + remaining = count.toNat) :
    Refines (eval (2 * remaining + 34) (y_vardar8_2erun67_281e55f4b767_state.b2 c program count index))
      (Spec.run (abs c) (((program.drop index.toNat).take remaining).map absOp)) := by
  induction remaining generalizing c index with
  | zero =>
    rw [show 2 * 0 + 34 = 32+2 by decide, eval_stop 32 c program count index (by omega)]
    exact ⟨c, rfl, by simp [Spec.run]⟩
  | succ remaining ih =>
    have hi : index.toNat < count.toNat := by omega
    have hi67 : index.toNat < 67 := by omega
    have hget : index.toNat < program.length := by omega
    have hinext : (index + 1#8).toNat = index.toNat + 1 := by
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index.toNat + 1 < 256)]
    have hsteps := @refines_mono
      (fun n => y_vardar8_2estep_da6f76fd5cfa n c program[index.toNat])
      32 (2 * remaining + 34) (Spec.step (abs c) (absOp program[index.toNat]))
      (y_vardar8_2estep_da6f76fd5cfa_monotone c program[index.toNat])
      (show 32 ≤ 2 * remaining + 34 by omega) (step_refines c program[index.toNat])
    obtain ⟨next, he, hs⟩ := hsteps
    have htail := ih next (index + 1#8) (by omega)
    rw [show 2 * (remaining + 1) + 34 = (2 * remaining + 34) + 2 by omega]
    rw [eval_next (2 * remaining + 34) c next program count index hi hi67 hget he]
    rw [List.drop_eq_getElem_cons hget]
    simpa only [List.take_succ_cons, List.map_cons, Spec.run, ← hs, hinext] using htail

theorem runner_refines : RunnerRefines := by
  intro c program count hlen hcount
  have hloop := loop_refines count.toNat c program count 0#8 hlen hcount (by simp)
  have hbound : 2 * count.toNat + 34 ≤ 255 := by omega
  have hwide := @refines_mono
    (fun n => y_vardar8_2erun67_281e55f4b767_eval n
      (y_vardar8_2erun67_281e55f4b767_state.b2 c program count 0#8))
    (2 * count.toNat + 34) 255
    (Spec.run (abs c) (((program.drop (0#8).toNat).take count.toNat).map absOp))
    (YugoExec.monotone_of_approx (fun n m h =>
      y_vardar8_2erun67_281e55f4b767_eval_approx n m h (y_vardar8_2erun67_281e55f4b767_state.b2 c program count 0#8)))
    hbound hloop
  rw [eval_start 255 c program count hcount]
  simpa only [BitVec.toNat_ofNat, Nat.zero_mod, List.drop_zero] using hwide
end Vardar
