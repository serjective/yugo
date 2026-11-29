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

private theorem loop_next (c next final : Cpu) (program : List Instruction) (count index nextIndex : BitVec 8)
    (converted : BitVec 64) (instruction : Instruction)
    (hi : Yugo.value false index < Yugo.value false count)
    (hc : YugoExec.lift (Yugo.convert false true 64 index) = .ok converted)
    (hg : YugoExec.bind (YugoExec.get program (Yugo.value true converted)) YugoExec.Result.ok = .ok instruction)
    (hs : y_vardar8_2estep_exec_runs c instruction next)
    (ha : YugoExec.lift (Yugo.add false index 1#8) = .ok nextIndex)
    (ht : y_vardar8_2erun67_exec_loop_1 count next nextIndex program final) :
    y_vardar8_2erun67_exec_loop_1 count c index program final := by
  rw [y_vardar8_2erun67_exec_loop_1_eq]
  simp only [hi, decide_true, ↓reduceIte]
  exact ⟨converted, hc, instruction, hg, next, hs, nextIndex, ha, ht⟩

private theorem step_completes (c : Cpu) (i : Instruction) :
    ∃ next, y_vardar8_2estep_exec_runs c i next ∧
      abs next = Spec.step (abs c) (absOp i) := by
  obtain ⟨next, he, hs⟩ := step_refines c i
  exact ⟨next, ⟨32, he⟩, hs⟩

private theorem cast_exec (i : BitVec 8) :
    YugoExec.lift (Yugo.convert false true 64 i) = .ok (BitVec.ofInt 64 i.toNat) :=
  congrArg YugoExec.lift (index_cast i)
private theorem get_exec (program : List Instruction) (i : BitVec 8) (h : i.toNat < program.length) :
    YugoExec.bind (YugoExec.get program (Yugo.value true (BitVec.ofInt 64 i.toNat)))
      YugoExec.Result.ok = .ok program[i.toNat] := by
  rw [index_value, get_index program i h]
  rfl
private theorem increment_exec (i : BitVec 8) (h : i.toNat < 67) :
    YugoExec.lift (Yugo.add false i 1#8) = .ok (i + 1#8) :=
  congrArg YugoExec.lift (increment_index i h)
/-- The invariant is stated using source variables and the generated loop rule. -/
private theorem loop_completes (remaining : Nat) (c : Cpu) (program : List Instruction)
    (count index : BitVec 8) (hlen : program.length = 67) (hcount : count.toNat ≤ 67)
    (hremaining : index.toNat + remaining = count.toNat) :
    ∃ final, y_vardar8_2erun67_exec_loop_1 count c index program final ∧
      abs final = Spec.run (abs c) (((program.drop index.toNat).take remaining).map absOp) := by
  induction remaining generalizing c index with
  | zero =>
    refine ⟨c, ?_, by simp [Spec.run]⟩
    rw [y_vardar8_2erun67_exec_loop_1_eq]
    simp [Yugo.value, show ¬ (index.toNat : Int) < count.toNat by omega]
  | succ remaining ih =>
    have hi67 : index.toNat < 67 := by omega
    have hget : index.toNat < program.length := by omega
    have hinext : (index + 1#8).toNat = index.toNat + 1 := by
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index.toNat + 1 < 256)]
    have hremaining_next : (index + 1#8).toNat + remaining = count.toNat := by omega
    have hless : Yugo.value false index < Yugo.value false count := by
      simp only [Yugo.value, Bool.false_eq_true, ↓reduceIte]
      omega
    obtain ⟨next, hstep, hs⟩ := step_completes c program[index.toNat]
    obtain ⟨final, htail, hpost⟩ := ih next (index + 1#8) hremaining_next
    refine ⟨final, ?_, ?_⟩
    · exact loop_next c next final program count index (index + 1#8)
        (BitVec.ofInt 64 index.toNat) program[index.toNat] hless (cast_exec index)
        (get_exec program index hget) hstep (increment_exec index hi67) htail
    · rw [List.drop_eq_getElem_cons hget]
      simpa only [List.take_succ_cons, List.map_cons, Spec.run, ← hs, hinext] using hpost

theorem runner_completes : RunnerCompletes := by
  intro c program count hlen hcount
  obtain ⟨final, hloop, hpost⟩ := loop_completes count.toNat c program count 0#8 hlen hcount (by simp)
  refine ⟨final, ?_, by simpa using hpost⟩
  rw [y_vardar8_2erun67_exec_runs_eq]
  simpa [Yugo.value, show (count.toNat : Int) ≤ 67 by omega] using hloop
end Vardar
