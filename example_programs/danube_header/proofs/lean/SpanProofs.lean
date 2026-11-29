import Proofs
namespace Danube

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

private theorem span_count (bytes : List (BitVec 8)) (h : bytes.length < 9223372036854775808) :
    Yugo.value true (YugoExec.spanCount bytes) = (bytes.length : Int) := by
  change (BitVec.ofNat 64 bytes.length).toInt = _
  rw [BitVec.toInt_ofNat']
  change (bytes.length : Int).bmod 18446744073709551616 = _
  have hmod : (bytes.length : Int) % 18446744073709551616 = bytes.length :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.bmod_eq_emod_of_lt]
  · exact hmod
  · change (bytes.length : Int) % 18446744073709551616 < 9223372036854775808
    omega

private theorem literal_indices :
    Yugo.value true 0#64 = 0 ∧ Yugo.value true 1#64 = 1 ∧
    Yugo.value true 2#64 = 2 ∧ Yugo.value true 3#64 = 3 ∧
    Yugo.value true 4#64 = 4 := by decide

private theorem short_header (bytes : List (BitVec 8)) (h : bytes.length < 4) :
    y_danube_2edecode_5fspan_exec_runs bytes (.mk .c0 0#8) := by
  have hc := span_count bytes (by omega)
  rw [y_danube_2edecode_5fspan_exec_runs_eq]
  simp [hc, literal_indices] <;> omega

theorem decode_span_refines : DecodeSpanRefines := by
  intro bytes valid
  rcases bytes with _ | ⟨magic, _ | ⟨flags, _ | ⟨high, _ | ⟨low, rest⟩⟩⟩⟩
  · exact ⟨.c0, short_header _ (by simp), rfl⟩
  · exact ⟨.c0, short_header _ (by simp), rfl⟩
  · exact ⟨.c0, short_header _ (by simp), rfl⟩
  · exact ⟨.c0, short_header _ (by simp), rfl⟩
  · obtain ⟨header, run, agrees⟩ := decode_refines magic flags high low 4#8
    refine ⟨header, ?_, agrees⟩
    have hc := span_count _ valid
    have hfull : (4 : Int) ≤ (rest.length : Int) + 1 + 1 + 1 + 1 := by omega
    change abs header = Spec.decode magic.toNat flags.toNat high.toNat low.toNat 4 at agrees
    change y_danube_2edecode_5fspan_exec_runs (magic :: flags :: high :: low :: rest)
      (.mk header (consumed (Spec.decode magic.toNat flags.toNat high.toNat low.toNat 4)))
    rw [← agrees, y_danube_2edecode_5fspan_exec_runs_eq]
    cases header <;>
      simp [hc, hfull, literal_indices, YugoExec.get, YugoExec.bind, abs, consumed,
        show Yugo.value false 3#32 = 3 by decide] <;>
      exact ⟨_, run, _, rfl, by decide, rfl⟩

theorem decode_window_refines : DecodeWindowRefines := by
  intro first magic flags high low last
  obtain ⟨header, run, agrees⟩ := decode_span_refines [magic, flags, high, low] (by simp)
  refine ⟨header, ?_, agrees⟩
  rw [y_danube_2edecode_5fwindow_exec_runs_eq]
  simpa [y_core_2eread_5fspan_8419311ef0aa_exec_runs_eq, literal_indices, YugoExec.sliceRead,
    show Yugo.value true (5#64 - 1#64) = 4 by decide] using run

end Danube
