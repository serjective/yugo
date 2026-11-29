import Goals

namespace Maritsa

private theorem indices :
    Yugo.value true 0#64 = 0 ∧ Yugo.value true 1#64 = 1 ∧ Yugo.value true 2#64 = 2 :=
  by decide

theorem fill_refines : FillRefines := by
  intro first second third fourth byte
  rw [y_maritsa_2efill_5fright_exec_runs_eq]
  simp [y_core_2ewrite_5fspan_f17e75ed18aa_exec_runs_eq,
    y_core_2esplit_5fwrite_7f4ee482f9a3_exec_runs_eq, y_maritsa_2eedirne_exec_runs_eq,
    YugoExec.spanRange, YugoExec.spanIndex, YugoExec.splitSpan, YugoExec.spanContents,
    YugoExec.writeSpan, YugoExec.shiftSpan, YugoExec.get, YugoExec.set, YugoExec.bind, indices]
  exact ⟨0, 2, 2, 2, [first, second, third, fourth], by simp, [byte, byte], rfl, rfl⟩

end Maritsa
