import Goals

namespace Dobruca

private theorem distinct_tags : Yugo.value false 1#32 ≠ Yugo.value false 0#32 := by decide

theorem assemble_refines : AssembleRefines := by
  intro first second
  simp [y_dobruca_2edobruca_exec_runs_eq, y_dobruca_2eizmir_exec_runs_eq,
    y_dobruca_2eassemble_exec_runs_eq, YugoExec.initialized, YugoExec.bind, distinct_tags,
    y_tuple_28u8_3b_29_field_0, y_tuple_28u8_3b_29_f0]

end Dobruca
