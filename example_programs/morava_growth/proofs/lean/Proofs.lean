import Goals

namespace Morava

private theorem open_ok (rest : List Bool) :
    YugoExec.tryGrowableRegion 64 (true :: rest) =
      (some ((64, 128, 16), 128), rest) := rfl

private theorem open_denied (rest : List Bool) :
    YugoExec.tryGrowableRegion 64 (false :: rest) = (none, rest) := rfl

private theorem keep_alloc (rest : List Bool) :
    YugoExec.growableAllocate ((64, 128, 16), 128) 8 8 rest =
      (((72, 128, 16), 128), true, rest) := rfl

private theorem grow_ok (rest : List Bool) :
    YugoExec.growableAllocate ((72, 128, 16), 128) 128 8 (true :: rest) =
      (((128, 128, 16), 256), true, rest) := rfl

private theorem grow_denied (rest : List Bool) :
    YugoExec.growableAllocate ((72, 128, 16), 128) 128 8 (false :: rest) =
      (((72, 128, 16), 128), false, rest) := rfl

private theorem reuse_old (rest : List Bool) :
    YugoExec.growableAllocate ((72, 128, 16), 128) 56 8 rest =
      (((128, 128, 16), 128), true, rest) := rfl

theorem reserve_refines : ReserveRefines := by
  intro kept requested reuse rest
  simp [y_morava_2ereserve_exec_runs_eq, Yugo.value, YugoExec.get, YugoExec.bind,
    open_ok, open_denied, keep_alloc, grow_ok, grow_denied, reuse_old,
    y_tuple_28core_2eRegion_3b_29_f0, y_tuple_28core_2eRegion_3b_29_field_0,
    y_tuple_28array_28u64_3b16_29_3b_29_f0, y_tuple_28array_28u64_3b16_29_3b_29_field_0,
    y_tuple_28Local_3c_5bu64_3b_2016_5d_3e_3b_29_f0,
    y_tuple_28Local_3c_5bu64_3b_2016_5d_3e_3b_29_field_0,
    y_tuple_28Local_3c_5bu64_3b_207_5d_3e_3b_29_f0,
    y_tuple_28Local_3c_5bu64_3b_207_5d_3e_3b_29_field_0]

end Morava
