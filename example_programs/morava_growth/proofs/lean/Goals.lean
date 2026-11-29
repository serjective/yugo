import YugoExport

namespace Morava

def ReserveRefines : Prop := ∀ (kept requested reuse : BitVec 64) (rest : List Bool),
  y_morava_2ereserve_exec_runs (true :: true :: rest) kept requested reuse
    (.c0 (.mk true kept requested 0#64)) ∧
  y_morava_2ereserve_exec_runs (true :: false :: rest) kept requested reuse
    (.c0 (.mk false kept requested reuse)) ∧
  y_morava_2ereserve_exec_runs (false :: rest) kept requested reuse (.c1 1#8)

end Morava
