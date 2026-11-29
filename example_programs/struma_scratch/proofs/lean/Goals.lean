import YugoExport

namespace Struma

def ReclaimRefines : Prop := ∀ (kept temporary reuse : BitVec 64),
  y_struma_2ereclaim_exec_runs kept temporary reuse
    (.c0 (.mk 72#64 72#64 0#64 kept temporary reuse))

end Struma
