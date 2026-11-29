import YugoExport

namespace Tundzha

def MeasureRefines : Prop := ∀ (byte : BitVec 8) (word denied : BitVec 64),
  y_tundzha_2emeasure_exec_runs byte word denied
    (.c0 (.mk 16#64 15#64 0#64 0#64 byte word denied))

end Tundzha
