import YugoExport

namespace Maritsa

def FillRefines : Prop := ∀ (first second third fourth byte : BitVec 8),
  y_maritsa_2efill_5fright_exec_runs [first, second, third, fourth] byte
    (first, [first, second, byte, byte])

end Maritsa
