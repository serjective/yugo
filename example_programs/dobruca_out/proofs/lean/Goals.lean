import YugoExport

namespace Dobruca

def AssembleRefines : Prop := ∀ (first second : BitVec 8),
  let kopru := y_dobruca_2eKopru.mk first second
  y_dobruca_2edobruca_exec_runs true first second (.c0 .mk, some kopru) ∧
  y_dobruca_2edobruca_exec_runs false first second (.c1 first, none) ∧
  y_dobruca_2eassemble_exec_runs true first second (.c0 kopru) ∧
  y_dobruca_2eassemble_exec_runs false first second (.c1 first)

end Dobruca
