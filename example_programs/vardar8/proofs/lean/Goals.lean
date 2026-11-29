import YugoExport
import Spec

namespace Vardar
abbrev Cpu := y_vardar8_2eCpu
abbrev Instruction := y_vardar8_2eInstruction

def abs (c : Cpu) : Spec.State :=
  match c with
  | .mk a b carry zero pc => ⟨a.toNat, b.toNat, carry, zero, pc.toNat⟩

def absOp : Instruction → Spec.Op
  | .c0 value => .adc value.toNat
  | .c1 value => .mask value.toNat
  | .c2 => .lsr
  | .c3 => .mul
  | .c4 => .inc
  | .c5 target => .jmp target.toNat

/-- A concrete completed result, with no trap or exhausted evaluation. -/
def Refines (result : YugoExec.Result Cpu) (reference : Spec.State) : Prop :=
  ∃ final, result = .ok final ∧ abs final = reference

def AdcRefines : Prop := ∀ (c : Cpu) (value : BitVec 8),
  Refines (y_vardar8_2eadc_64f2fa20a3a2 8 c value) (Spec.step (abs c) (.adc value.toNat))

def MaskRefines : Prop := ∀ (c : Cpu) (value : BitVec 8),
  Refines (y_vardar8_2emask_e709a2db3403 8 c value) (Spec.step (abs c) (.mask value.toNat))

def LsrRefines : Prop := ∀ (c : Cpu),
  Refines (y_vardar8_2elsr_42b838c099b9 8 c) (Spec.step (abs c) (.lsr))

def MulRefines : Prop := ∀ (c : Cpu),
  Refines (y_vardar8_2emul_0707ac3347ab 8 c) (Spec.step (abs c) (.mul))

def IncRefines : Prop := ∀ (c : Cpu),
  Refines (y_vardar8_2einc_03e21a55b56a 8 c) (Spec.step (abs c) (.inc))

def JmpRefines : Prop := ∀ (c : Cpu) (value : BitVec 16),
  Refines (y_vardar8_2ejmp_16270ea83af1 8 c value) (Spec.step (abs c) (.jmp value.toNat))

def StepRefines : Prop := ∀ (c : Cpu) (i : Instruction),
  Refines (y_vardar8_2estep_da6f76fd5cfa 32 c i) (Spec.step (abs c) (absOp i))

def runImpl (c : Cpu) : List Instruction → YugoExec.Result Cpu
  | [] => .ok c
  | i :: rest => YugoExec.bind (y_vardar8_2estep_da6f76fd5cfa 32 c i) (fun c' => runImpl c' rest)

def RunRefines : Prop := ∀ (c : Cpu) (program : List Instruction),
  Refines (runImpl c program) (Spec.run (abs c) (program.map absOp))

/-- The actual Yugo while-loop runner, with a uniform terminating depth bound. -/
def RunnerRefines : Prop := ∀ (c : Cpu) (program : List Instruction) (count : BitVec 8),
  program.length = 67 → count.toNat ≤ 67 →
  Refines (y_vardar8_2erun67_281e55f4b767 256 c program count)
    (Spec.run (abs c) ((program.take count.toNat).map absOp))
/-- Total functional correctness through the source-facing completion interface.
The separately checked RunnerRefines claim retains the explicit depth bound. -/
def RunnerCompletes : Prop := ∀ (c : Cpu) (program : List Instruction) (count : BitVec 8),
  program.length = 67 → count.toNat ≤ 67 →
  ∃ final, y_vardar8_2erun67_exec_runs c program count final ∧
    abs final = Spec.run (abs c) ((program.take count.toNat).map absOp)
end Vardar
