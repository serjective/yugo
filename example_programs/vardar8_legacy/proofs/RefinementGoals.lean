import YugoExport
import Spec

/-!
The reviewed refinement statements: the translated Yugo emulator (`YugoExport`) agrees
with the reference semantics (`Spec`) under the abstraction that reads each register's
value. The proofs are in `Refinement.lean`; this file has no tactics.
-/

namespace Vardar
open YugoExport

/-- The register values of a machine state. -/
abbrev abs (c : Cpu) : Spec.State :=
  { a := c.a.toNat, b := c.b.toNat, carry := c.carry, zero := c.zero, pc := c.pc.toNat }

def absOp : Instruction → Spec.Op
  | .adc v => .adc v.toNat
  | .mask v => .mask v.toNat
  | .lsr => .lsr
  | .mul => .mul
  | .inc => .inc
  | .jmp t => .jmp t.toNat

/-- Runs translated `vardar8.step` over a program, stopping at the first trap. -/
def runImpl (c : Cpu) : List Instruction → Except Yugo.Trap Cpu
  | [] => .ok c
  | i :: rest => do runImpl (← vardar8.step c i) rest

/-- One step never traps and matches the reference step. -/
def StepRefines : Prop :=
  ∀ (c : Cpu) (i : Instruction), (vardar8.step c i).map abs = .ok (Spec.step (abs c) (absOp i))

/-- Every program runs without trapping and ends in the reference state. -/
def RunRefines : Prop :=
  ∀ (c : Cpu) (program : List Instruction),
    (runImpl c program).map abs = .ok (Spec.run (abs c) (program.map absOp))

/-- The DSL relation agrees with the independently written architecture. -/
abbrev absModel (s : vardar8_Vardar_State) : Spec.State :=
  { a := s.a.toNat, b := s.b.toNat, carry := s.carry, zero := s.zero, pc := s.pc.toNat }

def ModelAgrees : Prop := ∀ (before after : vardar8_Vardar_State) (i : Instruction),
  YugoModel.vardar8.Vardar.step before after i = true →
    absModel after = Spec.step (absModel before) (absOp i)

end Vardar
