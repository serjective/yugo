import RefinementGoals

/-!
`lean --run Differential.lean SEED COUNT`: the trace of `vardar8 trace SEED COUNT`,
computed by the translated emulator (`YugoExport`), checked against the reference
semantics on every program. Output lines match the Yugo program's byte for byte; the
number of disagreements with `Spec` goes to stderr.
-/

open YugoExport

namespace Vardar.Differential

def next (state : UInt32) : UInt32 := state * 1664525 + 1013904223

def randomCpu (bits : UInt32) : Cpu :=
  { a := BitVec.ofNat 8 (bits &&& 0xFF).toNat, b := BitVec.ofNat 8 ((bits >>> 8) &&& 0xFF).toNat,
    carry := (bits >>> 16) &&& 1 == 1, zero := false,
    pc := BitVec.ofNat 16 ((bits >>> 17) &&& 0xFFFF).toNat }

def randomInstruction (bits : UInt32) : Instruction :=
  let operand := BitVec.ofNat 8 ((bits >>> 8) &&& 0xFF).toNat
  match bits.toNat % 6 with
  | 0 => .adc operand
  | 1 => .mask operand
  | 2 => .lsr
  | 3 => .mul
  | 4 => .inc
  | _ => .jmp (BitVec.ofNat 16 ((bits >>> 8) &&& 0xFFFF).toNat)

def flag (b : Bool) : Nat := if b then 1 else 0

def main (args : List String) : IO UInt32 := do
  let some seed := (args[0]?).bind String.toNat? | IO.eprintln "usage: SEED COUNT"; return 2
  let some count := (args[1]?).bind String.toNat? | IO.eprintln "usage: SEED COUNT"; return 2
  let mut state : UInt32 := seed.toUInt32
  let mut mismatches := 0
  for index in [0:count] do
    state := next state
    let cpu := randomCpu state
    let mut program : List Instruction := []
    for _ in [0:8] do
      state := next state
      program := program ++ [randomInstruction state]
    match runImpl cpu program with
    | .error trap =>
      IO.println s!"{index} trap {repr trap}"
      mismatches := mismatches + 1
    | .ok final =>
      IO.println s!"{index} {final.a.toNat} {final.b.toNat} {flag final.carry} {flag final.zero} {final.pc.toNat}"
      if abs final != Spec.run (abs cpu) (program.map absOp) then
        mismatches := mismatches + 1
  IO.eprintln s!"mismatches {mismatches}"
  return if mismatches == 0 then 0 else 1

end Vardar.Differential

def main (args : List String) : IO UInt32 := Vardar.Differential.main args
