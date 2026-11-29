/-!
Reference semantics of the Vardar-8 CPU, written independently of the Yugo program:
registers are natural numbers, MUL is plain multiplication, and flags are computed from
the mathematical results. Nothing here is generated from or imported from Yugo.
-/

namespace Vardar.Spec

structure State where
  a : Nat
  b : Nat
  carry : Bool
  zero : Bool
  pc : Nat
  deriving DecidableEq, Repr

inductive Op where
  | adc (operand : Nat)
  | mask (operand : Nat)
  | lsr
  | mul
  | inc
  | jmp (target : Nat)
  deriving DecidableEq, Repr

def step (s : State) : Op → State
  | .adc v =>
    let sum := s.a + v + (if s.carry then 1 else 0)
    { s with a := sum % 256, carry := decide (256 ≤ sum), zero := decide (sum % 256 = 0),
             pc := (s.pc + 2) % 65536 }
  | .mask v =>
    { s with a := s.a &&& v, carry := false, zero := decide (s.a &&& v = 0),
             pc := (s.pc + 2) % 65536 }
  | .lsr =>
    { s with a := s.a / 2, carry := decide (s.a % 2 = 1), zero := decide (s.a / 2 = 0),
             pc := (s.pc + 1) % 65536 }
  | .mul =>
    { s with a := s.a * s.b % 256, b := s.a * s.b / 256, zero := decide (s.a * s.b = 0),
             pc := (s.pc + 1) % 65536 }
  | .inc =>
    { s with a := (s.a + 1) % 256, zero := decide ((s.a + 1) % 256 = 0),
             pc := (s.pc + 1) % 65536 }
  | .jmp t => { s with pc := t }

def run (s : State) : List Op → State
  | [] => s
  | op :: rest => run (step s op) rest

end Vardar.Spec
