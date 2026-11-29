import Yugo.Attr

/-!
Machine-level semantics of Yugo integers for translated code and lemma statements.

Fixed-width integers are `BitVec w`. Wrapping operators are BitVec's own `+ - *`.
Checked operators return `Except Trap`: they fail exactly where Yugo traps (overflow,
division by zero, signed `MIN / -1`, a shift count outside the width, a conversion
that does not fit). Division and remainder truncate toward zero; the remainder has the
dividend's sign. Signedness is a property of the operation, not of the value.
-/

namespace Yugo

/-- Why a translated Yugo function stopped without a result. -/
inductive Trap where
  | overflow | divideByZero | conversion | shift | bounds | assertion | variant
  | explicit | unreachable | nontermination
  deriving DecidableEq, Repr, Inhabited

-- Lets `decide` compare translated results.
deriving instance DecidableEq for Except

/-- Whether `x` is representable in `w` bits, signed or unsigned. -/
def fits (signed : Bool) (w : Nat) (x : Int) : Bool :=
  if signed then -(2 ^ (w - 1) : Int) ≤ x && x < (2 ^ (w - 1) : Int)
  else 0 ≤ x && x < (2 ^ w : Int)

/-- The mathematical value of a machine integer. -/
@[yugo_simp] def value (signed : Bool) (x : BitVec w) : Int :=
  if signed then x.toInt else (x.toNat : Int)

/-- Checked arithmetic: the wrapped result when the mathematical result fits. -/
@[yugo_simp] def checked (signed : Bool) (exact : Int) (wrapped : BitVec w) :
    Except Trap (BitVec w) :=
  if fits signed w exact then .ok wrapped else .error .overflow

@[yugo_simp] def add (signed : Bool) (a b : BitVec w) : Except Trap (BitVec w) :=
  checked signed (value signed a + value signed b) (a + b)
@[yugo_simp] def sub (signed : Bool) (a b : BitVec w) : Except Trap (BitVec w) :=
  checked signed (value signed a - value signed b) (a - b)
@[yugo_simp] def mul (signed : Bool) (a b : BitVec w) : Except Trap (BitVec w) :=
  checked signed (value signed a * value signed b) (a * b)
@[yugo_simp] def neg (signed : Bool) (a : BitVec w) : Except Trap (BitVec w) :=
  checked signed (-(value signed a)) (-a)

/-- Truncating division; traps on a zero divisor and an unrepresentable quotient. -/
@[yugo_simp] def div (signed : Bool) (a b : BitVec w) : Except Trap (BitVec w) :=
  if b = 0 then .error .divideByZero
  else
    let q := (value signed a).tdiv (value signed b)
    if fits signed w q then .ok (BitVec.ofInt w q) else .error .overflow

/-- Remainder with the dividend's sign; the same traps as `div`. -/
@[yugo_simp] def rem (signed : Bool) (a b : BitVec w) : Except Trap (BitVec w) :=
  if b = 0 then .error .divideByZero
  else
    let q := (value signed a).tdiv (value signed b)
    if fits signed w q then .ok (BitVec.ofInt w ((value signed a).tmod (value signed b)))
    else .error .overflow

/-- Shifts trap unless `0 ≤ count < w`; the count is read with its own signedness. -/
@[yugo_simp] def shiftCount (signed : Bool) (w : Nat) (n : BitVec v) :
    Except Trap Nat :=
  let k := value signed n
  if 0 ≤ k ∧ k < (w : Int) then .ok k.toNat else .error .shift

@[yugo_simp] def shl (countSigned : Bool) (a : BitVec w) (n : BitVec v) :
    Except Trap (BitVec w) := do
  let k ← shiftCount countSigned w n
  return a <<< k
/-- Logical right shift for unsigned operands, arithmetic for signed ones. -/
@[yugo_simp] def shr (signed countSigned : Bool) (a : BitVec w) (n : BitVec v) :
    Except Trap (BitVec w) := do
  let k ← shiftCount countSigned w n
  return if signed then a.sshiftRight k else a >>> k

/-- A range-checked integer conversion. -/
@[yugo_simp] def convert (fromSigned toSigned : Bool) (w' : Nat) (x : BitVec w) :
    Except Trap (BitVec w') :=
  let v := value fromSigned x
  if fits toSigned w' v then .ok (BitVec.ofInt w' v) else .error .conversion

/-- A truncating conversion (`T(truncating: x)`): the low `w'` bits of the value, never a trap. -/
@[yugo_simp] def truncate (fromSigned : Bool) (w' : Nat) (x : BitVec w) : BitVec w' :=
  BitVec.ofInt w' (value fromSigned x)

/-- Ordering with the operation's signedness. -/
@[yugo_simp] def lt (signed : Bool) (a b : BitVec w) : Bool := value signed a < value signed b
@[yugo_simp] def le (signed : Bool) (a b : BitVec w) : Bool := value signed a ≤ value signed b

/-- Iterations of a for-range loop from `lo` to `hi` (inclusive when asked). -/
@[yugo_simp] def iterations (signed inclusive : Bool) (lo hi : BitVec w) : Nat :=
  (value signed hi - value signed lo + (if inclusive then 1 else 0)).toNat

attribute [yugo_simp] fits

-- Semantics spot checks, evaluated by the kernel when the library is built.
example : add false (200#8) (55#8) = .ok (255#8) := by decide
example : add false (200#8) (56#8) = .error .overflow := by decide
example : add true (100#8) (28#8) = .error .overflow := by decide
example : div true (BitVec.ofInt 8 (-128)) (BitVec.ofInt 8 (-1)) = .error .overflow := by decide
example : div true (BitVec.ofInt 8 (-7)) (2#8) = .ok (BitVec.ofInt 8 (-3)) := by decide
example : rem true (BitVec.ofInt 8 (-7)) (2#8) = .ok (BitVec.ofInt 8 (-1)) := by decide
example : div false (7#8) (0#8) = .error .divideByZero := by decide
example : shr false false (256#16) (8#16) = .ok (1#16) := by decide
example : shl false (1#8) (8#8) = .error .shift := by decide
example : convert false false 8 (255#16) = .ok (255#8) := by decide
example : convert false false 8 (256#16) = .error .conversion := by decide
example : convert true false 8 (BitVec.ofInt 8 (-1)) = .error .conversion := by decide
example : truncate false 8 (323#16) = 67#8 := by decide
example : truncate true 8 (BitVec.ofInt 16 (-200)) = 56#8 := by decide
example : truncate true 16 (BitVec.ofInt 8 (-1)) = BitVec.ofInt 16 (-1) := by decide

end Yugo
