/-! Independent header format, using natural numbers rather than machine words. -/
namespace Danube.Spec
inductive Decoded where
  | truncated
  | badMagic
  | badFlags
  | ok (length : Nat) (urgent : Bool)
  deriving DecidableEq, Repr

def decode (magic flags high low available : Nat) : Decoded :=
  if available < 4 then .truncated
  else if magic ≠ 67 then .badMagic
  else if flags > 1 then .badFlags
  else .ok (high * 256 + low) (flags == 1)
end Danube.Spec
