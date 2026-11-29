import YugoExport
import Spec
namespace Danube

def abs : y_danube_2eDecoded → Spec.Decoded
  | .c0 => .truncated
  | .c1 => .badMagic
  | .c2 => .badFlags
  | .c3 header => .ok (y_danube_2eHeader_field_length header).toNat
                       (y_danube_2eHeader_field_urgent header)

/-- Every four-byte buffer and every available-byte count has the specified result.
Errors are returned values; the decoder itself neither traps nor runs out of depth. -/
def DecodeRefines : Prop := ∀ (magic flags high low available : BitVec 8),
  ∃ result, y_danube_2edecode_exec_runs [magic, flags, high, low] available result ∧
    abs result = Spec.decode magic.toNat flags.toNat high.toNat low.toNat available.toNat

def spanSpec : List (BitVec 8) → Spec.Decoded
  | magic :: flags :: high :: low :: _ => Spec.decode magic.toNat flags.toNat high.toNat low.toNat 4
  | _ => .truncated

def consumed : Spec.Decoded → BitVec 8
  | .ok _ _ => 4#8
  | _ => 0#8

/-- The result depends on the first four bytes. Failure consumes no input. -/
def DecodeSpanRefines : Prop := ∀ (bytes : List (BitVec 8)), bytes.length < 9223372036854775808 →
  ∃ header, y_danube_2edecode_5fspan_exec_runs bytes (.mk header (consumed (spanSpec bytes))) ∧
    abs header = spanSpec bytes

def DecodeWindowRefines : Prop := ∀ (first magic flags high low last : BitVec 8),
  ∃ header, y_danube_2edecode_5fwindow_exec_runs [first, magic, flags, high, low, last]
    (.mk header (consumed (spanSpec [magic, flags, high, low]))) ∧
    abs header = spanSpec [magic, flags, high, low]
end Danube
