import Yugo.Attr

/-! Literal low-bit masks as remainders. Machine `&` against `2^k - 1` appears with the
mask already evaluated to a numeral, so `Nat.and_two_pow_sub_one_eq_mod` cannot match. -/

namespace Yugo

@[yugo_masks] theorem and_mask_1 (x : Nat) : x &&& 1 = x % 2 :=
  Nat.and_two_pow_sub_one_eq_mod x 1
@[yugo_masks] theorem and_mask_2 (x : Nat) : x &&& 3 = x % 4 :=
  Nat.and_two_pow_sub_one_eq_mod x 2
@[yugo_masks] theorem and_mask_3 (x : Nat) : x &&& 7 = x % 8 :=
  Nat.and_two_pow_sub_one_eq_mod x 3
@[yugo_masks] theorem and_mask_4 (x : Nat) : x &&& 15 = x % 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 4
@[yugo_masks] theorem and_mask_5 (x : Nat) : x &&& 31 = x % 32 :=
  Nat.and_two_pow_sub_one_eq_mod x 5
@[yugo_masks] theorem and_mask_6 (x : Nat) : x &&& 63 = x % 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 6
@[yugo_masks] theorem and_mask_7 (x : Nat) : x &&& 127 = x % 128 :=
  Nat.and_two_pow_sub_one_eq_mod x 7
@[yugo_masks] theorem and_mask_8 (x : Nat) : x &&& 255 = x % 256 :=
  Nat.and_two_pow_sub_one_eq_mod x 8
@[yugo_masks] theorem and_mask_9 (x : Nat) : x &&& 511 = x % 512 :=
  Nat.and_two_pow_sub_one_eq_mod x 9
@[yugo_masks] theorem and_mask_10 (x : Nat) : x &&& 1023 = x % 1024 :=
  Nat.and_two_pow_sub_one_eq_mod x 10
@[yugo_masks] theorem and_mask_11 (x : Nat) : x &&& 2047 = x % 2048 :=
  Nat.and_two_pow_sub_one_eq_mod x 11
@[yugo_masks] theorem and_mask_12 (x : Nat) : x &&& 4095 = x % 4096 :=
  Nat.and_two_pow_sub_one_eq_mod x 12
@[yugo_masks] theorem and_mask_13 (x : Nat) : x &&& 8191 = x % 8192 :=
  Nat.and_two_pow_sub_one_eq_mod x 13
@[yugo_masks] theorem and_mask_14 (x : Nat) : x &&& 16383 = x % 16384 :=
  Nat.and_two_pow_sub_one_eq_mod x 14
@[yugo_masks] theorem and_mask_15 (x : Nat) : x &&& 32767 = x % 32768 :=
  Nat.and_two_pow_sub_one_eq_mod x 15
@[yugo_masks] theorem and_mask_16 (x : Nat) : x &&& 65535 = x % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod x 16
@[yugo_masks] theorem and_mask_17 (x : Nat) : x &&& 131071 = x % 131072 :=
  Nat.and_two_pow_sub_one_eq_mod x 17
@[yugo_masks] theorem and_mask_18 (x : Nat) : x &&& 262143 = x % 262144 :=
  Nat.and_two_pow_sub_one_eq_mod x 18
@[yugo_masks] theorem and_mask_19 (x : Nat) : x &&& 524287 = x % 524288 :=
  Nat.and_two_pow_sub_one_eq_mod x 19
@[yugo_masks] theorem and_mask_20 (x : Nat) : x &&& 1048575 = x % 1048576 :=
  Nat.and_two_pow_sub_one_eq_mod x 20
@[yugo_masks] theorem and_mask_21 (x : Nat) : x &&& 2097151 = x % 2097152 :=
  Nat.and_two_pow_sub_one_eq_mod x 21
@[yugo_masks] theorem and_mask_22 (x : Nat) : x &&& 4194303 = x % 4194304 :=
  Nat.and_two_pow_sub_one_eq_mod x 22
@[yugo_masks] theorem and_mask_23 (x : Nat) : x &&& 8388607 = x % 8388608 :=
  Nat.and_two_pow_sub_one_eq_mod x 23
@[yugo_masks] theorem and_mask_24 (x : Nat) : x &&& 16777215 = x % 16777216 :=
  Nat.and_two_pow_sub_one_eq_mod x 24
@[yugo_masks] theorem and_mask_25 (x : Nat) : x &&& 33554431 = x % 33554432 :=
  Nat.and_two_pow_sub_one_eq_mod x 25
@[yugo_masks] theorem and_mask_26 (x : Nat) : x &&& 67108863 = x % 67108864 :=
  Nat.and_two_pow_sub_one_eq_mod x 26
@[yugo_masks] theorem and_mask_27 (x : Nat) : x &&& 134217727 = x % 134217728 :=
  Nat.and_two_pow_sub_one_eq_mod x 27
@[yugo_masks] theorem and_mask_28 (x : Nat) : x &&& 268435455 = x % 268435456 :=
  Nat.and_two_pow_sub_one_eq_mod x 28
@[yugo_masks] theorem and_mask_29 (x : Nat) : x &&& 536870911 = x % 536870912 :=
  Nat.and_two_pow_sub_one_eq_mod x 29
@[yugo_masks] theorem and_mask_30 (x : Nat) : x &&& 1073741823 = x % 1073741824 :=
  Nat.and_two_pow_sub_one_eq_mod x 30
@[yugo_masks] theorem and_mask_31 (x : Nat) : x &&& 2147483647 = x % 2147483648 :=
  Nat.and_two_pow_sub_one_eq_mod x 31
@[yugo_masks] theorem and_mask_32 (x : Nat) : x &&& 4294967295 = x % 4294967296 :=
  Nat.and_two_pow_sub_one_eq_mod x 32
@[yugo_masks] theorem and_mask_33 (x : Nat) : x &&& 8589934591 = x % 8589934592 :=
  Nat.and_two_pow_sub_one_eq_mod x 33
@[yugo_masks] theorem and_mask_34 (x : Nat) : x &&& 17179869183 = x % 17179869184 :=
  Nat.and_two_pow_sub_one_eq_mod x 34
@[yugo_masks] theorem and_mask_35 (x : Nat) : x &&& 34359738367 = x % 34359738368 :=
  Nat.and_two_pow_sub_one_eq_mod x 35
@[yugo_masks] theorem and_mask_36 (x : Nat) : x &&& 68719476735 = x % 68719476736 :=
  Nat.and_two_pow_sub_one_eq_mod x 36
@[yugo_masks] theorem and_mask_37 (x : Nat) : x &&& 137438953471 = x % 137438953472 :=
  Nat.and_two_pow_sub_one_eq_mod x 37
@[yugo_masks] theorem and_mask_38 (x : Nat) : x &&& 274877906943 = x % 274877906944 :=
  Nat.and_two_pow_sub_one_eq_mod x 38
@[yugo_masks] theorem and_mask_39 (x : Nat) : x &&& 549755813887 = x % 549755813888 :=
  Nat.and_two_pow_sub_one_eq_mod x 39
@[yugo_masks] theorem and_mask_40 (x : Nat) : x &&& 1099511627775 = x % 1099511627776 :=
  Nat.and_two_pow_sub_one_eq_mod x 40
@[yugo_masks] theorem and_mask_41 (x : Nat) : x &&& 2199023255551 = x % 2199023255552 :=
  Nat.and_two_pow_sub_one_eq_mod x 41
@[yugo_masks] theorem and_mask_42 (x : Nat) : x &&& 4398046511103 = x % 4398046511104 :=
  Nat.and_two_pow_sub_one_eq_mod x 42
@[yugo_masks] theorem and_mask_43 (x : Nat) : x &&& 8796093022207 = x % 8796093022208 :=
  Nat.and_two_pow_sub_one_eq_mod x 43
@[yugo_masks] theorem and_mask_44 (x : Nat) : x &&& 17592186044415 = x % 17592186044416 :=
  Nat.and_two_pow_sub_one_eq_mod x 44
@[yugo_masks] theorem and_mask_45 (x : Nat) : x &&& 35184372088831 = x % 35184372088832 :=
  Nat.and_two_pow_sub_one_eq_mod x 45
@[yugo_masks] theorem and_mask_46 (x : Nat) : x &&& 70368744177663 = x % 70368744177664 :=
  Nat.and_two_pow_sub_one_eq_mod x 46
@[yugo_masks] theorem and_mask_47 (x : Nat) : x &&& 140737488355327 = x % 140737488355328 :=
  Nat.and_two_pow_sub_one_eq_mod x 47
@[yugo_masks] theorem and_mask_48 (x : Nat) : x &&& 281474976710655 = x % 281474976710656 :=
  Nat.and_two_pow_sub_one_eq_mod x 48
@[yugo_masks] theorem and_mask_49 (x : Nat) : x &&& 562949953421311 = x % 562949953421312 :=
  Nat.and_two_pow_sub_one_eq_mod x 49
@[yugo_masks] theorem and_mask_50 (x : Nat) : x &&& 1125899906842623 = x % 1125899906842624 :=
  Nat.and_two_pow_sub_one_eq_mod x 50
@[yugo_masks] theorem and_mask_51 (x : Nat) : x &&& 2251799813685247 = x % 2251799813685248 :=
  Nat.and_two_pow_sub_one_eq_mod x 51
@[yugo_masks] theorem and_mask_52 (x : Nat) : x &&& 4503599627370495 = x % 4503599627370496 :=
  Nat.and_two_pow_sub_one_eq_mod x 52
@[yugo_masks] theorem and_mask_53 (x : Nat) : x &&& 9007199254740991 = x % 9007199254740992 :=
  Nat.and_two_pow_sub_one_eq_mod x 53
@[yugo_masks] theorem and_mask_54 (x : Nat) : x &&& 18014398509481983 = x % 18014398509481984 :=
  Nat.and_two_pow_sub_one_eq_mod x 54
@[yugo_masks] theorem and_mask_55 (x : Nat) : x &&& 36028797018963967 = x % 36028797018963968 :=
  Nat.and_two_pow_sub_one_eq_mod x 55
@[yugo_masks] theorem and_mask_56 (x : Nat) : x &&& 72057594037927935 = x % 72057594037927936 :=
  Nat.and_two_pow_sub_one_eq_mod x 56
@[yugo_masks] theorem and_mask_57 (x : Nat) : x &&& 144115188075855871 = x % 144115188075855872 :=
  Nat.and_two_pow_sub_one_eq_mod x 57
@[yugo_masks] theorem and_mask_58 (x : Nat) : x &&& 288230376151711743 = x % 288230376151711744 :=
  Nat.and_two_pow_sub_one_eq_mod x 58
@[yugo_masks] theorem and_mask_59 (x : Nat) : x &&& 576460752303423487 = x % 576460752303423488 :=
  Nat.and_two_pow_sub_one_eq_mod x 59
@[yugo_masks] theorem and_mask_60 (x : Nat) : x &&& 1152921504606846975 = x % 1152921504606846976 :=
  Nat.and_two_pow_sub_one_eq_mod x 60
@[yugo_masks] theorem and_mask_61 (x : Nat) : x &&& 2305843009213693951 = x % 2305843009213693952 :=
  Nat.and_two_pow_sub_one_eq_mod x 61
@[yugo_masks] theorem and_mask_62 (x : Nat) : x &&& 4611686018427387903 = x % 4611686018427387904 :=
  Nat.and_two_pow_sub_one_eq_mod x 62
@[yugo_masks] theorem and_mask_63 (x : Nat) : x &&& 9223372036854775807 = x % 9223372036854775808 :=
  Nat.and_two_pow_sub_one_eq_mod x 63
@[yugo_masks] theorem and_mask_64 (x : Nat) : x &&& 18446744073709551615 = x % 18446744073709551616 :=
  Nat.and_two_pow_sub_one_eq_mod x 64

end Yugo
