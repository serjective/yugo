import Goals
namespace Danube
set_option maxRecDepth 16384
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

private theorem be16_runs (high low : BitVec 8) :
    y_danube_2ebe16_exec_runs high low (high.setWidth 16 * 256#16 + low.setWidth 16) := by
  have hh := high.isLt
  have hl := low.isLt
  have hh16 : (high.toNat : Int) < 65536 := by omega
  have hl16 : (low.toNat : Int) < 65536 := by omega
  have hp : 0 ≤ (high.toNat : Int) * 256 ∧ (high.toNat : Int) * 256 < 65536 := by omega
  have hs : 0 ≤ (high.toNat : Int) * 256 + low.toNat ∧
      (high.toNat : Int) * 256 + low.toNat < 65536 := by omega
  rw [y_danube_2ebe16_exec_runs_eq]
  simp (disch := omega) [hh16, hl16, hp, hs, BitVec.toNat_setWidth, BitVec.toNat_mul,
    BitVec.toNat_add, YugoExec.bind, YugoExec.lift, Yugo.convert, Yugo.value, Yugo.fits, Yugo.mul,
    Yugo.add, Yugo.checked, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.ofInt_ofNat,
    Int.natCast_mul, Int.natCast_add, Nat.mod_eq_of_lt, Int.emod_eq_of_lt]
private theorem be16_value (high low : BitVec 8) :
    (high.setWidth 16 * 256#16 + low.setWidth 16).toNat = high.toNat * 256 + low.toNat := by
  have hh := high.isLt
  have hl := low.isLt
  simp (disch := omega) [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt]

theorem decode_refines : DecodeRefines := by
  intro magic flags high low available
  by_cases ht : available.toNat < 4
  · refine ⟨.c0, ?_, by simp [abs, Spec.decode, ht]⟩
    simp [y_danube_2edecode_exec_runs_eq, Yugo.value,
      show (available.toNat : Int) < 4 by omega]
  · have ht' : ¬ (available.toNat : Int) < 4 := by omega
    by_cases hm : magic.toNat = 67
    · have hm' : (magic.toNat : Int) = 67 := by omega
      by_cases hf : 1 < flags.toNat
      · refine ⟨.c2, ?_, by simp [abs, Spec.decode, ht, hm, hf]⟩
        simp [y_danube_2edecode_exec_runs_eq, Yugo.value, YugoExec.get, YugoExec.bind,
          ht', hm', show (1 : Int) < flags.toNat by omega]
      · have hf' : (flags.toNat : Int) ≤ 1 := by omega
        have hb : ((flags.toNat : Int) == 1) = (flags.toNat == 1) := by
          by_cases h : flags.toNat = 1
          · simp [h]
          · have h' : (flags.toNat : Int) ≠ 1 := by omega
            simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
        let length := high.setWidth 16 * 256#16 + low.setWidth 16
        refine ⟨.c3 (.mk length (flags.toNat == 1)), ?_, ?_⟩
        · simpa [y_danube_2edecode_exec_runs_eq, Yugo.value, YugoExec.get, YugoExec.bind,
            ht', hm', hf', hb, length] using be16_runs high low
        · simp only [Spec.decode, ht, hm, hf, ↓reduceIte, ne_eq, not_true_eq_false]
          change Spec.Decoded.ok length.toNat (flags.toNat == 1) = _
          rw [be16_value]
    · have hm' : (magic.toNat : Int) ≠ 67 := by omega
      refine ⟨.c1, ?_, by simp [abs, Spec.decode, ht, hm]⟩
      simp [y_danube_2edecode_exec_runs_eq, Yugo.value, YugoExec.get, YugoExec.bind, ht', hm']
end Danube
