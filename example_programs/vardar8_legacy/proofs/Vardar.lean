import YugoGoals.Vardar

/-! Shift-and-add multiplication: after `n` steps the partial product plus the shifted
remainder is the full product, and the remainder times `2^n` is at most `b`. Proved by
induction on `n` from the specification equations the statement provides as hypotheses. -/

set_option linter.deprecated false in
theorem vardar8.shift_add : YugoGoals.vardar8.shift_add := by
  intro pp pow2 shr bit pp_eq pow2_eq shr_eq bit_eq a b n ⟨hb, hn⟩
  -- shr c (k+1) = (shr c k).tdiv 2, by induction on k generalizing c.
  have halving : ∀ (k : Nat) (c : Int), shr c ((k : Int) + 1) = (shr c k).tdiv 2 := by
    intro k
    induction k with
    | zero =>
      intro c
      have e1 := shr_eq c 1
      have e0 := shr_eq c 0
      have e0' := shr_eq (c.tdiv 2) 0
      simp only [show ¬ ((1 : Int) ≤ 0) by decide, show (1 : Int) - 1 = 0 by decide,
        show ((0 : Int) ≤ 0) by decide, ite_true, ite_false] at e1 e0 e0'
      show shr c 1 = (shr c 0).tdiv 2
      rw [e1, e0', e0]
    | succ k ih =>
      intro c
      have e1 := shr_eq c ((k : Int) + 1 + 1)
      have e2 := shr_eq c ((k : Int) + 1)
      rw [if_neg (by omega), show (k : Int) + 1 + 1 - 1 = (k : Int) + 1 by omega] at e1
      rw [if_neg (by omega), show (k : Int) + 1 - 1 = (k : Int) by omega] at e2
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, e1, e2, ih (c.tdiv 2)]
  have pow2_pos : ∀ k : Nat, 0 < pow2 k := by
    intro k
    induction k with
    | zero =>
      have e := pow2_eq 0
      simp only [show ((0 : Int) ≤ 0) by decide, ite_true] at e
      show 0 < pow2 0
      omega
    | succ k ih =>
      have e := pow2_eq ((k : Int) + 1)
      rw [if_neg (by omega), show (k : Int) + 1 - 1 = (k : Int) by omega] at e
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, e]
      omega
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k := ⟨n.toNat, by omega⟩
  clear hn
  induction k with
  | zero =>
    have e1 := pp_eq a b 0
    have e2 := pow2_eq 0
    have e3 := shr_eq b 0
    simp only [show ((0 : Int) ≤ 0) by decide, ite_true] at e1 e2 e3
    show pp a b 0 + a * pow2 0 * shr b 0 = a * b ∧ 0 ≤ shr b 0 ∧ shr b 0 * pow2 0 ≤ b
    rw [e1, e2, e3]
    grind
  | succ k ih =>
    obtain ⟨ih_sum, ih_nonneg, ih_bound⟩ := ih
    have step_pp := pp_eq a b ((k : Int) + 1)
    have step_pow := pow2_eq ((k : Int) + 1)
    rw [if_neg (by omega), show (k : Int) + 1 - 1 = (k : Int) by omega] at step_pp step_pow
    have hs := halving k b
    have hdiv := Int.tmod_add_tdiv_mul (shr b k) 2
    have hmod : 0 ≤ (shr b k).tmod 2 := Int.tmod_nonneg 2 ih_nonneg
    have hpos := pow2_pos k
    have hbit := bit_eq b k
    rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, step_pp, step_pow, hs, hbit]
    refine ⟨by grind, Int.tdiv_nonneg ih_nonneg (by decide), ?_⟩
    have half : (shr b k).tdiv 2 * 2 ≤ shr b k := by omega
    have scaled := Int.mul_le_mul_of_nonneg_right half (Int.le_of_lt hpos)
    rw [show (shr b k).tdiv 2 * (2 * pow2 k) = (shr b k).tdiv 2 * 2 * pow2 k by
      rw [Int.mul_assoc]]
    omega
