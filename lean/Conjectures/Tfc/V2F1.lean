import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.V2F1 : (by
    classical
    exact
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (b : HilbertBasis ℕ ℝ H) (T : H →L[ℝ] H),
        (∀ (x : H) (k : ℕ), b.repr (T x) k =
          if k < 5 then 0 else b.repr x k / ((k:ℝ)+1)) →
        ‖T‖ = 1/6 ∧ ‖T (b 5)‖ = 1/6) := by
  intro H _ _ _ b T hT
  have hb5_norm : ‖b 5‖ = 1 := b.orthonormal.1 5
  have hTb5_eq : T (b 5) = ((1 : ℝ) / 6) • b 5 := by
    apply b.repr.injective
    ext k
    rw [hT (b 5) k, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = 5
    · subst hk
      norm_num
      ring
    · have h0 : b.repr (b 5) k = 0 := by
        rw [b.repr_apply_apply]
        exact b.orthonormal.2 hk
      rw [h0]
      split_ifs <;> ring
  have hTb5_norm : ‖T (b 5)‖ = 1 / 6 := by
    rw [hTb5_eq, norm_smul, hb5_norm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    ring
  refine ⟨?_, hTb5_norm⟩
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) (fun x => ?_)
    have hsum_Tx : HasSum (fun k : ℕ => ‖b.repr (T x) k‖ ^ 2) (‖T x‖ ^ 2) := by
      have hs := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr (T x))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at hs
      exact hs
    have hsum_x : HasSum (fun k : ℕ => ‖b.repr x k‖ ^ 2) (‖x‖ ^ 2) := by
      have hs := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr x)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at hs
      exact hs
    have hsum_scaled : HasSum (fun k : ℕ => ((1 : ℝ) / 6) ^ 2 * ‖b.repr x k‖ ^ 2) (((1 : ℝ) / 6) ^ 2 * ‖x‖ ^ 2) :=
      hsum_x.mul_left _
    have hle_sq : ‖T x‖ ^ 2 ≤ ((1 : ℝ) / 6) ^ 2 * ‖x‖ ^ 2 := by
      refine hasSum_le (fun k => ?_) hsum_Tx hsum_scaled
      rw [hT x k]
      split_ifs with hk
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · rw [norm_div, div_pow]
        have hkn : ‖(k : ℝ) + 1‖ = (k : ℝ) + 1 := by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [hkn]
        have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
        have hden : (36 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        have hinv : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / 36 :=
          one_div_le_one_div_of_le (by norm_num) hden
        have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖b.repr x k‖)
        linarith [show ‖b.repr x k‖ ^ 2 / ((k : ℝ) + 1) ^ 2 = 1 / ((k : ℝ) + 1) ^ 2 * ‖b.repr x k‖ ^ 2 by ring,
                  show ((1 : ℝ) / 6) ^ 2 * ‖b.repr x k‖ ^ 2 = 1 / 36 * ‖b.repr x k‖ ^ 2 by ring]
    have hle_sq' : ‖T x‖ ^ 2 ≤ ((1 : ℝ) / 6 * ‖x‖) ^ 2 := by
      linarith [show ((1 : ℝ) / 6 * ‖x‖) ^ 2 = ((1 : ℝ) / 6) ^ 2 * ‖x‖ ^ 2 by ring]
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  · have hle := T.le_opNorm (b 5)
    rw [hTb5_norm, hb5_norm, mul_one] at hle
    exact hle
