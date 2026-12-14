import Mathlib

theorem Conjectures.Goldbach.PortDirectedRationalExpBounds : (by
  classical
  exact
    ∀ {argument : ℚ} {scale terms : ℕ},
      0 ≤ argument → argument ≤ (scale : ℚ) → 0 < scale → 0 < terms →
      let reduced := argument / scale
      let series := ∑ k ∈ Finset.range terms, reduced ^ k / k.factorial
      let interval : ℚ × ℚ :=
        (series ^ scale, (series + reduced ^ terms * (terms + 1) / ((terms.factorial : ℚ) * terms)) ^ scale)
      (interval.1 : ℝ) ≤ Real.exp (argument : ℝ) ∧ Real.exp (argument : ℝ) ≤ (interval.2 : ℝ)) := by
  intro argument scale terms hnn hbound hscale hterms
  dsimp only
  push_cast [Rat.cast_sum]
  have scaleReal : (0 : ℝ) < scale := Nat.cast_pos.mpr hscale
  have reducedNonnegative : 0 ≤ (argument : ℝ) / scale := div_nonneg (by exact_mod_cast hnn) scaleReal.le
  have reducedBound : (argument : ℝ) / scale ≤ 1 := (div_le_one scaleReal).2 (by exact_mod_cast hbound)
  have powerIdentity : Real.exp (argument : ℝ) = (Real.exp ((argument : ℝ) / scale)) ^ scale := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ scaleReal.ne']
  rw [powerIdentity]
  have seriesLower := Real.sum_le_exp_of_nonneg reducedNonnegative terms
  have seriesUpper := Real.exp_bound' reducedNonnegative reducedBound hterms
  constructor
  · exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) seriesLower scale
  · exact pow_le_pow_left₀ (Real.exp_pos _).le seriesUpper scale
