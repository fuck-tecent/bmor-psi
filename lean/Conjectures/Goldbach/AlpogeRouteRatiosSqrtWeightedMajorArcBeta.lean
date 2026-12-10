import Mathlib

open Set Finset MeasureTheory

namespace SqrtMeanSquareReduction
noncomputable section

private theorem gamma_three_halves :
    Complex.Gamma (3/2 : ℂ) = (1/2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
  rw [show (3/2 : ℂ) = 1/2+1 by norm_num,
    Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq]
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]

private theorem beta_three_halves :
    Complex.betaIntegral (3/2 : ℂ) (3/2 : ℂ) = (Real.pi/8 : ℝ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    gamma_three_halves]
  have hGamma : Complex.Gamma ((3/2 : ℂ)+(3/2 : ℂ)) = 2 := by
    convert Complex.Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  rw [hGamma, Complex.ofReal_div]
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  calc
    _ = (((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2) / 8 := by ring
    _ = _ := by rw [hsq]; norm_num

theorem continuous_weight (N : ℝ) (hN : 0 < N) :
    (∫ x in 0..N, Real.sqrt (x * (N-x))) = Real.pi * N^2 / 8 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h : (∫ x in 0..N, (x : ℂ) ^ (3/2 - 1 : ℂ) *
      ((N : ℂ) - x) ^ (3/2 - 1 : ℂ)) = (N : ℂ)^2 * (Real.pi/8 : ℝ) := by
    rw [Complex.betaIntegral_scaled (3/2) (3/2) hN, beta_three_halves]
    rw [show (3/2 + 3/2 - 1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  calc
    _ = (∫ x in 0..N, (x : ℂ) ^ (3/2 - 1 : ℂ) *
          ((N : ℂ) - x) ^ (3/2 - 1 : ℂ)) := by
      refine intervalIntegral.integral_congr ?_
      intro x hx
      have hx' : x ∈ Icc 0 N := by
        rw [uIcc_of_le hN.le] at hx
        exact hx
      change ((Real.sqrt (x * (N-x)) : ℝ) : ℂ) =
        (x : ℂ) ^ (3/2 - 1 : ℂ) * ((N : ℂ) - (x : ℂ)) ^ (3/2 - 1 : ℂ)
      rw [show (3/2-1 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx'.1,
        ← Complex.ofReal_cpow (sub_nonneg.mpr hx'.2), ← Complex.ofReal_mul,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hx'.1]
    _ = _ := by rw [h]; push_cast; ring

end
end SqrtMeanSquareReduction

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcBeta : (by
  classical
  exact
    ∀ y : ℝ, 0 ≤ y →
      (∫ u : ℝ in (0 : ℝ)..y, Real.sqrt (u*(y-u))) = Real.pi*y^2/8) := by
  intro y hy
  rcases hy.eq_or_lt with h | h
  · subst y
    simp
  · exact SqrtMeanSquareReduction.continuous_weight y h
