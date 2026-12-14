import Main
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.Endpoint
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.SmoothScale
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortFinal

theorem Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay : (by
  classical
  exact ∃ A ζ : ℝ, 2 ≤ A ∧ 0 < ζ ∧
    ∀ (θ : ℝ) (h : ℕ), 0 < θ → θ < 1 → 0 < h →
      ∃ C N₀ : ℝ, 0 < C ∧ 2 ≤ N₀ ∧
        ∀ (N Y T : ℝ) (u v : Bool), N₀ ≤ N → N ≤ Y →
          Y ≤ N * (Real.log N) ^ (1 / A) →
          N ^ (11 / 10 : ℝ) ≤ |T| → |T| ≤ N ^ (3 : ℕ) →
            let s : Bool → ℕ → ℂ := fun b n =>
              if b then
                if n ∈ Nat.smoothNumbers (⌊N ^ θ⌋₊ + 1) then 1 else 0
              else 1
            ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
              s u n * s v (n + h) *
                Complex.exp (((T * Real.log (((n+h : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)‖
              ≤ C * Y / ((Real.log N) ^ (1 / A)) ^ ζ) := by
  exact GranTwist.from_estimates
    DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge.smooth_fixed_scale
    (GranTwist.short_sum LFunction_eq_zero_re)
