import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Matching
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Interval

theorem Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount : (by
  classical
  exact ∃ δ : ℝ, 0 < δ ∧
    ∀ (α ε : ℝ), 0 < α → 0 < ε →
      ∃ b x₀ : ℝ, 0 < b ∧ 2 ≤ x₀ ∧
        ∀ (x c : ℝ), x₀ ≤ x → (Real.log x) ^ (-δ) ≤ c → c ≤ 1 →
          b * c * Real.sqrt x / (Real.log x) ^ (Real.log 2 + ε) ≤
            (((Finset.Icc (⌊x⌋₊ + 1) (⌊x + c * Real.sqrt x⌋₊)).filter
              (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊x ^ α⌋₊ + 1))).card : ℝ)) := by
  exact Slim.from_matching Slim.matching
