import Mathlib
import Main
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907

theorem Conjectures.Goldbach.Lichtman2023BinaryGoldbachUpperBound3Part3907 : (letI := Classical.propDecidable;
∃ A₀ : ℕ, 6 ≤ A₀ ∧
  ∀ a : ℕ, A₀ ≤ a → a % 2 = 0 →
    ∀ P : ℕ, 3 ≤ P →
      (((Finset.Icc 2 (a - 2)).filter
        (fun p : ℕ => p.Prime ∧ (a - p).Prime)).card : ℝ) ≤
        ((33907 : ℝ) / 10000) * 2 *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => p.Prime),
            (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 a).filter (fun p : ℕ => p.Prime ∧ (p ∣ a)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (a : ℝ) / ((Real.log (a : ℝ)) ^ 2)) := by
  exact WuChen.finish_all (WuChen.count_bound LFunction_eq_zero_re WuChen.Flow.account_bound)
