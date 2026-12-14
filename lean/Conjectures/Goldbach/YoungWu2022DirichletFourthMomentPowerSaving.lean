import Mathlib
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part060CrossSliceWindow

theorem Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving : (letI := Classical.propDecidable;
∃ (a₃ a₂ a₁ a₀ : ℝ),
  ∀ ε : ℝ, 0 < ε →
    ∃ C_fm : ℝ, 0 < C_fm ∧
      ∀ (p g : ℕ) (dlog : ℕ → ℕ),
        3 ≤ p → p.Prime →
        g ∈ Finset.Icc 1 (p - 1) →
        (∀ d ∈ Finset.Icc 1 (p - 2), (g ^ d) % p ≠ 1) →
        (∀ n : ℕ, ¬(p ∣ n) →
          dlog n < p - 1 ∧ ((g ^ (dlog n)) % p = n % p)) →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |((1 / (((p - 2 : ℕ) : ℝ))) *
              (∑ r ∈ Finset.Icc 1 (p - 2),
                (‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬(p ∣ n)),
                    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                      ((((r * dlog n : ℕ) : ℂ)) / (((p - 1 : ℕ) : ℂ)))) *
                    ((((n : ℝ) ^ (-((1 : ℝ) / 2))) : ℝ) : ℂ)‖ ^ 4))) -
           ((1 / (2 * (Real.pi ^ 2))) * ((Real.log (p : ℝ)) ^ 4) +
            a₃ * ((Real.log (p : ℝ)) ^ 3) +
            a₂ * ((Real.log (p : ℝ)) ^ 2) +
            a₁ * Real.log (p : ℝ) + a₀)| ≤
            C_fm * ((p : ℝ) ^ (-((1 : ℝ) / 14) + ε))) := by
  exact YoungWu.young_wu_fourth_moment
