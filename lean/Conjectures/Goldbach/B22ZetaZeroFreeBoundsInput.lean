import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.ZeroFreeRegion

theorem Conjectures.Goldbach.B22ZetaZeroFreeBoundsInput : (∃ c C : ℝ, 0 < c ∧ c < 1 / 4 ∧ 0 < C ∧
      ∀ ⦃σ t : ℝ⦄, 1 - c / Real.log (|t| + 2) ≤ σ →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
        ((σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 →
          ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
            riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) +
            1 / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)‖ ≤ C * (Real.log (|t| + 2)) ^ 2) ∧
        (1 ≤ |t| →
          ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
            riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (Real.log (|t| + 2)) ^ 2) ∧
        ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C * (Real.log (|t| + 2)) ^ 2) := by
  exact LixiangAnalyticNumberTheory.RiemannZeta.riemannZeta_zero_free_region_with_bounds
