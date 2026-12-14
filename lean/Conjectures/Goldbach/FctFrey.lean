import Mathlib
theorem Conjectures.Goldbach.FctFrey : (by
  classical
  exact
    ∀ (u v w : ℤ) (k : ℕ), 7 ≤ k → w ≠ 0 → u^2 + v^3 = w^k →
    let E : WeierstrassCurve ℤ := ⟨0,0,0,3*v,2*u⟩
    E.Δ = -1728*w^k ∧ E.Δ ≠ 0) := by
  intro u v w k hk hw h
  have hΔ : (⟨0,0,0,3*v,2*u⟩ : WeierstrassCurve ℤ).Δ = -1728 * w^k := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -1728 * h
  refine ⟨hΔ, ?_⟩
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero k hw)
