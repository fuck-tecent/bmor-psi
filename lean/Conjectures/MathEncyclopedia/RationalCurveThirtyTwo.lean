import Conjectures.MathEncyclopedia.RationalCurveThirtyTwo.Part2

open Module (finrank)
open WeierstrassCurve

theorem Conjectures.MathEncyclopedia.RationalCurveThirtyTwo : (by
  classical
  exact
    let good := fun E : ℤ × ℤ => (∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ E.1 ∧ (p ^ 6 : ℤ) ∣ E.2)) ∧ 4 * E.1 ^ 3 + 27 * E.2 ^ 2 ≠ 0
    let rank := fun E : ℤ × ℤ => Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.1, a₆ := E.2} : WeierstrassCurve.Affine ℚ))
    ∃ E : ℤ × ℤ, good E ∧ 32 ≤ rank E ) := by
  refine ⟨(EC32Proof.E32.A, EC32Proof.E32.B), ?_, ?_⟩
  · exact ⟨EC32Proof.E32.reduced, EC32Proof.E32.Δ_ne_zero⟩
  · change 32 ≤ EC32Proof.E32.rank
    exact EC32Proof.rank_E32_ge_32
