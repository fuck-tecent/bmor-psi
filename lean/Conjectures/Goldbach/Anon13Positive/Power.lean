import Mathlib
namespace APos
open Height NumberField
def PowerEstimate : Prop :=
  ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧
  ∀ (m D : ℕ) (hm : 0 < m) (_hD : 1 ≤ D) (K : Type) [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ), Module.finrank ℚ K ≤ D →
    Real.log |(discr K : ℝ)| ≤ D →
    ∀ a z : Fin m → K, (∀ i, a i ≠ 0 ∧ z i ≠ 0 ∧ logHeight₁ (a i) ≤ D ∧ logHeight₁ (z i) ≤ D) →
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → z i ^ q ≠ z j ^ q) →
    ∀ n : ℕ, bound (m,D) < n →
    ‖σ (a ⟨0,hm⟩) * σ (z ⟨0,hm⟩)^n‖ * Real.exp (-(n : ℝ) / D) <
      ‖∑ i, σ (a i) * σ (z i)^n‖
end APos
