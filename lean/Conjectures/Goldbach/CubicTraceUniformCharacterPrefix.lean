import Mathlib
import Conjectures.Goldbach.CubicTraceUniformCharacterPrefix.Assembly

theorem Conjectures.Goldbach.CubicTraceUniformCharacterPrefix : (by
  classical
  exact
    let t := fun p : ℕ =>
      (((Finset.range p).filter fun x => (x^3+1) % p = (4*x) % p).card : ℂ) - 1
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, [NeZero q] → (q : ℝ) ≤ (Real.log X)^A →
      ∀ χ : DirichletCharacter ℂ q, ∀ y : ℕ, 2 ≤ y → y ≤ X →
      ‖∑ p ∈ (Finset.Icc 2 y).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 229*q),
        t p * χ p * (Real.log p : ℂ)‖ ≤ C * Real.sqrt X * Real.log (229*(q : ℝ)*X)^2) := by
  exact CubicTracePrefix.main_cubic_trace_uniform_character_prefix
