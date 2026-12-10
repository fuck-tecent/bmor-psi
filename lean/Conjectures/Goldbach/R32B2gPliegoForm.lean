import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Final
import Conjectures.Goldbach.R32B2gPliegoForm.Glue

theorem Conjectures.Goldbach.R32B2gPliegoForm : (by
    classical
    exact ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (g : ℕ), 1 < g → (1 : ℝ) / ε < (g : ℝ) →
      ∃ (A : Set ℕ) (c : ℝ) (N X : ℕ), 0 < c ∧
        (∀ m : ℕ, ((Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun x : ℕ × ℕ =>
            x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = m)).card ≤ g) ∧
        (∀ n : ℕ, N ≤ n → ∃ a₁ a₂ a₃ : ℕ, a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧
            n = a₁ + a₂ + a₃ ∧ (a₃ : ℝ) ≤ (n : ℝ) ^ ε) ∧
        (∀ x : ℕ, X ≤ x → 1 ≤ x →
            c * (x : ℝ) ^ ((g : ℝ) / (2 * (g : ℝ) + 1)) ≤
            (((Finset.Icc 1 x).filter (fun y : ℕ => y ∈ A)).card : ℝ))) := by
  exact PliegoFinal.pliego_of_bounds PliegoGlue.hL_of PliegoGlue.hM_of
