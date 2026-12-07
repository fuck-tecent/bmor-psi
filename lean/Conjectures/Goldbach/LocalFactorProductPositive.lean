import Mathlib

theorem Conjectures.Goldbach.LocalFactorProductPositive : (by
    classical
    exact ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ Odd p) →
      0 < (∏ p ∈ S, ((p : ℚ) - 2) * p / ((p : ℚ) - 1) ^ 2) ∧
      0 < (∏ p ∈ S, ((p : ℚ) - 1) * p / ((p : ℚ) - 1) ^ 2)) := by
  intro S hS
  have hp3 : ∀ p ∈ S, (3 : ℚ) ≤ (p : ℚ) := by
    intro p hp
    rcases hS p hp with ⟨hp_prime, hp_odd⟩
    have hge2 : 2 ≤ p := hp_prime.two_le
    have hne2 : p ≠ 2 := by
      intro h2
      subst h2
      exact (by decide : ¬ Odd 2) hp_odd
    have hge3 : (3 : ℕ) ≤ p := by omega
    exact_mod_cast hge3
  refine ⟨Finset.prod_pos ?_, Finset.prod_pos ?_⟩
  · intro p hp
    have h3 : (3 : ℚ) ≤ p := hp3 p hp
    have hnum : (0 : ℚ) < ((p : ℚ) - 2) * p := mul_pos (by linarith) (by linarith)
    have hden : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    exact div_pos hnum hden
  · intro p hp
    have h3 : (3 : ℚ) ≤ p := hp3 p hp
    have hnum : (0 : ℚ) < ((p : ℚ) - 1) * p := mul_pos (by linarith) (by linarith)
    have hden : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    exact div_pos hnum hden
