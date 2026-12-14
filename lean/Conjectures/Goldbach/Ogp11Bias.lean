import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Ogp11Bias : (by
  classical
  exact
    ∀ (P C : Finset ℕ) (w f : ℕ → ℝ) (δ : ℝ), Disjoint P C → (∀ n ∈ P, f n = -1) →
    let W := fun S : Finset ℕ => ∑ n ∈ S, w n
    0 < W C → (1-δ)*W (P ∪ C) ≤ (∑ n ∈ P ∪ C, w n * (1+f n)) →
    (W P-δ*W (P ∪ C))/W C ≤ (∑ n ∈ C, w n*f n)/W C) := by
  intro P C w f δ h hneg
  dsimp only
  intro hC hsum
  apply div_le_div_of_nonneg_right _ hC.le
  have hzero : (∑ n ∈ P, w n * (1 + f n)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [hneg n hn]
  rw [Finset.sum_union h, Finset.sum_union h, hzero, zero_add] at hsum
  simp only [mul_add, mul_one, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_union h]
  linarith
