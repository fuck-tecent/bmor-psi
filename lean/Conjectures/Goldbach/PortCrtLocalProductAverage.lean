import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.PortCrtLocalProductAverage : (by
  classical
  exact
    ∀ (ι X : Type) [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
        (E : ι → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
        (Φ : X → ∀ i, E i × E i) (c : ℕ),
      (∀ y, Fintype.card {x : X // Φ x = y} = c) →
      ∀ (g : ∀ i, E i × E i → ℝ) (bnd : ι → ℝ),
        (∀ i, 0 ≤ bnd i) → (∀ i p, 0 ≤ g i p) →
        (∀ i, (∑ p : E i × E i, g i p) / (Fintype.card (E i) : ℝ)^2 ≤ bnd i) →
        (∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ) ≤ ∏ i, bnd i) := by
  intro ι X _ _ _ _ E _ _ Φ c hf g bnd hb hg hlocal
  have fiber (f : (∀ i, E i × E i) → ℝ) :
      (∑ x, f (Φ x)) = (c : ℝ) * ∑ y, f y := by
    rw [← Fintype.sum_fiberwise' Φ f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by
      rw [Finset.sum_const, Finset.card_univ, hf, nsmul_eq_mul]
  have hcard : (Fintype.card X : ℝ) =
      (c : ℝ) * ∏ i, (Fintype.card (E i) : ℝ) ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_pi, Fintype.card_prod, Nat.cast_prod, Nat.cast_mul, pow_two]
      using fiber (fun _ => 1)
  rw [fiber (fun y => ∏ i, g i (y i)), hcard]
  by_cases hc : (c : ℝ) = 0
  · rw [hc, zero_mul, zero_div]
    exact Finset.prod_nonneg fun i _ => hb i
  rw [mul_div_mul_left _ _ hc, ← Fintype.prod_sum g, ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod₀
    (fun i _ => div_nonneg (Finset.sum_nonneg fun p _ => hg i p) (sq_nonneg _))
    (fun i _ => hlocal i)
