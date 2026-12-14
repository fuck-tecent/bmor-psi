import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LogRank.SzMixed : (by
  classical
  exact
    ∀ (m n : ℕ) (s : ℝ) (h c : Fin m → ℝ) (l d : Fin n → ℝ) (w : Fin m → Fin n → ℝ),
    s^2 = 1 → (∀ i, (s-2*h i)^2 = 1) → (∀ j, (s-2*l j)^2 = 1) →
    (∀ i j, (s-2*h i-2*l j+4*w i j)^2 = 1) →
    (∑ i, c i*h i)*(∑ j, d j*l j) + (∑ i, ∑ j, c i*d j*(s*w i j+2*(w i j)^2)) =
    2*(∑ i, c i*h i*(∑ j, d j*w i j)) + 2*(∑ j, d j*l j*(∑ i, c i*w i j))) := by
  intro m n s h c l d w hs hh hl hw
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => 2 * (d j * l j * (c i * w i j)))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have H : h i*l j+s*w i j+2*(w i j)^2 = 2*h i*w i j+2*l j*w i j := by
    linarith only [hs, hh i, hl j, hw i j]
  linear_combination c i * d j * H
