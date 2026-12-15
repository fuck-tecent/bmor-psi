import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.TriangleLogSaving.R05a : (∀ (K : ℕ) (e r : Fin K → ℝ) (κ ν y : ℝ), 0 < K → 0 < κ → 0 < ν → 0 < y →
 (∀ j, e j ≤ κ^2 * ν^2 * (r j)^2) → y * K * ν ≤ ∑ j, e j →
 y * K * ν / 2 ≤ ∑ j : Fin K, if y/(2*κ^2*ν) ≤ (r j)^2 then e j else 0) := by
  intro K e r κ ν y _ hk hn hy he hs
  have hp : 0 < 2 * κ^2 * ν := by positivity
  have h : (∑ j, e j) ≤ ∑ j : Fin K,
      ((if y/(2*κ^2*ν) ≤ (r j)^2 then e j else 0) + y * ν / 2) := by
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hj
      have ht := (lt_div_iff₀ hp).mp (lt_of_not_ge hj)
      linarith only [he j, mul_lt_mul_of_pos_right ht hn]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [hs, h]
