import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset

theorem Conjectures.EhMomentFrontier.EhCloseEnergy : (by
  classical
  exact ∀ (S : Finset ℕ) (H : ℕ) (z : ℕ → ℝ),
      let close := fun (H i j : ℕ) => i ≤ j+H ∧ j ≤ i+H
      let distant := fun (S : Finset ℕ) (H : ℕ) (z : ℕ → ℝ) =>
        ∑ i ∈ S, ∑ j ∈ S, if close H i j then 0 else z i*z j
      (∑ i ∈ S, z i)^2 ≤ distant S H z +
        (2*(H:ℝ)+1)*∑ i ∈ S, z i^2) := by
  classical
  intro S H z close distant
  let near := fun i j : ℕ => if close H i j then z i ^ 2 else 0
  have mass : (∑ i ∈ S, ∑ j ∈ S, near i j) ≤
      (2*(H:ℝ)+1)*∑ i ∈ S, z i^2 := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i _
    have hb : (S.filter (close H i)).card ≤ 2*H+1 := by
      have hsub : S.filter (close H i) ⊆ Icc (i-H) (i+H) := by
        intro j hj
        obtain ⟨ha, hb⟩ := (mem_filter.mp hj).2
        exact mem_Icc.mpr ⟨by omega, hb⟩
      refine (card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
    unfold near
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _)
  have hs : (∑ i ∈ S, ∑ j ∈ S, near j i) = ∑ i ∈ S, ∑ j ∈ S, near i j := sum_comm
  have ht : 2 * (∑ i ∈ S, z i)^2 ≤ 2 * distant S H z +
      (∑ i ∈ S, ∑ j ∈ S, near i j) + (∑ i ∈ S, ∑ j ∈ S, near j i) := by
    unfold distant
    rw [sq, sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hswap : close H j i ↔ close H i j := and_comm
    by_cases h : close H i j
    · simp only [near, hswap, h, ite_true]
      nlinarith [sq_nonneg (z i - z j)]
    · simp [near, hswap, h]
  rw [hs] at ht
  linarith
