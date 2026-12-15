import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

theorem Conjectures.TriangleLogSaving.A01b : (∀ S : ℕ → ℝ,
let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
let L := fun n h : ℕ => A n h - A n (2*h)
∀ n h : ℕ, 0 < h → 2*h ≤ n →
  2 * (h : ℝ) * L n h = ∑ s ∈ Finset.range h, (S (n-s) - S (n-h-s))) := by
  intro S
  dsimp only
  intro n h hh hn
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have hsplit := Finset.sum_range_add (fun j => S (n-j)) h h
  have hsub : (∑ j ∈ Finset.range h, S (n-(h+j))) =
      ∑ j ∈ Finset.range h, S (n-h-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    omega
  rw [← two_mul, hsub] at hsplit
  rw [hsplit, Finset.sum_sub_distrib]
  push_cast
  field_simp [hhR] <;> ring
