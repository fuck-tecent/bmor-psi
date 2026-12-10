import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cyclic product estimate used in Lemma 2.4 of Ford's dyadic divisor paper. -/

namespace Conjectures.Goldbach.Ford

open Finset

private noncomputable def initialProduct (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, x i

/-- Sum of the first through the r-th consecutive products, starting at index j. -/
noncomputable def cyclicProductSum (x : ℕ → ℝ) (r j : ℕ) : ℝ :=
  ∑ h ∈ range r, ∏ i ∈ range (h+1), x (j+i)

private theorem initialProduct_pos {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) (n : ℕ) :
    0 < initialProduct x n := prod_pos (fun i _ => hx i)

private theorem weighted_cyclicProductSum (x : ℕ → ℝ) (r j : ℕ) :
    initialProduct x j * cyclicProductSum x r j =
      ∑ h ∈ range r, initialProduct x (j + 1 + h) := by
  unfold initialProduct cyclicProductSum
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [show j + 1 + h = j + (h + 1) by omega]
  exact (prod_range_add x j (h+1)).symm

private theorem cyclic_mass_bounds {x : ℕ → ℝ} {r : ℕ} (hx : ∀ i, 0 < x i)
    (hp : ∀ i, x (r+i) = x i) {j : ℕ} (hj : j < r) :
    let X := initialProduct x r
    let S := ∑ i ∈ range r, initialProduct x i
    min 1 X * S ≤ initialProduct x j * cyclicProductSum x r j ∧
      initialProduct x j * cyclicProductSum x r j ≤ max 1 X * S := by
  dsimp only
  rw [weighted_cyclicProductSum]
  let head := ∑ i ∈ range (j+1), initialProduct x i
  let tail := ∑ i ∈ range (r-(j+1)), initialProduct x (j+1+i)
  have hhead : 0 ≤ head := sum_nonneg (fun i _ => (initialProduct_pos hx i).le)
  have htail : 0 ≤ tail := sum_nonneg (fun i _ => (initialProduct_pos hx _).le)
  have hsum : ∑ i ∈ range r, initialProduct x i = head + tail := by
    unfold head tail
    rw [← sum_range_add, show j+1+(r-(j+1)) = r by omega]
  have hperiod (i : ℕ) : initialProduct x (r+i) = initialProduct x r * initialProduct x i := by
    simp only [initialProduct, prod_range_add, hp]
  have hrot : ∑ h ∈ range r, initialProduct x (j+1+h) = tail + initialProduct x r * head := by
    conv_lhs => rw [show r = (r-(j+1))+(j+1) by omega, sum_range_add]
    unfold tail head
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show j+1+(r-(j+1)+i) = r+i by omega, hperiod]
  rw [hrot, hsum, mul_add, mul_add]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (initialProduct x r)) htail,
      mul_le_mul_of_nonneg_right (min_le_right 1 (initialProduct x r)) hhead]
  · linarith only [mul_le_mul_of_nonneg_right (le_max_left 1 (initialProduct x r)) htail,
      mul_le_mul_of_nonneg_right (le_max_right 1 (initialProduct x r)) hhead]

theorem cyclic_reciprocal_bounds {x : ℕ → ℝ} {r : ℕ} (hr : 0 < r)
    (hx : ∀ i, 0 < x i) (hp : ∀ i, x (r+i) = x i) :
    let X := ∏ i ∈ range r, x i
    1 / max 1 X ≤ ∑ j ∈ range r, 1 / cyclicProductSum x r j ∧
      (∑ j ∈ range r, 1 / cyclicProductSum x r j) ≤ 1 / min 1 X := by
  let X := initialProduct x r
  let S := ∑ i ∈ range r, initialProduct x i
  have hX : 0 < X := initialProduct_pos hx _
  have hS : 0 < S := sum_pos (fun i _ => initialProduct_pos hx i) ⟨0, mem_range.mpr hr⟩
  have hmax : 0 < max 1 X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmin : 0 < min 1 X := lt_min zero_lt_one hX
  have hlocal (j : ℕ) (hj : j ∈ range r) :
      initialProduct x j / (max 1 X * S) ≤ 1 / cyclicProductSum x r j ∧
      1 / cyclicProductSum x r j ≤ initialProduct x j / (min 1 X * S) := by
    have hrot := cyclic_mass_bounds hx hp (mem_range.mp hj)
    have hz : 0 < cyclicProductSum x r j := sum_pos
      (fun i _ => prod_pos (fun k _ => hx _)) ⟨0, mem_range.mpr hr⟩
    constructor
    · exact (div_le_div_iff₀ (mul_pos hmax hS) hz).mpr (by simpa [X, S] using hrot.2)
    · exact (div_le_div_iff₀ hz (mul_pos hmin hS)).mpr (by simpa [X, S] using hrot.1)
  have hnorm (m : ℝ) (hm : 0 < m) :
      (∑ j ∈ range r, initialProduct x j / (m*S)) = 1/m := by
    rw [← sum_div]
    change S / (m*S) = 1/m
    field_simp
  constructor
  · exact (hnorm _ hmax).symm.le.trans (sum_le_sum (fun j hj => (hlocal j hj).1))
  · exact (sum_le_sum (fun j hj => (hlocal j hj).2)).trans (hnorm _ hmin).le

end Conjectures.Goldbach.Ford
