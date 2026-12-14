import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/WeightedSieveDualsAndRoughChowla.lean#L91-L124
-/

namespace SieveParity.WeightedSieveDualsAndRoughChowla
open ArithmeticFunction
open scoped BigOperators

theorem rough_u0_exact_liouville_bridge_le4 {α : Type*} (s : Finset α)
    (w : α → ℝ) (Ω : α → ℕ) (hΩ : ∀ x ∈ s, 1 ≤ Ω x ∧ Ω x ≤ 4) :
    2 * (∑ x ∈ s, if Ω x = 1 then w x else 0) + 2 * (∑ x ∈ s, if Ω x = 3 then w x else 0) =
      (∑ x ∈ s, w x) - (∑ x ∈ s, (-1 : ℝ) ^ (Ω x) * w x) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h4⟩ := hΩ x hx; interval_cases h : Ω x <;> norm_num <;> ring

theorem rough_u0_exact_liouville_bridge_le2 {α : Type*} (s : Finset α)
    (w : α → ℝ) (Ω : α → ℕ) (hΩ : ∀ x ∈ s, 1 ≤ Ω x ∧ Ω x ≤ 2) :
    2 * (∑ x ∈ s, if Ω x = 1 then w x else 0) =
      (∑ x ∈ s, w x) - (∑ x ∈ s, (-1 : ℝ) ^ (Ω x) * w x) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := hΩ x hx
  rcases (by omega : Ω x = 1 ∨ Ω x = 2) with h | h
  · rw [h]; norm_num; ring
  · rw [h]; norm_num

theorem rough_u0_exact_liouville_bridge {α : Type*} (s : Finset α)
    (w : α → ℝ) (Ω : α → ℕ) (c0 c3 : ℝ) (hΩ : ∀ x ∈ s, 1 ≤ Ω x ∧ Ω x ≤ 4)
    (hP3 : (∑ x ∈ s, if Ω x = 3 then w x else 0) ≤ c3 * (∑ x ∈ s, w x))
    (hL : (∑ x ∈ s, (-1 : ℝ) ^ (Ω x) * w x) ≤ c0 * (∑ x ∈ s, w x))
    (hc : c0 + 2 * c3 < 1) (hM : 0 < ∑ x ∈ s, w x) :
    0 < ∑ x ∈ s, if Ω x = 1 then w x else 0 := by
  have hbridge := rough_u0_exact_liouville_bridge_le4 s w Ω hΩ
  nlinarith only [hbridge, hP3, hL, hc, hM]

end SieveParity.WeightedSieveDualsAndRoughChowla
