import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Bounds.PaddingSum

-/

namespace OAI

open scoped BigOperators

namespace TwoPointCorrelations

def paddingMass (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) : ℕ → ℕ → ℤ → ℝ
  | 0, _, _ => 1
  | m + 1, i, n => ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q)

theorem paddingMass_le (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hweight : ∀ i n q, q ∈ Q → 0 ≤ weight i n q)
    (hrow : ∀ i n, ∑ q ∈ Q, weight i n q ≤ K)
    (m i : ℕ) (n : ℤ) : paddingMass Q weight next m i n ≤ K ^ m := by
  induction m generalizing i n with
  | zero => simp [paddingMass]
  | succ m ih =>
    calc
      paddingMass Q weight next (m + 1) i n =
          ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q) := rfl
      _ ≤ ∑ q ∈ Q, weight i n q * K ^ m := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (ih _ _) (hweight i n q hq)
      _ = (∑ q ∈ Q, weight i n q) * K ^ m := by rw [Finset.sum_mul]
      _ ≤ K * K ^ m := mul_le_mul_of_nonneg_right (hrow i n) (pow_nonneg hK _)
      _ = K ^ (m + 1) := by ring

noncomputable def cutPaddingWeight (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (K : ℝ) (i : ℕ) (n : ℤ) (q : ℕ) : ℝ :=
  if (∑ r ∈ Q, raw i n r) ≤ K then raw i n q else 0

theorem cutPaddingWeight_nonneg (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (K : ℝ) (hraw : ∀ i n q, q ∈ Q → 0 ≤ raw i n q)
    (i : ℕ) (n : ℤ) (q : ℕ) (hq : q ∈ Q) :
    0 ≤ cutPaddingWeight Q raw K i n q := by
  unfold cutPaddingWeight
  split_ifs
  · exact hraw i n q hq
  · exact le_rfl

theorem cutPaddingWeight_row (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (i : ℕ) (n : ℤ) :
    ∑ q ∈ Q, cutPaddingWeight Q raw K i n q ≤ K := by
  by_cases h : (∑ r ∈ Q, raw i n r) ≤ K
  · simp [cutPaddingWeight, h]
  · simp [cutPaddingWeight, h, hK]

theorem cut_paddingMass_le (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hraw : ∀ i n q, q ∈ Q → 0 ≤ raw i n q)
    (m i : ℕ) (n : ℤ) :
    paddingMass Q (cutPaddingWeight Q raw K) next m i n ≤ K ^ m := by
  exact paddingMass_le Q _ next K hK (cutPaddingWeight_nonneg Q raw K hraw)
    (cutPaddingWeight_row Q raw K hK) m i n

end TwoPointCorrelations

end OAI
