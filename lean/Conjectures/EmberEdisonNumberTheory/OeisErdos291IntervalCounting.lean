import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291IntervalCounting.Counting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291IntervalCounting : (∀ (P : ℕ → Prop) [DecidablePred P] (x : ℕ → ℝ)
  (c d : ℕ → ℕ) (m : ℕ),
  MonotoneOn x (Set.Iic m) → 0 ≤ x 0 →
  (∀ i < m, ∀ n ∈ Finset.Ico (c i) (d i), P n) →
  x m - x 0 ≤ (((Finset.Ico ⌈x 0⌉₊ ⌈x m⌉₊).filter P).card : ℝ) +
    (∑ i ∈ Finset.range m,
      (|(c i : ℝ) - x i| + |x (i + 1) - (d i : ℝ)|)) + (m : ℝ) + 1) := by
  intro P _ x c d m hx hx₀ hcover
  exact Conjectures.EmberEdisonNumberTheory.WuYan.card_filter_Ico_natCeil_add_sum_endpoint_errors_ge
    P x c d m hx hx₀ hcover
