import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/paper/landau_lpf_1_323.tex#L942
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveSixTermTransfer : (∀ (linearLower a1Lower a3Lower tailLower a0Upper a2Upper : ℕ)
  (α A0 A1 A2 A3 T : ℝ),
  (linearLower : ℝ) / 10^12 ≤ 4 * α →
  A0 ≤ (a0Upper : ℝ) / 10^12 →
  (a1Lower : ℝ) / 10^12 ≤ A1 →
  A2 ≤ (a2Upper : ℝ) / 10^12 →
  (a3Lower : ℝ) / 10^12 ≤ A3 →
  (tailLower : ℝ) / 10^12 ≤ T →
  (Landau.recursiveCellSavingFromTerms linearLower a1Lower a3Lower tailLower a0Upper a2Upper : ℝ) / 10^12
    ≤ max 0 (4 * α - (A0 - A1 + A2 - A3 - T))) := by
  intro l a1 a3 t a0 a2 α A0 A1 A2 A3 T hl h0 h1 h2 h3 ht
  unfold Landau.recursiveCellSavingFromTerms
  by_cases h : a0 + a2 ≤ l + a1 + a3 + t
  · rw [Nat.cast_sub h]
    refine le_trans ?_ (le_max_right _ _)
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), Nat.cast_zero, zero_div]
    exact le_max_left _ _
