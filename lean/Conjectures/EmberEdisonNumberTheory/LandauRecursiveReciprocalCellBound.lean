import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.IntegerRounding
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveReciprocalCellBound.ReciprocalCell

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveReciprocalCellBound : (by
  exact ∀ d l r w : ℕ, 0 < d → 0 < l → l ≤ r →
    ((Landau.mulDown (Landau.floorScaled d l - Landau.ceilScaled d r) w : ℕ) : ℝ) /
      Landau.scale ≤
    ∫ x in ((l : ℝ) / d)..((r : ℝ) / d),
      ((w : ℝ) / Landau.scale) * (x ^ 2)⁻¹) := by
  exact Landau.Port.weightedReciprocalCell_le
