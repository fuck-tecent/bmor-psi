import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryCountComparisonSound.Count

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryCountComparisonSound :
    ∀ (c : ℕ) (h : BuchstabSwitchingK2.FiniteSlabs.SciHi18),
  BuchstabSwitchingK2.FiniteSlabs.Bins18Small.checkSciCount18 c h = true →
  0 ≤ h.mant ∧
  (c : ℝ) ≤ (h.mant : ℝ) * (10 : ℝ) ^ h.exp10 := by
  intro c h hok
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.checkSciCount18_sound hok
