import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTaylorMassSound.Mass

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTaylorMassSound :
    ∀ j : ℕ, 147 ≤ j → j ≤ 304 →
  Finset.sum (BuchstabSwitchingK2.FiniteSlabs.oddPrimesIoc (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.eps16 (j - 1)) (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.eps16 j))
    (fun p => (1 : ℝ) / ((p : ℝ) - 1)) ≤
  (BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.certMass36 j : ℝ) / (10 : ℝ) ^ 36 := by
  intro j hjlo hjhi
  have hscale : (BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.P36 : ℝ) = (10 : ℝ) ^ 36 := by
    norm_num [BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.P36]
  simpa only [hscale] using BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.certMass36_valid hjlo hjhi
