import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryExactMassSound.ExactMass

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryExactMassSound :
    ∃ scan : ℕ → ℕ → ℕ → ℕ → ℕ,
      (∀ L pm acc, scan 0 L pm acc =
        if pm == 0 then acc else acc + BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.ceilDivNat (10 ^ 36) (2 * L)) ∧
      (∀ d L pm acc, scan (d + 1) L pm acc =
        if pm == 0 then acc else
          let half := 1 <<< d
          let mask := (1 <<< half) - 1
          let acc1 := scan d L (pm &&& mask) acc
          scan d (L + half) (pm >>> half) acc1) ∧
      (∀ d L pm acc : ℕ, 1 ≤ L → pm < 2 ^ (2 ^ d) →
        (acc : ℝ) / (10 ^ 36 : ℝ) +
          Finset.sum ((Finset.range (2 ^ d)).filter (fun k => pm.testBit k))
            (fun k => (1 : ℝ) / (2 * ((L + k : ℕ) : ℝ))) ≤
          (scan d L pm acc : ℝ) / (10 ^ 36 : ℝ)) := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.scanExactTree, ?_, ?_, ?_⟩
  · intro L pm acc
    rfl
  · intro d L pm acc
    rfl
  · intro d L pm acc hL hpm
    have hP : (BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.P36 : ℝ) = (10 : ℝ) ^ 36 := by
      norm_num [BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.P36]
    simpa only [hP] using
      BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.scanExactTree_sound d L pm acc hL hpm
