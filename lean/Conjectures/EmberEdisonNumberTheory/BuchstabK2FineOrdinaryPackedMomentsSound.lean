import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryPackedMomentsSound.Moments

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryPackedMomentsSound :
    ∀ nLanes pm : ℕ, pm < 2 ^ (16 * nLanes) →
  let m := BuchstabSwitchingK2.FiniteSlabs.Bins18Mass.wideMom16 nLanes pm
  let packed : ℕ → ℕ := fun r =>
    Finset.sum (Finset.range nLanes) (fun l =>
      Finset.sum (Finset.range 16) (fun i =>
        i ^ r * (if pm.testBit (16 * l + i) then 1 else 0)) * 2 ^ (16 * l))
  m.s0 = packed 0 ∧ m.s1 = packed 1 ∧
  m.s2 = packed 2 ∧ m.s3 = packed 3 := by
  intro nLanes pm hpm
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.wideMom16_spec hpm
