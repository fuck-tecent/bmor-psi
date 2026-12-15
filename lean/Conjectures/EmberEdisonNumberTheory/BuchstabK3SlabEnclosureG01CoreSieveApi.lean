import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Core.MultiplicativeOmega
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Core.ShiftedPrimes
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.External.NumericalConstants.ExplicitConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.AbstractSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.OneStepSwitching

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/AbstractSieve.lean#L49
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi :
    let sieveCount := fun (I : Finset ℕ) (a : ℕ → ℝ) (P : Finset ℕ) => ∑ n ∈ I.filter (fun n => ∀ p ∈ P, ¬ p ∣ n), a n; ∀ (I : Finset ℕ) (a : ℕ → ℝ) (Q P : Finset ℕ) (hQP : Q ⊆ P) (hord : ∀ p ∈ P \ Q, ∀ q ∈ Q, q < p), sieveCount I a P = sieveCount I a Q - ∑ p ∈ P \ Q, sieveCount (I.filter (fun n => p ∣ n)) a (P.filter (fun q => q < p)) := by
  exact @BuchstabSwitching.buchstab_identity
