import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.External.NumericalConstants.ExplicitConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder.MainTermAndLiRatio
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder.SquaresAndMonotonicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstDefs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstEpdLi
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstExpProofs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstSciProofs

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/Regime2SlabBridge/SlabCertInstSciProofs.lean#L36
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding :
    ∀ n k : ℕ,
      let q := n >>> k
      let u := if (q <<< k) == n then q else q + 1
      (n : ℝ) / (2 : ℝ) ^ k ≤ (u : ℝ) := by
  exact BuchstabSwitching.SieveInst.Dyadic.ceilShr_ge
