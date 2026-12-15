import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.CharacterSums.DirichletGRH
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.Sieve.MertensTwoVar
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.PrimeFactorCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.AbstractSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.OneStepSwitching
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder.CountingAndRem
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder.MainTermAndLiRatio
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder.SquaresAndMonotonicity

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/ShiftedPrimeRemainder/SquaresAndMonotonicity.lean#L8
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder :
    ∀ (N q : ℕ), ((BuchstabSwitching.squareDivisibleShifted N q).card : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by
  exact @BuchstabSwitching.squareDivisible_card_le_div
