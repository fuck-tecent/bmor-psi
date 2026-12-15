import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.Sieve.MertensTwoVar
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.AbstractSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG04bRosserIwaniecComb.Sieve.RosserIwaniecComb
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction.AbelSummation
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction.ErrorEnvelope
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction.FiniteTermination
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction.InductiveBound
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction.MertensCond

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/LinearSieveInduction/AbelSummation.lean#L11
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction :
    ∀ (g : ℕ → ℝ) (P : Finset ℕ) (u : ℝ), ∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), g p * BuchstabSwitching.sieveV g (P.filter (· < p)) = BuchstabSwitching.sieveV g (P.filter (fun p : ℕ => (p : ℝ) < u)) - BuchstabSwitching.sieveV g P := by
  exact @BuchstabSwitching.sum_filter_ge_mul_sieveV_eq
