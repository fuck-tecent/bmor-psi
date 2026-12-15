import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.Contraction
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.ExpEnclosures
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.FHatDecay
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.Lyapunov
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.TailConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.Theorem6

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/LinearSieveBJS/Contraction.lean#L219
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction :
    ∀ {s M : ℝ} (hs : 3 ≤ s) (hM : s ≤ M), (∫ t in s..M, BuchstabSwitching.h_bjs (t - 1)) ≤ (8349 / 10000) * s * BuchstabSwitching.h_bjs s := by
  exact @BuchstabSwitching.H_bjs_le_three
