import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.FHatDecay
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsContraction.Sieve.LinearSieveBJS.TailConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsCertifiedC2.Sieve.LinearSieveBJS
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsCertifiedC2.Sieve.LinearSieveBJS.CertifiedC2
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsCertifiedC2.Sieve.LinearSieveBJS.CertifiedC2Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsCertifiedC2.Sieve.LinearSieveBJS.CertifiedC2Grid

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/LinearSieveBJS/CertifiedC2.lean#L734
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3BjsCertifiedC2 :
    ∃ c : ℕ → ℝ, BuchstabSwitching.ValidDecaySeq c ∧
      0 ≤ BuchstabSwitching.C2_bjs c (1 / 100) ∧
      BuchstabSwitching.C2_bjs c (1 / 100) ≤ 494 := by
  refine ⟨BuchstabSwitching.certifiedDecaySeq, BuchstabSwitching.validDecaySeq_certified,
    BuchstabSwitching.C2_bjs_certified_nonneg, ?_⟩
  exact BuchstabSwitching.C2_bjs_certified_le
