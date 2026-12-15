import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RosserIwaniecWeights.Sieve.RosserIwaniecComb.Weights
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG04bRosserIwaniecComb.Sieve.RosserIwaniecComb
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG04bRosserIwaniecComb.Sieve.RosserIwaniecComb.MainTermIdentity
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG04bRosserIwaniecComb.Sieve.RosserIwaniecComb.PointwiseAndTermination

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/RosserIwaniecComb/PointwiseAndTermination.lean#L30
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG04bRosserIwaniecComb :
    ∀ (P : Finset ℕ) (D : ℝ) (hP : ∀ p ∈ P, 1 ≤ p) (_hD : 1 ≤ D), ∑ S ∈ P.powerset.filter (BuchstabSwitching.DMinus D), (-1 : ℤ) ^ S.card ≤ if P = ∅ then 1 else 0 := by
  exact @BuchstabSwitching.rosser_iwaniec_pointwise_lower
