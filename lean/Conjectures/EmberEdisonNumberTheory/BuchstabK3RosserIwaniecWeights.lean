import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RosserIwaniecWeights.Sieve.RosserIwaniecComb.Weights

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/RosserIwaniecComb/Weights.lean#L120
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3RosserIwaniecWeights :
    let descPrimes := fun (S : Finset ℕ) => S.sort (· ≥ ·); ∀ {p : ℕ} {S : Finset ℕ} (hp_gt : ∀ q ∈ S, q < p), descPrimes (insert p S) = p :: descPrimes S := by
  exact @BuchstabSwitching.descPrimes_insert
