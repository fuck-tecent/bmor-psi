import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.DelayEquation
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.FHat
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.Monotonicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions.Sieve.BuchstabFunctions.Quadrature

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/BuchstabFunctions/BJSWeight.lean#L214
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG05BuchstabFunctions :
    let h_bjs := fun (s : ℝ) => if s ≤ 2 then Real.exp (-2) else if s ≤ 3 then Real.exp (-s) else (3 / s) * Real.exp (-s); ∀ {s M : ℝ} (hs : 4 ≤ s) (hM : s ≤ M), (1 / s) * (∫ t in s..M, h_bjs (t - 1)) ≤ (Real.exp 1 / (s - 1)) * h_bjs s := by
  exact @BuchstabSwitching.inv_mul_intervalIntegral_h_bjs_le_of_ge_four
