import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.CharacterSums.DirichletGRH
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.MertensSums.ReciprocalPrimeSums
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.External.NumericalConstants.ExplicitConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve.Sieve.BrunBlockSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.OneStepSwitching
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2BrunEnclosure.External.MultiplicativeBounds.SlabSieveEnclosure
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2BrunEnclosure.External.MultiplicativeBounds.SlabSieveEngineWiring

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/External/MultiplicativeBounds/SlabSieveEnclosure.lean#L155
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2BrunEnclosure :
    ∀ {li2 X_lo : ℝ} {N z : ℕ} (hGRH : BuchstabSwitching.External.DirichletLNonvanishingRightOfHalf) (hCls : BuchstabSwitching.ClassicalPrimePremises li2) (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_N : X_lo ≤ (N : ℝ)) (hN : Even N) (Q₁ : Finset ℕ) (blocks : List (Finset ℕ)) (caps : List ℕ) (hdisj_Q : Disjoint Q₁ (BuchstabSwitching.brunUnion blocks)) (hdisj_blocks : blocks.Pairwise Disjoint) (hlen : caps.length = blocks.length) (hodd : ∀ m ∈ caps, Odd m) (hmono : ∀ i j : ℕ, i ≤ j → j < caps.length → caps.getD i 0 ≤ caps.getD j 0) (hunion : Q₁ ∪ BuchstabSwitching.brunUnion blocks = BuchstabSwitching.fullOddPrimesBelow z) {d_max : ℝ} (hd_le : ∀ d ∈ BuchstabSwitching.brunDivisors Q₁ blocks caps, (d : ℝ) ≤ d_max) (hd_sqrt : d_max ≤ Real.sqrt X_lo) {n_d rat_lb : ℝ} (hnd : ((BuchstabSwitching.brunDivisors Q₁ blocks caps).card : ℝ) ≤ n_d) (hrat : rat_lb ≤ 1 - BuchstabSwitching.brunErrorBound blocks caps BuchstabSwitching.gTot), ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ) * BuchstabSwitching.External.VN N z * rat_lb - n_d * BuchstabSwitching.epdNormFn X_lo li2 X_lo * ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ) ≤ BuchstabSwitching.sieveCount (BuchstabSwitching.shiftedSet N) (fun _ => (1 : ℝ)) (BuchstabSwitching.shiftedPrimesBelow N z) := by
  exact BuchstabSwitching.External.lower_brun_block
