import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG02BonferroniEstimates.Sieve.BonferroniEstimates
import Conjectures.EmberEdisonNumberTheory.BuchstabK3LinearSieveInduction.Sieve.LinearSieveInduction
import Conjectures.EmberEdisonNumberTheory.BuchstabK3OddSquarefreeBounds.Sieve.OddSquarefreeBounds
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.OneStepSwitching
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergAsymptoticBridge.Sieve.SelbergAsymptoticBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SelbergDiagonalization.Sieve.SelbergDiagonalization
import Conjectures.EmberEdisonNumberTheory.BuchstabK3ShiftedPrimeRemainder.Sieve.ShiftedPrimeRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.BonferroniHelpers
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.Decomposition
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.LowerAndMaster
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.LowerOptions
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.SliceBonf
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.SliceBuchstab
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.SliceSelberg

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/Regime2SlabBridge/LowerAndMaster.lean#L267
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower :
    ∀ {N z y k : ℕ} (hN : Even N)
      (bpts : Fin (k + 1) → ℕ) (hb0 : bpts 0 = z) (hbk : bpts ⟨k, Nat.lt_succ_self k⟩ = y)
      (hmono : ∀ i : Fin k, bpts i.castSucc ≤ bpts i.succ)
      {r_odd rem_a err_q2 main_lb err_ub : ℝ}
      (h_lower :
        ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ) * BuchstabSwitching.External.VN N z * r_odd -
            rem_a * ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ) ≤
          BuchstabSwitching.sieveCount (BuchstabSwitching.shiftedSet N) (fun _ => (1 : ℝ))
            (BuchstabSwitching.shiftedPrimesBelow N z))
      (m_sl e_sl : Fin k → ℝ)
      (h_slices : ∀ i : Fin k,
        (∑ q ∈ (BuchstabSwitching.midPrimes N z y).filter (fun q => bpts i.castSucc ≤ q ∧ q < bpts i.succ),
            BuchstabSwitching.sieveCount ((BuchstabSwitching.shiftedSet N).filter (q ∣ ·))
              (fun _ => (1 : ℝ)) (BuchstabSwitching.shiftedPrimesBelow N z)) ≤
          ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ) *
            (BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN 2 z) * m_sl i +
            e_sl i * ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ))
      (h_q2 : (1 / 2 : ℝ) * (∑ q ∈ BuchstabSwitching.midPrimes N z y,
        ((BuchstabSwitching.squareDivisibleShifted N q).card : ℝ)) ≤
          err_q2 * ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ))
      (hb_pos : 0 ≤ BuchstabSwitching.External.VN 2 z * r_odd - (1 / 2 : ℝ) * (∑ i : Fin k, m_sl i))
      (hmain_le : main_lb ≤ BuchstabSwitching.External.VN 2 z * r_odd - (1 / 2 : ℝ) * (∑ i : Fin k, m_sl i))
      (herr_le : rem_a + (1 / 2 : ℝ) * (∑ i : Fin k, e_sl i) + err_q2 ≤ err_ub),
      (main_lb - err_ub) * ((BuchstabSwitching.shiftedCoprimePrimes N).card : ℝ) ≤
        (BuchstabSwitching.switchingBalance N z y : ℝ) := by
  intro N z y k hN bpts hb0 hbk hmono r remA errQ main err hLower m e hSlices hQ hPos hMain hErr
  have hb := BuchstabSwitching.regime2ab_switchingBalance_lb hN bpts hb0 hbk hmono hLower m e
    hSlices hQ hPos hMain hErr
  simpa only [sub_mul] using hb
