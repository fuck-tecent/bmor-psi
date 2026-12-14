import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.RosserBinDP
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.FoldedHead
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

noncomputable section

private theorem evalOrdinaryBin_plain_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j rowIdx pPower dpId k : ℕ} {box : PrimeBinData} {gapHi bHi : ℤ} {countSci : SciHi}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box) (hgetRow : dpTab.get rowIdx = some (.plain dpId k gapHi countSci))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower (.plain dpId k gapHi countSci) = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  have hMass_le : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) ≤
      ((if pPower == 1 then box.massHi else box.squareMassHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    rcases hpPow with rfl | rfl
    · simpa using hGrid.hBinMass1 j box (by lia) hjHi hgetBox
    · simpa using hGrid.hBinMass2 j box (by lia) hjHi hgetBox
  have hMass_nn : 0 ≤ ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMassHi_nn : 0 ≤ (if pPower == 1 then box.massHi else box.squareMassHi) := by
    have hle := hMass_nn.trans hMass_le
    have hmul := (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith [h.2])
    exact_mod_cast hmul.1
  have hBinCnt := hGrid.hBinCount j box (by lia) hjHi hgetBox
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal := by
    dsimp [unitReal]; exact mul_nonneg (div_nonneg (modeNormConst_pos c.mode).le hv_pos.le) (Real.exp_pos _).le
  have hsqrt_le_unit : Real.sqrt (N : ℝ) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤ unitReal :=
    sqrt_div_XV_le_unit c.mode hN hlo hv_pos hGrid.hVolLo
  unfold evalOrdinaryBin at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hocc, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hbad, heval⟩ := of_ite_none_eq_some heval
  have hocc_le : pPower * j ≤ c.ordCap := le_of_not_gt hocc
  have ⟨hdpId, hk_rem, hgap_nn, _⟩ :
      dpId = c.dpCfgId ∧ k ≤ c.ordCap - pPower * j ∧ 0 ≤ gapHi ∧ countSci.isWF = true := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, bltInt_eq,
      Bool.not_eq_true', not_or, not_ne_iff, not_lt, Bool.not_eq_false] at hbad
    exact ⟨hbad.1.1.1, hbad.1.1.2, hbad.1.2, hbad.2⟩
  have hkj_le : pPower * j + k ≤ c.ordCap := by lia
  cases hfee : (c.unitSci.mul (((SciHi.ofScaled12 (ordCoeffAt grid c (k + pPower * j))).mul
      box.countSci).mul countSci)).toScaleHi with
  | none => rw [hfee] at heval; cases heval
  | some fee =>
    rw [hfee] at heval; dsimp only at heval; injection heval with hb; subst hb
    obtain ⟨hgap_encl, hcnt_encl⟩ := hGrid.hPlainRow rowIdx dpId k gapHi countSci hgetRow hdpId
    obtain ⟨hcoeff_nn, hrem_bd⟩ := hProg.hPlainUpper j pPower k hj hpPow hkj_le
    have hcoeff_nnR : (0 : ℝ) ≤ (ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hcoeff_nn) hS.le
    set primesN := hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))
    have hper_q : ∀ q ∈ primeBinSet N c.stepInv j,
        sievedVonMangoldtDvd c.mode N Z (q ^ pPower) ≤
          (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
            (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k) +
          (rosserSupportCount false k hGrid.allPrimes : ℝ) *
            (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)) := by
      intro q hq
      have hq_cop : ∀ r ∈ hGrid.allPrimes, Nat.Coprime r.1 (q ^ pPower) := fun r hr =>
        coprime_bin_pow_of_gt_zBin hsi hj hq (hGrid.hPrimes3 r hr).1 (hGrid.hPrimesLe r hr)
      have hup := rosser_upper_sieve_bound c.mode heven hGrid.hSorted hGrid.hPrimes3 hGrid.hNodup
        hGrid.hCover hq_cop k
      have hrem_abs : |rosserDivisorSum (fun d => progressionRem c.mode N (q ^ pPower * d)) false k primesN| ≤
          (rosserSupportCount false k hGrid.allPrimes : ℝ) *
            (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)) := by
        have h1 := abs_rosserDivisorSum_le_supportCount
          (fun d => progressionRem c.mode N (q ^ pPower * d)) primesN
          (mul_nonneg hcoeff_nnR (Real.sqrt_nonneg _)) false k (hrem_bd q hq)
        have h2 : (rosserSupportCount false k primesN : ℝ) ≤ (rosserSupportCount false k hGrid.allPrimes : ℝ) := by
          exact_mod_cast rosserSupportCount_filter_le (fun r => decide (¬ r.1 ∣ N)) hGrid.allPrimes false k
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hcoeff_nnR (Real.sqrt_nonneg _)))
      linarith
    have hsum := Finset.sum_le_sum hper_q
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hmain_rew :
        (∑ q ∈ primeBinSet N c.stepInv j,
          (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
            (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) =
        ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
          (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hgap_nnR : 0 ≤ (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k :=
      (rosserExpectedGap_nonneg hGrid.allPrimes fun r hr => by
        have h3 : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (hGrid.hPrimes3 r hr).2
        exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩).1 k
    have hmain_encl := mul_one_add_le_ceilDiv_scale hMass_nn (by linarith) hMassHi_nn hMass_le hgap_encl
    have hcoeff_mem : SciHi.MemUpper ((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ))
        (SciHi.ofScaled12 (ordCoeffAt grid c (k + pPower * j))) :=
      sciHi_ofScaled12_mem hcoeff_nnR le_rfl
    have hprod_nn : 0 ≤ (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) *
        ((primeBinSet N c.stepInv j).card : ℝ)) *
        (rosserSupportCount false k hGrid.allPrimes : ℝ) :=
      mul_nonneg (mul_nonneg hcoeff_nnR (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hfee_mem := SciHi.toScaleHi_mem
      (SciHi.mul_mem hunit_nn hprod_nn hGrid.hUnit
        (SciHi.mul_mem (mul_nonneg hcoeff_nnR (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          (SciHi.mul_mem hcoeff_nnR (Nat.cast_nonneg _) hcoeff_mem hBinCnt)
          hcnt_encl)) hfee
    have hrem_encl :
        ((primeBinSet N c.stepInv j).card : ℝ) *
          ((rosserSupportCount false k hGrid.allPrimes : ℝ) *
            (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ))) ≤
          ((fee : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
      rw [← div_le_iff₀ hXV_pos]
      calc
        ((primeBinSet N c.stepInv j).card : ℝ) *
            ((rosserSupportCount false k hGrid.allPrimes : ℝ) *
              (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ))) /
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)
            = (Real.sqrt (N : ℝ) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) *
                ((((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) *
                  ((primeBinSet N c.stepInv j).card : ℝ)) *
                  (rosserSupportCount false k hGrid.allPrimes : ℝ)) := by ring
        _ ≤ unitReal *
              ((((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) *
                ((primeBinSet N c.stepInv j).card : ℝ)) *
                (rosserSupportCount false k hGrid.allPrimes : ℝ)) :=
              mul_le_mul_of_nonneg_right hsqrt_le_unit hprod_nn
        _ ≤ (fee : ℝ) / (SCALE : ℝ) := hfee_mem
    rw [hmain_rew] at hsum
    have hmain_mul := mul_le_mul_of_nonneg_right hmain_encl hXV_pos.le
    push_cast
    rw [add_div, add_mul]
    linarith

private theorem evalOrdinaryBin_folded_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j rowIdx pPower dpId k md : ℕ} {box : PrimeBinData} {gapHi bHi : ℤ} {fCountSci fDegSci : SciHi}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box)
    (hgetRow : dpTab.get rowIdx = some (.folded dpId k md gapHi fCountSci fDegSci))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower (.folded dpId k md gapHi fCountSci fDegSci) = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  have hwm_pos : 0 < modeWeightMax c.mode := modeWeightMax_pos c.mode
  have hnc_pos : 0 < modeNormConst c.mode := modeNormConst_pos c.mode
  have hMass_le : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) ≤
      ((if pPower == 1 then box.massHi else box.squareMassHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    rcases hpPow with rfl | rfl
    · simpa using hGrid.hBinMass1 j box (by lia) hjHi hgetBox
    · simpa using hGrid.hBinMass2 j box (by lia) hjHi hgetBox
  have hMass_nn : 0 ≤ ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMassHi_nn : 0 ≤ (if pPower == 1 then box.massHi else box.squareMassHi) := by
    have hle := hMass_nn.trans hMass_le
    have hmul := (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith [h.2])
    exact_mod_cast hmul.1
  have hBinCnt := hGrid.hBinCount j box (by lia) hjHi hgetBox
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal := by
    dsimp [unitReal]; exact mul_nonneg (div_nonneg hnc_pos.le hv_pos.le) (Real.exp_pos _).le
  unfold evalOrdinaryBin at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hocc, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h1, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h2, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h3, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h4, heval⟩ := of_ite_none_eq_some heval
  have hocc_le : pPower * j ≤ c.ordCap := le_of_not_gt hocc
  have ⟨hdpId, hk_rem, hfold_ne, hgap_nn⟩ :
      dpId = c.dpCfgId ∧ k ≤ c.ordCap - pPower * j ∧ c.ordFoldPrime ≠ 0 ∧ 0 ≤ gapHi := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq, bltInt_eq,
      not_or, not_ne_iff, not_lt] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have ⟨hfc_wf, hfd_wf, hmd_le2⟩ : fCountSci.isWF = true ∧ fDegSci.isWF = true ∧ md ≤ 2 := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      not_or, Bool.not_eq_false, not_lt] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  have hmd2_quad : md = 2 → c.mode = .quad := fun hm2 => by
    by_contra hnq; exact h3 (by simp [hm2, hnq])
  have hmd1_quad : md = 1 → c.mode = .quad := fun hm1 => by
    by_contra hnq; exact h4 (by simp [hm1, hnq])
  have hkj_le : pPower * j + k ≤ c.ordCap := by lia
  cases hdel : (c.foldDelUnitSci.mul box.countSci).toScaleHi with
  | none => rw [hdel] at heval; cases heval
  | some delHi =>
    rw [hdel] at heval; dsimp only at heval
    set energySci : SciHi :=
      if md == 2 then
        ((SciHi.ofScaled12 (qBaseNoExtraOf box pPower true + c.extraHi)).mul fCountSci).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi).mul fDegSci)
      else if md == 1 then
        ((SciHi.ofScaled12 (qBaseNoExtraOf box pPower false + c.extraHi)).mul fCountSci).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi).mul fDegSci)
      else
        (SciHi.ofScaled12 (ordCoeffAt grid c (pPower * j + k))).mul fCountSci
    cases hfee : (c.unitSci.mul (box.countSci.mul energySci)).toScaleHi with
    | none => rw [hfee] at heval; cases heval
    | some fee =>
      rw [hfee] at heval; dsimp only at heval; injection heval with hb; subst hb
      have hgap_encl := hGrid.hFoldedGap rowIdx dpId k md gapHi fCountSci fDegSci hgetRow hdpId
      obtain ⟨hqC_nn, hrem_fold⟩ := hProg.hFoldedUpper j box rowIdx dpId k md gapHi fCountSci fDegSci
        pPower hj hpPow hgetBox hgetRow hdpId hkj_le hfold_ne hmd_le2 hmd1_quad hmd2_quad
      set primesN := hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))
      set K := hGrid.foldCoprimeMod
      have hK_ne : K ≠ 0 := hGrid.hFoldCoprimeNe
      have hK_card : (K.primeFactors.card : ℝ) ≤ (hGrid.foldBlockLen : ℝ) := by
        exact_mod_cast hGrid.hFoldCoprimeCard hfold_ne
      have hsum_up :
          (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
            ((primeBinSet N c.stepInv j).card : ℝ) *
              (modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ)) +
            ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
              (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) *
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) +
            ∑ q ∈ primeBinSet N c.stepInv j,
              |rosserDivisorSum (fun d => progressionRemCoprime c.mode N K (q ^ pPower * d)) false k primesN| := by
        have hper_q : ∀ q ∈ primeBinSet N c.stepInv j,
            sievedVonMangoldtDvd c.mode N Z (q ^ pPower) ≤
              modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
              (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
                (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k) +
              |rosserDivisorSum (fun d => progressionRemCoprime c.mode N K (q ^ pPower * d)) false k primesN| := by
          intro q hq
          have hq_cop : ∀ r ∈ hGrid.allPrimes, Nat.Coprime r.1 (q ^ pPower) := fun r hr =>
            coprime_bin_pow_of_gt_zBin hsi hj hq (hGrid.hPrimes3 r hr).1 (hGrid.hPrimesLe r hr)
          exact rosser_upper_sieve_bound_coprime c.mode heven hN hGrid.hSorted hGrid.hPrimes3
            hGrid.hNodup hGrid.hCover hq_cop k hK_ne
        have hs := Finset.sum_le_sum hper_q
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
        have hrew :
            (∑ q ∈ primeBinSet N c.stepInv j,
              (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
                (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) =
            ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
              (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) *
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        linarith
      have hgap_nnR : 0 ≤ (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k :=
        (rosserExpectedGap_nonneg hGrid.allPrimes fun r hr => by
          have h3 : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (hGrid.hPrimes3 r hr).2
          exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩).1 k
      have hmain_encl := mul_one_add_le_ceilDiv_scale hMass_nn (by linarith) hMassHi_nn hMass_le hgap_encl
      have hdel_encl :
          (((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
            (hGrid.foldBlockLen : ℝ) / hGrid.volReal) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) * ((primeBinSet N c.stepInv j).card : ℝ)) ≤
            (delHi : ℝ) / (SCALE : ℝ) :=
        SciHi.toScaleHi_mem
          (SciHi.mul_mem (by positivity) (Nat.cast_nonneg _) (hGrid.hFoldDelUnit hfold_ne) hBinCnt) hdel
      have hfc_nn := sciHi_val_nonneg_of_isWF hfc_wf
      have hfd_nn := sciHi_val_nonneg_of_isWF hfd_wf
      have hds_nn : 0 ≤ modeDegSlope c.mode c.stepInv := by
        unfold modeDegSlope modeLogSlope; cases c.mode <;> positivity
      have hds_mem := degSlope_mem c.mode hsi
      set qCoeff : ℤ :=
        if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
        else if md = 1 then qBaseNoExtraOf box pPower false + c.extraHi
        else ordCoeffAt grid c (pPower * j + k)
      have hqC_nnR : (0 : ℝ) ≤ (qCoeff : ℝ) / (SCALE : ℝ) :=
        div_nonneg (by exact_mod_cast hqC_nn) hS.le
      have hEn_mem :
          SciHi.MemUpper
            (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
             else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                  modeDegSlope c.mode c.stepInv * fDegSci.val) energySci := by
        by_cases hm2 : md = 2
        · subst hm2
          simp only [energySci, qCoeff, beq_self_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero]
          exact sciHi_add_mem (mul_nonneg hqC_nnR hfc_nn) (mul_nonneg hds_nn hfd_nn)
            (SciHi.mul_mem hqC_nnR hfc_nn (sciHi_ofScaled12_mem hqC_nnR le_rfl) (sciHi_self_mem_of_isWF hfc_wf))
            (SciHi.mul_mem hds_nn hfd_nn hds_mem (sciHi_self_mem_of_isWF hfd_wf))
        · by_cases hm1 : md = 1
          · subst hm1
            simp only [energySci, qCoeff, beq_self_eq_true, OfNat.one_ne_ofNat, beq_iff_eq,
              ↓reduceIte, one_ne_zero]
            exact sciHi_add_mem (mul_nonneg hqC_nnR hfc_nn) (mul_nonneg hds_nn hfd_nn)
              (SciHi.mul_mem hqC_nnR hfc_nn (sciHi_ofScaled12_mem hqC_nnR le_rfl) (sciHi_self_mem_of_isWF hfc_wf))
              (SciHi.mul_mem hds_nn hfd_nn hds_mem (sciHi_self_mem_of_isWF hfd_wf))
          · have hm0 : md = 0 := by lia
            subst hm0
            simp only [energySci, qCoeff, beq_iff_eq, OfNat.zero_ne_ofNat, zero_ne_one, ↓reduceIte]
            exact SciHi.mul_mem hqC_nnR hfc_nn (sciHi_ofScaled12_mem hqC_nnR le_rfl) (sciHi_self_mem_of_isWF hfc_wf)
      have hEn_nn : 0 ≤ (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
          else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
               modeDegSlope c.mode c.stepInv * fDegSci.val) := by
        split_ifs <;> positivity
      have hfee_encl :
          unitReal * (((primeBinSet N c.stepInv j).card : ℝ) *
            (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
             else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                  modeDegSlope c.mode c.stepInv * fDegSci.val)) ≤ (fee : ℝ) / (SCALE : ℝ) :=
        SciHi.toScaleHi_mem
          (SciHi.mul_mem hunit_nn (mul_nonneg (Nat.cast_nonneg _) hEn_nn) hGrid.hUnit
            (SciHi.mul_mem (Nat.cast_nonneg _) hEn_nn hBinCnt hEn_mem)) hfee
      have hdel_term := del_term_div_XV_le c.mode (cardR := ((primeBinSet N c.stepInv j).card : ℝ))
        hN hv_pos hVN_pos hGrid.hVolLo hlo hhi
        (Nat.cast_nonneg _) hK_card (Nat.cast_nonneg _)
      have hdel_eq :
          ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) / hGrid.volReal) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) *
            ((hGrid.foldBlockLen : ℝ) * ((primeBinSet N c.stepInv j).card : ℝ)) =
          ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
            (hGrid.foldBlockLen : ℝ) / hGrid.volReal) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) * ((primeBinSet N c.stepInv j).card : ℝ) := by ring
      rw [hdel_eq] at hdel_term
      have hdel_mul := (div_le_iff₀ hXV_pos).mp (hdel_term.trans hdel_encl)
      have hrem_mul := (div_le_iff₀ hXV_pos).mp (hrem_fold.trans hfee_encl)
      have hmain_mul := mul_le_mul_of_nonneg_right hmain_encl hXV_pos.le
      push_cast
      rw [add_div, add_div, add_mul, add_mul]
      linarith

private theorem evalOrdinaryBin_pruned_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j pPower md treeIdx : ℕ} {box : PrimeBinData} {totNoExtraHi bHi : ℤ}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box)
    {rowIdx : ℕ} (hgetRow : dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi))
    (hInCell : CellUsesRow c pPower j rowIdx)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower (.pruned md treeIdx totNoExtraHi) = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  have hwm_pos : 0 < modeWeightMax c.mode := modeWeightMax_pos c.mode
  have hnc_pos : 0 < modeNormConst c.mode := modeNormConst_pos c.mode
  have hMass_le : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) ≤
      ((if pPower == 1 then box.massHi else box.squareMassHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    rcases hpPow with rfl | rfl
    · simpa using hGrid.hBinMass1 j box (by lia) hjHi hgetBox
    · simpa using hGrid.hBinMass2 j box (by lia) hjHi hgetBox
  have hMass_nn : 0 ≤ ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMassHi_nn : 0 ≤ (if pPower == 1 then box.massHi else box.squareMassHi) := by
    have hle := hMass_nn.trans hMass_le
    have hmul := (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith [h.2])
    exact_mod_cast hmul.1
  have hBinCnt := hGrid.hBinCount j box (by lia) hjHi hgetBox
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal := by
    dsimp [unitReal]; exact mul_nonneg (div_nonneg hnc_pos.le hv_pos.le) (Real.exp_pos _).le
  unfold evalOrdinaryBin at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hocc_not_gt, heval⟩ := of_ite_none_eq_some heval
  have hocc_le : pPower * j ≤ c.ordCap := by
    simp only [not_lt] at hocc_not_gt; exact hocc_not_gt
  obtain ⟨h1, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h2, heval⟩ := of_ite_none_eq_some heval
  have ⟨hz6, hmd_le2⟩ : c.zBin ≤ 6 * c.stepInv ∧ md ≤ 2 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    exact h1
  have hmd2_quad : md = 2 → c.mode = .quad := fun hm2 => by
    by_contra hnq; exact h2 (by simp [hm2, hnq])
  cases hgetTm : grids.treeMetaTab.get treeIdx with
  | none => rw [hgetTm] at heval; cases heval
  | some tm =>
    rw [hgetTm] at heval; dsimp only at heval
    obtain ⟨h3, heval⟩ := of_ite_none_eq_some heval
    obtain ⟨h4, heval⟩ := of_ite_none_eq_some heval
    have ⟨hwcap1, htmgap_nn⟩ : 1 ≤ tm.wCap ∧ 0 ≤ tm.gapHi := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bltInt_eq, not_or, not_lt] at h3
      exact h3
    have ⟨habs_wf, hlogA_wf, hprim_wf, hlogP_wf⟩ :
        tm.absMass.isWF = true ∧ tm.logAbs.isWF = true ∧ tm.primMass.isWF = true ∧ tm.logPrim.isWF = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h4
      exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩
    set exCh : ℕ := if tm.numPrimes > 16 then tm.numPrimes - 16 else 0
    obtain ⟨delHi, hdel, heval⟩ := of_option_bind_eq_some heval
    obtain ⟨chHi, hch, heval⟩ := of_option_bind_eq_some heval
    obtain ⟨fee, hfee, heval⟩ := of_option_bind_eq_some heval
    injection heval with hb; subst hb
    set energySci : SciHi :=
      if md == 2 then
        ((SciHi.ofScaled12 (qBaseNoExtraOf box pPower true + c.extraHi + chHi)).mul tm.primMass).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi).mul tm.logPrim)
      else if md == 1 then
        ((SciHi.ofScaled12 ((match c.mode with
          | .quad => qBaseNoExtraOf box pPower false + c.extraHi
          | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv) + chHi)).mul tm.absMass).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi).mul tm.logAbs)
      else
        (SciHi.ofScaled12 ((totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)) + chHi)).mul tm.absMass
    have hnp_eq : tm.numPrimes = hGrid.allPrimes.length :=
      hGrid.hPrunedNumPrimes pPower j rowIdx md treeIdx totNoExtraHi tm hInCell hgetRow hgetTm
    set T := hGrid.treeOf treeIdx
    set ps := hGrid.treePrime
    obtain ⟨hTwf, hTwcap, hps3, hpsLe, hps_inj, hps_cov, hTgap⟩ :=
      hGrid.hTreeEntry treeIdx tm hgetTm hz6 hnp_eq
    obtain ⟨hbase_nn, hrem_tree⟩ := hProg.hPrunedUpper j box rowIdx treeIdx tm md totNoExtraHi
      pPower hj hpPow hocc_le hgetBox hgetRow hInCell hgetTm hz6 hmd_le2 hmd2_quad hnp_eq
    set K := treeCoprimeMod ps tm.numPrimes N
    have hK_ne : K ≠ 0 := treeCoprimeMod_ne_zero ps tm.numPrimes N hps3
    have hK_card : (K.primeFactors.card : ℝ) ≤ ((tm.wCap * tm.numPrimes : ℕ) : ℝ) := by
      have h1 : K.primeFactors.card ≤ tm.numPrimes := treeCoprimeMod_primeFactors_card_le ps tm.numPrimes N hps3
      have h2 : tm.numPrimes ≤ tm.wCap * tm.numPrimes := Nat.le_mul_of_pos_left tm.numPrimes hwcap1
      exact_mod_cast h1.trans h2
    have hsum_up :
        (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
          ((primeBinSet N c.stepInv j).card : ℝ) *
            (modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ)) +
          ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
            (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T)) *
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) +
          ∑ q ∈ primeBinSet N c.stepInv j,
            |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T| := by
      have hper_q : ∀ q ∈ primeBinSet N c.stepInv j,
          sievedVonMangoldtDvd c.mode N Z (q ^ pPower) ≤
            modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
            (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
              (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T) +
            |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T| := by
        intro q hq
        have hq_cop : ∀ i < tm.numPrimes, Nat.Coprime (ps i) (q ^ pPower) := fun i hi =>
          coprime_bin_pow_of_gt_zBin hsi hj hq (hps3 i hi).1 (hpsLe i hi)
        exact pruned_tree_sieve_bound_coprime c.mode heven hN T hTwf hTwcap ps hps3 hps_inj hps_cov hq_cop hK_ne
      have hs := Finset.sum_le_sum hper_q
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      have hrew :
          (∑ q ∈ primeBinSet N c.stepInv j,
            (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
              (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T)) =
          ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
            (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T)) *
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      linarith
    have hTgap_nn : 0 ≤ OddStoppingTree.normalizedTreeGap
        (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T :=
      (OddStoppingTree.normalizedTreeGap_mono
        (g₁ := fun i => 1 / ((ps i : ℝ) - 1)) (g₂ := fun i => 1 / ((ps i : ℝ) - 1))
        (fun i hi => by
          have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (hps3 i hi).2
          exact ⟨div_nonneg zero_le_one (by linarith), le_rfl, by rw [div_lt_one (by linarith)]; linarith⟩)
        T tm.numPrimes le_rfl hTwf).1
    have hmain_encl := mul_one_add_le_ceilDiv_scale hMass_nn (by linarith) hMassHi_nn hMass_le hTgap
    have hdel_unit_nn :
        0 ≤ (modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) /
          hGrid.volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ))) :=
      mul_nonneg
        (div_nonneg
          (mul_nonneg (mul_nonneg hwm_pos.le hnc_pos.le)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          hv_pos.le)
        (Real.exp_pos _).le
    have hdel_encl :
        (((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) /
          hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) *
          (((tm.wCap * tm.numPrimes : ℕ) : ℝ) * ((primeBinSet N c.stepInv j).card : ℝ))) ≤
          (delHi : ℝ) / (SCALE : ℝ) :=
      SciHi.toScaleHi_mem
        (SciHi.mul_mem hdel_unit_nn
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hGrid.hTreeDelUnit
          (SciHi.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (sciHi_ofNat_mem (tm.wCap * tm.numPrimes)) hBinCnt)) hdel
    have hch_unit_nn :
        0 ≤ modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) :=
      mul_nonneg
        (mul_nonneg hwm_pos.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (Real.exp_pos _).le
    set chReal : ℝ :=
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * ((tm.wCap * exCh : ℕ) : ℝ)
    have hch_nn : 0 ≤ chReal := mul_nonneg hch_unit_nn (Nat.cast_nonneg _)
    have hch_encl : chReal ≤ (chHi : ℝ) / (SCALE : ℝ) :=
      SciHi.toScaleHi_mem
        (SciHi.mul_mem hch_unit_nn (Nat.cast_nonneg _) hGrid.hTreeChainUnit
          (sciHi_ofNat_mem (tm.wCap * exCh))) hch
    set baseCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then
        match c.mode with
        | .quad => qBaseNoExtraOf box pPower false + c.extraHi
        | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv
      else totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)
    have hbase_nnR : (0 : ℝ) ≤ (baseCoeff : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hbase_nn) hS.le
    have hbc_mem : SciHi.MemUpper ((baseCoeff : ℝ) / (SCALE : ℝ) + chReal)
        (SciHi.ofScaled12 (baseCoeff + chHi)) := by
      apply sciHi_ofScaled12_mem (add_nonneg hbase_nnR hch_nn)
      push_cast; rw [add_div]; exact add_le_add le_rfl hch_encl
    have habs_nn := sciHi_val_nonneg_of_isWF habs_wf
    have hlogA_nn := sciHi_val_nonneg_of_isWF hlogA_wf
    have hprim_nn := sciHi_val_nonneg_of_isWF hprim_wf
    have hlogP_nn := sciHi_val_nonneg_of_isWF hlogP_wf
    have hls_nn : 0 ≤ modeLogSlope c.mode := by unfold modeLogSlope; cases c.mode <;> norm_num
    have hls_mem := logSlope_mem c.mode
    set enReal : ℝ :=
      if md = 2 then
        (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.primMass.val +
          modeLogSlope c.mode * tm.logPrim.val)
      else if md = 1 then
        (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val +
          modeLogSlope c.mode * tm.logAbs.val)
      else
        (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val)
    have hEn_nn : 0 ≤ enReal := by
      dsimp [enReal]
      split_ifs
      · exact add_nonneg (mul_nonneg (add_nonneg hbase_nnR hch_nn) hprim_nn) (mul_nonneg hls_nn hlogP_nn)
      · exact add_nonneg (mul_nonneg (add_nonneg hbase_nnR hch_nn) habs_nn) (mul_nonneg hls_nn hlogA_nn)
      · exact mul_nonneg (add_nonneg hbase_nnR hch_nn) habs_nn
    have hEn_mem : SciHi.MemUpper enReal energySci := by
      by_cases hm2 : md = 2
      · subst hm2
        simp only [enReal, energySci, baseCoeff, beq_self_eq_true, ↓reduceIte] at hbc_mem ⊢
        exact sciHi_add_mem (mul_nonneg (add_nonneg hbase_nnR hch_nn) hprim_nn)
          (mul_nonneg hls_nn hlogP_nn)
          (SciHi.mul_mem (add_nonneg hbase_nnR hch_nn) hprim_nn hbc_mem (sciHi_self_mem_of_isWF hprim_wf))
          (SciHi.mul_mem hls_nn hlogP_nn hls_mem (sciHi_self_mem_of_isWF hlogP_wf))
      · by_cases hm1 : md = 1
        · subst hm1
          simp only [enReal, energySci, baseCoeff, beq_self_eq_true, OfNat.one_ne_ofNat,
            beq_iff_eq, ↓reduceIte] at hbc_mem ⊢
          exact sciHi_add_mem (mul_nonneg (add_nonneg hbase_nnR hch_nn) habs_nn)
            (mul_nonneg hls_nn hlogA_nn)
            (SciHi.mul_mem (add_nonneg hbase_nnR hch_nn) habs_nn hbc_mem (sciHi_self_mem_of_isWF habs_wf))
            (SciHi.mul_mem hls_nn hlogA_nn hls_mem (sciHi_self_mem_of_isWF hlogA_wf))
        · have hm0 : md = 0 := by lia
          subst hm0
          simp only [enReal, energySci, baseCoeff, beq_iff_eq, OfNat.zero_ne_ofNat,
            zero_ne_one, ↓reduceIte] at hbc_mem ⊢
          exact SciHi.mul_mem (add_nonneg hbase_nnR hch_nn) habs_nn hbc_mem (sciHi_self_mem_of_isWF habs_wf)
    have hfee' : (c.unitSci.mul (box.countSci.mul energySci)).toScaleHi = some fee := by
      cases hm : c.mode <;> simpa [energySci, hm] using hfee
    have hfee_encl :
        unitReal * (((primeBinSet N c.stepInv j).card : ℝ) * enReal) ≤ (fee : ℝ) / (SCALE : ℝ) :=
      SciHi.toScaleHi_mem
        (SciHi.mul_mem hunit_nn (mul_nonneg (Nat.cast_nonneg _) hEn_nn) hGrid.hUnit
          (SciHi.mul_mem (Nat.cast_nonneg _) hEn_nn hBinCnt hEn_mem)) hfee'
    have hdel_term := del_term_div_XV_le c.mode (cardR := ((primeBinSet N c.stepInv j).card : ℝ))
      hN hv_pos hVN_pos hGrid.hVolLo hlo hhi
      (Nat.cast_nonneg _) hK_card (Nat.cast_nonneg _)
    have hdel_mul := (div_le_iff₀ hXV_pos).mp (hdel_term.trans hdel_encl)
    have hrem_mul := (div_le_iff₀ hXV_pos).mp (hrem_tree.trans hfee_encl)
    have hmain_mul := mul_le_mul_of_nonneg_right hmain_encl hXV_pos.le
    push_cast
    rw [add_div, add_div, add_mul, add_mul]
    linarith

theorem evalOrdinaryBin_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j rowIdx pPower : ℕ} {box : PrimeBinData} {row : OrdDpRow} {bHi : ℤ}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (_haDen : 0 < c.aDen) (_hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box) (hgetRow : dpTab.get rowIdx = some row)
    (hInCell : CellUsesRow c pPower j rowIdx)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower row = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  cases row with
  | plain dpId k gapHi countSci =>
    exact evalOrdinaryBin_plain_sound heven hN hsi hvolPos hlo hj hjHi hpPow hgetBox hgetRow hGrid hProg heval
  | folded dpId k md gapHi fCountSci fDegSci =>
    exact evalOrdinaryBin_folded_sound heven hN hsi hvolPos hlo hhi hj hjHi hpPow hgetBox hgetRow hGrid hProg heval
  | pruned md treeIdx totNoExtraHi =>
    exact evalOrdinaryBin_pruned_sound heven hN hsi hvolPos hlo hhi hj hjHi hpPow hgetBox hgetRow hInCell hGrid hProg heval

theorem evalRunLoop_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N pPower : ℕ} (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen) (hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    ∀ (remLen j rowIdx step : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ),
      c.zBin + 1 ≤ j →
      jEnd ≤ max c.yBin (c.ordCap / 2) + 1 →
      (∀ j' rowIdx', InRunLoop remLen j rowIdx step j' rowIdx' → CellUsesRow c pPower j' rowIdx') →
      evalRunLoop grids grid dpTab c
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
        pPower remLen j rowIdx step acc = some (jEnd, accEnd) →
      jEnd = j + remLen ∧
      (∑ k ∈ Finset.Ico j jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
        sievedVonMangoldtDvd c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) (q ^ pPower)) ≤
        (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
  intro remLen
  induction remLen with
  | zero =>
    intro j rowIdx step acc jEnd accEnd _ _ _ heval
    simp only [evalRunLoop, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp
  | succ r ih =>
    intro j rowIdx step acc jEnd accEnd hj hjEndHi hInCell heval
    set degS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
    set logS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
    simp only [evalRunLoop] at heval
    cases hgetB : grid.bins.get j with
    | none => simp [hgetB] at heval
    | some box =>
      cases hgetR : dpTab.get rowIdx with
      | none => simp [hgetB, hgetR] at heval
      | some row =>
        simp only [hgetB, hgetR] at heval
        cases hb : evalOrdinaryBin grids grid c degS logS box j pPower row with
        | none => simp [hb] at heval
        | some bHi =>
          simp only [hb] at heval
          have hInRest : ∀ j' rowIdx', InRunLoop r (j + 1) (rowIdx + step) step j' rowIdx' →
              CellUsesRow c pPower j' rowIdx' := fun j' rowIdx' ⟨t, ht, hj', hr'⟩ =>
            hInCell j' rowIdx' ⟨t + 1, by lia, by lia, by rw [hr', Nat.add_mul, Nat.one_mul]; lia⟩
          obtain ⟨heq_rest, hrest⟩ := ih (j + 1) (rowIdx + step) step (acc + bHi) jEnd accEnd
            (by lia) hjEndHi hInRest heval
          have hIn0 : CellUsesRow c pPower j rowIdx :=
            hInCell j rowIdx ⟨0, by lia, by simp, by simp⟩
          have hjHi : j ≤ max c.yBin (c.ordCap / 2) := by lia
          have h1 := evalOrdinaryBin_sound heven hN hsi haDen hbDen hvolPos hlo hhi hj hjHi hpPow
            hgetB hgetR hIn0 hGrid hProg hb
          refine ⟨by lia, ?_⟩
          have hIco : Finset.Ico j jEnd = insert j (Finset.Ico (j + 1) jEnd) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
          rw [hIco, Finset.sum_insert (by simp)]
          have hcast : ((bHi : ℝ) / (SCALE : ℝ)) + (((accEnd - (acc + bHi) : ℤ) : ℝ) / (SCALE : ℝ)) =
              (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) := by
            push_cast; ring
          set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
          set XV := modeVolumeX c.mode (N : ℝ) * sieveVolume N Z
          calc
            (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) +
                (∑ k ∈ Finset.Ico (j + 1) jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
                  sievedVonMangoldtDvd c.mode N Z (q ^ pPower))
                ≤ ((bHi : ℝ) / (SCALE : ℝ)) * XV + (((accEnd - (acc + bHi) : ℤ) : ℝ) / (SCALE : ℝ)) * XV := add_le_add h1 hrest
            _ = (((bHi : ℝ) / (SCALE : ℝ)) + (((accEnd - (acc + bHi) : ℤ) : ℝ) / (SCALE : ℝ))) * XV := by ring
            _ = (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) * XV := by rw [hcast]

theorem evalTokenList_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N pPower : ℕ} (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen) (hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    ∀ (toks : List ℕ) (j : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ),
      c.zBin + 1 ≤ j →
      jEnd ≤ max c.yBin (c.ordCap / 2) + 1 →
      (∀ j' rowIdx', InTokenList j toks j' rowIdx' → CellUsesRow c pPower j' rowIdx') →
      evalTokenList grids grid dpTab c
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
        pPower j acc toks = some (jEnd, accEnd) →
      jEnd = j + tokenListLen toks ∧
      (∑ k ∈ Finset.Ico j jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
        sievedVonMangoldtDvd c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) (q ^ pPower)) ≤
        (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
  have evalRunLoop_end : ∀ (remLen j rowIdx step : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ)
      (degS logS : SciHi),
      evalRunLoop grids grid dpTab c degS logS pPower remLen j rowIdx step acc = some (jEnd, accEnd) →
      jEnd = j + remLen := by
    intro remLen; induction remLen with
    | zero => intro _ _ _ _ _ _ _ _ h; simp [evalRunLoop] at h; lia
    | succ r ih =>
      intro j rowIdx step acc jEnd accEnd degS logS h
      simp only [evalRunLoop] at h
      cases hB : grid.bins.get j with
      | none => simp [hB] at h
      | some box =>
        cases hR : dpTab.get rowIdx with
        | none => simp [hB, hR] at h
        | some row =>
          simp only [hB, hR] at h
          cases hE : evalOrdinaryBin grids grid c degS logS box j pPower row with
          | none => simp [hE] at h
          | some bHi =>
            simp only [hE] at h
            have := ih (j + 1) (rowIdx + step) step (acc + bHi) jEnd accEnd degS logS h
            lia
  intro toks
  induction toks with
  | nil =>
    intro j acc jEnd accEnd _ _ _ heval
    simp only [evalTokenList, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp [tokenListLen]
  | cons tok rest ih =>
    intro j acc jEnd accEnd hj hjEndHi hInCell heval
    set degS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
    set logS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
    simp only [evalTokenList] at heval
    split_ifs at heval with hbad
    cases hrun : evalRunLoop grids grid dpTab c degS logS pPower (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc with
    | none => simp [hrun] at heval
    | some pair =>
      rcases pair with ⟨jNext, accNext⟩
      simp only [hrun] at heval
      have hjNext_eq : jNext = j + tok % 512 :=
        evalRunLoop_end (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc jNext accNext degS logS hrun
      have hIn2 : ∀ j' rowIdx', InTokenList jNext rest j' rowIdx' → CellUsesRow c pPower j' rowIdx' :=
        fun j' rowIdx' h => hInCell j' rowIdx' (Or.inr (hjNext_eq ▸ h))
      obtain ⟨h2_eq, h2_sum⟩ := ih jNext accNext jEnd accEnd (by lia) hjEndHi hIn2 heval
      have h1_le : j ≤ jNext := by lia
      have h2_le : jNext ≤ jEnd := by lia
      have hjNextHi : jNext ≤ max c.yBin (c.ordCap / 2) + 1 := by lia
      have hIn1 : ∀ j' rowIdx', InRunLoop (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) j' rowIdx' →
          CellUsesRow c pPower j' rowIdx' := fun j' rowIdx' h => hInCell j' rowIdx' (Or.inl h)
      obtain ⟨_, h1_sum⟩ := evalRunLoop_sound heven hN hsi haDen hbDen hvolPos hlo hhi hpPow
        hGrid hProg (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc jNext accNext hj hjNextHi hIn1 hrun
      refine ⟨by simp only [tokenListLen]; lia, ?_⟩
      rw [← Finset.sum_Ico_consecutive _ h1_le h2_le]
      have hcast : (((accNext - acc : ℤ) : ℝ) / (SCALE : ℝ)) + (((accEnd - accNext : ℤ) : ℝ) / (SCALE : ℝ)) =
          (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) := by
        push_cast; ring
      set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      set XV := modeVolumeX c.mode (N : ℝ) * sieveVolume N Z
      calc
        (∑ k ∈ Finset.Ico j jNext, ∑ q ∈ primeBinSet N c.stepInv k,
            sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) +
          (∑ k ∈ Finset.Ico jNext jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
            sievedVonMangoldtDvd c.mode N Z (q ^ pPower))
            ≤ (((accNext - acc : ℤ) : ℝ) / (SCALE : ℝ)) * XV +
              (((accEnd - accNext : ℤ) : ℝ) / (SCALE : ℝ)) * XV := add_le_add h1_sum h2_sum
        _ = ((((accNext - acc : ℤ) : ℝ) / (SCALE : ℝ)) + (((accEnd - accNext : ℤ) : ℝ) / (SCALE : ℝ))) * XV := by ring
        _ = (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) * XV := by rw [hcast]

theorem checkWitRunTree_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N pPower : ℕ} (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen) (hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    ∀ (t : WitRunTree) (j jEnd : ℕ) (totSum : ℤ),
      c.zBin + 1 ≤ j →
      jEnd ≤ max c.yBin (c.ordCap / 2) + 1 →
      (∀ j' rowIdx', InWitRunTree j t j' rowIdx' → CellUsesRow c pPower j' rowIdx') →
      checkWitRunTree grids grid dpTab c
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
        pPower j t = some (jEnd, totSum) →
      jEnd = j + witRunTreeLen t ∧
      (∑ k ∈ Finset.Ico j jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
        sievedVonMangoldtDvd c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) (q ^ pPower)) ≤
        ((totSum : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
  have evalRunLoop_end : ∀ (remLen j rowIdx step : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ)
      (degS logS : SciHi),
      evalRunLoop grids grid dpTab c degS logS pPower remLen j rowIdx step acc = some (jEnd, accEnd) →
      jEnd = j + remLen := by
    intro remLen; induction remLen with
    | zero => intro _ _ _ _ _ _ _ _ h; simp [evalRunLoop] at h; lia
    | succ r ih =>
      intro j rowIdx step acc jEnd accEnd degS logS h
      simp only [evalRunLoop] at h
      cases hB : grid.bins.get j with
      | none => simp [hB] at h
      | some box =>
        cases hR : dpTab.get rowIdx with
        | none => simp [hB, hR] at h
        | some row =>
          simp only [hB, hR] at h
          cases hE : evalOrdinaryBin grids grid c degS logS box j pPower row with
          | none => simp [hE] at h
          | some bHi =>
            simp only [hE] at h
            have := ih (j + 1) (rowIdx + step) step (acc + bHi) jEnd accEnd degS logS h
            lia
  have evalTokenList_end : ∀ (toks : List ℕ) (j : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ)
      (degS logS : SciHi),
      evalTokenList grids grid dpTab c degS logS pPower j acc toks = some (jEnd, accEnd) →
      jEnd = j + tokenListLen toks := by
    intro toks; induction toks with
    | nil => intro _ _ _ _ _ _ h; simp [evalTokenList] at h; simp [tokenListLen]; lia
    | cons tok rest ih =>
      intro j acc jEnd accEnd degS logS h
      simp only [evalTokenList] at h
      split_ifs at h with hbad
      cases hrun : evalRunLoop grids grid dpTab c degS logS pPower (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc with
      | none => simp [hrun] at h
      | some pair =>
        rcases pair with ⟨jNext, accNext⟩
        simp only [hrun] at h
        have h1 := evalRunLoop_end _ _ _ _ _ _ _ _ _ hrun
        have h2 := ih jNext accNext jEnd accEnd degS logS h
        simp only [tokenListLen]; lia
  have checkWitRunTree_end : ∀ (t : WitRunTree) (j jEnd : ℕ) (totSum : ℤ) (degS logS : SciHi),
      checkWitRunTree grids grid dpTab c degS logS pPower j t = some (jEnd, totSum) →
      jEnd = j + witRunTreeLen t := by
    intro t; induction t with
    | empty => intro _ _ _ _ _ h; simp [checkWitRunTree] at h; simp [witRunTreeLen]; lia
    | leaf toks => intro j jEnd totSum degS logS h; exact evalTokenList_end toks j 0 jEnd totSum degS logS h
    | branch l r ihl ihr =>
      intro j jEnd totSum degS logS h
      simp only [checkWitRunTree] at h
      cases hl : checkWitRunTree grids grid dpTab c degS logS pPower j l with
      | none => simp [hl] at h
      | some pL =>
        rcases pL with ⟨jMid, sumL⟩
        simp only [hl] at h
        cases hr : checkWitRunTree grids grid dpTab c degS logS pPower jMid r with
        | none => simp [hr] at h
        | some pR =>
          rcases pR with ⟨jR, sumR⟩
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h1 := ihl j jMid sumL degS logS hl
          have h2 := ihr jMid jR sumR degS logS hr
          simp only [witRunTreeLen]; lia
  intro t
  induction t with
  | empty =>
    intro j jEnd totSum _ _ _ heval
    simp only [checkWitRunTree, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp [witRunTreeLen]
  | leaf toks =>
    intro j jEnd totSum hj hjEndHi hInCell heval
    simp only [checkWitRunTree] at heval
    simpa only [sub_zero, witRunTreeLen] using
      evalTokenList_sound heven hN hsi haDen hbDen hvolPos hlo hhi hpPow hGrid hProg toks j 0 jEnd totSum
        hj hjEndHi hInCell heval
  | branch l r ihl ihr =>
    intro j jEnd totSum hj hjEndHi hInCell heval
    set degS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
    set logS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
    simp only [checkWitRunTree] at heval
    cases hl : checkWitRunTree grids grid dpTab c degS logS pPower j l with
    | none => simp [hl] at heval
    | some pairL =>
      rcases pairL with ⟨jMid, sumL⟩
      simp only [hl] at heval
      cases hr : checkWitRunTree grids grid dpTab c degS logS pPower jMid r with
      | none => simp [hr] at heval
      | some pairR =>
        rcases pairR with ⟨jEndR, sumR⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        have hjMid_eq : jMid = j + witRunTreeLen l := checkWitRunTree_end l j jMid sumL degS logS hl
        have hjR_eq : jEndR = jMid + witRunTreeLen r := checkWitRunTree_end r jMid jEndR sumR degS logS hr
        have h1_le : j ≤ jMid := by lia
        have h2_le : jMid ≤ jEndR := by lia
        have hjMidHi : jMid ≤ max c.yBin (c.ordCap / 2) + 1 := by lia
        have hInL : ∀ j' rowIdx', InWitRunTree j l j' rowIdx' → CellUsesRow c pPower j' rowIdx' :=
          fun j' rowIdx' h => hInCell j' rowIdx' (Or.inl h)
        have hInR : ∀ j' rowIdx', InWitRunTree jMid r j' rowIdx' → CellUsesRow c pPower j' rowIdx' :=
          fun j' rowIdx' h => hInCell j' rowIdx' (Or.inr (hjMid_eq ▸ h))
        obtain ⟨_, h1_sum⟩ := ihl j jMid sumL hj hjMidHi hInL hl
        obtain ⟨_, h2_sum⟩ := ihr jMid jEndR sumR (hj.trans h1_le) hjEndHi hInR hr
        refine ⟨by simp only [witRunTreeLen]; lia, ?_⟩
        rw [← Finset.sum_Ico_consecutive _ h1_le h2_le]
        push_cast
        rw [add_div, add_mul]
        exact add_le_add h1_sum h2_sum

theorem lowerLo_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N : ℕ} {lowerCharge : ℤ}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo) (hcap : c.zBin ≤ c.lowerCap)
    (hextra_nn : 0 ≤ c.extraHi)
    (hlfc_wf : c.lowerFoldCntSci.isWF = true) (hlfd_wf : c.lowerFoldDegSci.isWF = true)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (hchg :
      (if c.lowerMode == 0 then
        let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
        (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
      else if c.lowerMode == 1 then
        let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
        (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
      else if c.lowerMode == 2 && c.mode == .quad then
        let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
        let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
        (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
      else none) = some lowerCharge) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (((SCALE - c.lowerGapHi - lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) *
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤ sievedVonMangoldt c.mode N Z := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  set primesN := hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
  have hbase_plain := rosser_lower_sieve_bound c.mode heven hGrid.hSorted hGrid.hPrimes3 hGrid.hNodup
    hGrid.hCover (hGrid.hMaxCost.trans hcap)
  have hbase_cop := rosser_lower_sieve_bound_coprime c.mode heven hGrid.hSorted hGrid.hPrimes3 hGrid.hNodup
    hGrid.hCover (hGrid.hMaxCost.trans hcap) hGrid.foldCoprimeMod
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal :=
    mul_nonneg (div_nonneg (modeNormConst_pos c.mode).le hv_pos.le) (Real.exp_pos _).le
  have hgap_mul :
      ((1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) ≤
        modeVolumeX c.mode (N : ℝ) * sieveVolume N Z *
          (1 - (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).2 c.lowerCap) := by
    have := mul_le_mul_of_nonneg_left (by linarith [hGrid.hLowerGap] :
      1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ) ≤
        1 - (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).2 c.lowerCap) hXV_pos.le
    linarith
  have hcast : (((SCALE - c.lowerGapHi - lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) =
      1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ) - (lowerCharge : ℝ) / (SCALE : ℝ) := by
    push_cast
    rw [sub_div, sub_div, div_self hS.ne']
  rw [hcast]
  by_cases hm0 : c.lowerMode = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hchg
    obtain ⟨hc_nn, hrem_d⟩ := hProg.hPlainLower hm0
    have habs := abs_rosserDivisorSum_le_supportCount (fun d => progressionRem c.mode N d) primesN
      (mul_nonneg (div_nonneg (by exact_mod_cast hc_nn) hS.le) (Real.sqrt_nonneg _))
      true c.lowerCap hrem_d
    have hcnt_le : (rosserSupportCount true c.lowerCap primesN : ℝ) ≤
        (rosserSupportCount true c.lowerCap hGrid.allPrimes : ℝ) := by
      exact_mod_cast rosserSupportCount_filter_le (fun q => decide (¬ q.1 ∣ N))
        hGrid.allPrimes true c.lowerCap
    have hsqrt_le := sqrt_div_XV_le_unit c.mode hN hlo hv_pos hGrid.hVolLo
    have hcoeff_mem := sciHi_ofScaled12_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) le_rfl
    have hchg_encl := SciHi.toScaleHi_mem
      (SciHi.mul_mem hunit_nn (by positivity) hGrid.hUnit
        (SciHi.mul_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) (Nat.cast_nonneg _)
          hcoeff_mem (hGrid.hLowerCount hm0))) hchg
    have hrem_le :
        |rosserDivisorSum (fun d => progressionRem c.mode N d) true c.lowerCap primesN| /
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤ (lowerCharge : ℝ) / (SCALE : ℝ) :=
      calc
        |rosserDivisorSum (fun d => progressionRem c.mode N d) true c.lowerCap primesN| /
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)
            ≤ ((rosserSupportCount true c.lowerCap primesN : ℝ) *
                (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ))) /
                (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
              div_le_div_of_nonneg_right habs hXV_pos.le
        _ = (Real.sqrt (N : ℝ) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) *
              (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) *
                (rosserSupportCount true c.lowerCap primesN : ℝ)) := by ring
        _ ≤ unitReal *
              (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) *
                (rosserSupportCount true c.lowerCap hGrid.allPrimes : ℝ)) :=
              mul_le_mul hsqrt_le
                (mul_le_mul_of_nonneg_left hcnt_le (div_nonneg (by exact_mod_cast hc_nn) hS.le))
                (by positivity) hunit_nn
        _ ≤ (lowerCharge : ℝ) / (SCALE : ℝ) := hchg_encl
    have hrem_mul := (div_le_iff₀ hXV_pos).mp hrem_le
    linarith
  · by_cases hm1 : c.lowerMode = 1
    · simp only [hm1, beq_iff_eq, one_ne_zero, ↓reduceIte] at hchg
      obtain ⟨hc_nn, hfold1⟩ := hProg.hFoldedLower1 hm1
      have hlfc_nn := sciHi_val_nonneg_of_isWF hlfc_wf
      have hchg_encl := SciHi.toScaleHi_mem
        (SciHi.mul_mem hunit_nn (by positivity) hGrid.hUnit
          (SciHi.mul_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) hlfc_nn
            (sciHi_ofScaled12_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) le_rfl)
            (sciHi_self_mem_of_isWF hlfc_wf))) hchg
      have hrem_mul := (div_le_iff₀ hXV_pos).mp (hfold1.trans hchg_encl)
      linarith
    · by_cases hm2 : c.lowerMode = 2 ∧ c.mode = .quad
      · rcases hm2 with ⟨hm2, hquad⟩
        simp only [hm2, hquad, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          ↓reduceIte] at hchg
        have hfold2 := hProg.hFoldedLower2 hm2 hquad
        have h35_ge : (0 : ℝ) ≤ ((GridI.ofRatParts 3 5).hi : ℝ) / (SCALE : ℝ) :=
          le_trans (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)
            (by simpa using (GridI.ofRatParts_mem 3 (by norm_num : 0 < 5)).2)
        have hbc_nn : (0 : ℝ) ≤ (((GridI.ofRatParts 3 5).hi + c.extraHi : ℤ) : ℝ) / (SCALE : ℝ) := by
          push_cast; rw [add_div]
          exact add_nonneg h35_ge (div_nonneg (by exact_mod_cast hextra_nn) hS.le)
        have hlfc_nn := sciHi_val_nonneg_of_isWF hlfc_wf
        have hlfd_nn := sciHi_val_nonneg_of_isWF hlfd_wf
        have hdc_nn : 0 ≤ modeDegSlope .quad c.stepInv := by
          unfold modeDegSlope modeLogSlope; positivity
        have hdc_mem := degSlope_mem .quad hsi
        have hchg_encl := SciHi.toScaleHi_mem
          (SciHi.mul_mem hunit_nn (by positivity) hGrid.hUnit
            (sciHi_add_mem (mul_nonneg hbc_nn hlfc_nn) (mul_nonneg hdc_nn hlfd_nn)
              (SciHi.mul_mem hbc_nn hlfc_nn (sciHi_ofScaled12_mem hbc_nn le_rfl) (sciHi_self_mem_of_isWF hlfc_wf))
              (SciHi.mul_mem hdc_nn hlfd_nn hdc_mem (sciHi_self_mem_of_isWF hlfd_wf)))) hchg
        have hrem_mul := (div_le_iff₀ hXV_pos).mp (hfold2.trans hchg_encl)
        linarith
      · have hnone : (c.lowerMode == 0) = false ∧ (c.lowerMode == 1) = false ∧
            (c.lowerMode == 2 && c.mode == .quad) = false := by
          refine ⟨beq_false_of_ne hm0, beq_false_of_ne hm1, ?_⟩
          by_cases h2 : c.lowerMode = 2
          · have hnq : c.mode ≠ .quad := fun hq => hm2 ⟨h2, hq⟩
            simp [h2, hnq]
          · simp [h2]
        simp [hnone.1, hnone.2.1, hnone.2.2] at hchg

def certOrdinaryLo (grids : SharedPrimeGrids) (dpTab : DpRowTab) (c : FiniteCellCert) : Option Int := do
  let grid ← findPrimeGrid grids c.stepInv
  let lowerChgOpt : Option Int :=
    if c.lowerMode == 0 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
    else if c.lowerMode == 1 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
    else if c.lowerMode == 2 && c.mode == .quad then
      let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
      let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
    else none
  let lowerCharge ← lowerChgOpt
  let lowerLo := SCALE - c.lowerGapHi - lowerCharge
  let degSlopeSci : SciHi := match c.mode with
    | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
    | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
  let logSlopeSci : SciHi := match c.mode with
    | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
    | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
  let (jEndFirst, firstSum) ←
    checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci 1 (c.zBin + 1) c.firstWits
  if jEndFirst != c.yBin + 1 then none else
  let subtractionHi := ceilDiv firstSum 2
  let sqCutoff := c.ordCap / 2
  if sqCutoff < c.zBin then none else
  let (jEndSq, sqSum) ←
    checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci 2 (c.zBin + 1) c.squareWits
  if jEndSq != sqCutoff + 1 then none else
  let endHi := c.tailHi + c.endpointOrdHi
  some (lowerLo - subtractionHi - sqSum - endHi)

structure CheckedCellData (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert) where
  grid         : SharedPrimeGrid
  hFindGrid    : findPrimeGrid grids c.stepInv = some grid
  haDen        : 0 < c.aDen
  hbDen        : 0 < c.bDen
  hstepInv     : 0 < c.stepInv
  ha42         : 4283 * c.aDen ≤ c.aNum * 100
  hab          : c.aNum * c.bDen < c.bNum * c.aDen
  hz_pos       : 0 < c.zBin
  hz_lt_y      : c.zBin < c.yBin
  hy_le_cap    : c.yBin ≤ c.ordCap
  hb_lt_z3y    : c.bNum * c.stepInv < (c.zBin + 3 * c.yBin) * c.bDen
  hvolPos      : 0 < c.volumeLo
  hextra_nn    : 0 ≤ c.extraHi
  hlowerCap_ge : c.zBin ≤ c.lowerCap
  hlfc_wf      : c.lowerFoldCntSci.isWF = true
  hlfd_wf      : c.lowerFoldDegSci.isWF = true
  lowerCharge  : ℤ
  hLowerChg    :
    (if c.lowerMode == 0 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
    else if c.lowerMode == 1 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
    else if c.lowerMode == 2 && c.mode == .quad then
      let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
      let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
    else none) = some lowerCharge
  firstSum     : ℤ
  hFirstWits   :
    checkWitRunTree grids grid dpTab c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      1 (c.zBin + 1) c.firstWits = some (c.yBin + 1, firstSum)
  hSqCut       : c.zBin ≤ c.ordCap / 2
  sqSum        : ℤ
  hSqWits      :
    checkWitRunTree grids grid dpTab c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      2 (c.zBin + 1) c.squareWits = some (c.ordCap / 2 + 1, sqSum)
  ordinaryLo   : ℤ
  hOrdEq       : ordinaryLo = (SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum - (c.tailHi + c.endpointOrdHi)
  hCertOrd     : certOrdinaryLo grids dpTab c = some ordinaryLo
  totMainHi    : ℤ
  totRemHi     : ℤ
  totEndHi     : ℤ
  hSwitch      : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi)
  hNetEq       : c.netMarginLo = ordinaryLo - totMainHi - totRemHi - totEndHi
  hNetPos      : 0 < c.netMarginLo

private theorem of_ite_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hP : P
  · simp [hP] at h
  · exact ⟨hP, by simpa [hP] using h⟩

theorem checkCellCert_extract {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true) :
    Nonempty (CheckedCellData grids dpTab envTab qrTab c) := by
  unfold checkCellCert at hchk
  obtain ⟨h1, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h2, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h3, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h4, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h6, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h11, hchk⟩ := of_ite_false_eq_true hchk
  have ⟨haDen, hbDen, hsi⟩ : 0 < c.aDen ∧ 0 < c.bDen ∧ 0 < c.stepInv := by
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
    exact ⟨Nat.pos_of_ne_zero h1.1.1.1, Nat.pos_of_ne_zero h1.1.1.2, Nat.pos_of_ne_zero h1.1.2⟩
  have ha42 : 4283 * c.aDen ≤ c.aNum * 100 := le_of_not_gt h2
  have hab : c.aNum * c.bDen < c.bNum * c.aDen := lt_of_not_ge h3
  have ⟨hz_pos, hz_lt_y, hy_le_cap⟩ : 0 < c.zBin ∧ c.zBin < c.yBin ∧ c.yBin ≤ c.ordCap := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at h4
    exact ⟨h4.1.1, h4.1.2, h4.2⟩
  have hb_lt_z3y : c.bNum * c.stepInv < (c.zBin + 3 * c.yBin) * c.bDen := lt_of_not_ge h6
  have ⟨hlfc_wf, hlfd_wf⟩ : c.lowerFoldCntSci.isWF = true ∧ c.lowerFoldDegSci.isWF = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h11
    exact ⟨h11.1.2, h11.2⟩
  cases hfg : findPrimeGrid grids c.stepInv with
  | none => simp [hfg] at hchk
  | some grid =>
    simp only [hfg] at hchk
    obtain ⟨h12, hchk⟩ := of_ite_false_eq_true hchk
    obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
    obtain ⟨h14, hchk⟩ := of_ite_false_eq_true hchk
    have ⟨hvolPos, hextra_nn⟩ : 0 < c.volumeLo ∧ 0 ≤ c.extraHi := by
      simp only [Bool.or_eq_true, bleInt_eq, bltInt_eq, decide_eq_true_eq, not_or, not_le, not_lt] at h12
      exact ⟨h12.1.1, h12.1.2⟩
    have hlowerCap_ge : c.zBin ≤ c.lowerCap := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at h14
      exact h14.1
    cases hlc : (if c.lowerMode == 0 then
          (c.unitSci.mul ((SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)).mul c.lowerCountSci)).toScaleHi
        else if c.lowerMode == 1 then
          (c.unitSci.mul ((SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)).mul c.lowerFoldCntSci)).toScaleHi
        else if c.lowerMode == 2 && c.mode == .quad then
          (c.unitSci.mul (((SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)).mul c.lowerFoldCntSci).add
            ((SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi).mul c.lowerFoldDegSci))).toScaleHi
        else none) with
    | none =>
      rw [hlc] at hchk; dsimp only at hchk; cases hchk
    | some lowerCharge =>
      rw [hlc] at hchk; dsimp only at hchk
      have hfinish : ∀ (degS logS : SciHi) (firstSum sqSum totMainHi totRemHi totEndHi : ℤ),
          degS = (match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi) →
          logS = (match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) →
          checkWitRunTree grids grid dpTab c degS logS 1 (c.zBin + 1) c.firstWits =
            some (c.yBin + 1, firstSum) →
          ¬ c.ordCap / 2 < c.zBin →
          checkWitRunTree grids grid dpTab c degS logS 2 (c.zBin + 1) c.squareWits =
            some (c.ordCap / 2 + 1, sqSum) →
          foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 =
            some (totMainHi, totRemHi, totEndHi) →
          c.netMarginLo = ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
            (c.tailHi + c.endpointOrdHi)) - totMainHi - totRemHi - totEndHi →
          0 < c.netMarginLo →
          Nonempty (CheckedCellData grids dpTab envTab qrTab c) := by
        intro degS logS firstSum sqSum totMainHi totRemHi totEndHi hdeg hlog hfw hsqc hsw hfsg hNetEq hNetPos
        subst hdeg; subst hlog
        have hSqCut : c.zBin ≤ c.ordCap / 2 := le_of_not_gt hsqc
        have hCertOrd : certOrdinaryLo grids dpTab c =
            some ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
              (c.tailHi + c.endpointOrdHi)) := by
          unfold certOrdinaryLo
          dsimp only [Bind.bind, Option.bind]
          rw [hfg]; dsimp only
          rw [hlc]; dsimp only
          cases hm : c.mode <;> (
            simp only [hm] at hfw hsw ⊢
            rw [hfw]; dsimp only
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsqc]
            rw [hsw]; dsimp only
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
        exact ⟨{
          grid := grid
          hFindGrid := hfg
          haDen := haDen
          hbDen := hbDen
          hstepInv := hsi
          ha42 := ha42
          hab := hab
          hz_pos := hz_pos
          hz_lt_y := hz_lt_y
          hy_le_cap := hy_le_cap
          hb_lt_z3y := hb_lt_z3y
          hvolPos := hvolPos
          hextra_nn := hextra_nn
          hlowerCap_ge := hlowerCap_ge
          hlfc_wf := hlfc_wf
          hlfd_wf := hlfd_wf
          lowerCharge := lowerCharge
          hLowerChg := hlc
          firstSum := firstSum
          hFirstWits := by cases hm : c.mode <;> simpa [hm] using hfw
          hSqCut := hSqCut
          sqSum := sqSum
          hSqWits := by cases hm : c.mode <;> simpa [hm] using hsw
          ordinaryLo := (SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
            (c.tailHi + c.endpointOrdHi)
          hOrdEq := rfl
          hCertOrd := hCertOrd
          totMainHi := totMainHi
          totRemHi := totRemHi
          totEndHi := totEndHi
          hSwitch := hfsg
          hNetEq := hNetEq
          hNetPos := hNetPos
        }⟩
      cases hm : c.mode
      · simp only [hm] at hchk
        cases hfw : checkWitRunTree grids grid dpTab c
            (SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi)
            (SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi) 1 (c.zBin + 1) c.firstWits with
        | none => rw [hfw] at hchk; dsimp only at hchk; cases hchk
        | some pair1 =>
          rcases pair1 with ⟨jEnd1, firstSum⟩
          rw [hfw] at hchk; dsimp only at hchk
          obtain ⟨hje1, hchk1⟩ := of_ite_false_eq_true hchk
          obtain ⟨hsqc, hchk2⟩ := of_ite_false_eq_true hchk1
          have hj1_eq : jEnd1 = c.yBin + 1 := by simpa using hje1
          subst hj1_eq
          cases hsw : checkWitRunTree grids grid dpTab c
              (SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi)
              (SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi) 2 (c.zBin + 1) c.squareWits with
          | none => rw [hsw] at hchk2; dsimp only at hchk2; cases hchk2
          | some pair2 =>
            rcases pair2 with ⟨jEnd2, sqSum⟩
            rw [hsw] at hchk2; dsimp only at hchk2
            obtain ⟨hje2, hchk3⟩ := of_ite_false_eq_true hchk2
            have hj2_eq : jEnd2 = c.ordCap / 2 + 1 := by simpa using hje2
            subst hj2_eq
            cases hfsg : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 with
            | none => rw [hfsg] at hchk3; dsimp only at hchk3; cases hchk3
            | some triple =>
              rcases triple with ⟨totMainHi, totRemHi, totEndHi⟩
              rw [hfsg] at hchk3; dsimp only at hchk3
              obtain ⟨hnet, hchk4⟩ := of_ite_false_eq_true hchk3
              have hNetEq : c.netMarginLo =
                  ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
                    (c.tailHi + c.endpointOrdHi)) - totMainHi - totRemHi - totEndHi := by
                simpa using hnet
              simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq] at hchk4
              exact hfinish _ _ firstSum sqSum totMainHi totRemHi totEndHi
                (by simp [hm]) (by simp [hm]) hfw hsqc hsw hfsg hNetEq (hNetEq ▸ hchk4.1)
      · simp only [hm] at hchk
        cases hfw : checkWitRunTree grids grid dpTab c
            (SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
            (SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) 1 (c.zBin + 1) c.firstWits with
        | none => rw [hfw] at hchk; dsimp only at hchk; cases hchk
        | some pair1 =>
          rcases pair1 with ⟨jEnd1, firstSum⟩
          rw [hfw] at hchk; dsimp only at hchk
          obtain ⟨hje1, hchk1⟩ := of_ite_false_eq_true hchk
          obtain ⟨hsqc, hchk2⟩ := of_ite_false_eq_true hchk1
          have hj1_eq : jEnd1 = c.yBin + 1 := by simpa using hje1
          subst hj1_eq
          cases hsw : checkWitRunTree grids grid dpTab c
              (SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
              (SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) 2 (c.zBin + 1) c.squareWits with
          | none => rw [hsw] at hchk2; dsimp only at hchk2; cases hchk2
          | some pair2 =>
            rcases pair2 with ⟨jEnd2, sqSum⟩
            rw [hsw] at hchk2; dsimp only at hchk2
            obtain ⟨hje2, hchk3⟩ := of_ite_false_eq_true hchk2
            have hj2_eq : jEnd2 = c.ordCap / 2 + 1 := by simpa using hje2
            subst hj2_eq
            cases hfsg : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 with
            | none => rw [hfsg] at hchk3; dsimp only at hchk3; cases hchk3
            | some triple =>
              rcases triple with ⟨totMainHi, totRemHi, totEndHi⟩
              rw [hfsg] at hchk3; dsimp only at hchk3
              obtain ⟨hnet, hchk4⟩ := of_ite_false_eq_true hchk3
              have hNetEq : c.netMarginLo =
                  ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
                    (c.tailHi + c.endpointOrdHi)) - totMainHi - totRemHi - totEndHi := by
                simpa using hnet
              simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq] at hchk4
              exact hfinish _ _ firstSum sqSum totMainHi totRemHi totEndHi
                (by simp [hm]) (by simp [hm]) hfw hsqc hsw hfsg hNetEq (hNetEq ▸ hchk4.1)

theorem ordinary_cert_sound_strict
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {ordinaryLo : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hord : certOrdinaryLo grids dpTab c = some ordinaryLo)
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    ((ordinaryLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
      ordinaryScore c.mode N Z Y -
        (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) := by
  intro Z Y
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hgrid_eq : d.grid = grid := Option.some.inj (d.hFindGrid.symm.trans hfg)
  subst hgrid_eq
  have hord_eq : d.ordinaryLo = ordinaryLo := Option.some.inj (d.hCertOrd.symm.trans hord)
  subst hord_eq

  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
    rw [div_le_div_iff₀ (by norm_num) haDenR]
    exact_mod_cast d.ha42
  have hlogN_ge42 : (42 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlogN_ge42; linarith
  have hN4 : 4 ≤ N := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 42 ≤ (N : ℝ) := by
      calc
        (2 : ℝ) ^ 42 ≤ (Real.exp 1) ^ 42 := pow_le_pow_left₀ (by norm_num) hexp1 42
        _ = Real.exp 42 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (N : ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hN_pos)).mp hlogN_ge42
    have h4R : (4 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hpow
    exact_mod_cast h4R
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos

  have hLow := lowerLo_sound heven hN_pos d.hstepInv d.hvolPos d.hlowerCap_ge d.hextra_nn
    d.hlfc_wf d.hlfd_wf hlo hGrid hProg d.hLowerChg

  have hFirst_tree := (checkWitRunTree_sound heven hN_pos d.hstepInv d.haDen d.hbDen d.hvolPos
    hlo hhi (Or.inl rfl) hGrid hProg c.firstWits (c.zBin + 1) (c.yBin + 1) d.firstSum
    le_rfl (by lia) (fun _ _ h => Or.inl ⟨rfl, h⟩) d.hFirstWits).2
  have hFirst_med :
      (1 / 2 : ℝ) * (∑ q ∈ mediumPrimesReal N Z Y,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight c.mode N p) ≤
        ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
    rw [sum_mediumPrimes_eq_sum_bins d.hstepInv d.hz_lt_y.le]
    have hvm_le :
        (∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight c.mode N p) ≤
        ∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
          sievedVonMangoldtDvd c.mode N Z (q ^ 1) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => ?_
      simpa only [pow_one] using sum_sievedPrimes_dvd_le_vonMangoldt c.mode (Z := Z) q
    have hdiv :
        (1 / 2 : ℝ) *
          ((∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
            sievedVonMangoldtDvd c.mode N Z (q ^ 1)) /
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) ≤
          ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) :=
      half_le_ceilDiv_two_scale ((div_le_iff₀ hXV_pos).mpr hFirst_tree)
    have hmul := (div_le_iff₀ hXV_pos).mp (by
      calc
        ((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
            sievedVonMangoldtDvd c.mode N Z (q ^ 1))) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)
            = (1 / 2 : ℝ) * ((∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
                sievedVonMangoldtDvd c.mode N Z (q ^ 1)) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) := by ring
        _ ≤ ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) := hdiv)
    linarith

  have hSq_tree := (checkWitRunTree_sound heven hN_pos d.hstepInv d.haDen d.hbDen d.hvolPos
    hlo hhi (Or.inr rfl) hGrid hProg c.squareWits (c.zBin + 1) (c.ordCap / 2 + 1) d.sqSum
    le_rfl (by lia) (fun _ _ h => Or.inr ⟨rfl, h⟩) d.hSqWits).2
  have hSq_bins :
      (∑ j ∈ Finset.Ico (c.zBin + 1) (c.ordCap / 2 + 1), ∑ q ∈ primeBinSet N c.stepInv j,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight c.mode N p) ≤
        ((d.sqSum : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
    calc
      (∑ j ∈ Finset.Ico (c.zBin + 1) (c.ordCap / 2 + 1), ∑ q ∈ primeBinSet N c.stepInv j,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight c.mode N p)
          ≤ ∑ j ∈ Finset.Ico (c.zBin + 1) (c.ordCap / 2 + 1), ∑ q ∈ primeBinSet N c.stepInv j,
              sievedVonMangoldtDvd c.mode N Z (q ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ =>
              sum_sievedPrimes_dvd_le_vonMangoldt c.mode (Z := Z) (q ^ 2)
      _ ≤ ((d.sqSum : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := hSq_tree
  have hSq_tail_raw := unsieved_square_tail_bound c.mode heven hN4 (Z := Z)
    (T := Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ)))
  have hSq_tail_main :
      (Real.log (N : ℝ) / 2) *
        (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
          (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX c.mode (N : ℝ) ≤
        ((c.tailHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
    have hsum_nn : 0 ≤ ∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
        (1 : ℝ) / ((q : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
    have hX_pos := modeVolumeX_pos c.mode hNR
    have hb_nn : 0 ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) / 2 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal) *
        sieveVolume N Z := by
      have hratio : 1 ≤ sieveVolume N Z / hGrid.volReal :=
        (one_le_div hv_pos).mpr hGrid.hVolLo
      calc
        Real.log (N : ℝ) / 2 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / 2 := by linarith
        _ = (((c.bNum : ℝ) / (c.bDen : ℝ)) / 2) * 1 := (mul_one _).symm
        _ ≤ (((c.bNum : ℝ) / (c.bDen : ℝ)) / 2) * (sieveVolume N Z / hGrid.volReal) :=
              mul_le_mul_of_nonneg_left hratio (by linarith)
        _ = ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal) * sieveVolume N Z := by ring
    calc
      (Real.log (N : ℝ) / 2) *
          (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
            (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX c.mode (N : ℝ)
          ≤ (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal) * sieveVolume N Z) *
            (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
              (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX c.mode (N : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hX_pos.le
            exact mul_le_mul_of_nonneg_right h1 hsum_nn
      _ = ((((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal)) *
            (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
              (1 : ℝ) / ((q : ℝ) ^ 2))) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by ring
      _ ≤ ((c.tailHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
            mul_le_mul_of_nonneg_right hGrid.hTail hXV_pos.le

  have hVM_diff := vonMangoldt_sub_sievedPrimes_le c.mode (by lia : 2 ≤ N) (Z := Z)
  have hNm1_le : (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) ≤
      modeWeightMax c.mode * Real.log (N : ℝ) := by
    split_ifs with hc
    · exact primeShiftWeight_le_max_log c.mode hc.1.one_le (Nat.sub_le N 1)
    · exact mul_nonneg (modeWeightMax_pos c.mode).le (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N)))
  have hEnd_bound :
      modeWeightMax c.mode * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ) ≤
        ((c.endpointOrdHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
    (endpoint_discrepancy_le c.mode ha42R hlo hv_pos hGrid.hVolLo).trans
      (mul_le_mul_of_nonneg_right hGrid.hEndpoint hXV_pos.le)

  unfold ordinaryScore
  rw [sum_largePrimes_eq_sum_bins_add_tail d.hstepInv d.hSqCut]
  have hord_cast : ((d.ordinaryLo : ℝ) / (SCALE : ℝ)) =
      (((SCALE - c.lowerGapHi - d.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) -
      ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) -
      (d.sqSum : ℝ) / (SCALE : ℝ) -
      (c.tailHi : ℝ) / (SCALE : ℝ) -
      (c.endpointOrdHi : ℝ) / (SCALE : ℝ) := by
    rw [d.hOrdEq]
    push_cast
    ring
  rw [hord_cast]
  linarith

theorem ordinary_cert_sound
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {ordinaryLo : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hord : certOrdinaryLo grids dpTab c = some ordinaryLo)
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    ((ordinaryLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
      ordinaryScore c.mode N Z Y := by
  have hstr := ordinary_cert_sound_strict hchk hfg hord heven hlo hhi hGrid hProg
  have hnn : 0 ≤ (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) := by
    split_ifs with hc
    · exact primeShiftWeight_nonneg c.mode hc.1.one_le (Nat.sub_le N 1)
    · exact le_rfl
  dsimp only at hstr ⊢
  linarith

theorem cell_chen_1p2_of_ordinary_and_switched
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (hSwBound :
      let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
      switchedTripleSum c.mode N Z Y ≤
        (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) :
    ∃ p m : ℕ, p.Prime ∧ p + m = N ∧ 2 ≤ m ∧ omegaMult m ≤ 2 ∧
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r) := by
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hgrid_eq : d.grid = grid := Option.some.inj (d.hFindGrid.symm.trans hfg)
  subst hgrid_eq
  have hsw_eq : (d.totMainHi, d.totRemHi, d.totEndHi) = (totMainHi, totRemHi, totEndHi) :=
    Option.some.inj (d.hSwitch.symm.trans hsw)
  rcases Prod.mk.inj hsw_eq with ⟨rfl, hsw2⟩
  rcases Prod.mk.inj hsw2 with ⟨rfl, rfl⟩
  set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
  set Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
  have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr d.hstepInv
  have hbDenR : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr d.hbDen
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have hZ1 : 1 ≤ Z := Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hsiR.le)
  have hZY : Z ≤ Y := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast d.hz_lt_y.le) hsiR.le)
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) haDenR]; exact_mod_cast d.ha42
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlo; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hb_lt : (c.bNum : ℝ) / (c.bDen : ℝ) <
      (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) := by
    have hnat : ((c.bNum * c.stepInv : ℕ) : ℝ) < (((c.zBin + 3 * c.yBin) * c.bDen : ℕ) : ℝ) := by
      exact_mod_cast d.hb_lt_z3y
    push_cast at hnat
    have hdiv : (c.bNum : ℝ) / (c.bDen : ℝ) < ((c.zBin : ℝ) + 3 * (c.yBin : ℝ)) / (c.stepInv : ℝ) := by
      rw [div_lt_div_iff₀ hbDenR hsiR]; linarith
    have heq : ((c.zBin : ℝ) + 3 * (c.yBin : ℝ)) / (c.stepInv : ℝ) =
        (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) := by ring
    linarith
  have hNY : (N : ℝ) < Z * Y ^ 3 := by
    have hlog_lt : Real.log (N : ℝ) <
        (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) :=
      lt_of_le_of_lt hhi hb_lt
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hNR, Real.exp_add, show (3 : ℝ) * ((c.yBin : ℝ) / (c.stepInv : ℝ)) =
      ((3 : ℕ) : ℝ) * ((c.yBin : ℝ) / (c.stepInv : ℝ)) by push_cast; rfl, Real.exp_nat_mul] at hexp_lt
    exact hexp_lt
  have hOrd := ordinary_cert_sound_strict hchk hfg d.hCertOrd heven hlo hhi hGrid hProg
  have hChen := chen_pointwise_weighted_strict_ineq c.mode hZ1 hZY hNY
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) (sieveVolume_pos_of_even heven Z)
  have hnet_posR : (0 : ℝ) < (c.netMarginLo : ℝ) / (SCALE : ℝ) :=
    div_pos (by exact_mod_cast d.hNetPos) SCALE_real_pos
  have hnet_cast : ((c.netMarginLo : ℝ) / (SCALE : ℝ)) =
      ((d.ordinaryLo : ℝ) / (SCALE : ℝ)) -
        (((d.totMainHi + d.totRemHi + d.totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) := by
    rw [d.hNetEq]; push_cast; ring
  have hpos_count : 0 < weightedChenCountStrict c.mode N := by
    have h1 : ((c.netMarginLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
        weightedChenCountStrict c.mode N := by
      rw [hnet_cast]
      dsimp only at hOrd hSwBound
      linarith
    exact lt_of_lt_of_le (mul_pos hnet_posR hXV_pos) h1
  exact exists_prime_add_prime_or_semiprime_of_strict_pos hpos_count

end

end BuchstabSwitchingK2.FiniteSlabs
