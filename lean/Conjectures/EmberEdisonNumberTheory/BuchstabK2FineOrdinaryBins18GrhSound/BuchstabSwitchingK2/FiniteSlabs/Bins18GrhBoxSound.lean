import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas. Adapted for Goldbach Proofs.
Source BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean, release/v3.0.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

lemma checkGrh18Box_sound {stepInv j eHi omHi em2Hi em2Lo : ℕ} {ev emu emv : Sci36} {b : PrimeBin18}
    (hPsi : PsiSchoenfeldBound19)
    (hc : GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo)
    (hlo19 : 19 ≤ binLo stepInv j)
    (hEv : Real.exp (binHi stepInv j) ≤ sci36Val ev)
    (hEmu : Real.exp (-(binLo stepInv j / 2)) ≤ sci36Val emu)
    (hEmv : Real.exp (-(binHi stepInv j / 2)) ≤ sci36Val emv)
    (hchk : checkGrh18Box stepInv j omHi em2Hi em2Lo ev emu emv b = true) :
    PrimeBin18Valid stepInv j b := by
  have hs : 0 < stepInv := hc.hstep
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo19; rw [le_div_iff₀ hsR] at hlo19
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo19
    lia
  set k := j - 1
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hM36_nat : 0 < M36 := by unfold M36; decide
  have hM36_pos : (0 : ℝ) < (M36 : ℝ) := Nat.cast_pos.mpr hM36_nat
  have hE8_pos : (0 : ℝ) < (E8 : ℝ) := by unfold E8; norm_num
  have hM36_eq : (M36 : ℝ) = (S28 : ℝ) * (E8 : ℝ) := by unfold M36 S28 E8; norm_num
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hj_cast]
  have huv : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
    have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
    linarith
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]
    dsimp only [k] at hkR ⊢
    field_simp [hkR.ne']
  unfold checkGrh18Box at hchk
  simp only [Bool.and_eq_true, List.isEmpty_iff, bleInt_eq, Nat.ble_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hempty, hExpU⟩, hExpV⟩, hokCnt⟩, hmassNN⟩, hokMass⟩, hsurvPos⟩, hokSurvR⟩, hokSurv⟩
  set shV := (-36 - emv.exp10).toNat
  set shU := (-36 - emu.exp10).toNat
  set p10V := 10 ^ shV
  set p10U := 10 ^ shU
  have hp10V_pos : 0 < p10V := Nat.pow_pos (by decide)
  have hp10U_pos : 0 < p10U := Nat.pow_pos (by decide)
  have hp10VR : (0 : ℝ) < (p10V : ℝ) := Nat.cast_pos.mpr hp10V_pos
  have hp10UR : (0 : ℝ) < (p10U : ℝ) := Nat.cast_pos.mpr hp10U_pos
  have hEmv_div : Real.exp (-(binHi stepInv j / 2)) ≤ (emv.mant : ℝ) / ((M36 : ℝ) * (p10V : ℝ)) := by
    have hp : (p10V : ℝ) = (10 : ℝ) ^ (-36 - emv.exp10).toNat := by dsimp [p10V, shV]; push_cast; rfl
    rw [hp]; rwa [sci36Val_eq_div_pow10 hExpV] at hEmv
  have hEmu_div : Real.exp (-(binLo stepInv j / 2)) ≤ (emu.mant : ℝ) / ((M36 : ℝ) * (p10U : ℝ)) := by
    have hp : (p10U : ℝ) = (10 : ℝ) ^ (-36 - emu.exp10).toNat := by dsimp [p10U, shU]; push_cast; rfl
    rw [hp]; rwa [sci36Val_eq_div_pow10 hExpU] at hEmu
  have hEmu_sq : Real.exp (-binLo stepInv j) ≤ ((emu.mant * emu.mant : ℕ) : ℝ) / (((M36 : ℝ) * (p10U : ℝ)) ^ 2) := by
    have hsq : Real.exp (-binLo stepInv j) = Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(binLo stepInv j / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hm := mul_le_mul hEmu_div hEmu_div (Real.exp_pos _).le (by positivity)
    rw [div_mul_div_comm] at hm
    rw [sq ((M36 : ℝ) * (p10U : ℝ))]
    push_cast; exact hm
  -- Count bound
  have hRestCount : SciHi18.MemUpper
      ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset).card : ℝ)
      b.restCountHi := by
    rw [hempty, List.toFinset_nil, Finset.sdiff_empty]
    by_cases hbm : 0 ≤ b.restCountHi.mant
    · simp only [hbm, ↓reduceIte] at hokCnt
      refine ⟨hbm, ?_⟩
      set cntErr36 := ceilDiv36 (199 * emv.mant * (j * j * M36 + k * k * em2Hi))
        (5000 * stepInv * stepInv * M36 * p10V)
      have hcnt_psi := oddPrimeBinCount_le_of_psi hPsi hlo19 huv
      unfold oddPrimeBinCount at hcnt_psi
      have hsub_half : (binHi stepInv j - binLo stepInv j) / 2 = 1 / (2 * (stepInv : ℝ)) := by
        rw [hhi_sub_lo]; field_simp [hsR.ne']
      have hterm_err : (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
          (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) ≤
          (cntErr36 : ℝ) / (M36 : ℝ) := by
        rw [hsub_half]
        have hbr : binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
            ((j * j * M36 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M36 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hc.hEmHi (sq_nonneg (binLo stepInv j))
          have h2 : binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * ((em2Hi : ℝ) / (M36 : ℝ)) =
              ((j * j * M36 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M36 : ℝ)) := by
            unfold binHi binLo; dsimp [k]; push_cast; field_simp [hsR.ne', hM36_pos.ne']
          linarith
        have hbr_nn : 0 ≤ binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by positivity
        have hcd := le_ceilDiv36_real (199 * emv.mant * (j * j * M36 + k * k * em2Hi))
          (5000 * stepInv * stepInv * M36 * p10V) (by positivity)
        calc (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
              (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))))
            ≤ (199 / 5000 : ℝ) * ((emv.mant : ℝ) / ((M36 : ℝ) * (p10V : ℝ))) *
                (((j * j * M36 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M36 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hEmv_div (by norm_num)) hbr hbr_nn (by positivity)
          _ = (((199 * emv.mant * (j * j * M36 + k * k * em2Hi) : ℕ) : ℝ) /
                ((5000 * stepInv * stepInv * M36 * p10V : ℕ) : ℝ)) / (M36 : ℝ) := by
              push_cast; field_simp [hsR.ne', hM36_pos.ne', hp10VR.ne']
          _ ≤ (cntErr36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
      have hom : 1 - Real.exp (-(binHi stepInv j - binLo stepInv j)) ≤ (omHi : ℝ) / (M36 : ℝ) := by
        rw [hhi_sub_lo]; exact hc.hOM
      have htot_br : (1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
          (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) ≤
          ((omHi + cntErr36 : ℕ) : ℝ) / (M36 : ℝ) := by
        push_cast; rw [add_div]; linarith
      have htot_nn : 0 ≤ (1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
          (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) := by
        have h1 : Real.exp (-(binHi stepInv j - binLo stepInv j)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h2 : 0 ≤ (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) := by positivity
        linarith
      have hstep1 : ((oddPrimesInBin (binLo stepInv j) (binHi stepInv j)).card : ℝ) ≤
          ((ev.mant * (omHi + cntErr36) * stepInv : ℕ) : ℝ) / ((M36 * k : ℕ) : ℝ) * (10 : ℝ) ^ ev.exp10 := by
        have hlo_eq : binLo stepInv j = (k : ℝ) / (stepInv : ℝ) := by unfold binLo; rfl
        have hnum := mul_le_mul hEv htot_br htot_nn (by unfold sci36Val; positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ binLo stepInv j by linarith)
        refine hcnt_psi.trans (hdiv.trans ?_)
        unfold sci36Val; rw [hlo_eq]; push_cast
        have : (ev.mant : ℝ) * (10 : ℝ) ^ ev.exp10 * (((omHi : ℝ) + (cntErr36 : ℝ)) / (M36 : ℝ)) /
            ((k : ℝ) / (stepInv : ℝ)) =
            (ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ) / ((M36 : ℝ) * (k : ℝ)) *
              (10 : ℝ) ^ ev.exp10 := by field_simp [hsR.ne', hkR.ne', hM36_pos.ne']
        exact this.le
      have htoNat : ((b.restCountHi.mant.toNat : ℕ) : ℝ) = (b.restCountHi.mant : ℝ) := by
        have : (b.restCountHi.mant.toNat : ℤ) = b.restCountHi.mant := Int.toNat_of_nonneg hbm
        exact_mod_cast this
      have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
      unfold SciHi18.val
      refine hstep1.trans ?_
      rw [mul_comm _ ((10 : ℝ) ^ ev.exp10), mul_div_assoc', div_le_iff₀ (by positivity)]
      by_cases hexp : ev.exp10 ≤ b.restCountHi.exp10
      · simp only [hexp, ↓reduceIte, Nat.ble_eq] at hokCnt
        have hR : ((ev.mant * (omHi + cntErr36) * stepInv : ℕ) : ℝ) ≤
            ((b.restCountHi.mant.toNat * M36 * k : ℕ) : ℝ) * (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat := by
          exact_mod_cast hokCnt
        have hdiff : ((b.restCountHi.exp10 - ev.exp10).toNat : ℤ) = b.restCountHi.exp10 - ev.exp10 :=
          Int.toNat_of_nonneg (by lia)
        have hpow : (10 : ℝ) ^ ev.exp10 * (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat =
            (10 : ℝ) ^ b.restCountHi.exp10 := by
          rw [← zpow_natCast, hdiff, ← zpow_add₀ h10_pos.ne']; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hR (zpow_nonneg h10_pos.le ev.exp10)
        push_cast at hmul ⊢
        rw [htoNat] at hmul
        calc (10 : ℝ) ^ ev.exp10 * ((ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ))
            ≤ (10 : ℝ) ^ ev.exp10 * ((b.restCountHi.mant : ℝ) * (M36 : ℝ) * (k : ℝ) *
                (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat) := hmul
          _ = (b.restCountHi.mant : ℝ) * ((10 : ℝ) ^ ev.exp10 * (10 : ℝ) ^ (b.restCountHi.exp10 - ev.exp10).toNat) *
                ((M36 : ℝ) * (k : ℝ)) := by ring
          _ = (b.restCountHi.mant : ℝ) * (10 : ℝ) ^ b.restCountHi.exp10 * ((M36 : ℝ) * (k : ℝ)) := by rw [hpow]
      · simp only [hexp, ↓reduceIte, Nat.ble_eq] at hokCnt
        have hR : ((ev.mant * (omHi + cntErr36) * stepInv : ℕ) : ℝ) *
            (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat ≤
            ((b.restCountHi.mant.toNat * M36 * k : ℕ) : ℝ) := by
          exact_mod_cast hokCnt
        have hdiff : ((ev.exp10 - b.restCountHi.exp10).toNat : ℤ) = ev.exp10 - b.restCountHi.exp10 :=
          Int.toNat_of_nonneg (by lia)
        have hpow : (10 : ℝ) ^ ev.exp10 =
            (10 : ℝ) ^ b.restCountHi.exp10 * (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat := by
          rw [← zpow_natCast, hdiff, ← zpow_add₀ h10_pos.ne']; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hR (zpow_nonneg h10_pos.le b.restCountHi.exp10)
        push_cast at hmul ⊢
        rw [htoNat] at hmul
        rw [hpow]
        calc (10 : ℝ) ^ b.restCountHi.exp10 * (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat *
              ((ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ))
            = (10 : ℝ) ^ b.restCountHi.exp10 *
                (((ev.mant : ℝ) * ((omHi : ℝ) + (cntErr36 : ℝ)) * (stepInv : ℝ)) *
                 (10 : ℝ) ^ (ev.exp10 - b.restCountHi.exp10).toNat) := by ring
          _ ≤ (10 : ℝ) ^ b.restCountHi.exp10 * ((b.restCountHi.mant : ℝ) * (M36 : ℝ) * (k : ℝ)) := hmul
          _ = (b.restCountHi.mant : ℝ) * (10 : ℝ) ^ b.restCountHi.exp10 * ((M36 : ℝ) * (k : ℝ)) := by ring
    · simp only [hbm, ↓reduceIte] at hokCnt; cases hokCnt
  -- Mass upper bound: oddPrimeBinMass <= log(v/u) + errHi36 / M36
  set aNum := (3 * k + 6 * stepInv) * M36 - (j + 6 * stepInv) * em2Lo
  set errPsi36 := ceilDiv36 (199 * emu.mant * aNum) (5000 * stepInv * M36 * p10U)
  set errDisc36 := ceilDiv36 (8 * stepInv * emu.mant * emu.mant) (k * M36 * p10U * p10U)
  set errHi36 := errPsi36 + errDisc36
  have haNum_le : (j + 6 * stepInv) * em2Lo ≤ (3 * k + 6 * stepInv) * M36 := by
    have hem2_le : em2Lo ≤ M36 := by
      have h1 : (em2Lo : ℝ) / (M36 : ℝ) ≤ 1 :=
        hc.hEmLo.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      rw [div_le_one hM36_pos] at h1
      exact_mod_cast h1
    have hj_le : j + 6 * stepInv ≤ 3 * k + 6 * stepInv := by dsimp [k]; lia
    exact Nat.mul_le_mul hj_le hem2_le
  have herrPsi_bd :
      (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
        (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤
      (errPsi36 : ℝ) / (M36 : ℝ) := by
    have hexp_fac : Real.exp (-(binHi stepInv j / 2)) =
        Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
      rw [← Real.exp_add]; congr 1
      have : binHi stepInv j = binLo stepInv j + 1 / (stepInv : ℝ) := by linarith
      rw [this]; field_simp [hsR.ne']; ring
    rw [hexp_fac]
    have hfact : (3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
        (binHi stepInv j + 6) * (Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) =
        Real.exp (-(binLo stepInv j / 2)) *
          ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) := by ring
    rw [hfact]
    have hbr : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
        (aNum : ℝ) / ((stepInv : ℝ) * (M36 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hc.hEmLo (show 0 ≤ binHi stepInv j + 6 by linarith)
      have h2 : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * ((em2Lo : ℝ) / (M36 : ℝ)) =
          (aNum : ℝ) / ((stepInv : ℝ) * (M36 : ℝ)) := by
        dsimp [aNum]; rw [Nat.cast_sub haNum_le]; unfold binLo binHi; dsimp [k]
        push_cast; field_simp [hsR.ne', hM36_pos.ne']
      linarith
    have hbr_nn : 0 ≤ (3 * binLo stepInv j + 6) -
        (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
      have h1 : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2 := mul_le_of_le_one_right (show 0 ≤ binHi stepInv j + 6 by linarith) h1
      linarith
    have hcd := le_ceilDiv36_real (199 * emu.mant * aNum) (5000 * stepInv * M36 * p10U) (by positivity)
    calc (199 / 5000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) *
            ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))))
        ≤ (199 / 5000 : ℝ) * (((emu.mant : ℝ) / ((M36 : ℝ) * (p10U : ℝ))) *
            ((aNum : ℝ) / ((stepInv : ℝ) * (M36 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hEmu_div hbr hbr_nn (by positivity)) (by norm_num)
      _ = (((199 * emu.mant * aNum : ℕ) : ℝ) / ((5000 * stepInv * M36 * p10U : ℕ) : ℝ)) / (M36 : ℝ) := by
          push_cast; field_simp [hsR.ne', hM36_pos.ne', hp10UR.ne']
      _ ≤ (errPsi36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
  have herrDisc_bd : 8 / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤ (errDisc36 : ℝ) / (M36 : ℝ) := by
    have hcd := le_ceilDiv36_real (8 * stepInv * emu.mant * emu.mant) (k * M36 * p10U * p10U) (by positivity)
    calc 8 / (binLo stepInv j * Real.exp (binLo stepInv j))
        = (8 / binLo stepInv j) * Real.exp (-binLo stepInv j) := by
          rw [Real.exp_neg]; field_simp [(show binLo stepInv j ≠ 0 by linarith), (Real.exp_pos _).ne']
      _ ≤ (8 / binLo stepInv j) * (((emu.mant * emu.mant : ℕ) : ℝ) / (((M36 : ℝ) * (p10U : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hEmu_sq (by positivity)
      _ = (((8 * stepInv * emu.mant * emu.mant : ℕ) : ℝ) / ((k * M36 * p10U * p10U : ℕ) : ℝ)) / (M36 : ℝ) := by
          unfold binLo; dsimp [k]; push_cast; field_simp [hsR.ne', hkR.ne', hM36_pos.ne', hp10UR.ne']
      _ ≤ (errDisc36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
  have hmass_ub : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ) := by
    have hpsi := oddPrimeBinMass_le_of_psi hPsi hlo19 huv hstep1
    have hadd : (errHi36 : ℝ) / (M36 : ℝ) = (errPsi36 : ℝ) / (M36 : ℝ) + (errDisc36 : ℝ) / (M36 : ℝ) := by
      dsimp [errHi36]; push_cast; ring
    linarith
  -- Mass check
  have hRestMass :
      (∑ p ∈ oddPrimesInBin (binLo stepInv j) (binHi stepInv j) \ b.smallPrimes.toFinset,
        (1 : ℝ) / ((p : ℝ) - 1)) ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := by
    rw [hempty, List.toFinset_nil, Finset.sdiff_empty]
    change oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (b.restMassHi : ℝ) / (S28 : ℝ)
    have hlog := logOddHi36_deg13_le (k := k) (by lia)
    rw [← hlog_eq] at hlog
    have hmR : ((logOddHi36 k 6 1 k 0 + (errHi36 : ℤ) : ℤ) : ℝ) ≤ (b.restMassHi : ℝ) * (E8 : ℝ) := by
      exact_mod_cast hokMass
    have h1 : Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ) ≤
        ((logOddHi36 k 6 1 k 0 + (errHi36 : ℤ) : ℤ) : ℝ) / (M36 : ℝ) := by
      push_cast; rw [add_div]; linarith
    have h2 : ((logOddHi36 k 6 1 k 0 + (errHi36 : ℤ) : ℤ) : ℝ) / (M36 : ℝ) ≤ (b.restMassHi : ℝ) / (S28 : ℝ) := by
      rw [hM36_eq, div_le_div_iff₀ (mul_pos S28_real_pos hE8_pos) S28_real_pos]
      nlinarith only [hmR, S28_real_pos]
    exact hmass_ub.trans (h1.trans h2)
  -- Survival check
  have hSurvLe : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    set err3eu36 := ceilDiv36 (3 * emu.mant * emu.mant) (M36 * p10U * p10U)
    set errSLo36 := errHi36 + err3eu36
    have h3eu : 3 * Real.exp (-binLo stepInv j) ≤ (err3eu36 : ℝ) / (M36 : ℝ) := by
      have hcd := le_ceilDiv36_real (3 * emu.mant * emu.mant) (M36 * p10U * p10U) (by positivity)
      calc 3 * Real.exp (-binLo stepInv j)
          ≤ 3 * (((emu.mant * emu.mant : ℕ) : ℝ) / (((M36 : ℝ) * (p10U : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEmu_sq (by norm_num)
        _ = (((3 * emu.mant * emu.mant : ℕ) : ℝ) / ((M36 * p10U * p10U : ℕ) : ℝ)) / (M36 : ℝ) := by
            push_cast; field_simp [hM36_pos.ne', hp10UR.ne']
        _ ≤ (err3eu36 : ℝ) / (M36 : ℝ) := div_le_div_of_nonneg_right hcd hM36_pos.le
    have h1 : (b.survLo18 : ℝ) / (S28 : ℝ) ≤ ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ)) := by
      have hsR : (b.survLo18 : ℝ) * (j : ℝ) * (E8 : ℝ) ≤
          (k : ℝ) * ((M36 - errSLo36 : ℕ) : ℝ) := by exact_mod_cast hokSurv
      rw [Nat.cast_sub hokSurvR] at hsR
      rw [div_le_iff₀ S28_real_pos]
      have heq : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ)) * (S28 : ℝ) =
          ((k : ℝ) * ((M36 : ℝ) - (errSLo36 : ℝ))) / ((j : ℝ) * (E8 : ℝ)) := by
        rw [hM36_eq]; field_simp [hjR.ne', S28_real_pos.ne', hE8_pos.ne']
      rw [heq, le_div_iff₀ (by positivity)]
      linarith
    set m := 1 / (Real.exp (binLo stepInv j) - 1)
    have hexp_u : (178482300 : ℝ) < Real.exp (binLo stepInv j) :=
      lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hlo19)
    have hm_le : m ≤ 2 * Real.exp (-binLo stepInv j) := by
      dsimp [m]; rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]
      linarith
    have hm_tiny : m ≤ 1 / 1000000 := by
      dsimp [m]; rw [div_le_iff₀ (by linarith)]; linarith
    have hdiv_le : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m) ≤
        Real.log (binHi stepInv j / binLo stepInv j) + (errSLo36 : ℝ) / (M36 : ℝ) := by
      have h1m : 0 < 1 - m := by linarith
      rw [div_le_iff₀ h1m]
      have hlog_nn : 0 ≤ Real.log (binHi stepInv j / binLo stepInv j) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr huv)
      have herrHi_le1 : (errHi36 : ℝ) / (M36 : ℝ) ≤ 1 := by
        have : errHi36 ≤ M36 := by dsimp [errSLo36] at hokSurvR; lia
        rw [div_le_one hM36_pos]; exact_mod_cast this
      have hsum_le : Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ) ≤ 11 / 10 := by
        have hlog19 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 / 19 := by
          rw [hlog_eq]
          have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (k : ℝ) by positivity)
          have hk19 : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 19 ≤ k by dsimp [k]; lia)
          have h2' : 1 / (k : ℝ) ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) hk19
          linarith
        linarith
      have hmul_m2 : m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ)) ≤
          (22 / 10 : ℝ) * Real.exp (-binLo stepInv j) := by
        calc m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ))
            ≤ (2 * Real.exp (-binLo stepInv j)) * (11 / 10) :=
              mul_le_mul hm_le hsum_le (by positivity) (by positivity)
          _ = (22 / 10 : ℝ) * Real.exp (-binLo stepInv j) := by ring
      have hsum_err : (errSLo36 : ℝ) / (M36 : ℝ) =
          (errHi36 : ℝ) / (M36 : ℝ) + (err3eu36 : ℝ) / (M36 : ℝ) := by
        dsimp [errSLo36]; push_cast; ring
      have hdiff_ge : 3 * Real.exp (-binLo stepInv j) ≤ (errSLo36 : ℝ) / (M36 : ℝ) - (errHi36 : ℝ) / (M36 : ℝ) := by
        linarith
      have hprod_ge : (999 / 1000 : ℝ) * (3 * Real.exp (-binLo stepInv j)) ≤
          (1 - m) * ((errSLo36 : ℝ) / (M36 : ℝ) - (errHi36 : ℝ) / (M36 : ℝ)) :=
        mul_le_mul (by linarith) hdiff_ge (by positivity) (by linarith)
      have heq_alg : (Real.log (binHi stepInv j / binLo stepInv j) + (errSLo36 : ℝ) / (M36 : ℝ)) * (1 - m) =
          (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ)) +
          (1 - m) * ((errSLo36 : ℝ) / (M36 : ℝ) - (errHi36 : ℝ) / (M36 : ℝ)) -
          m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi36 : ℝ) / (M36 : ℝ)) := by ring
      rw [heq_alg]
      linarith [Real.exp_pos (-binLo stepInv j)]
    have hexp_log : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
      unfold binLo binHi; rw [div_div_div_cancel_right₀ hsR.ne']
    have hexp_step : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ)) ≤
        Real.exp (-(oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m))) := by
      have h2 : 1 - (errSLo36 : ℝ) / (M36 : ℝ) ≤ Real.exp (-((errSLo36 : ℝ) / (M36 : ℝ))) := by
        linarith [Real.add_one_le_exp (-((errSLo36 : ℝ) / (M36 : ℝ)))]
      calc ((k : ℝ) / (j : ℝ)) * (1 - (errSLo36 : ℝ) / (M36 : ℝ))
          ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) *
              Real.exp (-((errSLo36 : ℝ) / (M36 : ℝ))) := by
            rw [hexp_log]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + (errSLo36 : ℝ) / (M36 : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hdiv_le)
    exact (h1.trans hexp_step).trans (oddPrimeBinSurvival_ge_of_exp_lo (by linarith))
  refine ⟨?_, ?_, hRestCount, hRestMass, hmassNN, by lia, hSurvLe⟩
  · rw [hempty]; exact List.nodup_nil
  · intro p hp; rw [hempty] at hp; cases hp


end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
