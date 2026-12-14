import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSharedValid_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open BuchstabSwitchingK2.SmoothExplicitFormula

private lemma midBox_count_valid (hPsi : PsiSchoenfeldBound19)
    {stepInv j mantV em2v omHi em2Hi : ℕ} {e10V : ℤ} {box : PrimeBinData}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hExpV : Real.exp (binHi stepInv j) ≤ (mantV : ℝ) * (10 : ℝ) ^ e10V)
    (hEm2v : Real.exp (-(binHi stepInv j / 2)) ≤ (em2v : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ))
    (hokCnt : (if bleInt 0 box.countSci.mant then
      let k := j - 1
      let cntErr20 := ceilDivN (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20)
      let lhs := mantV * (omHi + cntErr20) * stepInv
      let rhsBase := box.countSci.mant.toNat * M20 * k
      if bleInt e10V box.countSci.exp10 then
        Nat.ble lhs (rhsBase * (10 ^ (box.countSci.exp10 - e10V).toNat))
      else
        Nat.ble (lhs * (10 ^ (e10V - box.countSci.exp10).toNat)) rhsBase
      else false) = true) :
    SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  set k : ℕ := j - 1
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hcast]
  have hle : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hlo_pos : 0 < binLo stepInv j := by linarith
  simp only [bleInt_eq, decide_eq_true_eq] at hokCnt
  have hcnt0 : 0 ≤ box.countSci.mant := by
    by_cases hb0 : 0 ≤ box.countSci.mant
    · exact hb0
    · simp [hb0] at hokCnt
  refine ⟨hcnt0, (oddPrimeBinCount_le_of_psi hPsi hlo hle).trans ?_⟩
  simp only [hcnt0, ↓reduceIte] at hokCnt
  set cntErr20 : ℕ :=
    ceilDivN (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20)
  have hcntErr_ge : (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
      (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) ≤
      (cntErr20 : ℝ) / (M20 : ℝ) := by
    have hsub_half : -((binHi stepInv j - binLo stepInv j) / 2) = -(1 / (2 * (stepInv : ℝ))) := by
      rw [hhi_sub_lo]; ring
    rw [hsub_half]
    have hsq_sum : binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
        ((j * j * M20 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M20 : ℝ)) := by
      unfold binHi binLo
      have h1 : (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
          ((k : ℝ) / (stepInv : ℝ)) ^ 2 * ((em2Hi : ℝ) / (M20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hEm2Hi (sq_nonneg _)
      have halg : ((j : ℝ) / (stepInv : ℝ)) ^ 2 + ((k : ℝ) / (stepInv : ℝ)) ^ 2 * ((em2Hi : ℝ) / (M20 : ℝ)) =
          ((j * j * M20 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M20 : ℝ)) := by
        push_cast; field_simp [hsR.ne', hM20_pos.ne']
      linarith
    have hcd := le_ceilDivN_real_mid (199 * em2v * (j * j * M20 + k * k * em2Hi))
      (5000 * stepInv * stepInv * M20) (by positivity)
    calc (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-(1 / (2 * (stepInv : ℝ)))))
        ≤ (199 / 5000 : ℝ) * ((em2v : ℝ) / (M20 : ℝ)) *
            (((j * j * M20 + k * k * em2Hi : ℕ) : ℝ) / ((stepInv : ℝ) ^ 2 * (M20 : ℝ))) := by
          have h1 := mul_le_mul hEm2v hsq_sum (by positivity) (by positivity)
          nlinarith
      _ = (((199 * em2v * (j * j * M20 + k * k * em2Hi) : ℕ) : ℝ) /
            ((5000 * stepInv * stepInv * M20 : ℕ) : ℝ)) / (M20 : ℝ) := by
          push_cast; field_simp [hsR.ne', hM20_pos.ne']
      _ ≤ (cntErr20 : ℝ) / (M20 : ℝ) := div_le_div_of_nonneg_right hcd hM20_pos.le
  have hfac_le : (1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
      (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
        (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) ≤
      ((omHi + cntErr20 : ℕ) : ℝ) / (M20 : ℝ) := by
    have h1 : 1 - Real.exp (-(binHi stepInv j - binLo stepInv j)) ≤ (omHi : ℝ) / (M20 : ℝ) := by
      rw [hhi_sub_lo]; exact hOm
    push_cast; rw [add_div]; linarith
  have hmant_eq : (box.countSci.mant.toNat : ℝ) = (box.countSci.mant : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hcnt0
  have hcheckR : ((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10V ≤
      (box.countSci.mant : ℝ) * (M20 : ℝ) * (k : ℝ) * (10 : ℝ) ^ box.countSci.exp10 := by
    by_cases hexp : e10V ≤ box.countSci.exp10
    · simp only [hexp, ↓reduceIte, Nat.ble_eq] at hokCnt
      have hnat : ((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) ≤
          ((box.countSci.mant.toNat * M20 * k * 10 ^ (box.countSci.exp10 - e10V).toNat : ℕ) : ℝ) := by
        exact_mod_cast hokCnt
      push_cast [hmant_eq] at hnat
      have h10_sub : (10 : ℝ) ^ (box.countSci.exp10 - e10V).toNat * (10 : ℝ) ^ e10V =
          (10 : ℝ) ^ box.countSci.exp10 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by lia), ← zpow_add₀ (by norm_num), sub_add_cancel]
      have hmul := mul_le_mul_of_nonneg_right hnat (by positivity : 0 ≤ (10 : ℝ) ^ e10V)
      calc ((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10V
          ≤ ((box.countSci.mant : ℝ) * (M20 : ℝ) * (k : ℝ) *
              (10 : ℝ) ^ (box.countSci.exp10 - e10V).toNat) * (10 : ℝ) ^ e10V := by
            simpa [Nat.cast_mul] using hmul
        _ = (box.countSci.mant : ℝ) * (M20 : ℝ) * (k : ℝ) *
              ((10 : ℝ) ^ (box.countSci.exp10 - e10V).toNat * (10 : ℝ) ^ e10V) := by ring
        _ = (box.countSci.mant : ℝ) * (M20 : ℝ) * (k : ℝ) * (10 : ℝ) ^ box.countSci.exp10 := by rw [h10_sub]
    · simp only [hexp, ↓reduceIte, Nat.ble_eq] at hokCnt
      have hnat : ((mantV * (omHi + cntErr20) * stepInv * 10 ^ (e10V - box.countSci.exp10).toNat : ℕ) : ℝ) ≤
          ((box.countSci.mant.toNat * M20 * k : ℕ) : ℝ) := by
        exact_mod_cast hokCnt
      push_cast [hmant_eq] at hnat
      have h10_sub : (10 : ℝ) ^ (e10V - box.countSci.exp10).toNat * (10 : ℝ) ^ box.countSci.exp10 =
          (10 : ℝ) ^ e10V := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by lia), ← zpow_add₀ (by norm_num), sub_add_cancel]
      have hmul := mul_le_mul_of_nonneg_right hnat (by positivity : 0 ≤ (10 : ℝ) ^ box.countSci.exp10)
      calc ((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10V
          = ((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) *
              ((10 : ℝ) ^ (e10V - box.countSci.exp10).toNat * (10 : ℝ) ^ box.countSci.exp10) := by
            rw [h10_sub]
        _ = ((mantV : ℝ) * ((omHi : ℝ) + (cntErr20 : ℝ)) * (stepInv : ℝ) *
              (10 : ℝ) ^ (e10V - box.countSci.exp10).toNat) * (10 : ℝ) ^ box.countSci.exp10 := by
            push_cast; ring
        _ ≤ (box.countSci.mant : ℝ) * (M20 : ℝ) * (k : ℝ) * (10 : ℝ) ^ box.countSci.exp10 := hmul
  have hfac_nn : 0 ≤ (1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
      (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
        (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) := by
    have : Real.exp (-(binHi stepInv j - binLo stepInv j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have : 0 ≤ (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
        (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2))) := by
      positivity
    linarith
  calc Real.exp (binHi stepInv j) * ((1 - Real.exp (-(binHi stepInv j - binLo stepInv j))) +
          (199 / 5000 : ℝ) * Real.exp (-(binHi stepInv j / 2)) *
            (binHi stepInv j ^ 2 + binLo stepInv j ^ 2 * Real.exp (-((binHi stepInv j - binLo stepInv j) / 2)))) /
          binLo stepInv j
      ≤ ((mantV : ℝ) * (10 : ℝ) ^ e10V) * (((omHi + cntErr20 : ℕ) : ℝ) / (M20 : ℝ)) / binLo stepInv j :=
        div_le_div_of_nonneg_right (mul_le_mul hExpV hfac_le hfac_nn (by positivity)) hlo_pos.le
    _ = (((mantV * (omHi + cntErr20) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10V) / ((M20 : ℝ) * (k : ℝ)) := by
        unfold binLo; dsimp [k] at hkR ⊢; push_cast; field_simp [hsR.ne', hM20_pos.ne', hkR.ne']
    _ ≤ ((box.countSci.mant : ℝ) * (M20 : ℝ) * (k : ℝ) * (10 : ℝ) ^ box.countSci.exp10) / ((M20 : ℝ) * (k : ℝ)) :=
        div_le_div_of_nonneg_right hcheckR (by positivity)
    _ = box.countSci.val := by unfold SciHi.val; field_simp [hM20_pos.ne', hkR.ne']

private lemma midBox_errPsi_bd {stepInv j em2u em2Lo : ℕ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hEm2u : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ))))) :
    (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
      (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤
    ((ceilDivN (199 * em2u * ((3 * (j - 1) + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo))
      (5000 * stepInv * M20 * 100) : ℕ) : ℝ) / (1000000000000000000 : ℝ) := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  set M18 : ℕ := 1000000000000000000
  have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
  have hM20_eq : (M20 : ℝ) = (M18 : ℝ) * 100 := by unfold M20; dsimp [M18]; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  set k : ℕ := j - 1
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hcast]
  have hle : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hem2Lo_le_M20 : em2Lo ≤ M20 := by
    have h1 : (em2Lo : ℝ) / (M20 : ℝ) ≤ 1 :=
      hEm2Lo.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact_mod_cast (div_le_one hM20_pos).mp h1
  have haNum_le : (j + 6 * stepInv) * em2Lo ≤ (3 * k + 6 * stepInv) * M20 :=
    Nat.mul_le_mul (by dsimp [k]; lia) hem2Lo_le_M20
  set aNum : ℕ := (3 * k + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo
  have he : Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) =
      Real.exp (-(binHi stepInv j / 2)) := by
    rw [← Real.exp_add]; congr 1
    rw [show (1 : ℝ) / (2 * (stepInv : ℝ)) = (1 / (stepInv : ℝ)) / 2 by ring, ← hhi_sub_lo]
    ring
  have hsub_eq : (3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
      (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2)) =
      Real.exp (-(binLo stepInv j / 2)) *
        ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))) := by
    calc (3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
            (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))
        = (3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
            (binHi stepInv j + 6) * (Real.exp (-(binLo stepInv j / 2)) *
              Real.exp (-(1 / (2 * (stepInv : ℝ))))) := by rw [he]
      _ = _ := by ring
  rw [hsub_eq]
  have hbracket : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
      (aNum : ℝ) / ((stepInv : ℝ) * (M20 : ℝ)) := by
    have h1 : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤
        (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * ((em2Lo : ℝ) / (M20 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hEm2Lo (show 0 ≤ binHi stepInv j + 6 by linarith)
      linarith
    have h2 : (3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * ((em2Lo : ℝ) / (M20 : ℝ)) =
        (aNum : ℝ) / ((stepInv : ℝ) * (M20 : ℝ)) := by
      dsimp [aNum]; rw [Nat.cast_sub haNum_le]
      unfold binLo binHi; dsimp [k]; push_cast; field_simp [hsR.ne', hM20_pos.ne']
    linarith
  have hbracket_nn : 0 ≤ (3 * binLo stepInv j + 6) -
      (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
    have h1 : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ binHi stepInv j + 6 :=
      mul_le_of_le_one_right (by linarith) h1
    have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
      have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
      linarith
    linarith
  have hcd := le_ceilDivN_real_mid (199 * em2u * aNum) (5000 * stepInv * M20 * 100) (by positivity)
  calc (199 / 5000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) *
          ((3 * binLo stepInv j + 6) - (binHi stepInv j + 6) * Real.exp (-(1 / (2 * (stepInv : ℝ))))))
      ≤ (199 / 5000 : ℝ) * (((em2u : ℝ) / (M20 : ℝ)) * ((aNum : ℝ) / ((stepInv : ℝ) * (M20 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hEm2u hbracket hbracket_nn (by positivity)) (by norm_num)
    _ = (((199 * em2u * aNum : ℕ) : ℝ) / ((5000 * stepInv * M20 * 100 : ℕ) : ℝ)) / (M18 : ℝ) := by
        push_cast; rw [hM20_eq]; field_simp [hsR.ne', hM18_pos.ne']
    _ ≤ ((ceilDivN (199 * em2u * aNum) (5000 * stepInv * M20 * 100) : ℕ) : ℝ) / (M18 : ℝ) :=
        div_le_div_of_nonneg_right hcd hM18_pos.le

private lemma midBox_log_deg7_le {stepInv j : ℕ} (hs : 0 < stepInv) (hj : 2 ≤ j) :
    let M18 : ℕ := 1000000000000000000
    let k := j - 1
    let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2
    let k5 := k4 * k; let k6 := k3 * k3; let k7 := k6 * k
    Real.log (binHi stepInv j / binLo stepInv j) ≤
      (((ceilDivN M18 k : ℤ) - (M18 / (2 * k2) : ℕ) + (ceilDivN M18 (3 * k3) : ℤ) -
        (M18 / (4 * k4) : ℕ) + (ceilDivN M18 (5 * k5) : ℤ) - (M18 / (6 * k6) : ℕ) +
        (ceilDivN M18 (7 * k7) : ℤ) : ℤ) : ℝ) / (M18 : ℝ) := by
  intro M18 k k2 k3 k4 k5 k6 k7
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hk_pos : 0 < k := by dsimp [k]; lia
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp [k] at hkR ⊢; field_simp [hkR.ne']
  rw [hlog_eq]
  have ht := log_one_add_le_deg7 (t := 1 / (k : ℝ)) (by positivity)
  have h1 := le_ceilDivN_real_mid M18 k hk_pos
  have h2 := nat_div_real_le_mid M18 (2 * k2) (by positivity)
  have h3 := le_ceilDivN_real_mid M18 (3 * k3) (by positivity)
  have h4 := nat_div_real_le_mid M18 (4 * k4) (by positivity)
  have h5 := le_ceilDivN_real_mid M18 (5 * k5) (by positivity)
  have h6 := nat_div_real_le_mid M18 (6 * k6) (by positivity)
  have h7 := le_ceilDivN_real_mid M18 (7 * k7) (by positivity)
  rw [le_div_iff₀ hM18_pos]
  have hpow : (1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 -
      (1 / (k : ℝ)) ^ 4 / 4 + (1 / (k : ℝ)) ^ 5 / 5 - (1 / (k : ℝ)) ^ 6 / 6 +
      (1 / (k : ℝ)) ^ 7 / 7) * (M18 : ℝ) =
      (M18 : ℝ) / (k : ℝ) - (M18 : ℝ) / ((2 * k2 : ℕ) : ℝ) +
      (M18 : ℝ) / ((3 * k3 : ℕ) : ℝ) - (M18 : ℝ) / ((4 * k4 : ℕ) : ℝ) +
      (M18 : ℝ) / ((5 * k5 : ℕ) : ℝ) - (M18 : ℝ) / ((6 * k6 : ℕ) : ℝ) +
      (M18 : ℝ) / ((7 * k7 : ℕ) : ℝ) := by
    dsimp [k2, k3, k4, k5, k6, k7]; push_cast; field_simp [hkR.ne']
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  have hmul := mul_le_mul_of_nonneg_right ht hM18_pos.le
  linarith only [hmul, hpow, h1, h2, h3, h4, h5, h6, h7]

private lemma midBox_disc_bd {stepInv j em2u c : ℕ}
    (hs : 0 < stepInv) (hj : 2 ≤ j)
    (hem2u_sq : Real.exp (-binLo stepInv j) ≤ ((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) :
    (c : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤
      ((ceilDivN (c * stepInv * (em2u * em2u)) ((j - 1) * M20 * 100) : ℕ) : ℝ) /
        (1000000000000000000 : ℝ) := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hk_pos : 0 < j - 1 := by lia
  have hkR : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
  have hlo_pos : 0 < binLo stepInv j := by unfold binLo; positivity
  set M18 : ℕ := 1000000000000000000
  have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_eq : (M20 : ℝ) = (M18 : ℝ) * 100 := by unfold M20; dsimp [M18]; norm_num
  have hcd := le_ceilDivN_real_mid (c * stepInv * (em2u * em2u)) ((j - 1) * M20 * 100) (by positivity)
  calc (c : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j))
      = ((c : ℝ) / binLo stepInv j) * Real.exp (-binLo stepInv j) := by
        rw [Real.exp_neg]; field_simp [hlo_pos.ne', (Real.exp_pos _).ne']
    _ ≤ ((c : ℝ) / binLo stepInv j) * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hem2u_sq (by positivity)
    _ = (((c * stepInv * (em2u * em2u) : ℕ) : ℝ) / (((j - 1) * M20 * 100 : ℕ) : ℝ)) / (M18 : ℝ) := by
        unfold binLo; push_cast; rw [hM20_eq]; field_simp [hsR.ne', hkR.ne', hM18_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hcd hM18_pos.le

private lemma midBox_survivalLo_valid {stepInv j em2u errHi18 : ℕ} {sLo : ℤ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hem2u_sq : Real.exp (-binLo stepInv j) ≤ ((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2))
    (hmass_ub : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (1000000000000000000 : ℝ))
    (hokR : errHi18 + ceilDivN (3 * (em2u * em2u)) (M20 * 100) ≤ 1000000000000000000)
    (hokSLo : sLo * (j : ℤ) * (1000000000000000000 : ℤ) ≤
      ((j - 1 : ℕ) : ℤ) * ((1000000000000000000 - (errHi18 + ceilDivN (3 * (em2u * em2u)) (M20 * 100)) : ℕ) : ℤ) * SCALE) :
    (sLo : ℝ) / (SCALE : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  set M18 : ℕ := 1000000000000000000
  have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
  have hM20_eq : (M20 : ℝ) = (M18 : ℝ) * 100 := by unfold M20; dsimp [M18]; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  set k : ℕ := j - 1
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; lia)
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlo_pos : 0 < binLo stepInv j := by linarith
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hcast]
  have hle : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / (k : ℝ) := by
    unfold binHi binLo
    have hj_cast : (j : ℝ) = (k : ℝ) + 1 := by dsimp [k]; rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; dsimp [k] at hkR ⊢; field_simp [hkR.ne']
  have hexp_log : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hlo_pos), inv_div]
    unfold binLo binHi; rw [div_div_div_cancel_right₀ hsR.ne']
  set errSLo18 : ℕ := errHi18 + ceilDivN (3 * (em2u * em2u)) (M20 * 100)
  have h3eu : 3 * Real.exp (-binLo stepInv j) ≤
      ((ceilDivN (3 * (em2u * em2u)) (M20 * 100) : ℕ) : ℝ) / (M18 : ℝ) := by
    have hcd := le_ceilDivN_real_mid (3 * (em2u * em2u)) (M20 * 100) (by positivity)
    calc 3 * Real.exp (-binLo stepInv j)
        ≤ 3 * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hem2u_sq (by norm_num)
      _ = (((3 * (em2u * em2u) : ℕ) : ℝ) / ((M20 * 100 : ℕ) : ℝ)) / (M18 : ℝ) := by
          push_cast; rw [hM20_eq]; field_simp [hM18_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hcd hM18_pos.le
  have h1 : (sLo : ℝ) / (SCALE : ℝ) ≤
      ((k : ℝ) / (j : ℝ)) * (1 - (errSLo18 : ℝ) / (M18 : ℝ)) := by
    have hR : (sLo : ℝ) * (j : ℝ) * (M18 : ℝ) ≤
        (k : ℝ) * ((M18 - errSLo18 : ℕ) : ℝ) * (SCALE : ℝ) := by exact_mod_cast hokSLo
    rw [Nat.cast_sub hokR] at hR
    rw [div_le_iff₀ hS_pos]
    have heq : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo18 : ℝ) / (M18 : ℝ)) * (SCALE : ℝ) =
        ((k : ℝ) * ((M18 : ℝ) - (errSLo18 : ℝ)) * (SCALE : ℝ)) / ((j : ℝ) * (M18 : ℝ)) := by
      field_simp [hjR.ne', hM18_pos.ne']
    rw [heq, le_div_iff₀ (by positivity)]
    linarith
  set m := 1 / (Real.exp (binLo stepInv j) - 1)
  have hexp_u : (178482300 : ℝ) < Real.exp (binLo stepInv j) := exp_ge_178482300 hlo
  have hm_le : m ≤ 2 * Real.exp (-binLo stepInv j) := by
    dsimp [m]; rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]
    linarith
  have hm_tiny : m ≤ 1 / 1000000 := by
    dsimp [m]; rw [div_le_iff₀ (by linarith)]; linarith
  have hdiv_le : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errSLo18 : ℝ) / (M18 : ℝ) := by
    have h1m : 0 < 1 - m := by linarith
    rw [div_le_iff₀ h1m]
    have hlog_nn : 0 ≤ Real.log (binHi stepInv j / binLo stepInv j) :=
      Real.log_nonneg ((one_le_div hlo_pos).mpr hle)
    have herrHi_le1 : (errHi18 : ℝ) / (M18 : ℝ) ≤ 1 := by
      have : errHi18 ≤ M18 := by dsimp [errSLo18] at hokR; lia
      rw [div_le_one hM18_pos]; exact_mod_cast this
    have hsum_le_12 : Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (M18 : ℝ) ≤ 11 / 10 := by
      have hlog19 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 / 19 := by
        rw [hlog_eq]
        have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (k : ℝ) by positivity)
        have hk19 : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 19 ≤ k by dsimp [k]; lia)
        have h2' : 1 / (k : ℝ) ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) hk19
        linarith
      linarith
    have hmul_m2 : m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (M18 : ℝ)) ≤
        (22 / 10 : ℝ) * Real.exp (-binLo stepInv j) := by
      calc m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (M18 : ℝ))
          ≤ (2 * Real.exp (-binLo stepInv j)) * (11 / 10) :=
            mul_le_mul hm_le hsum_le_12 (by positivity) (by positivity)
        _ = (22 / 10 : ℝ) * Real.exp (-binLo stepInv j) := by ring
    have hsum_err : (errSLo18 : ℝ) / (M18 : ℝ) =
        (errHi18 : ℝ) / (M18 : ℝ) + ((ceilDivN (3 * (em2u * em2u)) (M20 * 100) : ℕ) : ℝ) / (M18 : ℝ) := by
      dsimp [errSLo18]; push_cast; ring
    have hdiff_ge : 3 * Real.exp (-binLo stepInv j) ≤ (errSLo18 : ℝ) / (M18 : ℝ) - (errHi18 : ℝ) / (M18 : ℝ) := by
      linarith
    have hprod_ge : (999 / 1000 : ℝ) * (3 * Real.exp (-binLo stepInv j)) ≤
        (1 - m) * ((errSLo18 : ℝ) / (M18 : ℝ) - (errHi18 : ℝ) / (M18 : ℝ)) :=
      mul_le_mul (by linarith) hdiff_ge (by positivity) (by linarith)
    have heq_alg : (Real.log (binHi stepInv j / binLo stepInv j) + (errSLo18 : ℝ) / (M18 : ℝ)) * (1 - m) =
        (Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (M18 : ℝ)) +
        (1 - m) * ((errSLo18 : ℝ) / (M18 : ℝ) - (errHi18 : ℝ) / (M18 : ℝ)) -
        m * (Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (M18 : ℝ)) := by ring
    rw [heq_alg]
    linarith [Real.exp_pos (-binLo stepInv j)]
  have hexp_step : ((k : ℝ) / (j : ℝ)) * (1 - (errSLo18 : ℝ) / (M18 : ℝ)) ≤
      Real.exp (-(oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) / (1 - m))) := by
    have h2 : 1 - (errSLo18 : ℝ) / (M18 : ℝ) ≤ Real.exp (-((errSLo18 : ℝ) / (M18 : ℝ))) := by
      linarith [Real.add_one_le_exp (-((errSLo18 : ℝ) / (M18 : ℝ)))]
    calc ((k : ℝ) / (j : ℝ)) * (1 - (errSLo18 : ℝ) / (M18 : ℝ))
        ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) *
            Real.exp (-((errSLo18 : ℝ) / (M18 : ℝ))) := by
          rw [hexp_log]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + (errSLo18 : ℝ) / (M18 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hdiv_le)
  exact (h1.trans hexp_step).trans (oddPrimeBinSurvival_ge_of_exp_lo (by linarith))

private lemma midBox_survivalHi_valid (hPsi : PsiSchoenfeldBound19)
    {stepInv j em2u em2Lo errPsi18 : ℕ} {sHi : ℤ}
    (hs : 0 < stepInv) (hlo : 19 ≤ binLo stepInv j)
    (hEm2u : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ)))))
    (herrPsi_bd : (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
      (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤
      (errPsi18 : ℝ) / (1000000000000000000 : ℝ))
    (hokR : 3 * (errPsi18 +
      (ceilDivN (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) +
        ceilDivN ((30 * stepInv + j) * (em2u * em2u)) (3 * stepInv * M20 * 100)) +
      ceilDivN (6 * stepInv * (em2u * em2u)) ((j - 1) * M20 * 100)) ≤ 1000000000000000000)
    (hokSHi :
      let M18 : ℕ := 1000000000000000000
      let errNp18 := ceilDivN (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) +
        ceilDivN ((30 * stepInv + j) * (em2u * em2u)) (3 * stepInv * M20 * 100)
      let errLoDisc18 := ceilDivN (6 * stepInv * (em2u * em2u)) ((j - 1) * M20 * 100)
      let errSHi18 := errPsi18 + errNp18 + errLoDisc18
      let x2Hi18 := ceilDivN (2 * errSHi18 * errSHi18) (3 * M18)
      let facHi18 := M18 + errSHi18 + x2Hi18
      ((j - 1 : ℕ) : ℤ) * (facHi18 : ℤ) * SCALE ≤ sHi * (j : ℤ) * (M18 : ℤ)) :
    oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤ (sHi : ℝ) / (SCALE : ℝ) := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_nat : 0 < M20 := by unfold M20; decide
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  set M18 : ℕ := 1000000000000000000
  have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
  have hM20_eq : (M20 : ℝ) = (M18 : ℝ) * 100 := by unfold M20; dsimp [M18]; norm_num
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  set k : ℕ := j - 1
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; lia)
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlo_pos : 0 < binLo stepInv j := by linarith
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hcast]
  have hle : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
    have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
    linarith
  have hem2Lo_le_M20 : em2Lo ≤ M20 := by
    have h1 : (em2Lo : ℝ) / (M20 : ℝ) ≤ 1 :=
      hEm2Lo.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact_mod_cast (div_le_one hM20_pos).mp h1
  have hem2u_sq : Real.exp (-binLo stepInv j) ≤ ((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2) := by
    have hsq : Real.exp (-binLo stepInv j) = Real.exp (-(binLo stepInv j / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hEm2u 2
    rw [div_pow] at h1
    simpa [Nat.cast_mul, sq] using h1
  have hexp_log : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) = (k : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hlo_pos), inv_div]
    unfold binLo binHi; rw [div_div_div_cancel_right₀ hsR.ne']
  set errNp18 : ℕ :=
    ceilDivN (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) +
      ceilDivN ((30 * stepInv + j) * (em2u * em2u)) (3 * stepInv * M20 * 100)
  set errLoDisc18 : ℕ := ceilDivN (6 * stepInv * (em2u * em2u)) (k * M20 * 100)
  set errSHi18 : ℕ := errPsi18 + errNp18 + errLoDisc18
  set x2Hi18 : ℕ := ceilDivN (2 * errSHi18 * errSHi18) (3 * M18)
  set facHi18 : ℕ := M18 + errSHi18 + x2Hi18
  have herrNp_bd :
      (148 / 1000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) - Real.exp (-(binHi stepInv j / 2))) +
        (10 + binHi stepInv j / 3) * Real.exp (-binLo stepInv j) ≤
      (errNp18 : ℝ) / (M18 : ℝ) := by
    have hp1 : (148 / 1000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) - Real.exp (-(binHi stepInv j / 2))) ≤
        ((ceilDivN (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) : ℕ) : ℝ) / (M18 : ℝ) := by
      have he : Real.exp (-(binLo stepInv j / 2)) * Real.exp (-(1 / (2 * (stepInv : ℝ)))) =
          Real.exp (-(binHi stepInv j / 2)) := by
        rw [← Real.exp_add]; congr 1
        rw [show (1 : ℝ) / (2 * (stepInv : ℝ)) = (1 / (stepInv : ℝ)) / 2 by ring, ← hhi_sub_lo]; ring
      have hdiff_eq : Real.exp (-(binLo stepInv j / 2)) - Real.exp (-(binHi stepInv j / 2)) =
          Real.exp (-(binLo stepInv j / 2)) * (1 - Real.exp (-(1 / (2 * (stepInv : ℝ))))) := by
        rw [mul_sub, mul_one, he]
      rw [hdiff_eq]
      have h1m : 1 - Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ ((M20 - em2Lo : ℕ) : ℝ) / (M20 : ℝ) := by
        rw [Nat.cast_sub hem2Lo_le_M20, sub_div, div_self hM20_pos.ne']
        linarith
      have h1m_nn : 0 ≤ 1 - Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (2 * (stepInv : ℝ))))]
      have hcd := le_ceilDivN_real_mid (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) (by positivity)
      calc (148 / 1000 : ℝ) * (Real.exp (-(binLo stepInv j / 2)) * (1 - Real.exp (-(1 / (2 * (stepInv : ℝ))))))
          ≤ (148 / 1000 : ℝ) * (((em2u : ℝ) / (M20 : ℝ)) * (((M20 - em2Lo : ℕ) : ℝ) / (M20 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hEm2u h1m h1m_nn (by positivity)) (by norm_num)
        _ = (((148 * em2u * (M20 - em2Lo) : ℕ) : ℝ) / ((1000 * M20 * 100 : ℕ) : ℝ)) / (M18 : ℝ) := by
            push_cast; rw [hM20_eq]; field_simp [hM18_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hcd hM18_pos.le
    have hp2 : (10 + binHi stepInv j / 3) * Real.exp (-binLo stepInv j) ≤
        ((ceilDivN ((30 * stepInv + j) * (em2u * em2u)) (3 * stepInv * M20 * 100) : ℕ) : ℝ) / (M18 : ℝ) := by
      have hcd := le_ceilDivN_real_mid ((30 * stepInv + j) * (em2u * em2u))
        (3 * stepInv * M20 * 100) (by positivity)
      calc (10 + binHi stepInv j / 3) * Real.exp (-binLo stepInv j)
          ≤ (10 + binHi stepInv j / 3) * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hem2u_sq (by linarith)
        _ = ((((30 * stepInv + j) * (em2u * em2u) : ℕ) : ℝ) / ((3 * stepInv * M20 * 100 : ℕ) : ℝ)) / (M18 : ℝ) := by
            unfold binHi; push_cast; rw [hM20_eq]; field_simp [hsR.ne', hM18_pos.ne']; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcd hM18_pos.le
    dsimp [errNp18]; push_cast; rw [add_div]; linarith
  have herrLoDisc_bd : 6 / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤
      (errLoDisc18 : ℝ) / (M18 : ℝ) := by
    simpa [errLoDisc18, k, M18] using midBox_disc_bd (c := 6) hs (by lia) hem2u_sq
  have hmass_lb : Real.log (binHi stepInv j / binLo stepInv j) - (errSHi18 : ℝ) / (M18 : ℝ) ≤
      oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) := by
    have hm_ge := oddPrimeBinMass_ge_of_psi hPsi hlo hle hstep1
    have hsum_err : (errSHi18 : ℝ) / (M18 : ℝ) =
        (errPsi18 : ℝ) / (M18 : ℝ) + (errNp18 : ℝ) / (M18 : ℝ) + (errLoDisc18 : ℝ) / (M18 : ℝ) := by
      dsimp [errSHi18]; push_cast; ring
    linarith
  have hexp_err : Real.exp ((errSHi18 : ℝ) / (M18 : ℝ)) ≤ (facHi18 : ℝ) / (M18 : ℝ) := by
    have hx0 : 0 ≤ (errSHi18 : ℝ) / (M18 : ℝ) := by positivity
    have hx13 : (errSHi18 : ℝ) / (M18 : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hM18_pos (by norm_num)]
      have h3 : ((3 * errSHi18 : ℕ) : ℝ) ≤ (M18 : ℝ) := by exact_mod_cast hokR
      push_cast at h3; linarith
    have hquad := exp_le_one_add_add_two_thirds_sq hx0 hx13
    have hcd := le_ceilDivN_real_mid (2 * errSHi18 * errSHi18) (3 * M18) (by positivity)
    have hx2_bd : (2 / 3 : ℝ) * ((errSHi18 : ℝ) / (M18 : ℝ)) ^ 2 ≤ (x2Hi18 : ℝ) / (M18 : ℝ) := by
      calc (2 / 3 : ℝ) * ((errSHi18 : ℝ) / (M18 : ℝ)) ^ 2
          = (((2 * errSHi18 * errSHi18 : ℕ) : ℝ) / ((3 * M18 : ℕ) : ℝ)) / (M18 : ℝ) := by
            push_cast; field_simp [hM18_pos.ne']
        _ ≤ (x2Hi18 : ℝ) / (M18 : ℝ) := div_le_div_of_nonneg_right hcd hM18_pos.le
    have hfac_eq : (facHi18 : ℝ) / (M18 : ℝ) =
        1 + (errSHi18 : ℝ) / (M18 : ℝ) + (x2Hi18 : ℝ) / (M18 : ℝ) := by
      dsimp [facHi18]; push_cast; field_simp [hM18_pos.ne']
    linarith
  have h1 : ((k : ℝ) / (j : ℝ)) * ((facHi18 : ℝ) / (M18 : ℝ)) ≤ (sHi : ℝ) / (SCALE : ℝ) := by
    have hR : (k : ℝ) * (facHi18 : ℝ) * (SCALE : ℝ) ≤
        (sHi : ℝ) * (j : ℝ) * (M18 : ℝ) := by exact_mod_cast hokSHi
    rw [le_div_iff₀ hS_pos]
    have heq : ((k : ℝ) / (j : ℝ)) * ((facHi18 : ℝ) / (M18 : ℝ)) * (SCALE : ℝ) =
        ((k : ℝ) * (facHi18 : ℝ) * (SCALE : ℝ)) / ((j : ℝ) * (M18 : ℝ)) := by
      field_simp [hjR.ne', hM18_pos.ne']
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  calc oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)
      ≤ Real.exp (-oddPrimeBinMass (binLo stepInv j) (binHi stepInv j)) :=
        oddPrimeBinSurvival_le_exp_neg_mass _ _
    _ ≤ Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) - (errSHi18 : ℝ) / (M18 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hmass_lb)
    _ = Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) * Real.exp ((errSHi18 : ℝ) / (M18 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((k : ℝ) / (j : ℝ)) * ((facHi18 : ℝ) / (M18 : ℝ)) := by
        rw [hexp_log]; exact mul_le_mul_of_nonneg_left hexp_err (by positivity)
    _ ≤ (sHi : ℝ) / (SCALE : ℝ) := h1

private theorem primeBinValid_of_checkGrhMidBox
    (hPsi : PsiSchoenfeldBound19)
    {stepInv j mantV em2u em2v omHi em2Hi em2Lo : ℕ} {e10V : ℤ} {box : PrimeBinData}
    (hs : 0 < stepInv)
    (hlo : 19 ≤ binLo stepInv j)
    (hExpV : Real.exp (binHi stepInv j) ≤ (mantV : ℝ) * (10 : ℝ) ^ e10V)
    (hEm2u : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ))
    (hEm2v : Real.exp (-(binHi stepInv j / 2)) ≤ (em2v : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ)))))
    (hchk : checkGrhMidBox stepInv j mantV em2u em2v omHi em2Hi em2Lo e10V box = true) :
    PrimeBinValid stepInv j box := by
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hj_ge : 19 * stepInv + 1 ≤ j := by
    unfold binLo at hlo; rw [le_div_iff₀ hsR] at hlo
    have h1 : 19 * stepInv ≤ j - 1 := by exact_mod_cast hlo
    lia
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binHi binLo
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [← sub_div, hcast]
  have hle : binLo stepInv j ≤ binHi stepInv j := by linarith [div_pos zero_lt_one hsR]
  have hstep1 : binHi stepInv j ≤ binLo stepInv j + 1 := by
    have : 1 / (stepInv : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
    linarith
  have hem2u_sq : Real.exp (-binLo stepInv j) ≤ ((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2) := by
    have hsq : Real.exp (-binLo stepInv j) = Real.exp (-(binLo stepInv j / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hEm2u 2
    rw [div_pow] at h1
    simpa [Nat.cast_mul, sq] using h1
  unfold checkGrhMidBox at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hokCnt, hokMass⟩, ⟨hokSq0, hokSq⟩⟩, hokS0⟩, ⟨hokSLoR, hokSLo⟩⟩, ⟨hokSHiR, hokSHi⟩⟩
  simp only [bleInt_eq, Nat.ble_eq, decide_eq_true_eq] at hokMass hokSq0 hokSq hokS0 hokSLoR hokSLo hokSHiR hokSHi
  set M18 : ℕ := 1000000000000000000
  set k : ℕ := j - 1
  set errPsi18 : ℕ := ceilDivN (199 * em2u * ((3 * k + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo))
    (5000 * stepInv * M20 * 100)
  set errHiDisc18 : ℕ := ceilDivN (8 * stepInv * (em2u * em2u)) (k * M20 * 100)
  set errHi18 : ℕ := errPsi18 + errHiDisc18
  have hcnt_ok := midBox_count_valid hPsi hs hlo hExpV hEm2v hOm hEm2Hi hokCnt
  have herrPsi_bd : (199 / 5000 : ℝ) * ((3 * binLo stepInv j + 6) * Real.exp (-(binLo stepInv j / 2)) -
      (binHi stepInv j + 6) * Real.exp (-(binHi stepInv j / 2))) ≤ (errPsi18 : ℝ) / (M18 : ℝ) :=
    midBox_errPsi_bd hs hlo hEm2u hEm2Lo
  have herrHiDisc_bd : 8 / (binLo stepInv j * Real.exp (binLo stepInv j)) ≤ (errHiDisc18 : ℝ) / (M18 : ℝ) := by
    simpa [errHiDisc18, k, M18] using midBox_disc_bd (c := 8) hs (by lia) hem2u_sq
  have hmass_ub : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      Real.log (binHi stepInv j / binLo stepInv j) + (errHi18 : ℝ) / (M18 : ℝ) := by
    have hm := oddPrimeBinMass_le_of_psi hPsi hlo hle hstep1
    have hsum : (errHi18 : ℝ) / (M18 : ℝ) = (errPsi18 : ℝ) / (M18 : ℝ) + (errHiDisc18 : ℝ) / (M18 : ℝ) := by
      dsimp [errHi18]; push_cast; ring
    linarith
  have hmass_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) := by
    have hlog_ub := midBox_log_deg7_le hs (by lia : 2 ≤ j)
    set k2 := k * k; set k3 := k2 * k; set k4 := k2 * k2; set k5 := k4 * k; set k6 := k3 * k3; set k7 := k6 * k
    set logHi18 : ℤ :=
      (ceilDivN M18 k : ℤ) - (M18 / (2 * k2) : ℕ) + (ceilDivN M18 (3 * k3) : ℤ) -
      (M18 / (4 * k4) : ℕ) + (ceilDivN M18 (5 * k5) : ℤ) - (M18 / (6 * k6) : ℕ) +
      (ceilDivN M18 (7 * k7) : ℤ)
    set mHi18 : ℤ := logHi18 + (errHi18 : ℤ)
    have hM18_eq : (M18 : ℝ) = (SCALE : ℝ) * (100000000 : ℝ) := by unfold SCALE; norm_num [M18]
    have hcd := le_ceilDiv_real mHi18 (show (0 : ℤ) < 100000000 by decide)
    have hbox : ((ceilDiv mHi18 100000000 : ℤ) : ℝ) ≤ (box.massHi : ℝ) := by exact_mod_cast hokMass
    have hdiv : (mHi18 : ℝ) / (M18 : ℝ) ≤ (box.massHi : ℝ) / (SCALE : ℝ) := by
      rw [hM18_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (hcd.trans hbox) hS_pos.le
    have hsum_m : (mHi18 : ℝ) / (M18 : ℝ) = (logHi18 : ℝ) / (M18 : ℝ) + (errHi18 : ℝ) / (M18 : ℝ) := by
      dsimp [mHi18]; push_cast; ring
    linarith
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) := by
    have h1 := oddPrimeBinSquareMass_le_mass_mul_exp_neg (binLo stepInv j) (binHi stepInv j)
    have hmass_nn : 0 ≤ (box.massHi : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hokSq0) hS_pos.le
    have h2 : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) * Real.exp (-binLo stepInv j) ≤
        ((box.massHi : ℝ) / (SCALE : ℝ)) * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) :=
      mul_le_mul hmass_ok hem2u_sq (Real.exp_pos _).le hmass_nn
    have h3 : (box.massHi : ℝ) * ((em2u * em2u : ℕ) : ℝ) ≤
        (box.squareMassHi : ℝ) * ((M20 * M20 : ℕ) : ℝ) := by exact_mod_cast hokSq
    have h4 : ((box.massHi : ℝ) / (SCALE : ℝ)) * (((em2u * em2u : ℕ) : ℝ) / ((M20 : ℝ) ^ 2)) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS_pos]
      have hcast : ((M20 * M20 : ℕ) : ℝ) = (M20 : ℝ) ^ 2 := by push_cast; ring
      rw [hcast] at h3
      nlinarith [hS_pos]
    exact h1.trans (h2.trans h4)
  have hsLo_ok := midBox_survivalLo_valid hs hlo hem2u_sq hmass_ub hokSLoR hokSLo
  have hsHi_ok := midBox_survivalHi_valid hPsi hs hlo hEm2u hEm2Lo herrPsi_bd hokSHiR hokSHi
  exact ⟨hcnt_ok, hmass_ok, hsq_ok, hokS0, ⟨hsLo_ok, hsHi_ok⟩⟩

private lemma checkGrhMidChunk_valid
    (hPsi : PsiSchoenfeldBound19)
    {stepInv jStart eHi omHi em2Hi em2Lo : ℕ} {bins : BinTab}
    (hs : 0 < stepInv)
    (h19 : 19 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ))))) :
    ∀ (fuel j mant : ℕ) (e10 : ℤ) (em2u : ℕ) (res : ℕ × ℤ × ℕ),
      1 ≤ j →
      Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (mant : ℝ) * (10 : ℝ) ^ e10 →
      Real.exp (-(((j - 1 : ℕ) : ℝ) / (2 * (stepInv : ℝ)))) ≤ (em2u : ℝ) / (M20 : ℝ) →
      checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins fuel j mant e10 em2u = some res →
      ∀ k, jStart ≤ k → j ≤ k → k < j + fuel →
        ∃ box, bins.get k = some box ∧ PrimeBinValid stepInv k box := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ _ _ _ _ _ k _ hjk hlt; lia
  | succ fuel ih =>
    intro j mant e10 em2u res hj1 hExp hEm2 hchk k hkStart hjk hlt
    rcases checkGrhMidChunk_succ hchk with ⟨m', e', em2v, hstep, hrest⟩
    rcases checkGrhMidStep_eq_some hstep with ⟨hns, hem2v_eq, hbox_of_ge⟩
    have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
    have hM20_nat : 0 < M20 := by unfold M20; decide
    have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
    have hExp' : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (m' : ℝ) * (10 : ℝ) ^ e' := by
      have h1 : Real.exp ((j : ℝ) / (stepInv : ℝ)) =
          Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) * Real.exp (1 / (stepInv : ℝ)) := by
        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have h2 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤
          ((mant : ℝ) * (10 : ℝ) ^ e10) * ((eHi : ℝ) / (M20 : ℝ)) := by
        rw [h1]; exact mul_le_mul hExp heHi (Real.exp_pos _).le (by positivity)
      have h3 := le_ceilDivN_real_mid (mant * eHi) M20 hM20_nat
      push_cast at h3
      have h4 : ((mant : ℝ) * (10 : ℝ) ^ e10) * ((eHi : ℝ) / (M20 : ℝ)) =
          (((mant : ℝ) * (eHi : ℝ)) / (M20 : ℝ)) * (10 : ℝ) ^ e10 := by ring
      rw [h4] at h2
      have h5 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤
          ((ceilDivN (mant * eHi) M20 : ℕ) : ℝ) * (10 : ℝ) ^ e10 :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      have h6 := normSci20_ge_mid (ceilDivN (mant * eHi) M20) e10
      rw [hns] at h6
      exact h5.trans h6
    have hEm2' : Real.exp (-((j : ℝ) / (2 * (stepInv : ℝ)))) ≤ (em2v : ℝ) / (M20 : ℝ) := by
      rw [← hem2v_eq]
      have h1 : Real.exp (-((j : ℝ) / (2 * (stepInv : ℝ)))) =
          Real.exp (-(((j - 1 : ℕ) : ℝ) / (2 * (stepInv : ℝ)))) *
            Real.exp (-(1 / (2 * (stepInv : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have h2 : Real.exp (-((j : ℝ) / (2 * (stepInv : ℝ)))) ≤
          ((em2u : ℝ) / (M20 : ℝ)) * ((em2Hi : ℝ) / (M20 : ℝ)) := by
        rw [h1]; exact mul_le_mul hEm2 hEm2Hi (Real.exp_pos _).le (by positivity)
      have h3 := le_ceilDivN_real_mid (em2u * em2Hi) M20 hM20_nat
      push_cast at h3
      have h4 : ((em2u : ℝ) / (M20 : ℝ)) * ((em2Hi : ℝ) / (M20 : ℝ)) =
          (((em2u : ℝ) * (em2Hi : ℝ)) / (M20 : ℝ)) / (M20 : ℝ) := by ring
      rw [h4] at h2
      exact h2.trans (div_le_div_of_nonneg_right h3 hM20_pos.le)
    rcases eq_or_lt_of_le hjk with rfl | hlt_jk
    · rcases hbox_of_ge hkStart with ⟨box, hget, hokBox⟩
      have hlo_j : 19 ≤ binLo stepInv j := by
        unfold binLo; rw [le_div_iff₀ hsR]
        have : 19 * stepInv ≤ j - 1 := by lia
        exact_mod_cast this
      have hEm2u_bin : Real.exp (-(binLo stepInv j / 2)) ≤ (em2u : ℝ) / (M20 : ℝ) := by
        refine Eq.trans_le ?_ hEm2; unfold binLo; congr 2; ring
      have hEm2v_bin : Real.exp (-(binHi stepInv j / 2)) ≤ (em2v : ℝ) / (M20 : ℝ) := by
        refine Eq.trans_le ?_ hEm2'; unfold binHi; congr 2; ring
      exact ⟨box, hget,
        primeBinValid_of_checkGrhMidBox hPsi hs hlo_j hExp' hEm2u_bin hEm2v_bin hOm hEm2Hi hEm2Lo hokBox⟩
    · exact ih (j + 1) m' e' em2v res (by lia) (by rwa [Nat.add_sub_cancel])
        (by rwa [Nat.add_sub_cancel]) hrest k hkStart (by lia) (by lia)

theorem primeGridValidOn_of_checkGrhMidRange
    (hPsi : PsiSchoenfeldBound19)
    {grid : SharedPrimeGrid} {stepInv jStart jEnd eHi omHi em2Hi em2Lo : ℕ}
    (hstep : grid.stepInv = stepInv)
    (hs : 0 < stepInv)
    (h19 : 19 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hEm2Hi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M20 : ℝ))
    (hEm2Lo : (em2Lo : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ)))))
    (hchk : checkGrhMidRange stepInv jStart jEnd eHi omHi em2Hi em2Lo grid.bins = true) :
    PrimeGridValidOn grid jStart jEnd := by
  refine ⟨by rwa [hstep], fun j hj1 hj2 => ?_⟩
  unfold checkGrhMidRange at hchk
  rcases Option.isSome_iff_exists.mp hchk with ⟨res, hres⟩
  have h0_exp : Real.exp (((1 - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (M20 : ℝ) * (10 : ℝ) ^ (-20 : ℤ) := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.exp_zero]
    unfold M20; norm_num
  have h0_em2 : Real.exp (-(((1 - 1 : ℕ) : ℝ) / (2 * (stepInv : ℝ)))) ≤ (M20 : ℝ) / (M20 : ℝ) := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero]
    unfold M20; norm_num
  have hres' := checkGrhMidChunk_valid hPsi hs h19 heHi hOm hEm2Hi hEm2Lo jEnd 1 M20 (-20)
    M20 res le_rfl h0_exp h0_em2 hres j hj1 (by lia) (by lia)
  rwa [hstep]

theorem sharedGrid8_mid_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValidOn SharedDataInternal.sharedGrid8 153 603 :=
  primeGridValidOn_of_checkGrhMidRange hPsi
    (stepInv := 8) (eHi := E8_HI) (omHi := ONE_M_EM8_HI) (em2Hi := EM2_8_HI) (em2Lo := EM2_8_LO)
    rfl (by decide) (by decide)
    (by simpa using exp_eighth_le_E8_HI)
    (by simpa using one_sub_exp_neg_eighth_le)
    (by rw [show (2 : ℝ) * ((8 : ℕ) : ℝ) = 16 by norm_num]; exact exp_neg_sixteenth_bounds.2)
    (by rw [show (2 : ℝ) * ((8 : ℕ) : ℝ) = 16 by norm_num]; exact exp_neg_sixteenth_bounds.1)
    check_sharedGrid8_mid

theorem sharedGrid4_mid_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValidOn SharedDataInternal.sharedGrid4 77 458 :=
  primeGridValidOn_of_checkGrhMidRange hPsi
    (stepInv := 4) (eHi := E4_HI) (omHi := ONE_M_EM4_HI) (em2Hi := EM4_2_HI) (em2Lo := EM2_4_LO)
    rfl (by decide) (by decide)
    (by simpa using exp_quarter_le_E4_HI)
    (by simpa using one_sub_exp_neg_quarter_le)
    (by rw [show (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 by norm_num]; exact exp_neg_eighth_le)
    (by rw [show (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 by norm_num]; exact exp_neg_eighth_lo)
    check_sharedGrid4_mid

theorem sharedGrid2_mid_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValidOn SharedDataInternal.sharedGrid2 39 236 :=
  primeGridValidOn_of_checkGrhMidRange hPsi
    (stepInv := 2) (eHi := E2_HI) (omHi := ONE_M_EM2_HI) (em2Hi := EM4_1_HI) (em2Lo := EM2_2_LO)
    rfl (by decide) (by decide)
    (by simpa using exp_half_le_E2_HI)
    (by simpa using one_sub_exp_neg_half_le)
    (by rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]; exact exp_neg_quarter_le)
    (by rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]; exact exp_neg_quarter_lo)
    check_sharedGrid2_mid

theorem sharedGrid1_mid_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValidOn SharedDataInternal.sharedGrid1 20 110 :=
  primeGridValidOn_of_checkGrhMidRange hPsi
    (stepInv := 1) (eHi := E1_HI) (omHi := ONE_M_EM1_HI) (em2Hi := EM2_1_HI) (em2Lo := EM2_1_LO)
    rfl (by decide) (by decide)
    (by simpa using exp_one_le_E1_HI)
    (by simpa using one_sub_exp_neg_one_le)
    (by rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num]; exact exp_neg_half_mid_bounds.2)
    (by rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num]; exact exp_neg_half_mid_bounds.1)
    check_sharedGrid1_mid

theorem sharedGridExt1_mid_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValidOn sharedGridExt1 20 110 :=
  primeGridValidOn_of_checkGrhMidRange hPsi
    (stepInv := 1) (eHi := E1_HI) (omHi := ONE_M_EM1_HI) (em2Hi := EM2_1_HI) (em2Lo := EM2_1_LO)
    rfl (by decide) (by decide)
    (by simpa using exp_one_le_E1_HI)
    (by simpa using one_sub_exp_neg_one_le)
    (by rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num]; exact exp_neg_half_mid_bounds.2)
    (by rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num]; exact exp_neg_half_mid_bounds.1)
    check_sharedGridExt1_mid

theorem sharedGrid16_all_valid : PrimeGridValid SharedDataInternal.sharedGrid16 285 :=
  sharedGrid16_valid

theorem sharedGrid8_all_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValid SharedDataInternal.sharedGrid8 603 :=
  PrimeGridValid.of_split sharedGrid8_u19_valid (sharedGrid8_mid_valid_of_psi hPsi)

theorem sharedGrid4_all_valid_of_psi (hPsi : PsiSchoenfeldBound19) :
    PrimeGridValid SharedDataInternal.sharedGrid4 458 :=
  PrimeGridValid.of_split sharedGrid4_u19_valid (sharedGrid4_mid_valid_of_psi hPsi)

theorem sharedGrid2_all_valid_of_psi (hPsi : PsiSchoenfeldBound19)
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValid SharedDataInternal.sharedGrid2 590 :=
  PrimeGridValid.of_split
    (PrimeGridValid.of_split sharedGrid2_u19_valid (sharedGrid2_mid_valid_of_psi hPsi))
    (sharedGrid2_tail_valid_of_grh hGRH)

theorem sharedGrid1_all_valid_of_psi (hPsi : PsiSchoenfeldBound19)
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValid SharedDataInternal.sharedGrid1 303 :=
  PrimeGridValid.of_split
    (PrimeGridValid.of_split sharedGrid1_u19_valid (sharedGrid1_mid_valid_of_psi hPsi))
    (sharedGrid1_tail_valid_of_grh hGRH)

theorem sharedGridExt1_all_valid_of_psi (hPsi : PsiSchoenfeldBound19)
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValid sharedGridExt1 1201 :=
  PrimeGridValid.of_split
    (PrimeGridValid.of_split sharedGridExt1_u19_valid (sharedGridExt1_mid_valid_of_psi hPsi))
    (sharedGridExt1_tail_valid_of_grh hGRH)

end BuchstabSwitchingK2.FiniteSlabs
