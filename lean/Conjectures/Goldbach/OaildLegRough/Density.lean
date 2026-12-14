import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost

/- SPDX-License-Identifier: Apache-2.0
Sieve estimates adapted from zhilizeng6648, Goldbach-Proofs ed3d2a671,
IwaniecLaborde1981P2ShortIntervals9over20/LinearSieveBridge.lean.
The square gap permits the lower parameter 5/2 and upper parameter 2. -/

open Finset Filter BigOperators
open Dyadic2k.RI MathlibNt.SieveTheory IwaniecLaborde

namespace Conjectures.Goldbach.OaildLegRough_aux
noncomputable section

open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
  MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
  MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne in
theorem lowerFactor_pos : 0 < suzukiContinuousLowerFactor (5/2) := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
        jr1965Section13HatSourceContract (by norm_num) (by norm_num),
      suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)]
  exact div_pos (mul_pos suzukiLowerSieveAmplitude_pos (Real.log_pos (by norm_num))) (by norm_num)

lemma one_lower_main_estimate {y D η η₁ e ρ : ℝ} {z₀ z U Deff M : ℕ}
    (hypos : 0 < y) (hD1 : 1 ≤ D) (hη : 0 < η) (hη₁pos : 0 < η₁) (hη₁ : η₁ ≤ η / 8)
    (hη₁f : η₁ ≤ suzukiContinuousLowerFactor (5/2) / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hρf : ρ ≤ η / (4 * (suzukiContinuousLowerFactor (5/2) + 1)))
    (hexp : (Real.exp e - 1 + e * Real.exp e) * (suzukiContinuousUpperFactor 2 + η₁) ≤ η / 8)
    (hz3 : 3 ≤ z) (hzz₀ : z₀ < z) (hzEq : z = ⌈D ^ ((1 : ℝ) / (5/2))⌉₊)
    (h2UDeff : 2 * (U * Deff) ≤ M)
    (hlogCutbig : 2 * Real.log 2 / ρ ≤ Real.log (D ^ ((1 : ℝ) / (5/2))))
    (hMertLo : (1 - ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) ≤ allPrimesProdLt z)
    (hMertHi : allPrimesProdLt z ≤ (1 + ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)))
    {sL sU : ArithmeticFunction ℝ}
    (hsLs : ∀ n, U < n → sL n = 0) (hsUs : ∀ n, U < n → sU n = 0)
    (hsLmass : natDivDensityProduct (oddPrimesUpTo z₀) * (1 - e * Real.exp e) ≤ natDivMass U sL)
    (hsUmass : natDivMass U sU ≤ natDivDensityProduct (oddPrimesUpTo z₀) * Real.exp e)
    (hsVle : natDivDensityProduct (oddPrimesUpTo z₀) ≤ natDivMass U sU)
    (hsLU : natDivMass U sL ≤ natDivMass U sU)
    (hrLo : natDivDensityProduct (largeOddPrimes z₀ z) * (suzukiContinuousLowerFactor (5/2) - η₁) ≤
      natDivMass Deff (rosserArithmeticWeight (largeOddPrimes z₀ z) Deff false))
    (hrUp : natDivMass Deff (rosserArithmeticWeight (largeOddPrimes z₀ z) Deff true) ≤
      natDivDensityProduct (largeOddPrimes z₀ z) * (suzukiContinuousUpperFactor 2 + η₁)) :
    let Q := largeOddPrimes z₀ z
    let w := evenFilter * presievedLower sL sU
      (rosserArithmeticWeight Q Deff false) (rosserArithmeticWeight Q Deff true)
    ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) *
      (suzukiContinuousLowerFactor (5/2) - η / 2) ≤ (y / 2) * natDivMass M w := by
  intro Q w
  set fLo := suzukiContinuousLowerFactor (5/2)
  set FUp := suzukiContinuousUpperFactor 2
  have hfLo : 0 < fLo := lowerFactor_pos
  have hFUp : 0 ≤ FUp := suzukiUpperFactor_nonneg (by norm_num) (by norm_num)
  have hDpos : 0 < D := by linarith
  have hQprOdd : ∀ p ∈ Q, p.Prime ∧ Odd p := fun p hp =>
    ⟨(largeOddPrimes_mem hp).1, (largeOddPrimes_mem hp).2.1⟩
  have hrLs : ∀ n, Deff < n → rosserArithmeticWeight Q Deff false n = 0 := fun n hn => by
    by_contra hne
    have := (rosserArithmeticWeight_support Q Deff false hQprOdd hne).2.2.1
    omega
  have hrUs : ∀ n, Deff < n → rosserArithmeticWeight Q Deff true n = 0 := fun n hn => by
    by_contra hne
    have := (rosserArithmeticWeight_support Q Deff true hQprOdd hne).2.2.1
    omega
  have hwOddSupp : ∀ n, U * Deff < n →
      presievedLower sL sU (rosserArithmeticWeight Q Deff false) (rosserArithmeticWeight Q Deff true) n = 0 :=
    fun n hn => by
      change (sU * rosserArithmeticWeight Q Deff false +
        (sL - sU) * rosserArithmeticWeight Q Deff true) n = 0
      rw [add_apply, convolution_support_le le_rfl hsUs hrLs n hn,
        convolution_support_le le_rfl
          (fun d hd => by rw [sub_apply, hsLs d hd, hsUs d hd, sub_zero]) hrUs n hn, add_zero]
  have hMassEq : natDivMass M w =
      (1 / 2) * (natDivMass U sU * natDivMass Deff (rosserArithmeticWeight Q Deff false) +
        (natDivMass U sL - natDivMass U sU) * natDivMass Deff (rosserArithmeticWeight Q Deff true)) := by
    rw [natDivMass_convolution h2UDeff evenFilter_support hwOddSupp, evenFilter_natDivMass le_rfl]
    congr 1
    change natDivMass (U * Deff) (sU * rosserArithmeticWeight Q Deff false +
      (sL - sU) * rosserArithmeticWeight Q Deff true) = _
    rw [natDivMass_add, natDivMass_convolution le_rfl hsUs hrLs,
      natDivMass_convolution le_rfl
        (fun d hd => by rw [sub_apply, hsLs d hd, hsUs d hd, sub_zero]) hrUs,
      natDivMass_sub]
  have hV1 : 0 ≤ natDivDensityProduct (oddPrimesUpTo z₀) :=
    natDivDensityProduct_nonneg _ (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hV2 : 0 ≤ natDivDensityProduct Q :=
    natDivDensityProduct_nonneg _ (fun p hp => (hQprOdd p hp).1.pos)
  have hComb := (presievedRosser_density_bounds hV1 hV2
    (show 0 ≤ fLo - η₁ by linarith) (show 0 ≤ FUp + η₁ by linarith)
    hsLmass hsUmass hsVle hsLU hrLo hrUp).1
  have hFactor : fLo - η / 4 ≤ (fLo - η₁) - (Real.exp e - 1 + e * Real.exp e) * (FUp + η₁) := by
    linarith
  have hMassGe : allPrimesProdLt z * (fLo - η / 4) ≤ natDivMass M w := by
    rw [hMassEq, ← allPrimesProdLt_eq_split hz3 hzz₀]
    calc
      (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q) * (fLo - η / 4)
          = (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q * (fLo - η / 4)) := by ring
      _ ≤ (1 / 2) * (natDivDensityProduct (oddPrimesUpTo z₀) * natDivDensityProduct Q *
            ((fLo - η₁) - (Real.exp e - 1 + e * Real.exp e) * (FUp + η₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFactor (mul_nonneg hV1 hV2)) (by norm_num)
      _ ≤ (1 / 2) * (natDivMass U sU * natDivMass Deff (rosserArithmeticWeight Q Deff false) +
            (natDivMass U sL - natDivMass U sU) * natDivMass Deff (rosserArithmeticWeight Q Deff true)) :=
          mul_le_mul_of_nonneg_left hComb (by norm_num)
  have hlogCutpos : 0 < Real.log (D ^ ((1 : ℝ) / (5/2))) :=
    (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hρ).trans_le hlogCutbig
  have hlogzpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogRatio : 1 - ρ / 2 ≤ Real.log (D ^ ((1 : ℝ) / (5/2))) / Real.log (z : ℝ) := by
    have hzle : (z : ℝ) ≤ 2 * D ^ ((1 : ℝ) / (5/2)) := by
      rw [hzEq]
      have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hDpos.le ((1 : ℝ) / (5/2)))
      have hge1 : 1 ≤ D ^ ((1 : ℝ) / (5/2)) := Real.one_le_rpow hD1 (by norm_num)
      linarith
    have hlogzle : Real.log (z : ℝ) ≤ Real.log (D ^ ((1 : ℝ) / (5/2))) + Real.log 2 := by
      have h := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hzle
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hDpos _).ne'] at h
      linarith
    have hlogzbig : 2 * Real.log 2 / ρ ≤ Real.log (z : ℝ) :=
      hlogCutbig.trans (Real.log_le_log (Real.rpow_pos_of_pos hDpos _) (hzEq ▸ Nat.le_ceil _))
    have hdiv : Real.log 2 / Real.log (z : ℝ) ≤ ρ / 2 := by
      rw [div_le_iff₀ hlogzpos]
      have := (div_le_iff₀ hρ).mp hlogzbig
      linarith
    rw [le_div_iff₀ hlogzpos, sub_mul, one_mul]
    have := (div_le_iff₀ hlogzpos).mp hdiv
    linarith
  have hMertGe : (1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2)))) ≤
      allPrimesProdLt z := by
    have h2 : (1 - ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2)))) ≤
        Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hlogCutpos hlogzpos]
      have hmul := (le_div_iff₀ hlogzpos).mp hlogRatio
      nlinarith [Real.exp_pos (-Real.eulerMascheroniConstant)]
    have h3 : (1 - ρ) ≤ (1 - ρ / 2) * (1 - ρ / 2) := by nlinarith [sq_nonneg ρ]
    calc
      (1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))
          ≤ (1 - ρ / 2) * ((1 - ρ / 2) *
              (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ (1 - ρ / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ allPrimesProdLt z := hMertLo
  have hρmul : ρ * (fLo + 1) ≤ η / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * (fLo + 1))).mp hρf
    linarith
  by_cases hcase : 0 ≤ fLo - η / 4
  · have hρf' : fLo - η / 2 ≤ (1 - ρ) * (fLo - η / 4) := by nlinarith
    calc
      ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) *
          (fLo - η / 2)
          ≤ ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) *
              ((1 - ρ) * (fLo - η / 4)) :=
            mul_le_mul_of_nonneg_left hρf' (by positivity)
      _ = (y / 2) * (((1 - ρ) * (Real.exp (-Real.eulerMascheroniConstant) /
              Real.log (D ^ ((1 : ℝ) / (5/2))))) * (fLo - η / 4)) := by ring
      _ ≤ (y / 2) * (allPrimesProdLt z * (fLo - η / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMertGe hcase) (by positivity)
      _ ≤ (y / 2) * natDivMass M w :=
            mul_le_mul_of_nonneg_left hMassGe (by positivity)
  · have hlogzge : Real.log (D ^ ((1 : ℝ) / (5/2))) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hDpos _) (hzEq ▸ Nat.le_ceil _)
    have hMertLe : allPrimesProdLt z ≤ 2 * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2)))) := by
      have h2 : Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ) ≤
          Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hlogCutpos hlogzge
      exact hMertHi.trans (mul_le_mul (by linarith) h2 (by positivity) (by norm_num))
    have h1 : (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2)))) * (fLo - η / 2) ≤
        allPrimesProdLt z * (fLo - η / 4) := by
      have h2 := mul_le_mul_of_nonpos_right hMertLe (show fLo - η / 4 ≤ 0 by linarith)
      have hbase : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))) := by positivity
      calc
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2)))) * (fLo - η / 2)
            ≤ (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2)))) * (2 * (fLo - η / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) hbase
        _ = (2 * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) * (fLo - η / 4) := by ring
        _ ≤ allPrimesProdLt z * (fLo - η / 4) := h2
    have h2 : ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / (5/2))))) *
        (fLo - η / 2) ≤ (y / 2) * (allPrimesProdLt z * (fLo - η / 4)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hMassGe (by positivity))

end
end Conjectures.Goldbach.OaildLegRough_aux
