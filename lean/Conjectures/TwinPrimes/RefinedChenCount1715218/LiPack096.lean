import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack095
import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack067

section PartLiGeometry

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIBound01,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (d)
open Erdos287.SpectralProbe Erdos287.PairPrimeMoment Erdos287.DIAverage
open Erdos287.DIBilinear Erdos287.DIMellin Erdos287.ClassicalDI.CorrectedBound
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open scoped Classical SchwartzMap FourierTransform ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

 
def both (U V P Z F : ℝ) (hZ : 0 < Z) :=
  max (firstMassBudget row U V P Z F hZ) (firstMassBudget row.adj U V P Z F hZ)

def ceiling (U V P Z F : ℝ) (hZ : 0 < Z) :=
  max (both (row.signed false) U V P Z F hZ) (both (row.signed true) U V P Z F hZ)

theorem signed_le (U V P Z F : ℝ) (hZ : 0 < Z) (negative : Bool) :
    both (row.signed negative) U V P Z F hZ ≤ ceiling row U V P Z F hZ := by
  cases negative
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem firstMassBudget_nonneg {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F) :
    0 ≤ firstMassBudget row U V P Z F hZ := by
  exact add_nonneg (by positivity)
    (mul_nonneg hF (add_nonneg
      (add_nonneg (periodicIntervalSup_nonneg row _ _ _ hZ)
        (periodicIntervalSup_nonneg row _ _ _ hZ))
      (periodicIntervalSup_nonneg row _ _ _ hZ)))

theorem ceiling_nonneg {U V P Z F : ℝ} (hU : 0 < U) (hV : 0 < V) (hP : 0 < P)
    (hZ : 0 < Z) (hF : 0 ≤ F) : 0 ≤ ceiling row U V P Z F hZ :=
  (firstMassBudget_nonneg (row.signed false) hU hV hP hZ hF).trans
    ((le_max_left _ _).trans (signed_le row U V P Z F hZ false))

theorem ceiling_bound {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    ceiling row U V P ((U * V) ^ 2 / P) F hZ ≤
      (averagedMassConstant * F * (U * V) ^ (5 * d)) * (U * V) * P := by
  unfold ceiling both
  exact max_le
    (max_le (averaged_firstMassBudget_factored _ hU hV hL hP hPL hF hZ)
      (averaged_firstMassBudget_factored _ hU hV hL hP hPL hF hZ))
    (max_le (averaged_firstMassBudget_factored _ hU hV hL hP hPL hF hZ)
      (averaged_firstMassBudget_factored _ hU hV hL hP hPL hF hZ))

def sourceGeometryBudget (U V P Q Cgeo D Y F E : ℝ)
    (hZ : 0 < (U * V) ^ 2 / P) : ℝ :=
  holomorphicSourceBudget U V P Q D E +
    spectralFamilyBudget U V Q Cgeo D Y 1
      (ceiling row U V P ((U * V) ^ 2 / P) F hZ) E

set_option maxHeartbeats 1200000 in
theorem sourceGeometryBudget_nonneg {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (_hF : 0 ≤ F) (_hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    0 ≤ sourceGeometryBudget row U V P Q Cgeo D Y F E hZ := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  exact add_nonneg (by positivity)
    (mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
theorem sameSign_source_pointwise {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand row hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hc : (∑ n ∈ frequencyWindow P, ‖hColumn (row.signed negative) P ξ n‖ ^ 2) ≤ 2 * P := by
    apply le_trans _ (frequencyWindow_card hP.le)
    exact (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (hColumn_norm (row.signed negative) P ξ n) 2).trans (by simp)
  have hb := sameSign_coprime_geometry_bound hU hV hP hQ hD hd
    (frequencyWindow P) (frequencyWindow Q) (hColumn (row.signed negative) P ξ)
    (typeISecondCBColumn C P Q Y B ξ) (fun _ hn => frequencyWindow_pos hn)
    (fun _ hn => frequencyWindow_pos hn)
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hscale (fun _ hn => (frequencyWindow_bounds hP.le hn).2)
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2) hc
  simp only [typeISecondCBColumn_norm] at hb
  have he := source_firstFamilyEnergy_bound (row.signed negative)
    (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have he' := he.trans (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans (signed_le row U V P _ F hZ negative)) (MellinBudget.abelCost_nonneg ξ))
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
    (ceiling_nonneg row (zero_lt_one.trans hU) hV hP hZ hF) ξ he'
  have hholo :
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (columnEnergy Q B) ≤
      (MellinBudget.abelCost ξ * d) * holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
    have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ)
      (show 0 ≤ d * holomorphicSourceBudget U V P Q D (columnEnergy Q B) by
        unfold holomorphicSourceBudget; positivity)
    convert hh using 1 <;> unfold holomorphicSourceBudget <;> ring
  have hgeom : ‖typeISecondCSameSignIntegrand row hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * d) *
        sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) hZ := by
    apply hb.trans
    convert add_le_add hholo hs using 1 <;>
      dsimp only [sourceGeometryBudget, columnEnergy]; ring
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.sourceTest_abel_fixed_budget hP hP₀ hY negative ξ)
    (sourceGeometryBudget_nonneg row (zero_lt_one.trans hU) hV hP hQ hD hY1 hF
      (columnEnergy_nonneg Q B) hZ))

set_option maxHeartbeats 1200000 in
theorem opposite_source_pointwise {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand row hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        (2 * sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity)) := by
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hb := opposite_coprime_raw_geometry_bound hU hV hP hQ hD hd
    (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q))
    (hColumnInt (row.signed negative) P ξ)
    (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
    (fun _ hn => negativeFrequencyWindow_neg hn)
    (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hscale (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
  simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hb
  have he := source_negative_firstFamilyEnergy_bound (row.signed negative)
    (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have he' := he.trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (signed_le row U V P _ F hZ negative)) (MellinBudget.abelCost_nonneg ξ))
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
    (ceiling_nonneg row (zero_lt_one.trans hU) hV hP hZ hF) ξ he'
  have hholo : 0 ≤ holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
    unfold holomorphicSourceBudget
    positivity
  have hgeom : ‖typeISecondCOppositeIntegrand row hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * d) *
        (2 * sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) hZ) := by
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans
    dsimp only [sourceGeometryBudget]
    have hh := mul_nonneg (mul_nonneg (MellinBudget.abelCost_nonneg ξ) hd) hholo
    dsimp only [columnEnergy] at *
    nlinarith
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.sourceTest_abel_fixed_budget hP hP₀ hY negative ξ)
    (mul_nonneg (by norm_num) (sourceGeometryBudget_nonneg row
      (zero_lt_one.trans hU) hV hP hQ hD hY1 hF (columnEnergy_nonneg Q B) hZ)))

set_option maxHeartbeats 1200000 in
theorem sameSign_source_integral_bound {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCSameSignIntegrand row hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCSameSignIntegrand row hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  have hp := sameSign_source_pointwise row (C := C) hU hV hD hP hQ hP₀ hY negative B hscale hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity))
    (typeISecondCSameSignIntegrand_continuous row hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1; ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

set_option maxHeartbeats 1200000 in
theorem opposite_source_integral_bound {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCOppositeIntegrand row hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCOppositeIntegrand row hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        2 * Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  have hp := opposite_source_pointwise row (C := C) hU hV hD hP hQ hP₀ hY negative B hscale hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      (2 * sourceGeometryBudget row U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity)))
    (typeISecondCOppositeIntegrand_continuous row hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1; ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

set_option maxHeartbeats 1200000 in
theorem sameSign_fullSource_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCSameSignFullSource row D C P Q negative B‖ ≤
      Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  rw [typeISecondCSameSignFullSource_eq_raw row hU hV hC hP hQ hY hscale,
    typeISecondCSameSignRawSource_eq_integral row hU hV hD hC hP hQ hY hscale]
  apply (sameSign_source_integral_bound row hU hV hD.le hP hQ (by positivity) hY
    negative B ?_ hF hdiv).2
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 1200000 in
theorem opposite_fullSource_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCOppositeFullSource row D C P Q negative B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  rw [typeISecondCOppositeFullSource_eq_raw row hU hV hC hP hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral row hU hV hD hC hP hQ hY hscale]
  apply (opposite_source_integral_bound row hU hV hD.le hP hQ (by positivity) hY
    negative B ?_ hF hdiv).2
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 1200000 in
theorem sourceGeometryBudget_mono_energy {U V P Q Cgeo D Y F E E' : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hZ : 0 < (U * V) ^ 2 / P) (hE : E ≤ E') :
    sourceGeometryBudget row U V P Q Cgeo D Y F E hZ ≤
      sourceGeometryBudget row U V P Q Cgeo D Y F E' hZ := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity)))
      (mul_nonneg (mul_nonneg (by positivity) (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
theorem fullSwitch_source_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative opposite : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCFullSwitch row D C P Q negative opposite B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  unfold typeISecondCFullSwitch
  split_ifs
  · exact opposite_fullSource_bound row hU hV hD hC hP hQ hY hscale negative B hF hdiv
  · have hh := sameSign_fullSource_bound row hU hV hD hC hP hQ hY hscale negative B hF hdiv
    have hp : 0 ≤ Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (fixedSourceCost_nonneg _ _ _))
        (sourceGeometryBudget_nonneg row (zero_lt_one.trans hU) hV hP hQ hD.le
          (typeISecondCSource_window_one hY) hF (columnEnergy_nonneg Q B) (by positivity))
    linarith

end
end Chen1715.Li.Row

end PartLiGeometry

section PartLiDictionary

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (d)
open Erdos287.SpectralProbe Erdos287.PairPrimeMoment Erdos287.DIAverage
open Erdos287.DIBilinear Erdos287.DIMellin Erdos287.ClassicalDI.CorrectedBound
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open scoped Classical SchwartzMap FourierTransform ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

def typeISecondCPairSource (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) : ℂ :=
  ∑ h : frequencyWindow P, ∑ w : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli u v C,
      (row.signed negativeH).coeff h * typeISecondCFixedCell D C negativeH opposite h w (B w) c

set_option maxHeartbeats 1200000 in
theorem typeISecondCPairSource_ite (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) (p : Prop) [Decidable p] :
    typeISecondCPairSource row D C P Q negativeH opposite u v (fun w => if p then B w else 0) =
      if p then typeISecondCPairSource row D C P Q negativeH opposite u v B else 0 := by
  by_cases hp : p <;>
    simp only [hp, ite_true, ite_false, typeISecondCPairSource, typeISecondCFixedCell,
      zero_mul, mul_zero, sum_const_zero]

set_option maxHeartbeats 1200000 in
theorem typeISecondCFullSwitch_eq_pairs {U V : ℝ} (D C P Q : ℝ) (negativeH opposite : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCFullSwitch row D C P Q negativeH opposite B =
      ∑ q : coprimeDyadicPairs U V,
        typeISecondCPairSource row D C P Q negativeH opposite q.val.val.1 q.val.val.2 (B q) := by
  cases opposite <;> rfl

set_option maxHeartbeats 1200000 in
theorem typeISecondCFullSwitch_fixed {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (u : ℕ) (hu : u ∈ frequencyWindow U) (B : ℕ → ℤ → ℂ) :
    typeISecondCFullSwitch row D C P Q negativeH (Bool.xor negativeH negativeW)
      (typeISecondFixedCoefficient (U := U) (V := V) u negativeW B) =
      ∑ v ∈ frequencyWindow V, if u.Coprime v then
        typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) u v
          (fun w => B v (typeIFirstSignedFrequency negativeW w)) else 0 := by
  rw [typeISecondCFullSwitch_eq_pairs row]
  calc
    _ = ∑ q : coprimeDyadicPairs U V, if q.val.val.1 = u then
        typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) u q.val.val.2
          (fun w => B q.val.val.2 (typeIFirstSignedFrequency negativeW w)) else 0 := by
      apply sum_congr rfl
      intro q hq
      change typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW)
        q.val.val.1 q.val.val.2
        (fun w => if q.val.val.1 = u then B q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0) = _
      rw [typeISecondCPairSource_ite]
      by_cases he : q.val.val.1 = u
      · simp only [ite_eq_left he]
        exact congrArg (fun a : ℕ =>
          typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) a q.val.val.2
            (fun w => B q.val.val.2 (typeIFirstSignedFrequency negativeW w))) he
      · simp only [ite_eq_right he]
    _ = _ := typeISecond_fixed_pair_sum (U := U) (V := V) u hu
      (fun v => typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) u v
        (fun w => B v (typeIFirstSignedFrequency negativeW w)))

set_option maxHeartbeats 1200000 in
theorem typeISecondCPairSource_finite (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) :
    typeISecondCPairSource row D C P Q negativeH opposite u v B =
      ∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
        ∑ c ∈ typeISecondCCompactModuli u v C,
          (row.signed negativeH).coeff h * typeISecondCFixedCell D C negativeH opposite h w (B w) c := by
  unfold typeISecondCPairSource
  apply typeISecond_sum_subtype_eq
  intro h
  apply typeISecond_sum_subtype_eq
  intro w
  rfl

set_option maxHeartbeats 1200000 in
theorem typeISecondCPairSource_zero_of_not_coprime (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) (huv : ¬u.Coprime v) :
    typeISecondCPairSource row D C P Q negativeH opposite u v B = 0 := by
  simp only [typeISecondCPairSource,
    typeISecondCCompactModuli_empty_of_not_coprime u v C huv, sum_empty, sum_const_zero]

set_option maxHeartbeats 1200000 in
theorem typeISecond_fixed_pair_source (D C P Q : ℝ) (u v : ℕ+)
    (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) :
    (∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
      (row.signed negativeH).coeff h * (B v (typeIFirstSignedFrequency negativeW w) *
        ∑ c ∈ typeISecondCompactPNats C,
          typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
            (DICutoff.schwartzPhi DICutoff.order) D C u v c
            (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h))) =
      typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) u v
        (fun w => B v (typeIFirstSignedFrequency negativeW w)) := by
  rw [typeISecondCPairSource_finite]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro w hw
  rw [← mul_sum]
  exact congrArg (_ * ·) (typeISecond_fixed_c_sum D C u v negativeH negativeW h w _)

def typeISecondFixedSignedBlock (D C P Q V : ℝ) (u : ℕ+)
    (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) : ℂ :=
  ∑ v ∈ typeISecondWindowPNats V, ∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
    (row.signed negativeH).coeff h * (B v (typeIFirstSignedFrequency negativeW w) *
      ∑ c ∈ typeISecondCompactPNats C,
        typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C u v c
          (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h))

set_option maxHeartbeats 1200000 in
theorem typeISecond_fixed_signed_dictionary {U V : ℝ} (D C P Q : ℝ) (u : ℕ+)
    (hu : (u : ℕ) ∈ frequencyWindow U) (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) :
    typeISecondFixedSignedBlock row D C P Q V u negativeH negativeW B =
      typeISecondCFullSwitch row D C P Q negativeH (Bool.xor negativeH negativeW)
        (typeISecondFixedCoefficient (U := U) (V := V) u negativeW B) := by
  unfold typeISecondFixedSignedBlock
  simp_rw [typeISecond_fixed_pair_source]
  apply (typeISecond_window_pnats_sum V (fun v : ℕ =>
    typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) u v
      (fun w => B v (typeIFirstSignedFrequency negativeW w)))).trans
  rw [typeISecondCFullSwitch_fixed row (U := U) (V := V) D C P Q negativeH negativeW u hu B]
  apply sum_congr rfl
  intro v hv
  by_cases huv : (u : ℕ).Coprime v
  · rw [ite_eq_left huv]
  · rw [ite_eq_right huv, typeISecondCPairSource_zero_of_not_coprime row D C P Q _ _ _ _ _ huv]

def sharedShortJointSignedBlock (D C P Q U V : ℝ) (negativeH negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) : ℂ :=
  ∑ u ∈ typeISecondWindowPNats U,
    typeISecondFixedSignedBlock row D C P Q V u negativeH negativeW (B u)

set_option maxHeartbeats 1200000 in
theorem sharedShort_joint_signed_dictionary {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortJointSignedBlock row D C P Q U V negativeH negativeW B =
      typeISecondCFullSwitch row D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) := by
  unfold sharedShortJointSignedBlock
  have he : (∑ u ∈ typeISecondWindowPNats U,
      typeISecondCFullSwitch row D C P Q negativeH (Bool.xor negativeH negativeW)
        (typeISecondFixedCoefficient (U := U) (V := V) u negativeW (B u))) =
      typeISecondCFullSwitch row D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) := by
    simp_rw [typeISecondCFullSwitch_eq_pairs row]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have hmem : q.val.val.1 ∈ frequencyWindow U := (mem_product.mp q.val.property).1
    have hu : (∑ u ∈ typeISecondWindowPNats U,
        typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
          (typeISecondFixedCoefficient (U := U) (V := V) u negativeW (B u) q)) =
        ∑ u ∈ typeISecondWindowPNats U,
          if q.val.val.1 = (u : ℕ) then
            typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
              (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B q) else 0 := by
      apply sum_congr rfl
      intro u hu
      change typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
        (fun w ↦ if q.val.val.1 = (u : ℕ) then B u q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0) = _
      rw [typeISecondCPairSource_ite]
      by_cases h : q.val.val.1 = (u : ℕ)
      · simp only [ite_eq_left h]
        apply congrArg (typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2)
        funext w
        change B u q.val.val.2 (typeIFirstSignedFrequency negativeW w) =
          B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW w)
        rw [h]
      · simp only [ite_eq_right h]
    rw [hu]
    let z := typeISecondCPairSource row D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
      (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B q)
    change (∑ u ∈ typeISecondWindowPNats U, if q.val.val.1 = (u : ℕ) then z else 0) = z
    rw [typeISecond_window_pnats_sum U (fun x ↦ if q.val.val.1 = x then z else 0)]
    simp only [sum_ite_eq, hmem, ite_true]
  apply Eq.trans _ he
  apply sum_congr rfl
  intro u hu
  exact typeISecond_fixed_signed_dictionary row D C P Q u (mem_subtype.mp hu) negativeH negativeW (B u)

set_option maxHeartbeats 1200000 in
theorem sharedShort_joint_signed_frequency_dictionary (D C P Q U V : ℝ)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    (∑ h ∈ frequencyWindow P,
      (row.signed negativeH).coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w ↦ B u v w) (typeIFirstSignedFrequency negativeH h)) =
      sharedShortJointSignedBlock row D C P Q U V negativeH negativeW B := by
  unfold sharedShortJointSignedBlock typeISecondFixedSignedBlock
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, typeISecondMixedFrequency_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro h hh
  exact sharedShortSignedWindow_sum negativeW Q _

set_option maxHeartbeats 1200000 in
theorem sharedShort_joint_signed_rounded_frequency (D C Q U V : ℝ) (negativeW : Bool) (Jh : ℕ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    (∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jh)).erase 0,
      row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) =
      ∑ negativeH : Bool, ∑ jh ∈ range (Jh + 1),
        sharedShortJointSignedBlock row D C (secondHWindowScale jh) Q U V negativeH negativeW B := by
  rw [secondHRounded_signed_sum]
  apply sum_congr rfl
  intro negativeH hnegativeH
  apply sum_congr rfl
  intro jh hjh
  exact sharedShort_joint_signed_frequency_dictionary row D C _ Q U V negativeH negativeW B

end
end Chen1715.Li.Row

end PartLiDictionary

section PartLiTail

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00, DIBound00, DIBound01,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (d)
open Erdos287.SpectralProbe Erdos287.PairPrimeMoment Erdos287.DIAverage
open Erdos287.DIBilinear Erdos287.DIMellin Erdos287.ClassicalDI.CorrectedBound
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open scoped Classical SchwartzMap FourierTransform ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

open Erdos287.DITail

theorem norm_mul_le (n : ℤ) (z : ℂ) : ‖row.coeff n * z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (row.norm_le _)

theorem truncation_norm_le (f : ℤ → ℂ) (hf : Summable (fun h => ‖f h‖)) (H : ℕ) :
    ‖(∑' h : ℤ, row.coeff h * f h) -
      ∑ h ∈ DIPoisson.finiteFrequencies H, row.coeff h * f h‖ ≤
    ∑' h : {h : ℤ // H < h.natAbs}, ‖f h.val‖ := by
  let g (h : ℤ) := row.coeff h * f h
  have hg : Summable (fun h => ‖g h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => row.norm_mul_le h _) hf
  let e : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H} ≃ {h : ℤ // H < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h => by rw [DIPoisson.mem_finiteFrequencies, not_le])
  have htail := e.tsum_eq (fun h => ‖f h.val‖)
  change (∑' h : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H}, ‖f h.val‖) = _ at htail
  have hsum := hg.of_norm.sum_add_tsum_subtype_compl (DIPoisson.finiteFrequencies H)
  change ‖(∑' h : ℤ, g h) - ∑ h ∈ DIPoisson.finiteFrequencies H, g h‖ ≤ _
  rw [← hsum, add_sub_cancel_left, ← htail]
  exact (norm_tsum_le_tsum_norm (hg.subtype _)).trans
    ((hg.subtype _).tsum_le_tsum (fun h => row.norm_mul_le h.val _) (hf.subtype _))

set_option maxHeartbeats 1200000 in
theorem block_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 2 ≤ H) (hY : 0 ≤ Y) (C : ℝ)
    (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ)
    (hqD : ∀ v ∈ Vs, ∀ c ∈ Cs, (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) :
    ‖(∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs F Cs B h) - ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      20 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H * cellL1 Us Vs F Cs B := by
  let K := 5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * cellL1 Us Vs F Cs B
  have hL : 0 ≤ cellL1 Us Vs F Cs B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt (by linarith)).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    unfold DIPoisson.blockFrequency
    calc
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1 * DIPoisson.cellFrequency
            (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
            D C a.1.1 a.1.2 a.2.2 a.2.1 h.val‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1‖ *
            (5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h.val : ℝ) ^ 2)⁻¹) := by
        apply sum_le_sum
        intro a ha
        have ha' := mem_product.mp ha
        have hav := (mem_product.mp ha'.1).2
        have hac := (mem_product.mp ha'.2).2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (cellFrequency_tail_bound r j hj hj2 hD (by linarith) hY C _ _ _ _ _
            (hqD _ hav _ hac) hh) (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; dsimp [K, cellL1]; ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
        ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h.val‖ :=
      row.truncation_norm_le _ (DIPoisson.summable_norm_blockFrequency _ _ hD C Us Vs F Cs B) ⌊H⌋₊
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (DIPoisson.summable_norm_blockFrequency _ _ hD C Us Vs F Cs B |>.subtype _).tsum_le_tsum
        hpoint (hs.mul_left K)
    _ = K * (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp [K]; field_simp; ring

set_option maxHeartbeats 1200000 in
theorem physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {ε X H D C U V W : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hUX : U ≤ X) (hVX : V ≤ X) (hWX : W ≤ X)
    (hHlo : completionHeight ε X V C D ≤ H)
    (hHhi : H ≤ 3 * completionHeight ε X V C D)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖(∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hH : 2 ≤ H := (completionHeight_ge_two hX hε).trans hHlo
  have hlen : D * H ≤ 30 * X ^ ε * X ^ 2 := by
    calc
      _ ≤ D * (3 * completionHeight ε X V C D) :=
        mul_le_mul_of_nonneg_left hHhi hD0.le
      _ = 3 * (D * completionHeight ε X V C D) := by ring
      _ ≤ 3 * (10 * X ^ ε * X ^ 2) :=
        mul_le_mul_of_nonneg_left
          (length_mul_completionHeight_le hX hD0 hDX hVX (by linarith) hCX)
          (by norm_num)
      _ = _ := by ring
  have hcard : (Cs.card : ℝ) ≤ 5 * X :=
    (DIZeroFrequency.card_pnat_le Cs (by linarith : 0 ≤ 5 * C) hCs).trans
      (by linarith)
  have hL1 := DITail.coefficientL1_le Us Vs F B hX
    (fun u hu ↦ (hUs u hu).trans (by linarith))
    (fun v hv ↦ (hVs v hv).trans (by linarith)) (hF.trans (by linarith))
  have hcoef0 : 0 ≤ DITail.coefficientL1 Us Vs F B :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hqD (v : ℕ+) (hv : v ∈ Vs) (c : ℕ+) (hc : c ∈ Cs) :
      (DIPoisson.cellModulus v c : ℝ) / D ≤ H * X ^ (-ε) :=
    (modulus_div_le_completionHeight hX hD0 v c (hVs v hv) (hCs c hc)).trans
      (mul_le_mul_of_nonneg_right hHlo (Real.rpow_nonneg hX0.le _))
  have hraw := block_tail_bound row r r (Nat.le_succ _) hr hD0 hH
    (Real.rpow_nonneg hX0.le _) C Us Vs F Cs B hqD
  have hpow : (X ^ (-ε)) ^ r * X ^ ε * X ^ (5 : ℕ) =
      X ^ (5 + ε - ε * r) := by
    rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_natCast X 5,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-ε)) ^ r) *
        (D * H) * (Cs.card : ℝ) * DITail.coefficientL1 Us Vs F B := by
      convert hraw using 1
      rw [DITail.cellL1_eq]
      ring
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-ε)) ^ r) *
        (30 * X ^ ε * X ^ 2) * (5 * X) *
          (3 * X ^ 2 * Real.sqrt (DITail.coefficientMass Us Vs F B)) := by
      gcongr
    _ = 9000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (5 + ε - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
      rw [← hpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul
        (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 16 * (r + 1 : ℝ)) r] :
          (9000 : ℝ) * (16 * (r + 1 : ℝ)) ^ r ≤
            100000 * (16 * (r + 1 : ℝ)) ^ r)
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
        (by positivity) (by positivity)

set_option maxHeartbeats 1200000 in
theorem rounded_physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {ε X D C U V W : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hUX : U ≤ X) (hVX : V ≤ X) (hWX : W ≤ X)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖(∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h) -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight ε X V C D)),
        row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hh := secondHRoundHeight_bounds
    (show 1 ≤ completionHeight ε X V C D by
      linarith [completionHeight_ge_two (V := V) (C := C) (D := D) hX hε])
  simpa only [Nat.floor_natCast] using
    physical_tail_bound row r hr hε hε1 hX hD hDX hC hCX hUX hVX hWX
      hh.1 hh.2 Us Vs Cs F hUs hVs hCs hF B

set_option maxHeartbeats 1200000 in
theorem rounded_tail_M0 {x D C U V W : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hWX : W ≤ x ^ (3 : ℕ))
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖(∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h) -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight spectralLoss x V C D)),
        row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h‖ ≤
      x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by
    have hv := Threshold.one_le_log_of_quarter_le hx
    exact hv.trans (Real.log_le_self hx0.le)
  have hraw := rounded_physical_tail_bound row DICutoff.order
    (by norm_num [DICutoff.order] : 2 ≤ DICutoff.order)
    (by norm_num [spectralLoss] : 0 ≤ spectralLoss / 3)
    (by norm_num [spectralLoss] : spectralLoss / 3 ≤ 1)
    (one_le_pow₀ hx1 : 1 ≤ x ^ (3 : ℕ))
    hD hDX hC hCX hUX hVX hWX Us Vs Cs F hUs hVs hCs hF B
  rw [cubic_completionHeight hx0, cubic_tail_power hx0] at hraw
  have hpay := Threshold.cutoff_cubic_tail_payment hx
    (j := DICutoff.order) (by norm_num [DICutoff.order]) (by norm_num [DICutoff.order])
  have hpay' :
      100000 * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order *
        x ^ (18 - spectralLoss * DICutoff.order) ≤ x ^ (-90 : ℝ) := by
    simpa only [show (10 : ℝ) ^ 5 = 100000 by norm_num] using hpay
  exact hraw.trans (mul_le_mul_of_nonneg_right hpay' (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
theorem rounded_compact_tail_M0 {x D C U V W : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hWX : W ≤ x ^ (3 : ℕ))
    (Us Vs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖(∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h) -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight spectralLoss x V C D)),
        row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
      x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hC0 : 0 < C := by linarith
  have hh := rounded_tail_M0 row hx hD hDX hC hCX hUX hVX hWX Us Vs (activeCompactModuli C)
    F hUs hVs (fun _ hc => (mem_filter.mp hc).2) hF B
  simpa only [blockFrequency_active_moduli _ hC0] using hh

end
end Chen1715.Li.Row

end PartLiTail
