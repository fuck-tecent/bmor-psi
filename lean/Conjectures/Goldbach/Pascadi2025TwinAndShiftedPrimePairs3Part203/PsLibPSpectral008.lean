import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSwitchMellin
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSwitchSkewSource
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad

section PsLibPSwitchSkewSpectralScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchSkewSpectral
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of SkewSpectral.
/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

section PartPhysical

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

open Finset PairPrimeMoment DIAverage DIMellin
open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 1200000 in
def skewBudget (U V D C Q F E Z : ℝ) (hU : 0 < U) (hV : 0 < V) (J : ℕ) : ℝ :=
  ∑ _negativeH : Bool, ∑ j ∈ range (J + 1),
    2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
      sourceGeometryBudget U V (secondHWindowScale j) Q (Z / (2 * Real.pi)) D
        (sourceWindowY U V C (secondHWindowScale j) Q) F E
        (by have hp := secondHWindowScale_one_le j; positivity)

set_option maxHeartbeats 1200000 in
theorem skew_block_bound {x U V D C Q F E R Z : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ≤
      signedZeroBudget D U V Q E +
        skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) +
        x ^ (-90 : ℝ) * Real.sqrt E := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) :
      U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds (zero_lt_one.trans hU).le (mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) :
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds (zero_lt_one.trans_le hV).le (mem_subtype.mp hv)
  have ht := rounded_compact_tail_M0 hx hD hDX hC hCX hUX hVX hQX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negativeW (zero_le_one.trans hQ)) (fun u v w => B u v w)
  rw [← sharedShortPhysicalBlock_eq_blockCount] at ht
  have hz := signed_zero_norm_sq_le DICutoff.order (zero_le_one.trans hD)
    (zero_lt_one.trans_le hC) hU.le hV (show 1 ≤ 2 * Q by linarith)
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negativeW Q) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith)⟩)
    (sharedShortSignedWindow_ne_zero negativeW Q)
    (fun w hw => (sharedShortSignedWindow_bounds negativeW (zero_le_one.trans hQ) w hw).2)
    (fun u v w => B u v w)
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hx0 := Threshold.pos_of_quarter_le hx
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity))
  have hz' := Real.le_sqrt_of_sq_le (hz.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
  have hs : ‖∑ negativeH : Bool, ∑ j ∈ range (J + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
      skewBudget U V D C Q F E Z (zero_lt_one.trans hU)
        (zero_lt_one.trans_le hV) J := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    apply sum_le_sum
    intro negativeH _
    apply sum_le_sum
    intro j hj
    exact physical_weighted_bound hU (zero_lt_one.trans_le hV)
      (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le hQ)
      (hY j hj) rfl negativeH negativeW B hF hR hZ hB hW hdiv
  rw [sharedShortPhysicalBlock_signed_rounded_decomposition D C Q U V negativeW J]
  exact norm_add₃_le.trans (add_le_add (add_le_add hz' hs) ht')

set_option maxHeartbeats 1200000 in
theorem skewBudget_square (U V D C Q F E Z : ℝ)
    (hU : 0 < U) (hV : 0 < V) (J : ℕ) :
    skewBudget U V D C Q F E Z hU hV J ^ 2 ≤
      4 * (J + 1 : ℕ) * ∑ j ∈ range (J + 1),
        (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
          sourceGeometryBudget U V (secondHWindowScale j) Q (Z / (2 * Real.pi)) D
            (sourceWindowY U V C (secondHWindowScale j) Q) F E
            (by have hp := secondHWindowScale_one_le j; positivity)) ^ 2 := by
  let f (j : ℕ) := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
    sourceGeometryBudget U V (secondHWindowScale j) Q (Z / (2 * Real.pi)) D
      (sourceWindowY U V C (secondHWindowScale j) Q) F E
      (by have hp := secondHWindowScale_one_le j; positivity)
  have hh := sq_sum_le_card_mul_sum_sq (s := range (J + 1)) (f := f)
  have ht : skewBudget U V D C Q F E Z hU hV J = 2 * ∑ j ∈ range (J + 1), f j := by
    simp only [skewBudget, sum_const, card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, f]
  rw [ht, mul_pow]
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
  simp only [card_range, f] at hh'
  convert hh' using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem skew_block_square {x U V D C Q F E R Z : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      3 * (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * E +
        skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) ^ 2 +
        x ^ (-180 : ℝ) * E) := by
  let S := skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
    (secondHRoundIndex (completionHeight spectralLoss x V C D))
  let Z₀ := signedZeroBudget D U V Q E
  let T := x ^ (-90 : ℝ) * Real.sqrt E
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hB
  have hx0 := Threshold.pos_of_quarter_le hx
  have hb := skew_block_bound hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B hF hR hZ hB hW hdiv hY
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hthree : (Z₀ + S + T) ^ 2 ≤ 3 * (Z₀ ^ 2 + S ^ 2 + T ^ 2) := by
    nlinarith [sq_nonneg (Z₀ - S), sq_nonneg (Z₀ - T), sq_nonneg (S - T)]
  have hz : Z₀ ^ 2 = 160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3 * E := by
    have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
    have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    exact Real.sq_sqrt (by positivity)
  have ht : T ^ 2 = x ^ (-180 : ℝ) * E := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hE, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  exact hs.trans (hthree.trans_eq (by rw [hz, ht]))

end

end DistributionSwitch

end PartPhysical

section PartFinish

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

open Finset PairPrimeMoment DIAverage DIMellin
open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 900000 in
theorem physical_skew_KSq_M0 {x U V D C Q F Ycap E R Z : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F) (_hYcap : 1 ≤ Ycap)
    (hZ0 : 0 < Z) (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ Ycap) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      classicalBlockFactor x U V Q F Ycap
        (secondHRoundIndex (completionHeight spectralLoss x V C D)) *
          skewKSq U V Q C D Z *
          E := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let A := Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
    (1 + Real.log (2 * Ycap)) ^ 2 * skewNonzero U V C D Z * E
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hD0 := zero_lt_one.trans_le hD
  have hC0 := zero_lt_one.trans_le hC
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hB
  have hNZ : 0 ≤ skewNonzero U V C D Z := by unfold skewNonzero; positivity
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      Threshold.spectralConstant_pos.le (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _))
        (sq_nonneg _)) hNZ) hE
  have hper (j : ℕ) (hj : j ∈ range (J + 1)) :
      (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
        sourceGeometryBudget U V (secondHWindowScale j) Q (Z / (2 * Real.pi)) D
          (sourceWindowY U V C (secondHWindowScale j) Q) F E (by
            have hp := secondHWindowScale_one_le j; positivity)) ^ 2 ≤ A := by
    have hY1 := typeISecondCSource_window_one (hYlo j hj)
    apply (skew_square hZ0 hU hV hD0 hC0
      (secondHWindowScale_one_le j) (zero_lt_one.trans_le hQ) hY1
      (hPL j hj) hQL hF hE).trans
    have hlog := Real.log_le_log (show 0 < 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)
      (mul_le_mul_of_nonneg_left (hYhi j hj) (by norm_num : (0 : ℝ) ≤ 2))
    have hsq := pow_le_pow_left₀
      (show 0 ≤ 1 + Real.log (2 * sourceWindowY U V C (secondHWindowScale j) Q) by
        linarith [Real.log_nonneg (show 1 ≤ 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)])
      (add_le_add (le_refl (1 : ℝ)) hlog) 2
    have hh := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        skewNonzero U V C D Z * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Threshold.spectralConstant_pos.le
          (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) hNZ) hE)
    dsimp only [A]
    convert hh using 1 <;> ring
  have hs : skewBudget U V D C Q F E Z hU0 hV0 J ^ 2 ≤ 4 * (J + 1 : ℕ) ^ 2 * A := by
    apply (skewBudget_square U V D C Q F E Z hU0 hV0 J).trans
    have hh := sum_le_sum hper
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4 * (J + 1 : ℕ) by positivity)
    convert hh' using 1; ring
  have hNZle : skewNonzero U V C D Z ≤ skewKSq U V Q C D Z :=
    le_add_of_nonneg_right (by positivity)
  have hZle : D ^ 2 * Q * U ≤ skewKSq U V Q C D Z :=
    le_add_of_nonneg_left hNZ
  have hK1 : 1 ≤ skewKSq U V Q C D Z :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hD) hQ) hU.le).trans hZle
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hz := mul_le_mul_of_nonneg_left hZle
    (show 0 ≤ 320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 * E by positivity)
  have hspec := mul_le_mul_of_nonneg_left hNZle
    (show 0 ≤ 4 * (J + 1 : ℕ) ^ 2 * Threshold.spectralConstant * F *
      (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Ycap)) ^ 2 * E by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        Threshold.spectralConstant_pos.le) (by linarith))
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hE)
  have htail := mul_le_mul_of_nonneg_left hK1
    (show 0 ≤ x ^ (-180 : ℝ) * E by
      exact mul_nonneg (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _) hE)
  have hb := skew_block_square hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B (by linarith) hR hZ hB hW hdiv hYlo
  apply hb.trans
  have hh := add_le_add (add_le_add hz (hs.trans (by
    dsimp only [A]
    convert hspec using 1; ring))) htail
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [classicalBlockFactor]
  convert hh' using 1 <;> ring

set_option maxHeartbeats 21200000 in
theorem physical_skew_bound_M0 {x U V D C Q E R Z : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (hlevel : 4 * (U * V) ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ)
    (hZ0 : 0 < Z) (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ x ^ (3 : ℕ)) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        skewKSq U V Q C D Z *
          E := by
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hF : 1 ≤ x ^ DITail.omega := Real.one_le_rpow hx1 (by norm_num [DITail.omega])
  have hYcap : 1 ≤ x ^ (3 : ℕ) := one_le_pow₀ hx1
  have hb := physical_skew_KSq_M0 hx hU hV hQ hQL hD hDX hC hCX hUX hVX hQX
    negativeW B hF hYcap hZ0 hR hZ hB hW
    (fun l _ hl => typeISecondDI_divisor_le_M26 (Threshold.legacy_quarter_le hx) hlevel l hl)
    hPL hYlo hYhi
  apply hb.trans
  have hpay := classicalBlockFactor_payment hx hU.le hV hQ hYcap hC hD hF
    hUX hVX hCX hQX le_rfl le_rfl
  have hK := skewKSq_nonneg (zero_lt_one.trans hU).le (zero_le_one.trans hV)
    (zero_le_one.trans hQ) (zero_le_one.trans hC) (zero_le_one.trans hD) hZ0.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay hK)
    ((DITail.coefficientMass_nonneg _ _ _ _).trans hB)

end

end DistributionSwitch

end PartFinish

section PartSkewKernel

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff Erdos287.PairPrimeMoment TwinSwitch.ETwo

namespace DistributionSwitch
noncomputable section

def skewKernel (D C : ℝ) (u : ℕ) (w : ℤ) : ℂ :=
  ∑ c ∈ Icc 1 ⌈5*C⌉₊, ∑ b ∈ Icc 1 ⌈5*D⌉₊,
    if (b*u).Coprime c then
      (spectralWeight C c : ℂ) * (spectralWeight D b : ℂ) * phaseInv (b*u) c w
    else 0

theorem skew_cell {D : ℝ} (hD : 0 < D) (C : ℝ) (u v : ℕ+) (hv : v.val = 1) (w : ℤ) :
    (∑ c ∈ typeISecondCompactPNats C, schwartzPhi order ((c : ℝ) / C) *
      ∑' k : ℤ, typeISecondNativeKernel c v u w k * schwartzPhi order ((k : ℝ) / D)) =
    skewKernel D C u w := by
  unfold skewKernel typeISecondCompactPNats
  refine sumPNats _ (fun n hn => (mem_Icc.mp hn).1) _ _ ?_
  intro c
  rw [spectralWeight_tsum hD, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integralReciprocal_cell, schwartzPhi_apply, hv, mul_one]
  change ((spectralWeight C c : ℂ) * _) = _
  split <;> ring

 
def unitColumn (A : ℕ → ℕ → ℂ) (u v : ℕ) (w : ℤ) : ℂ :=
  if v = 1 then A u w.natAbs else 0

theorem unitColumn_signed (A : ℕ → ℕ → ℂ) (negative : Bool) (u n : ℕ) :
    unitColumn A u 1 (diSign negative n) = A u n := by
  cases negative <;> simp [unitColumn, diSign]

theorem one_mem_di : 1 ∈ diWindow 1 := by
  simp [diWindow]

theorem unit_mass (U W : ℝ) (negative : Bool) (A : ℕ → ℕ → ℂ) :
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
      (sharedShortSignedWindow negative W) (fun u v w => unitColumn A u v w) =
    ∑ u ∈ diWindow U, ∑ n ∈ diWindow W, ‖A u n‖ ^ 2 := by
  rw [spectral_mass]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem 1 one_mem_di]
  · simp_rw [unitColumn_signed]
  · intro v _ hv
    simp [unitColumn,hv]

theorem unit_block {D : ℝ} (hD : 0 < D) (C U W : ℝ) (negative : Bool)
    (A : ℕ → ℕ → ℂ) :
    sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) D C
      (typeISecondWindowPNats U) (typeISecondWindowPNats 1) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats C) (fun u v w => unitColumn A u v w) =
      ∑ u ∈ diWindow U, ∑ n ∈ diWindow W,
        A u n * skewKernel D C u (diSign negative n) := by
  unfold sharedShortPhysicalBlock
  refine sumDiWindow U _ _ fun u => ?_
  have h1 : (1 : ℕ+) ∈ typeISecondWindowPNats 1 := mem_subtype.mpr one_mem_di
  rw [sum_eq_single_of_mem 1 h1]
  · rw [sharedShortSignedWindow_sum]
    apply sum_congr rfl
    intro k _
    rw [skew_cell hD C u 1 rfl]
    exact congrArg (· * _) (unitColumn_signed A negative u k)
  · intro v _ hv
    have hv' : v.val ≠ 1 := fun h => hv (Subtype.ext h)
    simp [unitColumn,hv']

end
end DistributionSwitch

end PartSkewKernel

section PartPad

open Finset Filter

namespace DistributionSwitch

 
theorem pad_primes {n : ℕ} (hn : 0 < n) (K : ℕ) :
    ∃ T : Finset ℕ, T.card = K ∧ ∀ p ∈ T, p.Prime ∧ n < p ∧ p ≤ 2^K * n := by
  induction K with
  | zero => exact ⟨∅, card_empty, by simp⟩
  | succ K ih =>
    obtain ⟨T, hK, hT⟩ := ih
    have hn' : n ≤ 2^K * n := le_mul_of_one_le_left hn.le (one_le_pow₀ (by decide))
    obtain ⟨p, hp, hp₁, hp₂⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2^K * n) (hn.trans_le hn').ne'
    have hnot : p ∉ T := fun h => hp₁.not_ge (hT p h).2.2
    refine ⟨insert p T, by rw [card_insert_of_notMem hnot, hK], ?_⟩
    intro q hq
    rw [pow_succ', mul_assoc]
    rcases mem_insert.mp hq with rfl | h
    · exact ⟨hp, hn'.trans_lt hp₁, hp₂⟩
    · obtain ⟨h₁,h₂,h₃⟩ := hT q h
      exact ⟨h₁,h₂,h₃.trans (hp₁.le.trans hp₂)⟩

theorem pad_coprime {n c : ℕ} (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ n < p)
    (hc : 0 < c) (h : c < n^T.card) : ∃ p ∈ T, p.Coprime c := by
  by_contra! hf
  have hsub : T ⊆ c.primeFactors := by
    intro p hp
    have ht := (hT p hp).1
    exact Nat.mem_primeFactors.mpr
      ⟨ht, not_not.mp (mt ht.coprime_iff_not_dvd.mpr (hf p hp)), hc.ne'⟩
  apply h.not_ge
  calc
    _ = ∏ _p ∈ T, n := by rw [prod_const]
    _ ≤ ∏ p ∈ T, p := prod_le_prod (fun p hp => (hT p hp).2.le)
    _ ≤ ∏ p ∈ c.primeFactors, p := prod_le_prod_of_subset_of_one_le₀ hsub
      (fun _ _ => Nat.zero_le _) (fun _ hp _ => (Nat.mem_primeFactors.mp hp).1.one_le)
    _ ≤ c := Nat.le_of_dvd hc c.prod_primeFactors_dvd

theorem pad_eventually {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ᶠ x : ℝ in atTop, ∃ T : Finset ℕ, T.card = K ∧
      (∀ p ∈ T, x ^ η ≤ p ∧ (p : ℝ) ≤ x ^ (2*η)) ∧
      ∀ c : ℕ, 0 < c → (c : ℝ) ≤ x^3 → ∃ p ∈ T, p.Coprime c := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3 / η)
  refine ⟨K, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop ((2:ℝ)^K*2))] with x hx hx'
  let n := ⌈x^η⌉₊
  have hx0 := zero_lt_one.trans hx
  have hxη := Real.one_le_rpow hx.le hη.le
  have hn : x^η ≤ n := Nat.le_ceil _
  have hn₀ : 0 < n := Nat.cast_pos.mp ((zero_lt_one.trans_le hxη).trans_le hn)
  obtain ⟨T,hT,hp⟩ := pad_primes hn₀ K
  refine ⟨T,hT,?_,?_⟩
  · intro p ht
    refine ⟨hn.trans (Nat.cast_le.mpr (hp p ht).2.1.le), ?_⟩
    have hn' : (n : ℝ) ≤ 2 * x ^ η := by
      have hh : (n : ℝ) < x^η + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    calc
      (p : ℝ) ≤ (2:ℝ)^K * n := by exact_mod_cast (hp p ht).2.2
      _ ≤ (2:ℝ)^K * (2 * x^η) := by gcongr
      _ ≤ x^η * x^η := by rw [← mul_assoc]; gcongr
      _ = _ := by rw [← Real.rpow_add hx0, two_mul]
  · intro c hc hc'
    refine pad_coprime T (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩) hc ?_
    rw [hT]
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    apply lt_of_le_of_lt hc'
    calc
      x^3 = x ^ (3:ℝ) := by norm_cast
      _ < x ^ (η * K) := Real.rpow_lt_rpow_of_exponent_lt hx
        (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp hK)
      _ = (x^η)^K := Real.rpow_mul_natCast hx0.le _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hn K

end DistributionSwitch

end PartPad

section PartSkewScale

open Finset Filter
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound

namespace DistributionSwitch

noncomputable section

theorem skew_scale_eventually (A η : ℝ) (hη : spectralLoss < η) :
    ∀ᶠ x : ℝ in atTop, A * x ^ spectralLoss ≤ x ^ η := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hη)).eventually (eventually_ge_atTop A)] with x hx h
  calc
    _ ≤ x ^ (η - spectralLoss) * x ^ spectralLoss :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

theorem skew_window_scale {x B S : ℝ} (hx : 1 ≤ x) (hB : 0 < B) (hS : 1 ≤ S)
    {j : ℕ} (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x 1 (B * S) B) + 1)) :
    secondHWindowScale j ≤ 15 * x ^ spectralLoss * S := by
  let Y := completionHeight spectralLoss x 1 (B * S) B
  have hY : 1 ≤ Y :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (completionHeight_ge_two hx (by norm_num [spectralLoss]))
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hend : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j : ℝ) ≤ 3 * Y :=
    (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hY).2
  have he : Y = 10 * x ^ spectralLoss * S := by
    dsimp only [Y, completionHeight]
    rw [one_mul, mul_comm B S, mul_div_cancel_right₀ S hB.ne', max_eq_right hS]
  rw [he] at h
  unfold secondHWindowScale
  linarith only [h]

theorem skew_window_geometry {x U B S W : ℝ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hW : 1 ≤ W) (hWU : W ≤ U)
    (hUx : U ≤ x) (hCx : B * S ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ spectralLoss ≤ B)
    (hUlarge : 15 * x ^ spectralLoss * S ≤ U)
    {j : ℕ} (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x 1 (B * S) B) + 1)) :
    secondHWindowScale j ≤ U ∧
      100 * Real.exp 6 ≤ sourceWindowY U 1 (B * S) (secondHWindowScale j) W ∧
      sourceWindowY U 1 (B * S) (secondHWindowScale j) W ≤ x ^ (3 : ℕ) := by
  let P := secondHWindowScale j
  have hP : 1 ≤ P := secondHWindowScale_one_le j
  have hP' : P ≤ 15 * x ^ spectralLoss * S := skew_window_scale hx (by linarith) hS hj
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hL : 1 ≤ x ^ spectralLoss * S :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx (by norm_num [spectralLoss])) hS
  refine ⟨hP'.trans hUlarge, ?_, ?_⟩
  · have hs : Real.sqrt (P * W) ≤ 4 * (x ^ spectralLoss * S) * Real.sqrt U := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h15 : 15 * (x ^ spectralLoss * S) ≤ 16 * (x ^ spectralLoss * S) ^ 2 := by
        nlinarith [sq_nonneg (x ^ spectralLoss * S - 1)]
      calc
        P * W ≤ (15 * (x ^ spectralLoss * S)) * U := by
          exact mul_le_mul (by simpa only [mul_assoc] using hP') hWU (by positivity) (by positivity)
        _ ≤ (16 * (x ^ spectralLoss * S) ^ 2) * U := by gcongr
        _ = _ := by simp only [mul_pow, Real.sq_sqrt hU0]; ring
    unfold sourceWindowY
    rw [one_mul]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (P * W))).mpr
    calc
      _ ≤ 100 * Real.exp 6 * (2 * 4 * (4 * (x ^ spectralLoss * S) * Real.sqrt U)) := by
        gcongr
        exact Real.pi_lt_four.le
      _ = (3200 * Real.exp 6 * x ^ spectralLoss) * S * Real.sqrt U := by ring
      _ ≤ _ := by gcongr
  · have hs : Real.sqrt U ≤ x := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, hUx.trans (by nlinarith)⟩
    have hd : 1 ≤ 2 * Real.pi * Real.sqrt (P * W) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hP hW))
    unfold sourceWindowY
    rw [one_mul]
    calc
      _ ≤ B * S * Real.sqrt U := div_le_self (by positivity) hd
      _ ≤ x * x := mul_le_mul hCx hs (by positivity) (by linarith)
      _ ≤ x ^ (3 : ℕ) := by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

theorem skew_height_condition {U W C R Y : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hYheight : Y * U ≤ W * R) :
    C ^ 2 * (U * 1) ≤ (C / Real.sqrt Y) ^ 2 * W * R := by
  have h := mul_le_mul_of_nonneg_left hYheight ((sq_nonneg (C / Real.sqrt Y)))
  rw [div_pow, Real.sq_sqrt hY.le] at h ⊢
  rw [mul_one]
  calc
    C ^ 2 * U = (C ^ 2 / Y) * (Y * U) := by field_simp
    _ ≤ _ := by simpa only [mul_assoc] using h

theorem physical_skew_block_single {x U B S W E R Y : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hW : 1 ≤ W) (hWU : W ≤ U)
    (hUx : U ≤ x) (hCx : B * S ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ spectralLoss ≤ B)
    (hUlarge : 15 * x ^ spectralLoss * S ≤ U)
    (hR : 0 < R) (hY : 0 < Y) (hYheight : Y * U ≤ W * R)
    (negative : Bool) (b : ℕ → ℕ → ℤ → ℂ)
    (hMass : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
      (sharedShortSignedWindow negative W) (fun u v w => b u v w) ≤ E)
    (hColumn : WeightedBlock U 1 W R E negative b) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) B (B * S) (typeISecondWindowPNats U)
        (typeISecondWindowPNats 1) (sharedShortSignedWindow negative W)
        (typeISecondCompactPNats (B * S)) (fun u v w => b u v w)‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        skewKSq U 1 W (B * S) B (B * S / Real.sqrt Y) * E := by
  have hxlarge := inner_scale_ge_100000 hx
  have hx1 : 1 ≤ x := by linarith
  have hC : 1 ≤ B * S := one_le_mul_of_one_le_of_one_le hB hS
  have hB' : B ≤ x := (le_mul_of_one_le_right (by linarith) hS).trans hCx
  have hx3 : x ≤ x ^ (3 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 3)
  have hlevel : 4 * (U * 1) ≤ x ^ (3 : ℕ) := by
    rw [mul_one]
    have h4 : 4 ≤ x ^ (2 : ℕ) := by nlinarith
    calc
      4 * U ≤ 4 * x := by gcongr
      _ ≤ x ^ (2 : ℕ) * x := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hx1)
      _ = _ := by ring
  have hW' : W ≤ U * 1 := by simpa only [mul_one] using hWU
  have hgeom {j : ℕ}
      (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x 1 (B * S) B) + 1)) :=
    skew_window_geometry hx1 hU.le hB hS hW hWU hUx hCx hBlarge hUlarge hj
  exact physical_skew_bound_M0 hx hU le_rfl hW hW' hB (hB'.trans hx3)
    hC (hCx.trans hx3) (hUx.trans hx3) (hx1.trans hx3) ((hWU.trans hUx).trans hx3) hlevel
    negative b (by positivity) hR (skew_height_condition (by linarith) hY hYheight)
    hMass hColumn (fun _ hj => by simpa only [mul_one] using (hgeom hj).1)
    (fun _ hj => (hgeom hj).2.1) (fun _ hj => (hgeom hj).2.2)

end

end DistributionSwitch

end PartSkewScale

section PartSkewPay

namespace DistributionSwitch

noncomputable section

private theorem div_sqrt_le_mul_sqrt {P L H Y : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hH : 0 ≤ H) (hY : 0 < Y)
    (h : P ^ 2 ≤ Y * (L ^ 2 * H)) :
    P / Real.sqrt Y ≤ L * Real.sqrt H := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt hY.le, mul_pow, Real.sq_sqrt hH]
  exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm Y] using h)

theorem skew_exceptional_payment {F H S L P Y : ℝ}
    (hF : 1 ≤ F) (hH : 0 < H) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hLS : L ≤ S) (hFH : F * H ≤ S) (hFF : F ^ 2 ≤ S)
    (hY : 0 < Y) (hP : 0 ≤ P) (hPH : P ≤ H * L)
    (hgain : (P ≤ L ∧ P ≤ Y * L) ∨ (F * L ≤ S ∧ P ≤ Y * L) ∨ F * P ≤ Y * L) :
    F ^ 2 * (L + H) * (P / Real.sqrt Y) ≤ 2 * F * Real.sqrt S * S ^ 2 := by
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hY0 : 0 < Y := hY
  have hHS : H ≤ S := (le_mul_of_one_le_left hH.le hF).trans hFH
  have hsum : L + H ≤ 2 * S := by linarith
  have hFs : F ≤ Real.sqrt S := Real.le_sqrt_of_sq_le hFF
  rcases hgain with ⟨hshort, hPY⟩ | ⟨hFL, hPY⟩ | hlong
  · have hp2 : P ^ 2 ≤ Y * (L ^ 2 * 1) := by
      calc
        _ ≤ L * (Y * L) := by
          rw [pow_two]
          exact mul_le_mul hshort hPY hP hL0
        _ = _ := by ring
    have hh : P / Real.sqrt Y ≤ L := by
      simpa only [Real.sqrt_one, mul_one] using
        div_sqrt_le_mul_sqrt hP hL0 (show (0 : ℝ) ≤ 1 by norm_num) hY hp2
    have hf2 : F ^ 2 ≤ F * Real.sqrt S := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hFs hF0.le
    calc
      _ ≤ (F * Real.sqrt S) * (2 * S) * S :=
        mul_le_mul (mul_le_mul hf2 hsum (by positivity) (by positivity))
          (hh.trans hLS) (by positivity) (by positivity)
      _ = _ := by ring
  · have hp2 : P ^ 2 ≤ Y * (L ^ 2 * H) := by
      calc
        _ ≤ (H * L) * (Y * L) := by
          rw [pow_two]
          exact mul_le_mul hPH hPY hP (by positivity)
        _ = _ := by ring
    have hh := div_sqrt_le_mul_sqrt hP hL0 hH.le hY0 hp2
    have hFH' : F * (L + H) ≤ 2 * S := by linarith only [add_le_add hFL hFH]
    have hF2 : F ^ 2 * (L + H) * L ≤ 2 * S ^ 2 := by
      calc
        _ = (F * L) * (F * (L + H)) := by ring
        _ ≤ S * (2 * S) := mul_le_mul hFL hFH' (by positivity) hS0
        _ = _ := by ring
    have hroot : Real.sqrt H ≤ F * Real.sqrt S :=
      (Real.sqrt_le_sqrt hHS).trans (le_mul_of_one_le_left (Real.sqrt_nonneg S) hF)
    calc
      _ ≤ (F ^ 2 * (L + H) * L) * Real.sqrt H := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh
          (show 0 ≤ F ^ 2 * (L + H) by positivity)
      _ ≤ (2 * S ^ 2) * (F * Real.sqrt S) := mul_le_mul hF2 hroot (by positivity) (by positivity)
      _ = _ := by ring
  · have hPY : P ≤ Y * L / F := (le_div_iff₀ hF0).mpr (by simpa only [mul_comm P F] using hlong)
    have hp2 : P ^ 2 ≤ Y * (L ^ 2 * (H / F)) := by
      calc
        _ ≤ (H * L) * (Y * L / F) := by
          rw [pow_two]
          exact mul_le_mul hPH hPY hP (by positivity)
        _ = _ := by ring
    have hh := div_sqrt_le_mul_sqrt hP hL0 (div_nonneg hH.le hF0.le) hY0 hp2
    have hroot : F * Real.sqrt (H / F) ≤ Real.sqrt S := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (div_nonneg hH.le hF0.le)]
      convert hFH using 1
      field_simp
    calc
      _ ≤ (F * (F * Real.sqrt (H / F))) * (L + H) * L := by
        convert mul_le_mul_of_nonneg_left hh (show 0 ≤ F ^ 2 * (L + H) by positivity) using 1
        ring
      _ ≤ (F * Real.sqrt S) * (2 * S) * S :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hroot hF0.le) hsum
          (by positivity) (by positivity)) hLS hL0 (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem skew_fixed_f_payment {B C F G H H₀ L P S W Y E K : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hCS : C ≤ B * S)
    (hF : 1 ≤ F) (hG : 1 ≤ G) (hH : 0 < H)
    (hH₀ : H ≤ H₀) (hF₀ : F ≤ H₀) (hL : 1 ≤ L)
    (hS : 1 ≤ S) (hGL : G * L = S) (hFS : F * H₀ ≤ S)
    (hBpay : F * H₀ * Real.sqrt S ≤ B)
    (hP : 0 ≤ P) (hPH : P ≤ H * L) (_hW : 0 ≤ W) (hWU : W ≤ S * L)
    (hY : 0 < Y) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hEbudget : E ≤ K * ((1 + F / H) * (G * P * H * L * (1 + H / L))))
    (hgain : (P ≤ L ∧ P ≤ Y * L) ∨ (F * L ≤ S ∧ P ≤ Y * L) ∨ F * P ≤ Y * L) :
    F ^ 2 * skewKSq (S * L) 1 W C B (C / Real.sqrt Y) * E ≤
      12 * K * (B ^ 2 * S ^ 3) ^ 2 * (F * H₀ * Real.sqrt S / B) := by
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hH₀0 : 0 < H₀ := hH.trans_le hH₀
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 : 0 < Y := hY
  have hLS : L ≤ S := by
    rw [← hGL]
    exact le_mul_of_one_le_left hL0.le hG
  have hFH : F * H ≤ S := (mul_le_mul_of_nonneg_left hH₀ hF0.le).trans hFS
  have hFF : F ^ 2 ≤ S := by
    have h := (mul_le_mul_of_nonneg_left hF₀ hF0.le).trans hFS
    simpa only [pow_two] using h
  have hHS : H ≤ S := (le_mul_of_one_le_left hH.le hF).trans hFH
  have hsum : L + H ≤ 2 * S := by linarith
  have hsumF : H + F ≤ 2 * H₀ := by linarith
  have hE' : E ≤ K * (S * P * (H + F) * (L + H) / L) := by
    apply hEbudget.trans_eq
    rw [← hGL]
    field_simp
  have hz : B ^ 2 * W * (S * L) ≤ (B * S) * B * (S * L) ^ 2 := by
    calc
      _ ≤ B ^ 2 * (S * L) * (S * L) := by gcongr
      _ ≤ (B ^ 2 * (S * L) * (S * L)) * S := le_mul_of_one_le_right (by positivity) hS
      _ = _ := by ring
  have hcost : skewKSq (S * L) 1 W C B (C / Real.sqrt Y) ≤
      2 * ((B * S) * B * (S * L) ^ 2) + (B * S) * (B * S / Real.sqrt Y) * B * (S * L) := by
    unfold skewKSq skewNonzero
    simp only [one_pow, mul_one, Real.sqrt_one]
    have hterm : C * B * (S * L) ^ 2 + C * (C / Real.sqrt Y) * B * (S * L) ≤
        (B * S) * B * (S * L) ^ 2 + (B * S) * (B * S / Real.sqrt Y) * B * (S * L) := by gcongr
    linarith only [hz, hterm]
  have hmain : F ^ 2 * (2 * ((B * S) * B * (S * L) ^ 2)) * E ≤
      8 * K * (B ^ 2 * S ^ 3) ^ 2 * (F * H₀ * Real.sqrt S / B) := by
    have hPl : L * P ≤ H * S ^ 2 := by
      calc
        _ ≤ L * (H * L) := by gcongr
        _ = H * L ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ F ^ 2 * (2 * ((B * S) * B * (S * L) ^ 2)) *
          (K * (S * P * (H + F) * (L + H) / L)) := by gcongr
      _ = 2 * K * F ^ 2 * B ^ 2 * S ^ 4 * ((L * P) * (H + F) * (L + H)) := by
        field_simp
      _ ≤ 2 * K * F ^ 2 * B ^ 2 * S ^ 4 * ((H * S ^ 2) * (2 * H₀) * (2 * S)) := by gcongr
      _ ≤ 2 * K * F ^ 2 * B ^ 2 * S ^ 4 * ((H₀ * S ^ 2) * (2 * H₀) * (2 * S)) := by gcongr
      _ = 8 * K * B ^ 2 * S ^ 6 * (F * H₀ * Real.sqrt S) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hS0.le]
        ring
      _ ≤ 8 * K * B ^ 2 * S ^ 6 * ((F * H₀ * Real.sqrt S) * B) := by
        have hbudget : (F * H₀ * Real.sqrt S) ^ 2 ≤ (F * H₀ * Real.sqrt S) * B := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left hBpay (by positivity)
        exact mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by field_simp
  have hspec : F ^ 2 * ((B * S) * (B * S / Real.sqrt Y) * B * (S * L)) * E ≤
      4 * K * (B ^ 2 * S ^ 3) ^ 2 * (F * H₀ * Real.sqrt S / B) := by
    have hh := skew_exceptional_payment hF hH hS hL hLS hFH hFF hY hP hPH hgain
    calc
      _ ≤ F ^ 2 * ((B * S) * (B * S / Real.sqrt Y) * B * (S * L)) *
          (K * (S * P * (H + F) * (L + H) / L)) := by gcongr
      _ = K * B ^ 3 * S ^ 4 * (H + F) * (F ^ 2 * (L + H) * (P / Real.sqrt Y)) := by
        field_simp
      _ ≤ K * B ^ 3 * S ^ 4 * (2 * H₀) * (2 * F * Real.sqrt S * S ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  calc
    _ ≤ F ^ 2 * (2 * ((B * S) * B * (S * L) ^ 2) +
        (B * S) * (B * S / Real.sqrt Y) * B * (S * L)) * E := by gcongr
    _ ≤ _ := by linarith only [hmain, hspec]

end

end DistributionSwitch

end PartSkewPay

section PartSkewPower

open Erdos287 Erdos287.ClassicalDI

namespace DistributionSwitch

noncomputable section

theorem wFour_power_budget {x N Q R S δ : ℝ}
    (hx : 0 < x) (hN : 0 < N) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hmod : x ≤ (Q * R * S) ^ 2)
    (hgap₁ : N ^ 2 * R ^ 2 * S ≤ x ^ (1 - δ))
    (hgap₂ : N ^ 2 * R ^ 2 * S ^ 5 ≤ x ^ (2 - δ)) :
    let F := N / Q
    let H₀ := N * Q * R ^ 2 * S ^ 2 / x
    let B := N * R
    F ≤ H₀ ∧ F * H₀ ≤ S * x ^ (-δ) ∧
      F * H₀ * Real.sqrt S / B ≤ x ^ (-δ / 2) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · apply (le_div_iff₀ hx).mpr
    apply (div_mul_eq_mul_div _ _ _).le.trans
    apply (div_le_iff₀ hQ).mpr
    calc
      N * x ≤ N * (Q * R * S) ^ 2 := by gcongr
      _ = _ := by ring
  · have hpow : x ^ (1 - δ) = x * x ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    calc
      _ = (N ^ 2 * R ^ 2 * S) * S / x := by field_simp
      _ ≤ x ^ (1 - δ) * S / x := by gcongr
      _ = S * x ^ (-δ) := by rw [hpow]; field_simp
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hpow : x ^ (2 - δ) / x ^ (2 : ℕ) = (x ^ (-δ / 2)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast x, ← Real.rpow_natCast (x ^ (-δ / 2)),
        ← Real.rpow_mul hx.le]
      rw [← Real.rpow_sub hx]
      congr 1
      norm_num
    calc
      _ = (N ^ 2 * R ^ 2 * S ^ 5) / x ^ (2 : ℕ) := by
        simp only [mul_pow, div_pow, Real.sq_sqrt hS.le]
        field_simp
      _ ≤ x ^ (2 - δ) / x ^ (2 : ℕ) := by gcongr
      _ = _ := hpow

theorem skew_padding_payment {B F H₀ S t K : ℝ}
    (hB : 0 < B) (hF : 0 ≤ F) (hH₀ : 0 ≤ H₀) (_hS : 0 ≤ S)
    (ht : 1 ≤ t) (hK : 0 ≤ K) :
    12 * K * (B ^ 2 * (t * S) ^ 3) ^ 2 * (F * H₀ * Real.sqrt (t * S) / B) ≤
      12 * K * t ^ (7 : ℕ) * (B ^ 2 * S ^ 3) ^ 2 * (F * H₀ * Real.sqrt S / B) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hs : Real.sqrt t ≤ t := (Real.sqrt_le_iff.mpr ⟨ht0, by nlinarith⟩)
  calc
    _ = 12 * K * t ^ (6 : ℕ) * (B ^ 2 * S ^ 3) ^ 2 *
        (F * H₀ * (Real.sqrt t * Real.sqrt S) / B) := by
      rw [Real.sqrt_mul ht0]
      ring
    _ ≤ 12 * K * t ^ (6 : ℕ) * (B ^ 2 * S ^ 3) ^ 2 *
        (F * H₀ * (t * Real.sqrt S) / B) := by gcongr
    _ = _ := by ring

theorem skew_padding_exponent {x t η δ : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (htx : t ≤ x ^ (2 * η)) :
    t ^ (7 : ℕ) * x ^ (-δ / 2) ≤ x ^ (14 * η - δ / 2) := by
  calc
    _ ≤ (x ^ (2 * η)) ^ (7 : ℕ) * x ^ (-δ / 2) := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast (x ^ (2 * η)), ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      congr 1
      norm_num
      ring

theorem skew_padding_window {x t S L : ℝ}
    (hx : 0 ≤ x) (hS : 0 ≤ S) (hL : 1 ≤ L)
    (ht : 30 * x ^ spectralLoss ≤ t) :
    15 * x ^ spectralLoss * (2 * S) ≤ t * S * L := by
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ 30 * x ^ spectralLoss).trans ht
  calc
    _ = (30 * x ^ spectralLoss) * S := by ring
    _ ≤ t * S := mul_le_mul_of_nonneg_right ht hS
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg ht0 hS) hL

theorem skew_padded_pressure {x B F H₀ S t η κ : ℝ}
    (hx : 1 ≤ x) (hB : 0 < B) (hF : 0 ≤ F) (hH₀ : 0 ≤ H₀) (_hS : 0 ≤ S)
    (ht : 0 ≤ t) (htx : t ≤ x ^ (2 * η)) (hηκ : η ≤ κ)
    (hbudget : F * H₀ * Real.sqrt S / B ≤ x ^ (-κ)) :
    F * H₀ * Real.sqrt (t * S) ≤ B := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hroot : Real.sqrt t ≤ x ^ η := by
    have hpow : x ^ (2 * η) = (x ^ η) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (x ^ η), ← Real.rpow_mul hx0.le]
      congr 1
      norm_num
      ring
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, htx.trans_eq hpow⟩)
  apply (div_le_one hB).mp
  calc
    _ = Real.sqrt t * (F * H₀ * Real.sqrt S / B) := by rw [Real.sqrt_mul ht]; ring
    _ ≤ x ^ η * x ^ (-κ) := mul_le_mul hroot hbudget (by positivity) (by positivity)
    _ = x ^ (η - κ) := by rw [sub_eq_add_neg, Real.rpow_add hx0]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr hηκ)

theorem skew_fixed_f_padded {x B C F F₀ G H H₀ L P S t W Y E K η δ : ℝ}
    (hx : 1 ≤ x) (hB : 0 < B) (hC : 0 ≤ C) (hCS : C ≤ B * (t * S))
    (hF : 1 ≤ F) (hFtop : F ≤ F₀) (hG : 1 ≤ G) (hH : 0 < H)
    (hH₀ : H ≤ H₀) (hF₀ : F₀ ≤ H₀) (hL : 1 ≤ L)
    (hS : 1 ≤ S) (hGL : G * L = S) (hFS : F₀ * H₀ ≤ S)
    (ht : 1 ≤ t) (htx : t ≤ x ^ (2 * η)) (hηδ : η ≤ δ / 2)
    (hpressure : F₀ * H₀ * Real.sqrt S / B ≤ x ^ (-δ / 2))
    (hP : 0 ≤ P) (hPH : P ≤ H * L) (hW : 0 ≤ W) (hWU : W ≤ (t * S) * L)
    (hY : 0 < Y) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hEbudget : E ≤ K * ((1 + F / H) * ((t * G) * P * H * L * (1 + H / L))))
    (hgain : (P ≤ L ∧ P ≤ Y * L) ∨
      (F * L ≤ t * S ∧ P ≤ Y * L) ∨ F * P ≤ Y * L) :
    F ^ 2 * skewKSq ((t * S) * L) 1 W C B (C / Real.sqrt Y) * E ≤
      12 * K * (B ^ 2 * S ^ 3) ^ 2 * x ^ (14 * η - δ / 2) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hHpos : 0 ≤ H₀ := (hH.trans_le hH₀).le
  have hFnonneg : 0 ≤ F₀ := zero_le_one.trans (hF.trans hFtop)
  have hpressure' : F * H₀ * Real.sqrt S / B ≤ x ^ (-(δ / 2)) := by
    have hh : F * H₀ * Real.sqrt S / B ≤ F₀ * H₀ * Real.sqrt S / B := by gcongr
    exact hh.trans (by simpa only [neg_div] using hpressure)
  have hBpay := skew_padded_pressure hx hB (zero_le_one.trans hF) hHpos
    (zero_le_one.trans hS) ht0 htx hηδ hpressure'
  have hprod : (t * G) * L = t * S := by rw [mul_assoc, hGL]
  have hscaled : F * H₀ ≤ t * S :=
    ((mul_le_mul_of_nonneg_right hFtop hHpos).trans hFS).trans
      (le_mul_of_one_le_left (zero_le_one.trans hS) ht)
  calc
    _ ≤ 12 * K * (B ^ 2 * (t * S) ^ 3) ^ 2 * (F * H₀ * Real.sqrt (t * S) / B) :=
      skew_fixed_f_payment hB hC hCS hF (one_le_mul_of_one_le_of_one_le ht hG) hH hH₀
        (hFtop.trans hF₀) hL (one_le_mul_of_one_le_of_one_le ht hS) hprod hscaled hBpay
        hP hPH hW hWU hY hE hK hEbudget hgain
    _ ≤ 12 * K * t ^ (7 : ℕ) * (B ^ 2 * S ^ 3) ^ 2 * (F * H₀ * Real.sqrt S / B) :=
      skew_padding_payment hB (zero_le_one.trans hF) hHpos (zero_le_one.trans hS) ht hK
    _ ≤ 12 * K * t ^ (7 : ℕ) * (B ^ 2 * S ^ 3) ^ 2 * x ^ (-δ / 2) := by
      gcongr
      simpa only [neg_div] using hpressure'
    _ = 12 * K * (B ^ 2 * S ^ 3) ^ 2 * (t ^ (7 : ℕ) * x ^ (-δ / 2)) := by ring
    _ ≤ _ := by
      gcongr
      exact skew_padding_exponent (zero_lt_one.trans_le hx) ht0 htx

theorem skew_height_single {S L a P : ℝ} (hL : 0 < L) (ha : 0 < a) :
    (P / L) * (S * L) = (a * P) * (S / a) := by
  field_simp

theorem skew_height_double {S L a P : ℝ} (hL : 0 < L) :
    (a * P / L) * (S * L) = (a * P) * S := by
  field_simp

theorem skew_geometry_caps {x B S t L η δ : ℝ}
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hS : 1 ≤ S) (_ht : 0 ≤ t) (hL : 0 ≤ L)
    (hLS : L ≤ S) (hη : 2 * η ≤ 1 / 5) (hδ : 0 ≤ δ)
    (htx : t ≤ x ^ (2 * η)) (hB2 : 2 ≤ x ^ (δ / 2))
    (hshape : B ^ 2 * S ^ 5 ≤ x ^ (2 - δ)) :
    t * S * L ≤ x ∧ B * (2 * S) ≤ x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hBS0 : 0 ≤ B * S := by positivity
  have h2 : (2 - δ : ℝ) ≤ 2 := by linarith
  have hS5 : S ^ 5 ≤ x ^ (2 : ℕ) := by
    calc
      _ ≤ B ^ 2 * S ^ 5 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)
      _ ≤ _ := hshape
      _ ≤ x ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast x]
        exact Real.rpow_le_rpow_of_exponent_le hx (by simpa only [Nat.cast_ofNat] using h2)
  have hSexp : S ≤ x ^ (2 / 5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    calc
      _ ≤ x ^ (2 : ℕ) := hS5
      _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hBSexp : B * S ≤ x ^ (1 - δ / 2) := by
    apply (sq_le_sq₀ hBS0 (by positivity)).mp
    calc
      _ = B ^ 2 * S ^ 2 := by ring
      _ ≤ B ^ 2 * S ^ 5 := by gcongr; norm_num
      _ ≤ _ := hshape
      _ = (x ^ (1 - δ / 2)) ^ (2 : ℕ) := by
        rw [← Real.rpow_mul_natCast hx0.le]
        congr 1
        norm_num
        ring
  constructor
  · calc
      _ ≤ x ^ (1 / 5 : ℝ) * x ^ (2 / 5 : ℝ) * x ^ (2 / 5 : ℝ) := by
        have hh := htx.trans (Real.rpow_le_rpow_of_exponent_le hx hη)
        gcongr
        exact hLS.trans hSexp
      _ = x := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
  · calc
      _ = 2 * (B * S) := by ring
      _ ≤ x ^ (δ / 2) * x ^ (1 - δ / 2) := by gcongr
      _ = x := by rw [← Real.rpow_add hx0, show δ / 2 + (1 - δ / 2) = 1 by ring, Real.rpow_one]

theorem wFour_inflated_budget {x N Q R S δ A_F A_H e : ℝ}
    (hx : 0 < x) (hN : 0 < N) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hmod : x ≤ (Q * R * S) ^ 2)
    (hgap₁ : N ^ 2 * R ^ 2 * S ≤ x ^ (1 - δ))
    (hgap₂ : N ^ 2 * R ^ 2 * S ^ 5 ≤ x ^ (2 - δ))
    (hA : 0 ≤ A_F) (hAH : A_F ≤ A_H) (hcost : A_F * A_H ≤ x ^ e) :
    let F := A_F * (N / Q)
    let H₀ := A_H * (N * Q * R ^ 2 * S ^ 2 / x)
    let B := N * R
    F ≤ H₀ ∧ F * H₀ ≤ S * x ^ (e - δ) ∧
      F * H₀ * Real.sqrt S / B ≤ x ^ (e - δ / 2) := by
  have h := wFour_power_budget hx hN hQ hR hS hmod hgap₁ hgap₂
  dsimp only at h ⊢
  refine ⟨mul_le_mul hAH h.1 (by positivity) (hA.trans hAH), ?_, ?_⟩
  · calc
      _ = (A_F * A_H) * (N / Q * (N * Q * R ^ 2 * S ^ 2 / x)) := by ring
      _ ≤ x ^ e * (S * x ^ (-δ)) := mul_le_mul hcost h.2.1 (by positivity) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hx]; ring
  · calc
      _ = (A_F * A_H) * (N / Q * (N * Q * R ^ 2 * S ^ 2 / x) * Real.sqrt S / (N * R)) := by ring
      _ ≤ x ^ e * x ^ (-δ / 2) := mul_le_mul hcost h.2.2 (by positivity) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, neg_div, Real.rpow_add hx]

theorem skew_norm_payment {x B S F norm cost E K σ κ : ℝ}
    (hx : 0 < x) (_hB : 0 ≤ B) (hS : 0 ≤ S) (hF : 0 ≤ F) (hnorm : 0 ≤ norm)
    (hK : 0 ≤ K)
    (hphysical : norm ^ 2 ≤
      Threshold.spectralConstant * x ^ σ * cost * E)
    (hpay : F ^ 2 * cost * E ≤ 12 * K * (B ^ 2 * S ^ 3) ^ 2 * x ^ κ) :
    F * norm ≤ Real.sqrt (12 * K * Threshold.spectralConstant) *
      (B ^ 2 * S ^ 3) * x ^ ((σ + κ) / 2) := by
  apply (sq_le_sq₀ (mul_nonneg hF hnorm) (by positivity)).mp
  have hσ : 0 ≤ Threshold.spectralConstant * x ^ σ :=
    mul_nonneg Threshold.spectralConstant_pos.le (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ F ^ 2 * (Threshold.spectralConstant * x ^ σ * cost * E) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hphysical (sq_nonneg F)
    _ = (Threshold.spectralConstant * x ^ σ) * (F ^ 2 * cost * E) := by ring
    _ ≤ (Threshold.spectralConstant * x ^ σ) * (12 * K * (B ^ 2 * S ^ 3) ^ 2 * x ^ κ) :=
      mul_le_mul_of_nonneg_left hpay hσ
    _ = _ := by
      have hh : 0 ≤ 12 * K * Threshold.spectralConstant :=
        mul_nonneg (mul_nonneg (by norm_num) hK) Threshold.spectralConstant_pos.le
      simp only [mul_pow, Real.sq_sqrt hh]
      rw [← Real.rpow_mul_natCast hx.le, show (σ + κ) / 2 * (2 : ℕ) = σ + κ by push_cast; ring,
        Real.rpow_add hx]
      ring

end

end DistributionSwitch

end PartSkewPower

end PsLibPSwitchSkewSpectralScope

section PsLibPSpectral008Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral008
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of SpectralLosses, SpectralInitial, SpectralInterval.
section SourceSpectralLosses

open Filter Finset Erdos287 Erdos287.ClassicalDI
open ClassicalDI.IntervalMean

namespace Pascal.Spectral

noncomputable section

theorem divisor_power {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / δ)
  have hr₀ : 0 < (r : ℝ) := (div_pos (by norm_num) hδ).trans hr
  have hrNat : 0 < r := by exact_mod_cast hr₀
  have hpow : 2 / (r : ℝ) ≤ δ := by
    apply (div_le_iff₀ hr₀).mpr
    simpa only [mul_comm] using ((div_le_iff₀ hδ).mp hr.le)
  refine ⟨(2 : ℝ) ^ ((2 : ℝ) ^ r), Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
  intro n hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact (divisor_card_explicit r hrNat hn).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hpow) (by positivity))

theorem divisor_maximum_power {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hdiv : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ)
    {K : ℕ} (hK : 0 < K) :
    (divisorMaximum K : ℝ) ≤ C * (K : ℝ) ^ δ := by
  obtain ⟨n, hn, he⟩ := sup_mem_of_nonempty (f := fun n : ℕ => n.divisors.card)
    (show (Icc 1 K).Nonempty from ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩)
  have hn' := mem_Icc.mp hn
  rw [show divisorMaximum K = n.divisors.card from he.symm]
  exact (hdiv n hn'.1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn'.2) hδ) hC)

theorem one_add_log_le_power {δ t : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ht : 1 ≤ t) :
    1 + Real.log t ≤ δ⁻¹ * t ^ δ := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht₀ δ)
  rw [Real.log_rpow ht₀] at h
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hδ).mpr (by nlinarith)

theorem constant_mul_rpow_eventually (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C] with x hx hC
  calc
    _ ≤ x ^ (b-a) * x ^ a := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = x ^ b := by rw [← Real.rpow_add (zero_lt_one.trans_le hx)]; congr 1; ring

theorem divisor_dyadic_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ (3 : ℕ) →
      (n.divisors.card : ℝ) ≤ x ^ δ := by
  obtain ⟨C, hC, hdiv⟩ := divisor_power (show 0 < δ/6 by positivity)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    constant_mul_rpow_eventually C (show δ/2 < δ by linarith)] with x hx hpay
  intro n hn hnX
  calc
    _ ≤ C * (n : ℝ) ^ (δ/6) := hdiv n hn
    _ ≤ C * (x ^ (3 : ℕ)) ^ (δ/6) := by gcongr
    _ = C * x ^ (δ/2) := by
      rw [← Real.rpow_natCast_mul (zero_le_one.trans hx)]
      congr 2
      push_cast
      ring
    _ ≤ _ := hpay

end

end Pascal.Spectral

end SourceSpectralLosses

section SourceSpectralInitial

/- The geometry and the interval estimate follow the corresponding
   Apache-2.0 Erdos287.ClassicalDI.IntervalMean declarations. -/

open Erdos287 Erdos287.ClassicalDI Erdos287.SpectralProbe
open ClassicalDI.IntervalMean
open Finset

namespace Pascal.Spectral

noncomputable section

set_option maxHeartbeats 1800000 in
private theorem initial_rectangle_geometry {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n ∈ I, 0 < n) :
    ‖sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (10 : ℝ)^15 * (4 * (divisorMaximum (initialModulus P Y) : ℝ) *
        (divisorMaximum (5 * (initialModulus P Y)^2) : ℝ) *
        ((I.card : ℝ) * I.card + initialModulus P Y) *
          (1 + Real.log (initialModulus P Y))^2) := by
  obtain ⟨a,b,rfl⟩ := hI
  let K := initialModulus P Y
  have hK : 0 < K := initialModulus_pos hP hY
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  by_cases hab : a ≤ b
  · let M := (Icc a b).card
    have hbox := Icc_rectangle_dyadic (zero_lt_one.trans_le hP) hab hIP
    have hm := complete_smooth_rectangle_mean (zero_lt_one.trans_le hY)
      hK hbox.1 hbox.1 M M hbox.2 hbox.2
    have hg := norm_sourceGeometry_le_product_divisors (zero_lt_one.trans_le hL)
      (zero_lt_one.trans_le hP) hY (Icc a b) hn hIP
    simp only [physicalRectangle_Icc_eq_smoothRectangle] at hg
    exact (hg.trans hm).trans
      (mul_le_mul_of_nonneg_left (rectangleBudget_bound hK M M) (by positivity))
  · have hz : sourceGeometry hY L (Icc a b) (fun _ => 1) (fun n hnI => (hn n hnI).ne')=0 := by
      unfold sourceGeometry physicalBilinear
      apply Finset.sum_eq_zero
      intro l hl
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro n hnI
      have hh := Finset.mem_Icc.mp n.property
      omega
    rw [hz,norm_zero]
    positivity

set_option maxHeartbeats 1800000 in
theorem interval_initial_power {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L P Y : ℝ} (_hL : 1 ≤ L) (_hP : 1 ≤ P) (hY : 1 ≤ Y),
      intervalSup L Y P (zero_lt_one.trans_le hY) ≤
        C * (2 * L * P * Y) ^ ε * P * (L+P+Y) := by
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨D,hD,hdiv⟩ := divisor_power hδ
  let C₁ := 32 * (10 : ℝ)^15 * Real.exp 301200 * δ⁻¹
  let C₂ := (10 : ℝ)^15 * 4 * D^2 * (5 : ℝ)^δ * δ⁻¹^2 *
    (2000000 : ℝ)^ε * 2000000
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨1 + 16 * (C₁+C₂), by linarith, ?_⟩
  intro L P Y hL hP hY
  let X := 2*L*P*Y
  let K := initialModulus P Y
  let Y₀ := zero_lt_one.trans_le hY
  have hY₂ : 1 ≤ 2*Y := by linarith
  have hX₁ : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hL) hP) hY
  have hX₀ := zero_lt_one.trans_le hX₁
  have hPX : P*Y ≤ X := by
    dsimp [X]
    nlinarith [mul_nonneg (show 0 ≤ 2*L-1 by linarith) (show 0 ≤ P*Y by positivity)]
  have hYX : 2*Y ≤ X := by
    have hLP := one_le_mul_of_one_le_of_one_le hL hP
    dsimp [X]
    nlinarith [mul_nonneg (sub_nonneg.mpr hLP) (show 0 ≤ Y by positivity)]
  have hK := initialModulus_pos hP hY
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hKX : (K : ℝ) ≤ 2000000 * X :=
    (initialModulus_bound hP hY).trans (mul_le_mul_of_nonneg_left hPX (by norm_num))
  apply intervalSup_le L Y Y₀ (zero_lt_one.trans_le hP)
  intro I hI hIP
  have hn (n : ℤ) (hnI : n ∈ I) : 0 < n := by
    exact_mod_cast (zero_lt_one.trans_le hP).trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n ∈ I) : (n.natAbs : ℝ) ≤ 2 * P := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hmean := mean_le_source_geometry (zero_lt_one.trans_le hL)
    (zero_lt_one.trans_le hP) hY I hn hnP
  have hg := initial_rectangle_geometry hL hP hY hI hIP hn
  have hA := interval_coefficientMass_le hP hI hIP
  have hM := initial_rectangle_size_bound hP hY (interval_card_le hP hI hIP)
  have hlogY : 1 + Real.log (2*Y) ≤ δ⁻¹ * X^ε := by
    apply (one_add_log_le_power hδ hδ₁ hY₂).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.rpow_le_rpow (by positivity) hYX hδ.le).trans
      (Real.rpow_le_rpow_of_exponent_le hX₁ (by dsimp [δ]; linarith))
  have ho : 1000000000000000 * Real.exp 301200 * (1 + Real.log (2*Y)) *
        (L+P) * ExchangeBudget.coefficientMass I (fun _ => 1) ≤
      C₁ * X^ε * P * (L+P+Y) := by
    have hlogY₀ : 0 ≤ 1 + Real.log (2*Y) := by linarith [Real.log_nonneg hY₂]
    have hA₀ := ExchangeBudget.coefficientMass_nonneg I (fun _ => 1)
    calc
      _ ≤ 1000000000000000 * Real.exp 301200 * (δ⁻¹ * X^ε) *
          (L+P+Y) * (2*P) := by
        gcongr 1000000000000000 * Real.exp 301200 * ?_ * ?_ * ?_
        linarith
      _ ≤ _ := by
        dsimp [C₁]
        nlinarith [show 0 ≤ (Real.exp 301200 * δ⁻¹ * X^ε) * P * (L+P+Y) by positivity]
  have hKlog : 1 + Real.log (K : ℝ) ≤ δ⁻¹ * (K : ℝ)^δ :=
    one_add_log_le_power hδ hδ₁ hK₁
  have hKd := divisor_maximum_power hδ.le (zero_le_one.trans hD) hdiv hK
  have hKd₂ := divisor_maximum_power hδ.le (zero_le_one.trans hD) hdiv
    (show 0 < 5*K^2 by positivity)
  have hKε : (K : ℝ)^ε ≤ (2000000 : ℝ)^ε * X^ε := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2000000) hX₀.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hKX hε.le
  have hgeo : ‖sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      C₂ * X^ε * P * (L+P+Y) := by
    have hlog₀ := Real.log_nonneg hK₁
    calc
      _ ≤ (10 : ℝ)^15 * (4 * (D * (K : ℝ)^δ) *
          (D * ((5 * K^2 : ℕ) : ℝ)^δ) * (2000000*P*(P+Y)) *
          (δ⁻¹ * (K : ℝ)^δ)^2) := by
        apply hg.trans
        change (10 : ℝ)^15 * (4 * (divisorMaximum K : ℝ) *
          (divisorMaximum (5*K^2) : ℝ) * ((I.card : ℝ)*I.card+K) *
          (1+Real.log (K : ℝ))^2) ≤ _
        gcongr
      _ = (10 : ℝ)^15 * 4 * D^2 * (5 : ℝ)^δ * δ⁻¹^2 *
          (K : ℝ)^ε * 2000000 * P * (P+Y) := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (by positivity : 0 ≤ (K : ℝ)^2),
          ← Real.rpow_natCast_mul (Nat.cast_nonneg K)]
        norm_num
        have he : (K : ℝ)^ε = (K : ℝ)^δ * (K : ℝ)^(2*δ) * (K : ℝ)^δ * (K : ℝ)^δ := by
          have hK₀ := zero_lt_one.trans_le hK₁
          rw [← Real.rpow_add hK₀, ← Real.rpow_add hK₀, ← Real.rpow_add hK₀]
          congr 1
          dsimp [δ]
          ring
        rw [he]
        ring
      _ ≤ _ := by
        calc
          _ ≤ (10 : ℝ)^15 * 4 * D^2 * (5 : ℝ)^δ * δ⁻¹^2 *
              ((2000000 : ℝ)^ε * X^ε) * 2000000*P*(L+P+Y) := by gcongr; linarith
          _ = _ := by dsimp [C₂]; ring
  calc
    _ ≤ _ := hmean
    _ ≤ 16 * (C₁ * X^ε * P * (L+P+Y) + C₂ * X^ε * P * (L+P+Y)) :=
      mul_le_mul_of_nonneg_left (add_le_add ho hgeo) (by norm_num)
    _ = 16 * (C₁ + C₂) * X^ε * P * (L+P+Y) := by ring
    _ ≤ _ := by
      have hc : 16 * (C₁ + C₂) ≤ 1 + 16 * (C₁ + C₂) := by linarith
      dsimp [X]
      gcongr

end

end Pascal.Spectral

end SourceSpectralInitial

section SourceSpectralInterval

/- The interval exchange recursion follows the Apache-2.0 Erdos287
   interval mean argument, with the exponent and constants free. -/

open Erdos287 Erdos287.ClassicalDI
open ClassicalDI.IntervalMean
open Filter Finset
open scoped Topology

namespace Pascal.Spectral

noncomputable section

private def weight (ρ L P : ℝ) : ℝ := L ^ (2 - 2 * ρ) / P

private def lowerLevel (ρ L : ℝ) (i : Fin 18) : ℝ := (2 : ℝ) ^ i.val * L ^ (1 - 2 * ρ)

private theorem recursion_ratio_identity {ρ : ℝ} {L L' P : ℝ} (hL : 0 < L) (hLp : 0 < L') (hP : 0 < P) :
    (weight ρ L P / weight ρ L' P) ^ (1 / 2 : ℝ) * L' ^ (1 + 4 * ρ) =
      L ^ (1 + 4 * ρ) * (L' / L) ^ (5 * ρ) := by
  have hq : weight ρ L P / weight ρ L' P = (L / L') ^ (2 - 2 * ρ) := by
    unfold weight
    rw [Real.div_rpow hL.le hLp.le]
    field_simp
  rw [hq, ← Real.rpow_mul (div_nonneg hL.le hLp.le),
    show (2 - 2 * ρ) * (1 / 2) = 1 - ρ by ring,
    Real.div_rpow hL.le hLp.le, Real.div_rpow hLp.le hL.le]
  have heL : L ^ (1 + 4 * ρ) = L ^ (1 - ρ) * L ^ (5 * ρ) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have heLp : L' ^ (1 + 4 * ρ) = L' ^ (1 - ρ) * L' ^ (5 * ρ) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  rw [heL, heLp]
  field_simp

private theorem weight_pos {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    0 < weight ρ L P :=
  div_pos (Real.rpow_pos_of_pos hL _) hP

private theorem recursion_power_decomposition {ρ : ℝ} {L : ℝ} (hL : 0 < L) :
    L ^ (2 - 2 * ρ) = L * L ^ (1 - 2 * ρ) := by
  calc
    _ = L ^ (1 + (1 - 2 * ρ)) := by congr 1; ring
    _ = L ^ (1 : ℝ) * L ^ (1 - 2 * ρ) := Real.rpow_add hL _ _
    _ = _ := by rw [Real.rpow_one]

private theorem recursion_center_identity {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    P * weight ρ L P / L = L ^ (1 - 2 * ρ) := by
  unfold weight
  rw [recursion_power_decomposition hL]
  field_simp

private theorem weight_ge_one {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (hPL : P ≤ L) :
    1 ≤ weight ρ L P := by
  apply (le_div_iff₀ hP).mpr
  have hpow : L ^ (1 : ℝ) ≤ L ^ (2 - 2 * ρ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  rw [Real.rpow_one] at hpow
  simpa only [one_mul] using hPL.trans hpow

private theorem weight_le_square {ρ : ℝ} (hρ : 0 < ρ) {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    weight ρ L P ≤ L ^ (2 : ℕ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : L ^ (2 - 2 * ρ) ≤ L ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
  rw [Real.rpow_natCast] at hp
  exact (div_le_self (Real.rpow_nonneg hL0.le _) hP).trans hp

private theorem recursion_center_le_level {ρ : ℝ} (hρ : 0 < ρ) {L : ℝ} (hL : 1 ≤ L) : L ^ (1 - 2 * ρ) ≤ L := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hL (show 1 - 2 * ρ ≤ 1 by linarith)

private theorem weight_le_level_of_high {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hhigh : L ^ (1 - 2 * ρ) ≤ P) : weight ρ L P ≤ L := by
  apply (div_le_iff₀ hP).mpr
  rw [recursion_power_decomposition hL]
  exact mul_le_mul_of_nonneg_left hhigh hL.le

private theorem weight_mono {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {L L' P : ℝ} (hLp : 0 < L') (hLL : L' ≤ L) (hP : 0 < P) :
    weight ρ L' P ≤ weight ρ L P := by
  unfold weight
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hLp.le hLL (by linarith)) hP.le

private theorem recursion_logarithmic_bound {ρ : ℝ} (hρ : 0 < ρ) {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    1 + Real.log (2 * weight ρ L P) ≤ 1 + 3 * Real.log (2 * L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 := weight_pos (ρ := ρ) hL0 hP0
  have hy := Real.log_le_log hY0 (weight_le_square hρ hL hP)
  rw [Real.log_pow] at hy
  norm_num only [Nat.cast_ofNat] at hy
  have hlogL := Real.log_nonneg hL
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne']
  linarith

private theorem lowerLevel_ge_frequency {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 1 ≤ P)
    (hlow : P ≤ L ^ (1 - 2 * ρ)) (i : Fin 18) :
    1 ≤ lowerLevel ρ L i ∧ P ≤ lowerLevel ρ L i := by
  have hC0 : 0 ≤ L ^ (1 - 2 * ρ) := Real.rpow_nonneg hL.le _
  have hp : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have hc : L ^ (1 - 2 * ρ) ≤ lowerLevel ρ L i :=
    le_mul_of_one_le_left hC0 hp
  exact ⟨hP.trans (hlow.trans hc), hlow.trans hc⟩

private theorem lowerLevel_ratio_power {ρ : ℝ} (hρ : 0 < ρ) {L : ℝ} (hL : 0 < L) (i : Fin 18) :
    (lowerLevel ρ L i / L) ^ (5 * ρ) ≤
      exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) := by
  have hr : lowerLevel ρ L i / L = (2 : ℝ) ^ i.val * L ^ (-(2 * ρ)) := by
    have he : L ^ (1 - 2 * ρ) = L * L ^ (-(2 * ρ)) := by
      calc
        _ = L ^ (1 + (-(2 * ρ))) := by congr 1
        _ = L ^ (1 : ℝ) * L ^ (-(2 * ρ)) := Real.rpow_add hL _ _
        _ = _ := by rw [Real.rpow_one]
    unfold lowerLevel
    rw [he]
    field_simp
  have hi : (2 : ℝ) ^ i.val ≤ exchangeDyadicFactor := by
    unfold exchangeDyadicFactor
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hr, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  have he : -(2 * ρ) * (5 * ρ) = -(10 * ρ ^ (2 : ℕ)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hi (by positivity))
    (Real.rpow_nonneg hL.le _)

set_option maxHeartbeats 1800000 in
private theorem recursion_exchange_step {ρ L P A : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 2) (hL1 : 1 ≤ L) (hA₀ : 0 ≤ A)
    (hshrink : ∀ i : Fin 18, lowerLevel ρ L i ≤ L / 2)
    (hcontract : exchangeConstant * (1 + 3 * Real.log (2 * L)) *
      exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) ≤ 1 / 2)
    (hadd : exchangeConstant * (1 + 3 * Real.log (2 * L)) * 3 ≤ (A / 2) * L ^ (4 * ρ))
    (hP : 1 ≤ P) (hPL : P ≤ L) (hlow : P ≤ L ^ (1 - 2 * ρ))
    (hsmaller : ∀ i : Fin 18,
      intervalSup (lowerLevel ρ L i) (weight ρ (lowerLevel ρ L i) P) P
          (weight_pos (zero_lt_one.trans_le (lowerLevel_ge_frequency
            (zero_lt_one.trans_le hL1) hP hlow i).1) (zero_lt_one.trans_le hP)) ≤
        A * (lowerLevel ρ L i) ^ (1 + 4 * ρ) * P) :
    intervalSup L (weight ρ L P) P
        (weight_pos (zero_lt_one.trans_le hL1) (zero_lt_one.trans_le hP)) ≤
      A * L ^ (1 + 4 * ρ) * P := by
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY1 := weight_ge_one hρ₁ hL1 hP0 hPL
  have hY0 := weight_pos (ρ := ρ) hL0 hP0
  have hC := exchangeConstant_pos
  have hDyadic : 0 ≤ exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hX : exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0 ≤
      (A * L ^ (1 + 4 * ρ) * P) *
        (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ)))) := by
    apply exchangeIntervalSup_le
    intro i
    have hi := lowerLevel_ge_frequency hL0 hP hlow i
    have hi0 := zero_lt_one.trans_le hi.1
    have hiL : lowerLevel ρ L i ≤ L := by linarith [hshrink i]
    have hYi0 := weight_pos (ρ := ρ) hi0 hP0
    have hYiY := weight_mono (ρ := ρ) hρ₁ hi0 hiL hP0
    calc
      _ ≤ (weight ρ L P / weight ρ (lowerLevel ρ L i) P) ^ (1 / 2 : ℝ) *
          intervalSup (lowerLevel ρ L i) (weight ρ (lowerLevel ρ L i) P) P hYi0 :=
        intervalSup_scale_of_le _ hP0 hYi0 hYiY
      _ ≤ (weight ρ L P / weight ρ (lowerLevel ρ L i) P) ^ (1 / 2 : ℝ) *
          (A * (lowerLevel ρ L i) ^ (1 + 4 * ρ) * P) :=
        mul_le_mul_of_nonneg_left (hsmaller i) (Real.rpow_nonneg (by positivity) _)
      _ = A * ((weight ρ L P / weight ρ (lowerLevel ρ L i) P) ^
          (1 / 2 : ℝ) * (lowerLevel ρ L i) ^ (1 + 4 * ρ)) * P := by ring
      _ = A * (L ^ (1 + 4 * ρ) * (lowerLevel ρ L i / L) ^ (5 * ρ)) * P := by
        rw [recursion_ratio_identity hL0 hi0 hP0]
      _ ≤ A * (L ^ (1 + 4 * ρ) *
          (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))))) * P := by
        gcongr
        exact lowerLevel_ratio_power hρ hL0 i
      _ = _ := by ring
  have hF : 0 ≤ 1 + Real.log (2 * weight ρ L P) := by
    have := Real.log_nonneg (show 1 ≤ 2 * weight ρ L P by linarith)
    linarith
  have hrecursive : exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
      exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0 ≤
        (A / 2) * L ^ (1 + 4 * ρ) * P := by
    calc
      _ ≤ exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
          ((A * L ^ (1 + 4 * ρ) * P) *
            (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hC.le hF)
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          ((A * L ^ (1 + 4 * ρ) * P) *
            (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))))) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (recursion_logarithmic_bound hρ hL1 hP) hC.le)
        positivity
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ)))) *
            (A * L ^ (1 + 4 * ρ) * P) := by ring
      _ ≤ (1 / 2 : ℝ) * (A * L ^ (1 + 4 * ρ) * P) :=
        mul_le_mul_of_nonneg_right hcontract (by positivity)
      _ = _ := by ring
  have hpayment : exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
      ((L + P + L ^ (1 - 2 * ρ)) * P) ≤ (A / 2) * L ^ (1 + 4 * ρ) * P := by
    have hcenter := recursion_center_le_level hρ hL1
    calc
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) * ((3 * L) * P) := by
        have hlog := recursion_logarithmic_bound hρ hL1 hP
        have hR : 0 ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) := by
          exact mul_nonneg hC.le (hF.trans hlog)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le)
          (mul_le_mul_of_nonneg_right (by linarith : L+P+L^(1-2*ρ) ≤ 3*L) (by positivity))
          (by positivity) hR
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) * 3) * L * P := by ring
      _ ≤ ((A/2) * L ^ (4 * ρ)) * L * P := by gcongr
      _ = _ := by
        rw [show L ^ (1+4*ρ) = L * L ^ (4*ρ) from by
          rw [Real.rpow_add hL0, Real.rpow_one]]
        ring
  have honce := interval_once_exchange hL1 hP hY1
  rw [recursion_center_identity hL0 hP0] at honce
  calc
    _ ≤ exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
        (((L + P + L ^ (1 - 2 * ρ)) * P) +
          exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0) := honce
    _ = exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
        ((L + P + L ^ (1 - 2 * ρ)) * P) +
        exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
          exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0 := by ring
    _ ≤ (A / 2) * L ^ (1 + 4 * ρ) * P +
        (A / 2) * L ^ (1 + 4 * ρ) * P := add_le_add hpayment hrecursive
    _ = _ := by ring

private theorem recursion_threshold {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/2) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ L : ℝ, T ≤ L →
      (∀ i : Fin 18, lowerLevel ρ L i ≤ L / 2) ∧
      exchangeConstant * (1 + 3 * Real.log (2 * L)) *
        exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) ≤ 1/2 := by
  have he := exchangeConstant_pos
  have hDyadic : 0 ≤ exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have ha : 0 < ρ ^ (2 : ℕ) := by positivity
  have ha₁ : ρ ^ (2 : ℕ) ≤ 1 := by nlinarith
  let K := exchangeConstant * (10 / ρ ^ (2 : ℕ)) * exchangeDyadicFactor ^ (5 * ρ)
  have hshrink := constant_mul_rpow_eventually (2 ^ (18 : ℕ) : ℝ)
    (show -(2 * ρ) < (0 : ℝ) by linarith)
  have hcontract := constant_mul_rpow_eventually (2*K)
    (show -(9 * ρ ^ (2 : ℕ)) < (0 : ℝ) by linarith)
  have hevt : ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
      (∀ i : Fin 18, lowerLevel ρ L i ≤ L/2) ∧
      exchangeConstant * (1 + 3 * Real.log (2 * L)) *
        exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) ≤ 1/2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hshrink, hcontract] with L hL hs hc
    have hL₁ : 1 ≤ L := by linarith
    have hL₀ : 0 < L := by linarith
    rw [Real.rpow_zero] at hs hc
    refine ⟨hL, ?_, ?_⟩
    · intro i
      have hi : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ (17 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hh := mul_le_mul_of_nonneg_right hs hL₀.le
      rw [Real.rpow_neg hL₀.le] at hh
      have hp : L ^ (1-2*ρ) = L * (L ^ (2*ρ))⁻¹ := by
        rw [Real.rpow_sub hL₀, Real.rpow_one, div_eq_mul_inv]
      calc
        _ ≤ (2 : ℝ) ^ (17 : ℕ) * L ^ (1-2*ρ) :=
          mul_le_mul_of_nonneg_right hi (by positivity)
        _ ≤ _ := by rw [hp]; norm_num at hh ⊢; nlinarith only [hh]
    · calc
        _ ≤ exchangeConstant * ((10 / ρ ^ (2 : ℕ)) * L ^ (ρ ^ (2 : ℕ))) *
            exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (logarithmic_budget_le_power hL₁ ha ha₁) he.le)
            (Real.rpow_nonneg hDyadic _)) (Real.rpow_nonneg hL₀.le _)
        _ = K * L ^ (-(9 * ρ ^ (2 : ℕ))) := by
          have hpow : L ^ (ρ ^ (2 : ℕ)) * L ^ (-(10 * ρ ^ (2 : ℕ))) =
              L ^ (-(9 * ρ ^ (2 : ℕ))) := by
            rw [← Real.rpow_add hL₀]
            congr 1
            ring
          rw [← hpow]
          dsimp [K]
          ring
        _ ≤ _ := by linarith only [hc]
  obtain ⟨T,hT⟩ := eventually_atTop.mp hevt
  exact ⟨T,(hT T le_rfl).1, fun L hL => (hT L hL).2⟩

set_option maxHeartbeats 1800000 in
private theorem recursion_initial_payment {ρ A C T L P Y : ℝ}
    (hρ : 0 < ρ) (hA : C * (2 : ℝ)^ρ * (T+2) ≤ A) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) (hY : 1 ≤ Y)
    (hY₁ : Y ≤ L ^ (2 : ℕ)) (hY₂ : Y ≤ T*L) :
    C * (2*L*P*Y)^ρ * P * (L+P+Y) ≤ A * L^(1+4*ρ) * P := by
  have hL₀ := zero_lt_one.trans_le hL
  have hpow : (2*L*P*Y)^ρ ≤ (2 : ℝ)^ρ * L^(4*ρ) := by
    calc
      _ ≤ (2 * L ^ (4 : ℕ)) ^ ρ := by
        apply Real.rpow_le_rpow (by positivity) _ hρ.le
        calc
          _ ≤ 2 * L * L * L^2 := by gcongr
          _ = _ := by ring
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_natCast_mul hL₀.le]
        norm_num
  have hy : L+P+Y ≤ (T+2)*L := by nlinarith only [hPL,hY₂]
  calc
    _ ≤ C * ((2 : ℝ)^ρ * L^(4*ρ)) * P * ((T+2)*L) := by gcongr
    _ = (C * (2 : ℝ)^ρ * (T+2)) * L^(1+4*ρ) * P := by
      rw [Real.rpow_add hL₀, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr
set_option maxHeartbeats 2000000 in
theorem interval_average_power {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 5) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (L ^ (2 : ℕ) / P) P
        (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        A * L ^ (1 + 5 * ρ) * P := by
  have hρhalf : ρ ≤ 1/2 := by linarith
  obtain ⟨C, hC, hinit⟩ := interval_initial_power hρ (by linarith)
  obtain ⟨T,hT,hlarge⟩ := recursion_threshold hρ hρhalf
  let A := 1 + C * (2 : ℝ)^ρ * (T+2) + 60 * exchangeConstant / ρ
  have he := exchangeConstant_pos
  have hbase : 0 ≤ C * (2 : ℝ)^ρ * (T+2) := by positivity
  have hbudget : 0 ≤ 60 * exchangeConstant / ρ := by positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hAC : C * (2 : ℝ)^ρ * (T+2) ≤ A := by dsimp [A]; linarith
  have hAL : 30 * exchangeConstant / ρ ≤ A/2 := by
    dsimp [A]
    rw [show 60 * exchangeConstant / ρ = 2 * (30 * exchangeConstant / ρ) by ring]
    linarith
  have aux : ∀ k : ℕ, ∀ (L P : ℝ), ⌈L⌉₊ = k → ∀ (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (weight ρ L P) P
        (weight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
        A * L^(1+4*ρ) * P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro L P hk hL hP hPL
      have hL₀ := zero_lt_one.trans_le hL
      have hP₀ := zero_lt_one.trans_le hP
      have hY₁ := weight_ge_one hρhalf hL hP₀ hPL
      have hY₂ := weight_le_square hρ hL hP
      by_cases hsmall : L ≤ T
      · have hYL : weight ρ L P ≤ T * L :=
          hY₂.trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall hL₀.le])
        exact (hinit hL hP hY₁).trans
          (recursion_initial_payment hρ hAC (by linarith) hL hP hPL hY₁ hY₂ hYL)
      by_cases hhigh : L ^ (1-2*ρ) ≤ P
      · have hYL : weight ρ L P ≤ T * L :=
          (weight_le_level_of_high hL₀ hP₀ hhigh).trans
          (le_mul_of_one_le_left hL₀.le (by linarith))
        exact (hinit hL hP hY₁).trans
          (recursion_initial_payment hρ hAC (by linarith) hL hP hPL hY₁ hY₂ hYL)
      have hTL := (lt_of_not_ge hsmall).le
      have hlow := (lt_of_not_ge hhigh).le
      obtain ⟨hshrink,hcontract⟩ := hlarge L hTL
      have hadd : exchangeConstant * (1 + 3 * Real.log (2 * L)) * 3 ≤
          (A/2) * L^(4*ρ) := by
        calc
          _ ≤ exchangeConstant * ((10/ρ) * L^ρ) * 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (logarithmic_budget_le_power hL hρ (by linarith)) he.le)
              (by norm_num)
          _ = (30 * exchangeConstant / ρ) * L^ρ := by ring
          _ ≤ _ := mul_le_mul hAL (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
            (by positivity) (by linarith)
      apply recursion_exchange_step hρ hρhalf hL (by linarith) hshrink hcontract hadd hP hPL hlow
      intro i
      have hi := lowerLevel_ge_frequency hL₀ hP hlow i
      have hdec : ⌈lowerLevel ρ L i⌉₊ < k := hk ▸
        ceil_rank_decreases (hT.trans hTL) (by linarith [hi.1]) (hshrink i)
      exact ih _ hdec _ _ rfl hi.1 hP hi.2
  refine ⟨A,hA, ?_⟩
  intro L P hL hP hPL
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := weight_pos (ρ := ρ) hL0 hP0
  have hYle : weight ρ L P ≤ L ^ (2 : ℕ) / P := by
    apply div_le_div_of_nonneg_right _ hP0.le
    have hp := Real.rpow_le_rpow_of_exponent_le hL (show 2 - 2 * ρ ≤ (2 : ℝ) by linarith)
    simpa only [Real.rpow_two] using hp
  have hratio : (L ^ (2 : ℕ) / P) / weight ρ L P = L ^ (2 * ρ) := by
    have hpow : L ^ (2 : ℕ) = L ^ (2 - 2 * ρ) * L ^ (2 * ρ) := by
      calc
        _ = L ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = L ^ ((2 - 2 * ρ) + 2 * ρ) := by congr 1; ring
        _ = _ := Real.rpow_add hL0 _ _
    unfold weight
    rw [hpow]
    field_simp
  have hsqrt : ((L ^ (2 : ℕ) / P) / weight ρ L P) ^ (1 / 2 : ℝ) = L ^ ρ := by
    rw [hratio, ← Real.rpow_mul hL0.le, show (2 * ρ) * (1 / 2 : ℝ) = ρ by ring]
  calc
    _ ≤ ((L ^ (2 : ℕ) / P) / weight ρ L P) ^ (1 / 2 : ℝ) *
        intervalSup L (weight ρ L P) P hY0 := intervalSup_scale_of_le L hP0 hY0 hYle
    _ ≤ ((L ^ (2 : ℕ) / P) / weight ρ L P) ^ (1 / 2 : ℝ) *
        (A * L ^ (1 + 4 * ρ) * P) :=
      mul_le_mul_of_nonneg_left (aux ⌈L⌉₊ L P rfl hL hP hPL) (by positivity)
    _ = A * (L ^ ρ * L ^ (1 + 4 * ρ)) * P := by rw [hsqrt]; ring
    _ = _ := by rw [← Real.rpow_add hL0, show ρ+(1+4*ρ)=1+5*ρ by ring]

end

end Pascal.Spectral

end SourceSpectralInterval

end PsLibPSpectral008Scope
