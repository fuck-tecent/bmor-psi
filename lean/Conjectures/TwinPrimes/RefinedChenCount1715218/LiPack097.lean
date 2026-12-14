import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack096

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02, DIBound02,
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

set_option maxHeartbeats 1200000 in
theorem sharedShortPhysicalBlock_signed_rounded_decomposition (D C Q U V : ℝ) (negativeW : Bool) (Jh : ℕ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    (∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) =
    row.coeff 0 * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) 0 +
    (∑ negativeH : Bool, ∑ jh ∈ range (Jh + 1),
      sharedShortJointSignedBlock row D C (secondHWindowScale jh) Q U V negativeH negativeW B) +
    ((∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) -
      ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh),
        row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
          (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) := by
  let Fh (h : ℤ) := row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h
  have hzero : (0 : ℤ) ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh) := by simp [DIPoisson.finiteFrequencies]
  have he : (∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh), Fh h) =
      Fh 0 + ∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jh)).erase 0, Fh h :=
    (sum_erase_add _ Fh hzero).symm.trans (add_comm _ _)
  change _ = Fh 0 + _ + (_ - ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh), Fh h)
  rw [he, sharedShort_joint_signed_rounded_frequency]
  ring

set_option maxHeartbeats 2600000 in
theorem physical_signed_source_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock row D C P Q U V negativeH negativeW B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F
          (DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)) (by positivity) := by
  rw [sharedShort_joint_signed_dictionary]
  apply (fullSwitch_source_bound row hU hV hD hC hP hQ hY hscale negativeH
    (Bool.xor negativeH negativeW) _ hF hdiv).trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _))
  exact sourceGeometryBudget_mono_energy row (zero_lt_one.trans hU) hV hP hQ hD.le
    (typeISecondCSource_window_one hY) (by positivity)
    (jointSignedCoefficient_energy_le U V Q negativeW B)

set_option maxHeartbeats 2600000 in
theorem sourceGeometryBudget_square {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (_hD : 0 ≤ D) (_hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    sourceGeometryBudget row U V P Q Cgeo D Y F E hZ ^ 2 ≤
      5120000 * D ^ 2 * U ^ 2 * (V * P) *
        ((1 + P / (U * V)) * (1 + Q / (U * V))) * E +
      16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
        ceiling row U V P ((U * V) ^ 2 / P) F hZ *
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E := by
  let H := holomorphicSourceBudget U V P Q D E
  let S := spectralFamilyBudget U V Q Cgeo D Y 1
    (ceiling row U V P ((U * V) ^ 2 / P) F hZ) E
  have hs : (H + S) ^ 2 ≤ 2 * H ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (H - S)]
  have hmass := ceiling_nonneg row hU hV hP hZ hF
  have hcoeff : 0 ≤ (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E := by positivity
  have hroot := Real.sq_sqrt (show 0 ≤ 2 * D ^ 2 * U *
    ceiling row U V P ((U * V) ^ 2 / P) F hZ by positivity)
  simp only [mul_pow] at hroot
  change (H + S) ^ 2 ≤ _
  apply hs.trans_eq
  dsimp only [H, S, holomorphicSourceBudget, spectralFamilyBudget]
  simp only [mul_pow, mul_one,
    Real.sq_sqrt (mul_pos hV hP).le,
    Real.sq_sqrt (show 0 ≤ (1 + P / (U * V)) * (1 + Q / (U * V)) by positivity),
    Real.sq_sqrt hE, hroot,
    Real.sq_sqrt hcoeff]
  ring

def signedSpectralBudget (U V D C Q F E : ℝ) (hU : 0 < U) (hV : 0 < V) (J : ℕ) : ℝ :=
  ∑ _negativeH : Bool, ∑ j ∈ range (J + 1),
    2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
      sourceGeometryBudget row U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
        (sourceWindowY U V C (secondHWindowScale j) Q) F E
        (by have hp := secondHWindowScale_one_le j; positivity)

set_option maxHeartbeats 2600000 in
theorem physical_block_bound_M0 {x U V D C Q F : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
    ‖∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w) h‖ ≤
      signedZeroBudget D U V Q E +
        signedSpectralBudget row U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) +
        x ^ (-90 : ℝ) * Real.sqrt E := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) :
      U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds (zero_lt_one.trans hU).le (mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) :
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds (zero_lt_one.trans_le hV).le (mem_subtype.mp hv)
  have ht := rounded_compact_tail_M0 row hx hD hDX hC hCX hUX hVX hQX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negativeW (zero_le_one.trans hQ)) (fun u v w => B u v w)
  have hz := signed_zero_norm_sq_le DICutoff.order (zero_le_one.trans hD)
    (zero_lt_one.trans_le hC) hU.le hV (show 1 ≤ 2 * Q by linarith)
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negativeW Q) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith)⟩)
    (sharedShortSignedWindow_ne_zero negativeW Q)
    (fun w hw => (sharedShortSignedWindow_bounds negativeW (zero_le_one.trans hQ) w hw).2)
    (fun u v w => B u v w)
  have hz' := (row.norm_mul_le 0 _).trans (Real.le_sqrt_of_sq_le hz)
  have hs : ‖∑ negativeH : Bool, ∑ j ∈ range (J + 1),
      sharedShortJointSignedBlock row D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
      signedSpectralBudget row U V D C Q F E (zero_lt_one.trans hU)
        (zero_lt_one.trans_le hV) J := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    apply sum_le_sum
    intro negativeH _
    apply sum_le_sum
    intro j hj
    exact physical_signed_source_bound row hU (zero_lt_one.trans_le hV)
      (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le hQ)
      (hY j hj) rfl negativeH negativeW B hF hdiv
  rw [sharedShortPhysicalBlock_signed_rounded_decomposition row D C Q U V negativeW J]
  exact norm_add₃_le.trans (add_le_add (add_le_add hz' hs) ht)

set_option maxHeartbeats 2600000 in
theorem source_square_from_mass {U V P Q Cgeo D Y F E R : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hZ : 0 < (U * V) ^ 2 / P)
    (hmass : ceiling row U V P ((U * V) ^ 2 / P) F hZ ≤ R * (U * V) * P) :
    sourceGeometryBudget row U V P Q Cgeo D Y F E hZ ^ 2 ≤
      sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E := by
  let B₀ := D ^ 2 * U ^ 2 * (V * P) * E
  let W₀ := (1 + Real.log (2 * Y)) ^ 2 * classicalGain (U * V) V Cgeo ^ 2
  have hB : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hlog : 1 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hlog2 : 1 ≤ (1 + Real.log (2 * Y)) ^ 2 := by nlinarith
  have hG : 1 ≤ classicalGain (U * V) V Cgeo := le_max_left _ _
  have hG2 : 1 ≤ classicalGain (U * V) V Cgeo ^ 2 := by nlinarith
  have hW : 1 ≤ W₀ := one_le_mul_of_one_le_of_one_le hlog2 hG2
  have hRW : 1 ≤ R * W₀ := one_le_mul_of_one_le_of_one_le hR hW
  have hpq := two_windows_factor_le hU hV hP.le hQ.le hPL hQL
  have hfirst : 5120000 * D ^ 2 * U ^ 2 * (V * P) *
      ((1 + P / (U * V)) * (1 + Q / (U * V))) * E ≤
      20480000 * R * W₀ * B₀ := by
    have hh := mul_le_mul_of_nonneg_left hpq
      (show 0 ≤ 5120000 * B₀ by positivity)
    have hh' := mul_le_mul_of_nonneg_left hRW
      (show 0 ≤ 20480000 * B₀ by positivity)
    apply (show _ ≤ 20480000 * B₀ by convert hh using 1 <;> dsimp only [B₀] <;> ring).trans
    convert hh' using 1 <;> ring
  have hq : 1 + Q / (U * V) ≤ 2 := by
    have hh := (div_le_one (mul_pos hU hV)).mpr hQL
    linarith
  have hm := mul_le_mul hmass hq (show 0 ≤ 1 + Q / (U * V) by positivity)
    (show 0 ≤ R * (U * V) * P by positivity)
  have hmul := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
      classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
      (Real.exp 301000 + 100000000) * E by positivity)
  have hsecond :
      16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
        ceiling row U V P ((U * V) ^ 2 / P) F hZ *
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E ≤
      (32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000)) * R * W₀ * B₀ := by
    dsimp only [B₀, W₀]
    convert hmul using 1 <;> ring
  apply (sourceGeometryBudget_square row hU hV hP hQ hD hY hF hE hZ).trans
  have hh := add_le_add hfirst hsecond
  dsimp only [B₀, W₀] at hh
  dsimp only [sourceSquareConstant]
  convert hh using 1; ring

set_option maxHeartbeats 2600000 in
theorem signedSpectralBudget_square (U V D C Q F E : ℝ)
    (hU : 0 < U) (hV : 0 < V) (J : ℕ) :
    signedSpectralBudget row U V D C Q F E hU hV J ^ 2 ≤
      4 * (J + 1 : ℕ) * ∑ j ∈ range (J + 1),
        (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
          sourceGeometryBudget row U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
            (sourceWindowY U V C (secondHWindowScale j) Q) F E
            (by have hp := secondHWindowScale_one_le j; positivity)) ^ 2 := by
  let f (j : ℕ) := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
    sourceGeometryBudget row U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
      (sourceWindowY U V C (secondHWindowScale j) Q) F E
      (by have hp := secondHWindowScale_one_le j; positivity)
  have hh := sq_sum_le_card_mul_sum_sq (s := range (J + 1)) (f := f)
  have ht : signedSpectralBudget row U V D C Q F E hU hV J = 2 * ∑ j ∈ range (J + 1), f j := by
    simp only [signedSpectralBudget, sum_const, card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, f]
  rw [ht, mul_pow]
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
  simp only [card_range, f] at hh'
  convert hh' using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem physical_block_square_M0 {x U V D C Q F : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
    ‖∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w) h‖ ^ 2 ≤
      3 * (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * E +
        signedSpectralBudget row U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) ^ 2 +
        x ^ (-180 : ℝ) * E) := by
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  let S := signedSpectralBudget row U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
    (secondHRoundIndex (completionHeight spectralLoss x V C D))
  let Z := signedZeroBudget D U V Q E
  let T := x ^ (-90 : ℝ) * Real.sqrt E
  have hE : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _
  have hx0 := Threshold.pos_of_quarter_le hx
  have hb := physical_block_bound_M0 row hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B hF hdiv hY
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hthree : (Z + S + T) ^ 2 ≤ 3 * (Z ^ 2 + S ^ 2 + T ^ 2) := by
    nlinarith [sq_nonneg (Z - S), sq_nonneg (Z - T), sq_nonneg (S - T)]
  have hz : Z ^ 2 = 160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3 * E := by
    have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
    have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    exact Real.sq_sqrt (by positivity)
  have ht : T ^ 2 = x ^ (-180 : ℝ) * E := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hE, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  exact hs.trans (hthree.trans_eq (by rw [hz, ht]))

set_option maxHeartbeats 2600000 in
theorem finiteSourceBudget_square_from_mass {U V D C P Q Y F R E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hmass : ceiling row U V P ((U * V) ^ 2 / P) F (by positivity) ≤
      R * (U * V) * P) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      fullSourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 * nonzeroKSq U V C D * E := by
  let G := sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)
  let K := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P
  let A := sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
    classicalGain (U * V) V (C / (2 * Real.pi)) ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E
  let S := 4 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant *
    R * (1 + Real.log (2 * Y)) ^ 2 * E
  have hG : G ^ 2 ≤ A := source_square_from_mass row hU hV hP hQ
    hD.le hY hF hE hPL hQL hR (by positivity) hmass
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) sourceSquareConstant_pos.le) (by linarith))
        (sq_nonneg _)) hE
  calc
    _ = K ^ 2 * G ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * A := mul_le_mul_of_nonneg_left hG (sq_nonneg K)
    _ = S * (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
        classicalGain (U * V) V (C / (2 * Real.pi))) ^ 2 := by
      dsimp only [K, A, S]
      rw [fixedSourceCost_zero]
      simp only [mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
      ring
    _ ≤ S * (2 * nonzeroKSq U V C D) := mul_le_mul_of_nonneg_left
      (natural_physical_prefactor_sq_le hU hV hP hC hD) hS
    _ = _ := by dsimp only [S, fullSourceSquareConstant]; ring

set_option maxHeartbeats 2600000 in
theorem finiteSourceBudget_classical_square {U V D C P Q Y F E : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hF : 1 ≤ F) (hE : 0 ≤ E) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget row U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        (1 + Real.log (2 * Y)) ^ 2 * nonzeroKSq U V C D * E := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL : 1 ≤ U * V := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hCM : 1 ≤ averagedMassConstant := by
    have he : 1 ≤ Real.exp (301000 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    have hc := IntervalMean.averageConstant_pos
    unfold averagedMassConstant
    linarith
  have hpower : 1 ≤ (U * V) ^ (5 * IntervalMean.d) :=
    Real.one_le_rpow hL (by have hd := IntervalMean.d_pos; positivity)
  have hR := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCM hF) hpower
  have hm := ceiling_bound row hU0 hV0 hL hP hPL hF (by positivity)
  apply (finiteSourceBudget_square_from_mass row hU0 hV0 hD hC hP0 hQ hY
    (by linarith) hE hPL hQL hR hm).trans
  have hK : 0 ≤ nonzeroKSq U V C D := by unfold nonzeroKSq; positivity
  have hpay := mul_le_mul_of_nonneg_right fixed_source_constants_payment
    (show 0 ≤ F * (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Y)) ^ 2 *
      nonzeroKSq U V C D * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hK) hE)
  convert hpay using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem physical_classical_KSq_M0 {x U V D C Q F Ycap : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F) (_hYcap : 1 ≤ Ycap)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ Ycap) :
    ‖∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w) h‖ ^ 2 ≤
      classicalBlockFactor x U V Q F Ycap
        (secondHRoundIndex (completionHeight spectralLoss x V C D)) *
          correctedKSq U V Q C D *
          DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  let A := Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
    (1 + Real.log (2 * Ycap)) ^ 2 * nonzeroKSq U V C D * E
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hD0 := zero_lt_one.trans_le hD
  have hC0 := zero_lt_one.trans_le hC
  have hE : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _
  have hNZ : 0 ≤ nonzeroKSq U V C D := by unfold nonzeroKSq; positivity
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      Threshold.spectralConstant_pos.le (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _))
        (sq_nonneg _)) hNZ) hE
  have hper (j : ℕ) (hj : j ∈ range (J + 1)) :
      (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
        sourceGeometryBudget row U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
          (sourceWindowY U V C (secondHWindowScale j) Q) F E (by
            have hp := secondHWindowScale_one_le j; positivity)) ^ 2 ≤ A := by
    have hY1 := typeISecondCSource_window_one (hYlo j hj)
    apply (finiteSourceBudget_classical_square row hU hV hD0 hC0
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
        nonzeroKSq U V C D * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Threshold.spectralConstant_pos.le
          (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) hNZ) hE)
    dsimp only [A]
    convert hh using 1 <;> ring
  have hs : signedSpectralBudget row U V D C Q F E hU0 hV0 J ^ 2 ≤ 4 * (J + 1 : ℕ) ^ 2 * A := by
    apply (signedSpectralBudget_square row U V D C Q F E hU0 hV0 J).trans
    have hh := sum_le_sum hper
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4 * (J + 1 : ℕ) by positivity)
    convert hh' using 1; ring
  have hcor := nonzeroKSq_add_correction_le hU0.le hV0.le (zero_le_one.trans hQ) hC0.le hD0.le
  have hNZle : nonzeroKSq U V C D ≤ correctedKSq U V Q C D :=
    (le_add_of_nonneg_right (by positivity)).trans hcor
  have hZle : D ^ 2 * Q * U ≤ correctedKSq U V Q C D :=
    (le_add_of_nonneg_left hNZ).trans hcor
  have hK1 : 1 ≤ correctedKSq U V Q C D :=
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
  have hb := physical_block_square_M0 row hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B (by linarith) hdiv hYlo
  apply hb.trans
  have hh := add_le_add (add_le_add hz (hs.trans (by
    dsimp only [A]
    convert hspec using 1; ring))) htail
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [classicalBlockFactor]
  dsimp only [E] at hh'
  convert hh' using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem physical_classical_bound_M0 {x U V D C Q : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (hlevel : 4 * (U * V) ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ x ^ (3 : ℕ)) :
    ‖∑' h : ℤ, row.coeff h * DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w) h‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        correctedKSq U V Q C D *
          DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hF : 1 ≤ x ^ DITail.omega := Real.one_le_rpow hx1 (by norm_num [DITail.omega])
  have hYcap : 1 ≤ x ^ (3 : ℕ) := one_le_pow₀ hx1
  have hb := physical_classical_KSq_M0 row hx hU hV hQ hQL hD hDX hC hCX hUX hVX hQX
    negativeW B hF hYcap
    (fun l _ hl => typeISecondDI_divisor_le_M26 (Threshold.legacy_quarter_le hx) hlevel l hl)
    hPL hYlo hYhi
  apply hb.trans
  have hpay := classicalBlockFactor_payment hx hU.le hV hQ hYcap hC hD hF
    hUX hVX hCX hQX le_rfl le_rfl
  have hK := correctedKSq_nonneg (zero_lt_one.trans hU).le (zero_le_one.trans hV)
    (zero_le_one.trans hQ) (zero_le_one.trans hC) (zero_le_one.trans hD)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay hK)
    (DITail.coefficientMass_nonneg _ _ _ _)

end
end Chen1715.Li.Row
