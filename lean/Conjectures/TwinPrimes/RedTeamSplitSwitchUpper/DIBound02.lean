import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DICProfile00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIFamily00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DILimits00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.PhysicalSource
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

set_option maxHeartbeats 1200000 in
theorem jointSignedCoefficient_energy_le (U V Q : ℝ) (negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) :
    columnEnergy Q (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) ≤
      DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
        (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  let e (q : coprimeDyadicPairs U V) : ℕ+ × ℕ+ :=
    (⟨q.val.val.1, coprimePair_left_pos q⟩, ⟨q.val.val.2, coprimePair_right_pos q⟩)
  have he : Set.InjOn e (↑(univ : Finset (coprimeDyadicPairs U V))) := by
    intro q _ r _ h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p : ℕ+ × ℕ+ => (p.1 : ℕ)) h
    · exact congrArg (fun p : ℕ+ × ℕ+ => (p.2 : ℕ)) h
  have ht : (univ.image e) ⊆ typeISecondWindowPNats U ×ˢ typeISecondWindowPNats V := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_subtype.mpr (mem_product.mp q.val.property).1,
      mem_subtype.mpr (mem_product.mp q.val.property).2⟩
  have hh := sum_le_sum_of_injOn
    (f := fun q : coprimeDyadicPairs U V =>
      ∑ n ∈ frequencyWindow Q, ‖B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW n)‖ ^ 2)
    (g := fun p : ℕ+ × ℕ+ => ∑ w ∈ sharedShortSignedWindow negativeW Q, ‖B p.1 p.2 w‖ ^ 2)
    e he ht (fun q _ => by rw [sharedShortSignedWindow_sum]; exact le_rfl)
    (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  simpa only [columnEnergy, sharedShortJointSignedCoefficient, DITail.coefficientMass,
    sum_product] using hh

set_option maxHeartbeats 1200000 in
theorem physical_signed_source_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)) (by positivity) := by
  rw [sharedShort_joint_signed_dictionary]
  apply (fullSwitch_source_bound hU hV hD hC hP hQ hY hscale negativeH
    (Bool.xor negativeH negativeW) _ hF hdiv).trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _))
  exact sourceGeometryBudget_mono_energy (zero_lt_one.trans hU) hV hP hQ hD.le
    (typeISecondCSource_window_one hY) (by positivity)
    (jointSignedCoefficient_energy_le U V Q negativeW B)

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SourceSquare
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option maxHeartbeats 2600000 in
theorem sourceGeometryBudget_square {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ ^ 2 ≤
      5120000 * D ^ 2 * U ^ 2 * (V * P) *
        ((1 + P / (U * V)) * (1 + Q / (U * V))) * E +
      16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
        firstMassBudget U V P ((U * V) ^ 2 / P) F hZ *
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E := by
  let H := holomorphicSourceBudget U V P Q D E
  let S := spectralFamilyBudget U V Q Cgeo D Y 1
    (firstMassBudget U V P ((U * V) ^ 2 / P) F hZ) E
  have hs : (H + S) ^ 2 ≤ 2 * H ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (H - S)]
  have hmass := firstMassBudget_nonneg hU hV hP hZ hF
  have hcoeff : 0 ≤ (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E := by positivity
  have hroot := Real.sq_sqrt (show 0 ≤ 2 * D ^ 2 * U *
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ by positivity)
  simp only [mul_pow] at hroot
  change (H + S) ^ 2 ≤ _
  apply hs.trans_eq
  dsimp only [H, S, holomorphicSourceBudget, spectralFamilyBudget]
  simp only [mul_pow, one_mul, mul_one,
    Real.sq_sqrt (mul_pos hV hP).le,
    Real.sq_sqrt (show 0 ≤ (1 + P / (U * V)) * (1 + Q / (U * V)) by positivity),
    Real.sq_sqrt hE, hroot,
    Real.sq_sqrt hcoeff]
  ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.PhysicalBlock
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 1200000 in
def sourceWindowY (U V C P Q : ℝ) : ℝ :=
  V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))

set_option maxHeartbeats 1200000 in
def signedSpectralBudget (U V D C Q F E : ℝ) (hU : 0 < U) (hV : 0 < V) (J : ℕ) : ℝ :=
  ∑ _negativeH : Bool, ∑ j ∈ range (J + 1),
    2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
      sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
        (sourceWindowY U V C (secondHWindowScale j) Q) F E
        (by have hp := secondHWindowScale_one_le j; positivity)

set_option maxHeartbeats 1200000 in
def signedZeroBudget (D U V Q E : ℝ) : ℝ :=
  Real.sqrt (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
    (1 + Real.log (4 * V)) ^ 3 * E)

set_option maxHeartbeats 1200000 in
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
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ≤
      signedZeroBudget D U V Q E +
        signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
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
  have hz' := Real.le_sqrt_of_sq_le hz
  have hs : ‖∑ negativeH : Bool, ∑ j ∈ range (J + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
      signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU)
        (zero_lt_one.trans_le hV) J := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    apply sum_le_sum
    intro negativeH _
    apply sum_le_sum
    intro j hj
    exact physical_signed_source_bound hU (zero_lt_one.trans_le hV)
      (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le hQ)
      (hY j hj) rfl negativeH negativeW B hF hdiv
  rw [sharedShortPhysicalBlock_signed_rounded_decomposition D C Q U V negativeW J]
  exact norm_add₃_le.trans (add_le_add (add_le_add hz' hs) ht)

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SourceKSquare
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option maxHeartbeats 600000 in
def sourceSquareConstant : ℝ :=
  20480000 + 32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000)

set_option maxHeartbeats 600000 in
theorem sourceSquareConstant_pos : 0 < sourceSquareConstant := by
  unfold sourceSquareConstant
  positivity

set_option maxHeartbeats 600000 in
theorem source_square_from_mass {U V P Q Cgeo D Y F E R : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hZ : 0 < (U * V) ^ 2 / P)
    (hmass : firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤ R * (U * V) * P) :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ ^ 2 ≤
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
        firstMassBudget U V P ((U * V) ^ 2 / P) F hZ *
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E ≤
      (32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000)) * R * W₀ * B₀ := by
    dsimp only [B₀, W₀]
    convert hmul using 1 <;> ring
  apply (sourceGeometryBudget_square hU hV hP hQ hD hY hF hE hZ).trans
  have hh := add_le_add hfirst hsecond
  dsimp only [B₀, W₀] at hh
  dsimp only [sourceSquareConstant]
  convert hh using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.FrequencySquare
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIMellin

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 600000 in
theorem signedSpectralBudget_square (U V D C Q F E : ℝ)
    (hU : 0 < U) (hV : 0 < V) (J : ℕ) :
    signedSpectralBudget U V D C Q F E hU hV J ^ 2 ≤
      4 * (J + 1 : ℕ) * ∑ j ∈ range (J + 1),
        (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
          sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
            (sourceWindowY U V C (secondHWindowScale j) Q) F E
            (by have hp := secondHWindowScale_one_le j; positivity)) ^ 2 := by
  let f (j : ℕ) := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
    sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
      (sourceWindowY U V C (secondHWindowScale j) Q) F E
      (by have hp := secondHWindowScale_one_le j; positivity)
  have hh := sq_sum_le_card_mul_sum_sq (s := range (J + 1)) (f := f)
  have ht : signedSpectralBudget U V D C Q F E hU hV J = 2 * ∑ j ∈ range (J + 1), f j := by
    simp only [signedSpectralBudget, sum_const, card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, f]
  rw [ht, mul_pow]
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
  simp only [card_range, f] at hh'
  convert hh' using 1 <;> ring

set_option maxHeartbeats 600000 in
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
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      3 * (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * E +
        signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) ^ 2 +
        x ^ (-180 : ℝ) * E) := by
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  let S := signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
    (secondHRoundIndex (completionHeight spectralLoss x V C D))
  let Z := signedZeroBudget D U V Q E
  let T := x ^ (-90 : ℝ) * Real.sqrt E
  have hE : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _
  have hx0 := Threshold.pos_of_quarter_le hx
  have hb := physical_block_bound_M0 hx hU hV hQ hD hDX hC hCX hUX hVX hQX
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

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SourceFiniteSquare
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option maxHeartbeats 900000 in
def fullSourceSquareConstant : ℝ :=
  8 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant

set_option maxHeartbeats 900000 in
theorem fixedSourceCost_zero (P₀ P : ℝ) :
    fixedSourceCost 0 P₀ P = Real.exp 1000000 * naturalGain P₀ P := by
  simp only [fixedSourceCost, naturalSourceGain, naturalGain, abs_zero, add_zero,
    one_pow, one_mul]

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Numerical
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

set_option maxHeartbeats 2600000 in
theorem add_exp_le_exp_add_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.exp a + Real.exp b ≤ Real.exp (a + b + 1) := by
  have h₁ : Real.exp a ≤ Real.exp (a + b) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp b ≤ Real.exp (a + b) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 2 * Real.exp (a + b) := by linarith
    _ ≤ Real.exp 1 * Real.exp (a + b) :=
      mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 2600000 in
theorem nonnegative_constant_le_exp (a : ℝ) : a ≤ Real.exp a := by
  linarith [Real.add_one_le_exp a]

set_option maxHeartbeats 2600000 in
theorem sourceSquareConstant_le_exp : sourceSquareConstant ≤ Real.exp 1000000000 := by
  have hK : Real.exp 301000 + 100000000 ≤ Real.exp 100301001 :=
    (add_le_add le_rfl (nonnegative_constant_le_exp 100000000)).trans
      (by convert (add_exp_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 301000)
        (by norm_num : (0 : ℝ) ≤ 100000000)) using 1 <;> norm_num)
  have hm : 32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000) ≤
      Real.exp 100301433 := by
    calc
      _ ≤ Real.exp 32 * (Real.exp 200) ^ 2 * Real.exp 100301001 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (nonnegative_constant_le_exp 32) (sq_nonneg _)) hK
          (by positivity) (by positivity)
      _ = _ := by simp only [pow_two, ← Real.exp_add]; norm_num
  unfold sourceSquareConstant
  exact ((add_le_add (nonnegative_constant_le_exp 20480000) hm).trans
    (by convert (add_exp_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 20480000)
      (by norm_num : (0 : ℝ) ≤ 100301433)) using 1 <;> norm_num)).trans
    (Real.exp_le_exp.mpr (by norm_num))

set_option maxHeartbeats 2600000 in
theorem fullSourceSquareConstant_le_exp : fullSourceSquareConstant ≤ Real.exp 2000000000 := by
  have hpi : Real.pi ^ (4 : ℕ) ≤ 256 := by
    have hh := pow_le_pow_left₀ Real.pi_nonneg Real.pi_le_four 4
    norm_num at hh
    exact hh
  unfold fullSourceSquareConstant
  calc
    _ ≤ 2048 * (Real.exp 1000000) ^ 2 * Real.exp 1000000000 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (by nlinarith : 8 * Real.pi ^ 4 ≤ 2048) (sq_nonneg _))
        sourceSquareConstant_le_exp sourceSquareConstant_pos.le (by positivity)
    _ ≤ Real.exp 2048 * (Real.exp 1000000) ^ 2 * Real.exp 1000000000 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (nonnegative_constant_le_exp 2048) (sq_nonneg _))
        (Real.exp_pos _).le
    _ = Real.exp 1002002048 := by simp only [pow_two, ← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

set_option maxHeartbeats 2600000 in
theorem averagedMassConstant_le_exp :
    averagedMassConstant ≤ Real.exp 1000000000 * (1 + IntervalMean.averageConstant) := by
  have hc := IntervalMean.averageConstant_pos
  have hm : 16 * Real.exp 301000 + 32 ≤ Real.exp 1000000000 := by
    have hfirst : 16 * Real.exp 301000 ≤ Real.exp 301016 := by
      calc
        _ ≤ Real.exp 16 * Real.exp 301000 :=
          mul_le_mul_of_nonneg_right (nonnegative_constant_le_exp 16) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; norm_num
    exact ((add_le_add hfirst (nonnegative_constant_le_exp 32)).trans
      (by convert (add_exp_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 301016)
        (by norm_num : (0 : ℝ) ≤ 32)) using 1 <;> norm_num)).trans
      (Real.exp_le_exp.mpr (by norm_num))
  have hpoly : averagedMassConstant ≤ (16 * Real.exp 301000 + 32) *
      (1 + IntervalMean.averageConstant) := by
    unfold averagedMassConstant
    nlinarith [Real.exp_pos (301000 : ℝ)]
  exact hpoly.trans (mul_le_mul_of_nonneg_right hm (by positivity))

set_option maxHeartbeats 2600000 in
theorem fixed_source_constants_payment :
    fullSourceSquareConstant * averagedMassConstant ≤ Threshold.spectralConstant := by
  have hi : 0 < IntervalMean.initialConstantMajorant := by
    unfold IntervalMean.initialConstantMajorant
    positivity
  have hc := IntervalMean.averageConstant_pos
  have hpow : 1 + IntervalMean.averageConstant ≤
      (1 + IntervalMean.initialConstantMajorant + IntervalMean.averageConstant) ^ (4 : ℕ) := by
    have hsum : 1 ≤ 1 + IntervalMean.initialConstantMajorant + IntervalMean.averageConstant := by linarith
    have hh := pow_le_pow_right₀ hsum (by norm_num : (1 : ℕ) ≤ 4)
    simp only [pow_one] at hh
    linarith
  apply le_trans _ Threshold.spectral_input_constants_payment
  calc
    _ ≤ Real.exp 2000000000 * (Real.exp 1000000000 * (1 + IntervalMean.averageConstant)) :=
      mul_le_mul fullSourceSquareConstant_le_exp averagedMassConstant_le_exp
        averagedMassConstant_pos.le (Real.exp_pos _).le
    _ = Real.exp 3000000000 * (1 + IntervalMean.averageConstant) := by
      rw [← mul_assoc, ← Real.exp_add]
      norm_num
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (by norm_num)) hpow (by positivity) (Real.exp_pos _).le

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.BudgetSquare
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option maxHeartbeats 600000 in
theorem finiteSourceBudget_square_from_mass {U V D C P Q Y F R E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hmass : firstMassBudget U V P ((U * V) ^ 2 / P) F (by positivity) ≤
      R * (U * V) * P) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      fullSourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 * nonzeroKSq U V C D * E := by
  let G := sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)
  let K := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P
  let A := sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
    classicalGain (U * V) V (C / (2 * Real.pi)) ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E
  let S := 4 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant *
    R * (1 + Real.log (2 * Y)) ^ 2 * E
  have hG : G ^ 2 ≤ A := source_square_from_mass hU hV hP hQ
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

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.ClassicalSource
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option maxHeartbeats 2600000 in
theorem finiteSourceBudget_classical_square {U V D C P Q Y F E : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hF : 1 ≤ F) (hE : 0 ≤ E) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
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
  have hm := averaged_firstMassBudget_factored hU0 hV0 hL hP hPL hF (by positivity)
  apply (finiteSourceBudget_square_from_mass hU0 hV0 hD hC hP0 hQ hY
    (by linarith) hE hPL hQL hR hm).trans
  have hK : 0 ≤ nonzeroKSq U V C D := by unfold nonzeroKSq; positivity
  have hpay := mul_le_mul_of_nonneg_right fixed_source_constants_payment
    (show 0 ≤ F * (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Y)) ^ 2 *
      nonzeroKSq U V C D * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hK) hE)
  convert hpay using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.ClassicalBlock
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIMellin

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 900000 in
def classicalBlockFactor (x U V Q F Ycap : ℝ) (J : ℕ) : ℝ :=
  3 * (320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 +
    4 * (J + 1 : ℕ) ^ 2 * Threshold.spectralConstant * F *
      (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Ycap)) ^ 2 + x ^ (-180 : ℝ))

set_option maxHeartbeats 900000 in
theorem physical_classical_KSq_M0 {x U V D C Q F Ycap : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F) (hYcap : 1 ≤ Ycap)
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
        sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
          (sourceWindowY U V C (secondHWindowScale j) Q) F E (by
            have hp := secondHWindowScale_one_le j; positivity)) ^ 2 ≤ A := by
    have hY1 := typeISecondCSource_window_one (hYlo j hj)
    apply (finiteSourceBudget_classical_square hU hV hD0 hC0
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
  have hs : signedSpectralBudget U V D C Q F E hU0 hV0 J ^ 2 ≤ 4 * (J + 1 : ℕ) ^ 2 * A := by
    apply (signedSpectralBudget_square U V D C Q F E hU0 hV0 J).trans
    have hh := sum_le_sum hper
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4 * (J + 1 : ℕ) by positivity)
    convert hh' using 1 <;> ring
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
  have hb := physical_block_square_M0 hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B (by linarith) hdiv hYlo
  apply hb.trans
  have hh := add_le_add (add_le_add hz (hs.trans (by
    dsimp only [A]
    convert hspec using 1 <;> ring))) htail
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [classicalBlockFactor]
  dsimp only [E] at hh'
  convert hh' using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.FinitePayments
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open PairPrimeMoment

set_option maxHeartbeats 900000 in
theorem inner_scale_ge_100000 {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) : 100000 ≤ x := by
  have hh := Threshold.cutoff_constant_le_inner_scale hx (j := 0) (by norm_num)
  norm_num at hh
  exact hh

set_option maxHeartbeats 900000 in
theorem completionHeight_cap_M0 {x V C D : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    completionHeight spectralLoss x V C D ≤ x ^ (10 : ℕ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have h10 : 10 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hpow : x ^ spectralLoss ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [spectralLoss] : spectralLoss ≤ 1)
  have hratio : V * C / D ≤ x ^ (6 : ℕ) := by
    apply (div_le_self (by positivity : 0 ≤ V * C) hD).trans
    convert mul_le_mul hVX hCX (by linarith : 0 ≤ C) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hm : max 1 (V * C / D) ≤ x ^ (6 : ℕ) :=
    max_le (one_le_pow₀ hx1) hratio
  unfold completionHeight
  calc
    _ ≤ x * x * x ^ (6 : ℕ) := mul_le_mul
      (mul_le_mul h10 hpow (Real.rpow_nonneg hx0.le _) hx0.le) hm (by positivity) (by positivity)
    _ = x ^ (8 : ℕ) := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)

set_option maxHeartbeats 900000 in
theorem completionIndex_count_M0 {x V C D : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    ((secondHRoundIndex (completionHeight spectralLoss x V C D) + 1 : ℕ) : ℝ) ≤
      x ^ DITail.omega := by
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hH := completionHeight_ge_two (V := V) (C := C) (D := D) hx1
    (by norm_num [spectralLoss] : 0 ≤ spectralLoss)
  exact secondHRoundIndex_budget_M26 (Threshold.legacy_quarter_le hx) (by linarith)
    (completionHeight_cap_M0 hx hV hC hD hVX hCX)

set_option maxHeartbeats 900000 in
theorem scaled_log_le_budget {x Z k : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hZ : 1 ≤ Z) (hZX : Z ≤ x ^ (3 : ℕ)) (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    1 + Real.log (k * Z) ≤ 100 * Real.log x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hZ0 := zero_lt_one.trans_le hZ
  have hk0 := zero_lt_one.trans_le hk
  have hlog := Real.log_le_log hZ0 hZX
  rw [Real.log_pow] at hlog
  have hlogk : Real.log k ≤ 4 := (Real.log_le_self hk0.le).trans hk4
  rw [Real.log_mul hk0.ne' hZ0.ne']
  have hl := Threshold.one_le_log_of_quarter_le hx
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

set_option maxHeartbeats 900000 in
theorem classicalBlockFactor_payment {x U V D C Q F Ycap : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hY : 1 ≤ Ycap)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hF : 1 ≤ F)
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ))
    (hCX : C ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ)) (hYX : Ycap ≤ x ^ (3 : ℕ))
    (hFX : F ≤ x ^ DITail.omega) :
    classicalBlockFactor x U V Q F Ycap
      (secondHRoundIndex (completionHeight spectralLoss x V C D)) ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let T := 100 * Real.log x
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hl := Threshold.one_le_log_of_quarter_le hx
  have hT : 100 ≤ T := by dsimp only [T]; linarith
  have hQ0 : 0 ≤ 1 + Real.log (2 * Q) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Q by linarith)]
  have hV0 : 0 ≤ 1 + Real.log (4 * V) := by linarith [Real.log_nonneg (show 1 ≤ 4 * V by linarith)]
  have hY0 : 0 ≤ 1 + Real.log (2 * Ycap) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Ycap by linarith)]
  have hq := scaled_log_le_budget hx hQ hQX (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hv := scaled_log_le_budget hx hV hVX (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)
  have hy := scaled_log_le_budget hx hY hYX (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hpoly (j : ℕ) (hj : j ≤ 10 ^ 20) : T ^ j ≤ x ^ DITail.omega :=
    regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) hj
  have hzero : 3 * (320000 * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3) ≤ x ^ DITail.omega := by
    have hnum : 960000 ≤ T ^ (3 : ℕ) :=
      (by norm_num : (960000 : ℝ) ≤ 100 ^ (3 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num) hT 3)
    calc
      _ = 960000 * ((1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3) := by ring
      _ ≤ T ^ 3 * (T ^ 3 * T ^ 3) := mul_le_mul hnum
        (mul_le_mul (pow_le_pow_left₀ hQ0 hq 3) (pow_le_pow_left₀ hV0 hv 3)
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = T ^ (9 : ℕ) := by ring
      _ ≤ _ := hpoly 9 (by norm_num)
  have hlog : 12 * (1 + Real.log (2 * Ycap)) ^ 2 ≤ x ^ DITail.omega := by
    calc
      _ ≤ T * T ^ 2 := by gcongr; linarith
      _ = T ^ (3 : ℕ) := by ring
      _ ≤ _ := hpoly 3 (by norm_num)
  have hN := completionIndex_count_M0 hx hV hC hD hVX hCX
  have hN2 : ((J + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ (2 * DITail.omega) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  have hUV : U * V ≤ x ^ (6 : ℕ) := by
    convert mul_le_mul hUX hVX (by linarith : 0 ≤ V) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hL : (U * V) ^ (5 * IntervalMean.d) ≤ x ^ (30 * IntervalMean.d) := by
    apply (Real.rpow_le_rpow (by positivity) hUV (by have hd := IntervalMean.d_pos; positivity)).trans_eq
    rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hspec : 12 * ((J + 1 : ℕ) : ℝ) ^ 2 * F * (U * V) ^ (5 * IntervalMean.d) *
      (1 + Real.log (2 * Ycap)) ^ 2 ≤ x ^ (30 * IntervalMean.d + 4 * DITail.omega) := by
    calc
      _ = ((J + 1 : ℕ) : ℝ) ^ 2 * F * (U * V) ^ (5 * IntervalMean.d) *
          (12 * (1 + Real.log (2 * Ycap)) ^ 2) := by ring
      _ ≤ x ^ (2 * DITail.omega) * x ^ DITail.omega * x ^ (30 * IntervalMean.d) *
          x ^ DITail.omega := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have h3 : (3 : ℝ) ≤ x ^ DITail.omega :=
    (by linarith : (3 : ℝ) ≤ T).trans (by simpa only [pow_one] using hpoly 1 (by norm_num))
  have htail : 3 * x ^ (-180 : ℝ) ≤ x ^ DITail.omega :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 3)).trans (by simpa only [mul_one] using h3)
  have hCsp : 1 ≤ Threshold.spectralConstant :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1000000)).trans
      Threshold.exp_oneMillion_le_spectralConstant
  have hscale : x ^ DITail.omega ≤ x ^ (30 * IntervalMean.d + 4 * DITail.omega) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.d, DITail.omega])
  have hscale' : x ^ DITail.omega ≤ Threshold.spectralConstant *
      x ^ (30 * IntervalMean.d + 4 * DITail.omega) := hscale.trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hCsp
      (Real.rpow_nonneg hx0.le (30 * IntervalMean.d + 4 * DITail.omega))))
  have hsum := add_le_add (add_le_add hzero
    (mul_le_mul_of_nonneg_left hspec Threshold.spectralConstant_pos.le)) htail
  calc
    _ ≤ x ^ DITail.omega + Threshold.spectralConstant *
        x ^ (30 * IntervalMean.d + 4 * DITail.omega) + x ^ DITail.omega := by
      unfold classicalBlockFactor
      convert hsum using 1 <;> ring
    _ ≤ 3 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 4 * DITail.omega) := by linarith
    _ ≤ Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 5 * DITail.omega) := by
      have hh := mul_le_mul_of_nonneg_right h3
        (mul_nonneg Threshold.spectralConstant_pos.le
          (Real.rpow_nonneg hx0.le (30 * IntervalMean.d + 4 * DITail.omega)))
      have he : x ^ (30 * IntervalMean.d + 5 * DITail.omega) =
          x ^ DITail.omega * x ^ (30 * IntervalMean.d + 4 * DITail.omega) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      rw [he]
      convert hh using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.d, DITail.omega]))
      Threshold.spectralConstant_pos.le

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Closed
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment

open scoped SchwartzMap FourierTransform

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
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        correctedKSq U V Q C D *
          DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hF : 1 ≤ x ^ DITail.omega := Real.one_le_rpow hx1 (by norm_num [DITail.omega])
  have hYcap : 1 ≤ x ^ (3 : ℕ) := one_le_pow₀ hx1
  have hb := physical_classical_KSq_M0 hx hU hV hQ hQL hD hDX hC hCX hUX hVX hQX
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

end Erdos287.ClassicalDI.CorrectedBound
end
