import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas. Adapted for Goldbach Proofs.
Source BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean, release/v3.0.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

lemma le_ceilDiv36_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv36 a b : ℝ) :=
  le_ceilDivNat_real a b hb
lemma exp_1_16_bounds40 :
    (10644944589178594295633905946428896731007 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
    Real.exp (1 / 16 : ℝ) ≤ (10644944589178594295633905946428896731008 : ℝ) / (10 ^ 40 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp (x := (1 / 16 : ℝ)) (by norm_num) 22
  have hhi := exp_le_sum_pow_div_fact_add (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 22
  have hlo_num : (10644944589178594295633905946428896731007 : ℝ) / (10 ^ 40 : ℝ) ≤
      ∑ k ∈ Finset.range 22, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 22, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 16 : ℝ) ^ 22 / (Nat.factorial 22 : ℝ) ≤
      (10644944589178594295633905946428896731008 : ℝ) / (10 ^ 40 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

lemma exp_sq_bounds40 {x a b c d : ℝ}
    (ha : 0 ≤ a) (hx : a ≤ Real.exp x ∧ Real.exp x ≤ b)
    (hlo : c ≤ a * a) (hhi : b * b ≤ d) :
    c ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ d := by
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  rw [h2]
  exact ⟨hlo.trans (mul_le_mul hx.1 hx.1 ha (Real.exp_pos x).le),
    (mul_le_mul hx.2 hx.2 (Real.exp_pos x).le (ha.trans (hx.1.trans hx.2))).trans hhi⟩

lemma exp_1_8_bounds40 :
    (11331484530668263168290072278117938725654 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
    Real.exp (1 / 8 : ℝ) ≤ (11331484530668263168290072278117938725657 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 / 8 : ℝ) = 2 * (1 / 16 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_16_bounds40 (by norm_num) (by norm_num)

lemma exp_1_4_bounds40 :
    (12840254166877414840734205680624364583360 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
    Real.exp (1 / 4 : ℝ) ≤ (12840254166877414840734205680624364583368 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 / 4 : ℝ) = 2 * (1 / 8 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_8_bounds40 (by norm_num) (by norm_num)

lemma exp_1_2_bounds40 :
    (16487212707001281468486507878141635716530 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
    Real.exp (1 / 2 : ℝ) ≤ (16487212707001281468486507878141635716552 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_4_bounds40 (by norm_num) (by norm_num)

lemma exp_1_bounds40 :
    (27182818284590452353602874713526624977546 : ℝ) / (10 ^ 40 : ℝ) ≤ Real.exp (1 : ℝ) ∧
    Real.exp (1 : ℝ) ≤ (27182818284590452353602874713526624977620 : ℝ) / (10 ^ 40 : ℝ) := by
  rw [show (1 : ℝ) = 2 * (1 / 2 : ℝ) by norm_num]
  exact exp_sq_bounds40 (by norm_num) exp_1_2_bounds40 (by norm_num) (by norm_num)

structure GrhStepConsts36 (stepInv eHi omHi em2Hi em2Lo : ℕ) : Prop where
  hstep : 0 < stepInv
  hE    : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M36 : ℝ)
  hOM   : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M36 : ℝ)
  hEmHi : Real.exp (-(1 / (2 * (stepInv : ℝ)))) ≤ (em2Hi : ℝ) / (M36 : ℝ)
  hEmLo : (em2Lo : ℝ) / (M36 : ℝ) ≤ Real.exp (-(1 / (2 * (stepInv : ℝ))))

lemma mk_grhStepConsts36 {stepInv eHi omHi em2Hi em2Lo : ℕ} {a b c d : ℝ}
    (hs : 0 < stepInv)
    (h1 : a ≤ Real.exp (1 / (stepInv : ℝ)) ∧ Real.exp (1 / (stepInv : ℝ)) ≤ b)
    (h2 : c ≤ Real.exp (1 / (2 * (stepInv : ℝ))) ∧ Real.exp (1 / (2 * (stepInv : ℝ))) ≤ d)
    (hc : 0 < c)
    (hb : b ≤ (eHi : ℝ) / (M36 : ℝ))
    (hom : 1 - b⁻¹ ≤ (omHi : ℝ) / (M36 : ℝ))
    (hhi : c⁻¹ ≤ (em2Hi : ℝ) / (M36 : ℝ))
    (hlo : (em2Lo : ℝ) / (M36 : ℝ) ≤ d⁻¹) :
    GrhStepConsts36 stepInv eHi omHi em2Hi em2Lo := by
  refine ⟨hs, h1.2.trans hb, ?_, ?_, ?_⟩
  · rw [Real.exp_neg]
    have hinv : b⁻¹ ≤ (Real.exp (1 / (stepInv : ℝ)))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) h1.2
    linarith
  · rw [Real.exp_neg]
    exact (inv_anti₀ hc h2.1).trans hhi
  · rw [Real.exp_neg]
    exact hlo.trans (inv_anti₀ (Real.exp_pos _) h2.2)

lemma consts36_1 : GrhStepConsts36 1 E1_HI36 OM1_HI36 EM2_1_HI36 EM2_1_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_one, div_one] using exp_1_bounds40)
    (by simpa only [Nat.cast_one, mul_one] using exp_1_2_bounds40)
    (by norm_num) (by unfold E1_HI36 M36; norm_num) (by unfold OM1_HI36 M36; norm_num)
    (by unfold EM2_1_HI36 M36; norm_num) (by unfold EM2_1_LO36 M36; norm_num)

lemma consts36_2 : GrhStepConsts36 2 E2_HI36 OM2_HI36 EM2_2_HI36 EM2_2_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_ofNat] using exp_1_2_bounds40)
    (by rw [show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num]; exact exp_1_4_bounds40)
    (by norm_num) (by unfold E2_HI36 M36; norm_num) (by unfold OM2_HI36 M36; norm_num)
    (by unfold EM2_2_HI36 M36; norm_num) (by unfold EM2_2_LO36 M36; norm_num)

lemma consts36_4 : GrhStepConsts36 4 E4_HI36 OM4_HI36 EM2_4_HI36 EM2_4_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_ofNat] using exp_1_4_bounds40)
    (by rw [show (1 : ℝ) / (2 * ((4 : ℕ) : ℝ)) = 1 / 8 by norm_num]; exact exp_1_8_bounds40)
    (by norm_num) (by unfold E4_HI36 M36; norm_num) (by unfold OM4_HI36 M36; norm_num)
    (by unfold EM2_4_HI36 M36; norm_num) (by unfold EM2_4_LO36 M36; norm_num)

lemma consts36_8 : GrhStepConsts36 8 E8_HI36 OM8_HI36 EM2_8_HI36 EM2_8_LO36 := by
  refine mk_grhStepConsts36 (by decide)
    (by simpa only [Nat.cast_ofNat] using exp_1_8_bounds40)
    (by rw [show (1 : ℝ) / (2 * ((8 : ℕ) : ℝ)) = 1 / 16 by norm_num]; exact exp_1_16_bounds40)
    (by norm_num) (by unfold E8_HI36 M36; norm_num) (by unfold OM8_HI36 M36; norm_num)
    (by unfold EM2_8_HI36 M36; norm_num) (by unfold EM2_8_LO36 M36; norm_num)


end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
