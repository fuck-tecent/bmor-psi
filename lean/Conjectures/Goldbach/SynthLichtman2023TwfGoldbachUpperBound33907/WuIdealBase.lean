import Mathlib
import Conjectures.Goldbach.RoughFifthMass

/-
Apache-2.0. Wu and Chen upper sieve estimates.
Based on RoughFifthMass and PortWangSieveS2SecondCutoffBaseLower.Integral
in the Goldbach community library. The Suzuki layers there credit
subfish-zhou/goldbach-lean and Nous Research.
-/

noncomputable section
namespace WuChen.Ideal

open MeasureTheory Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def plus (R z : ℝ) : ℝ :=
  if R ≤ 3 * z then 4 / R else
    4 / suzukiLowerSieveAmplitude / z * suzukiContinuousUpperFactor (R / z)

def minus (R z : ℝ) : ℝ :=
  -(4 / suzukiLowerSieveAmplitude / z * suzukiContinuousLowerFactor (R / z))

theorem amp_pos : 0 < suzukiLowerSieveAmplitude := by
  unfold suzukiLowerSieveAmplitude
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos
    (tsum_nonneg suzuki_oddLayer_at_three_nonneg))

theorem plus_small {R z : ℝ} (h : R ≤ 3 * z) :
    plus R z = 4 / R := ite_eq_left h

theorem plus_first {s : ℝ} (h : 1 < s) (ht : s ≤ 3) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude / s := by
  have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract h ht
  rw [eq_div_iff (by linarith : s ≠ 0)]
  unfold suzukiContinuousUpperFactor
  linarith

theorem plus_large {R z : ℝ} (hz : 0 < z) (h : 3 * z ≤ R) :
    plus R z = 4 / suzukiLowerSieveAmplitude / z * suzukiContinuousUpperFactor (R / z) := by
  rcases h.eq_or_lt with rfl | h'
  · rw [plus_small le_rfl, mul_div_cancel_right₀ _ hz.ne',
      plus_first (by norm_num) le_rfl]
    field_simp [amp_pos.ne']
  · exact ite_eq_right (not_le.mpr h')

theorem minus_first {R z : ℝ} (hz : 0 < z) (h₂ : 2 * z ≤ R) (h₄ : R ≤ 4 * z) :
    minus R z = -(4 / R * Real.log ((R - z) / z)) := by
  have hl : 2 ≤ R / z := (le_div_iff₀ hz).mpr h₂
  have hu : R / z ≤ 4 := (div_le_iff₀ hz).mpr h₄
  have hR : 0 < R := by linarith
  unfold minus suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract hl hu,
    suzukiLowerSieveFactorFirstInterval_eq_log hl hu,
    show R / z - 1 = (R - z) / z by field_simp]
  field_simp [amp_pos.ne']

theorem plus_second {R z : ℝ} (hz : 0 < z) (h₃ : 3 * z ≤ R) (h₅ : R ≤ 5 * z) :
    plus R z = 4 / R *
      (1 + ∫ t in (2 : ℝ)..(R / z - 1), Real.log (t - 1) / t) := by
  have hl : 3 ≤ R / z := (le_div_iff₀ hz).mpr h₃
  have hu : R / z ≤ 5 := (div_le_iff₀ hz).mpr h₅
  have hR : 0 < R := by linarith
  rw [plus_large hz h₃, suzukiContinuousUpperFactor_eq_second_source_formula
    jr1965Section13HatSourceContract hl hu]
  field_simp [amp_pos.ne']

end WuChen.Ideal
end
