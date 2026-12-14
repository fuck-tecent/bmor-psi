import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPricePoly
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenRateDefs

/-!
Adapted from Goldbach-Proofs, Apache-2.0,
Conjectures/Goldbach/PortWangSieveS7ThirdBandSingleMarkUpper/Rate.lean,
first_rate and second_rate. The Suzuki integral formula is imported
through RoughFifthMass from subfish-zhou/goldbach-lean, Apache-2.0,
revision 9d4c3a4010d42aedd9e7231bf94386019cfffccc.
-/

namespace ChenMass
open WangSieve
open Dyadic2k.RI (rosserSieveAmplitude_eq)
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- Rational upper bound on the rate in each admissible exponent cell. -/
theorem rate0_le_Pure {z x y d t : ℝ} (h : Cell z x y d t) :
    rate0 z x y t ≤ Pure z x y t := by
  have hz : 0 < z := by linarith only [h.pos]
  have hx : 0 < x := hz.trans h.low
  have hs : 1 < t := by linarith only [h.min_s]
  have ht : 0 < t := zero_lt_one.trans hs
  have hc : densityLimit z * (2 * Real.exp Real.eulerMascheroniConstant / t) =
      4 / (z*t) := by
    rw [densityLimit,Real.exp_neg]
    field_simp
    ring
  by_cases hu : t ≤ 3
  · have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
      jr1965Section13HatSourceContract hs hu
    have hf : suzukiContinuousUpperFactor t = 2 * Real.exp Real.eulerMascheroniConstant / t := by
      rw [suzukiContinuousUpperFactor,eq_div_iff ht.ne']
      rw [rosserSieveAmplitude_eq] at he
      linarith only [he]
    rw [rate0,hf,hc,Pure,ite_eq_left hu,add_zero,mul_one]
    exact mul_le_mul_of_nonneg_left (Price.log_ratio_upper hx h.order) (by positivity)
  · have hl : 3 ≤ t := le_of_not_ge hu
    have he := suzukiContinuousUpperFactor_eq_second_source_formula
      jr1965Section13HatSourceContract hl h.max_s
    have hv : 0 ≤ (t-3)/(t-1) := div_nonneg (sub_nonneg.mpr hl) (by linarith)
    have hp : 0 ≤ 4/(z*t) * (1+PricePoly ((t-3)/(t-1))) := by
      unfold PricePoly
      positivity
    have hb : densityLimit z * suzukiContinuousUpperFactor t ≤
        4/(z*t) * (1+PricePoly ((t-3)/(t-1))) := by
      rw [he,rosserSieveAmplitude_eq,← mul_assoc,hc]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Price.integral_upper hl h.max_s))
        (by positivity)
    rw [rate0,Pure,ite_eq_right hu]
    exact mul_le_mul hb (Price.log_ratio_upper hx h.order)
      (Real.log_nonneg ((one_le_div hx).mpr h.order)) hp

end ChenMass
