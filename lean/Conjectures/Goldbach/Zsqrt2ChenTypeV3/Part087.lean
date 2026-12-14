import Conjectures.Goldbach.Zsqrt2ChenTypeV3.ColemanProfile
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part085

section
namespace RootTwoDot.HinzColemanCertifiedMargin
open HinzColemanDirectCertificate HinzColemanMertensScalar HinzMitsuiMertens
open HinzMitsuiUnweightedSector HinzSwitch HinzVaughan HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators

set_option maxHeartbeats 600000 in
noncomputable def scoreMargin : ℝ := (lowerAtFive:ℝ)-(edgeUpper:ℝ)/2

set_option maxHeartbeats 600000 in
theorem scoreMargin_pos : 0<scoreMargin := by
  have hm : (107/100:ℝ)<10*(14/25)*scoreMargin := by
    have h : ((107/100:ℚ):ℝ)<((10*(14/25)*(lowerAtFive-edgeUpper/2):ℚ):ℝ) :=
      Rat.cast_lt.mpr direct_scalar_margin
    simpa [scoreMargin,Rat.cast_div,Rat.cast_mul,Rat.cast_sub] using h
  nlinarith

set_option maxHeartbeats 600000 in
theorem exact_density_certified_margin {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ x≥X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
      (105/100:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) ≤
        scoreMargin*directSieveDensity ξ (x^(1/10:ℝ)) := by
  obtain ⟨X,hX,hV⟩ := direct_density_power_uniform ht hn hr
    (by norm_num : (0:ℝ)<1/10) (by norm_num : (0:ℝ)<1/100)
  have hκ := switch_idealDensity_pos hn hr
  have hM := scoreMargin_pos
  have hm : (107/100:ℝ)<10*(14/25)*scoreMargin := by
    have h : ((107/100:ℚ):ℝ)<((10*(14/25)*(lowerAtFive-edgeUpper/2):ℚ):ℝ) :=
      Rat.cast_lt.mpr direct_scalar_margin
    simpa [scoreMargin,Rat.cast_div,Rat.cast_mul,Rat.cast_sub] using h
  have hE := euler_factor_lower
  have hcoef : (105/100:ℝ)≤(99/100)*10*scoreMargin*Real.exp (-Real.eulerMascheroniConstant) := by
    have he := mul_le_mul_of_nonneg_left hE.le (by positivity : 0≤(99/100:ℝ)*10*scoreMargin)
    nlinarith only [hm,he]
  refine ⟨X,hX,?_⟩
  intro x hx ξ hξ hN
  have hx1 := hX.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hLog := Real.log_pos hx1
  have hS := paperSwitchSingularFactor_pos ξ
  have ha := hV x hx ξ hξ hN
  rw [Real.log_rpow hx0] at ha
  have hV' :
      (99/100:ℝ)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
        paperSwitchSingularFactor ξ/((1/10)*Real.log x) ≤ directSieveDensity ξ (x^(1/10:ℝ)) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ha])
  calc
    _ ≤ ((99/100)*10*scoreMargin*Real.exp (-Real.eulerMascheroniConstant))*
          paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hS.le) (by positivity)
    _ = scoreMargin*((99/100)*(Real.exp (-Real.eulerMascheroniConstant)/idealDensity r s)*
          paperSwitchSingularFactor ξ/((1/10)*Real.log x)) := by
      field_simp [hκ.ne',hLog.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hV' hM.le

end RootTwoDot.HinzColemanCertifiedMargin

end
