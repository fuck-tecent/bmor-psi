import Conjectures.Tfc.Tf039.CriticalProfileFarCompactness

noncomputable section
namespace TF45
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero
variable {N : ℕ}

private lemma side {γ b r z a t : ℝ} (hg : 0 < γ) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (h : z ≤ 2*(1+r)) :
    2*b*z^(γ/2)*|a*t| ≤ (2:ℝ)^(γ/2)*((1+r)^γ*a^2 + b^2*t^2) := by
  by_cases hb : 0 ≤ b
  · have he := Real.rpow_le_rpow hz h (half_pos hg).le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at he
    have hv := sq_nonneg ((1+r)^(γ/2)*|a|-b*|t|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,← Real.rpow_mul_natCast (by positivity),
      Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hv
    rw [abs_mul]
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*b*(|a| *|t|) by positivity)
    have hv' := mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (γ/2)) hv
    linarith only [he',hv']
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (abs_nonneg _)) (by positivity)

set_option maxHeartbeats 800000 in
lemma corrBound {γ b : ℝ} (hg : 0<γ) (h : Profile N) (hf : MemLp h 2 volume)
    (hm : massL2 h=1) (hi : Integrable (fun x=>(1+‖x‖)^γ*h x^2) volume)
    (hb : 0 < b) (z : Space N) :
    b*‖z‖^(γ/2)*|correlation h z| ≤ (2:ℝ)^(γ/2)*((∫ x,(1+‖x‖)^γ*h x^2) + b^2) := by
  let g (x : Space N) := (1+‖x‖)^γ*h x^2 + b^2*h x^2
  have hs : Integrable (fun x=>h x^2) volume := hf.integrable_sq
  have ig : Integrable g volume := hi.add (hs.const_mul (b^2))
  have iz : Integrable (fun x=>g (x-z)) volume := (integrable_translate_iff (u:=g) z).mpr ig
  have eg : (∫ x, g x) = (∫ x,(1+‖x‖)^γ*h x^2) + b^2 := by
    simp only [massL2,sq_abs,lebesgue] at hm
    unfold g
    rw [integral_add hi (hs.const_mul (b^2)),integral_const_mul,hm,mul_one]
  have em (x : Space N) : 2*b*‖z‖^(γ/2)*|h x*h (x-z)| ≤
      (2:ℝ)^(γ/2)*(g x + g (x-z)) := by
    have hn : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by simpa using norm_sub_le x (x-z)
    rcases le_total ‖x-z‖ ‖x‖ with hle|hle
    · apply (side (b:=b) (a:=h x) (t:=h (x-z)) hg (norm_nonneg x) (norm_nonneg z) (by linarith)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold g
      linarith only [show 0 ≤ b^2*h x^2 by positivity,
        show 0 ≤ (1+‖x-z‖)^γ*h (x-z)^2 by positivity]
    · rw [mul_comm (h x)]
      apply (side (b:=b) (a:=h (x-z)) (t:=h x) hg (norm_nonneg (x-z)) (norm_nonneg z) (by linarith)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold g
      linarith only [show 0 ≤ b^2*h (x-z)^2 by positivity,
        show 0 ≤ (1+‖x‖)^γ*h x^2 by positivity]
  have hc : Integrable (fun x => h x*h (x-z)) volume := correlation_integrable hf z
  have he := integral_mono (hc.abs.const_mul (2*b*‖z‖^(γ/2))) ((ig.add iz).const_mul ((2:ℝ)^(γ/2))) em
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_add ig iz,integral_sub_right_eq_self,eg] at he
  have he' := mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs
    (f:=fun x => h x*h (x-z)) (μ:=volume)) (show 0 ≤ 2*b*‖z‖^(γ/2) by positivity)
  unfold correlation lebesgue
  exact le_of_mul_le_mul_left (by rw [← mul_assoc,← mul_assoc]; refine (he'.trans he).trans_eq ?_; ring) (by norm_num : (0:ℝ) < 2)
end TF45
