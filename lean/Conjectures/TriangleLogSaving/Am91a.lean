import Mathlib

section
open MeasureTheory Real Metric Filter
open scoped ComplexConjugate
noncomputable section
namespace Harm91
def E (t : ℝ) := Complex.exp (Complex.I*t)
def J := Set.Icc (0:ℝ) (2*π)
def av (f : ℝ → ℂ) := (∫ t in J, f t)/(2*π:ℂ)
lemma E_norm (t : ℝ) : ‖E t‖ = 1 := by simp [E,Complex.norm_exp]
lemma E_ne (t : ℝ) : E t ≠ 0 := Complex.exp_ne_zero _
lemma E_mul (t : ℝ) : E t * conj (E t) = 1 := by
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,E_norm]
lemma E_neg (t : ℝ) : E (-t) = (E t)⁻¹ := by simp [E,Complex.exp_neg]
lemma E_conj (t : ℝ) : conj (E t) = (E t)⁻¹ := eq_inv_of_mul_eq_one_right (E_mul t)
lemma av_conj (f : ℝ → ℂ) : av (fun t => conj (f t)) = conj (av f) := by
  simp [av,integral_conj,map_ofNat]
lemma av_const (c : ℂ) : av (fun _ => c) = c := by
  rw [av,J,setIntegral_const,Real.volume_real_Icc_of_le (by positivity)]
  simp only [sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma av_mean (f : ℂ → ℂ) (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z) :
    av (fun t => f (E t)) = f 0 := by
  have h : DiffContOnCl ℂ f (ball 0 |(1:ℝ)|) := by
    constructor
    · intro z hz
      simp only [mem_ball,dist_zero_right,abs_one] at hz
      exact (hf z hz.le).differentiableWithinAt
    · rw [abs_one,closure_ball _ one_ne_zero]
      intro z hz
      simp only [mem_closedBall,dist_zero_right] at hz
      exact (hf z hz).continuousAt.continuousWithinAt
  have hc := h.circleAverage
  rw [circleAverage_def,intervalIntegral.integral_of_le (by positivity),
    ←integral_Icc_eq_integral_Ioc,Complex.real_smul] at hc
  have he : circleMap 0 1 = E := by funext t;rw [circleMap_zero,E,mul_comm (t:ℂ)];simp
  rw [he,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat] at hc
  rw [av,J,div_eq_inv_mul]
  exact hc

lemma no_zero (a b : ℂ) (h : ‖b‖ < ‖a‖) {z : ℂ} (hz : ‖z‖ ≤ 1) : a + b*z ≠ 0 := by
  intro hx
  have hnorm : ‖a‖ = ‖b‖*‖z‖ := by rw [eq_neg_of_add_eq_zero_left hx,norm_neg,norm_mul]
  nlinarith [norm_nonneg b]
lemma av_frac (a b c d : ℂ) (h : ‖d‖ < ‖c‖) :
    av (fun t => (a+b*E t)/(c+d*E t)) = a/c := by
  let f := fun z : ℂ => (a+b*z)/(c+d*z)
  have hf : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z := by
    intro z hz
    have h₁ : DifferentiableAt ℂ (fun w : ℂ => a+b*w) z := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun w : ℂ => c+d*w) z := by fun_prop
    exact h₁.div h₂ (no_zero c d h hz)
  simpa [f] using av_mean f hf

lemma ae_nz (A : ℂ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ t : ℝ, A + b * E t ≠ 0 := by
  by_cases h : ∃ t, A + b * E t = 0
  · obtain ⟨t,ht⟩ := h
    rw [ae_iff]
    apply Set.Countable.measure_zero
    refine (Set.countable_range (fun n : ℤ => t+(n:ℝ)*(2*π))).mono ?_
    intro s hs
    change ¬ (A + b * E s ≠ 0) at hs
    have he : E s = E t := mul_left_cancel₀ (show (b:ℂ)≠0 by exact_mod_cast hb.ne')
      (add_left_cancel ((not_not.mp hs).trans ht.symm))
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    exact ⟨n,by simpa using (congrArg Complex.im hn).symm⟩
  exact Eventually.of_forall (not_exists.mp h)
end Harm91
end
end

section
open MeasureTheory Real Metric Filter
open scoped ComplexConjugate
noncomputable section
namespace Harm91
def W (A : ℂ) (b t : ℝ) := (A+(b:ℂ)*E t) / star (A+(b:ℂ)*E t) * E (-t)
lemma W_left (A : ℂ) (b t : ℝ) :
    W A b t = (A+(b:ℂ)*E t) / ((b:ℂ) + conj A* E t) := by
  have h := E_ne t
  rw [W,E_neg,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,E_conj]
  rw [← div_eq_mul_inv,←div_mul_eq_div_div,add_mul,inv_mul_cancel_right₀ h,add_comm (conj A*E t)]
lemma W_right (A : ℂ) (b t : ℝ) :
    W A b t = conj (((b:ℂ) + conj A*E t) / (A + (b:ℂ)* E t)) := by
  have h := E_ne t
  rw [W_left,map_div₀,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,E_conj,
    map_add,map_mul,Complex.conj_ofReal,E_conj]
  conv_rhs => rw [← mul_div_mul_right _ _ h,add_mul,add_mul,inv_mul_cancel_right₀ h,inv_mul_cancel_right₀ h]
  ring_nf

lemma W_int (A : ℂ) (b : ℝ) : IntegrableOn (W A b) J := by
  have h : Measurable (W A b) := by unfold W E; fun_prop
  have h₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) J := by
    exact continuous_const.integrableOn_Icc
  refine h₁.mono' h.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [W,norm_mul,norm_div,norm_star,E_norm,mul_one]
  exact div_self_le_one _

theorem main (A : ℂ) (b : ℝ) (hb : 0 < b) :
    IntegrableOn (W A b) J ∧ av (W A b) = if ‖A‖ ≤ b then A/(b:ℂ) else (b:ℂ)/star A := by
  refine ⟨W_int A b,?_⟩
  rcases lt_trichotomy ‖A‖ b with h|h|h
  · rw [ite_eq_left h.le]
    have hh : ‖conj A‖ < ‖(b:ℂ)‖ := by simpa [abs_of_pos hb] using h
    rw [show W A b = _ from funext (W_left A b)]
    exact av_frac A b b (conj A) hh
  · rw [ite_eq_left h.le,← av_const (A/(b:ℂ))]
    unfold av
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_nz A hb)] with t ht
    have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hn : (b:ℂ)+conj A*E t ≠ 0 := by
      have h' : conj (A+(b:ℂ)*E t) * E t ≠ 0 :=
        mul_ne_zero (by intro hh;apply ht;simpa only [starRingEnd_self_apply,map_zero] using congrArg conj hh) (E_ne t)
      simpa only [map_add,map_mul,Complex.conj_ofReal,E_conj,add_mul,inv_mul_cancel_right₀ (E_ne t),add_comm] using h'
    have ha : A*conj A = (b:ℂ)^2 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,Complex.ofReal_pow]
    rw [W_left,div_eq_div_iff hn hb']
    linear_combination -E t * ha
  · rw [ite_eq_right h.not_ge]
    have hh : ‖(b:ℂ)‖ < ‖A‖ := by simpa [abs_of_pos hb] using h
    rw [show W A b = _ from funext (W_right A b),av_conj,av_frac _ _ _ _ hh,map_div₀,Complex.conj_ofReal]
    rfl
end Harm91
end
end

theorem Conjectures.TriangleLogSaving.Am91a : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ (A : ℂ) (b : ℝ), 0 < b →
 let F := fun t => A+(b:ℂ)*e t
 let G := fun t => F t / star (F t) * e (-t)
 IntegrableOn G (Set.Icc 0 (2*Real.pi)) ∧
 (∫ t in Set.Icc (0:ℝ) (2*Real.pi), G t)/(2*Real.pi:ℂ) =
   if ‖A‖ ≤ b then A/(b:ℂ) else (b:ℂ)/star A
) := by
  exact Harm91.main
