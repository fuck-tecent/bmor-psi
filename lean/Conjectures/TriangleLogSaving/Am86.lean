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
end Harm91
end
end

section
open MeasureTheory Real Metric Filter
open scoped ComplexConjugate
noncomputable section
namespace Harm91
def integrand (b t : ℝ) := 1+(b:ℂ)*E t
def val (b t : ℝ) : ℂ := (integrand b t / conj (integrand b t))^2
lemma contE : Continuous E := by unfold E;fun_prop
lemma norm_ratio (z : ℂ) : ‖(z / conj z)^2‖ ≤ 1 := by
  rw [norm_pow,norm_div,Complex.norm_conj]
  exact pow_le_one₀ (by positivity) (div_self_le_one _)
lemma val_int (b : ℝ) : IntegrableOn (val b) J := by
  have h : Measurable (val b) := by unfold val integrand E; fun_prop
  have h₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) J := continuous_const.integrableOn_Icc
  exact h₁.mono' h.aestronglyMeasurable (Eventually.of_forall fun t => norm_ratio (integrand b t))
lemma val_re (z : ℂ) (hz : z ≠ 0) : ((z / conj z)^2).re = Real.cos (4*Complex.arg z) := by
  have h : z/conj z = E (Complex.arg z)^2 := by
    have he : (‖z‖:ℂ)*E (Complex.arg z) = z := by
      rw [E,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
    have hconj := congrArg conj he
    rw [map_mul,Complex.conj_ofReal,E_conj] at hconj
    rw [div_eq_iff (by simpa using hz)]
    rw [← hconj]
    have hh := E_ne (Complex.arg z)
    calc
      z = (‖z‖:ℂ)*E (Complex.arg z) := he.symm
      _ = _ := by field_simp
  rw [h,←pow_mul,show 2*2=4 by rfl,E,←Complex.exp_nat_mul,←Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

def H (b z : ℂ) := (1 - 4*b^2 + 3*b^4 - (2*b-2*b^3)*b^2*z)/(1+b*z)^2
def L (b z : ℂ) := b^2*z^2+(2*b-2*b^3)*z
lemma split (b t : ℝ) (h : ‖(b:ℂ)‖ < 1) :
    val b t = conj (H b (E t)) + L b (E t) := by
  have hz : 1 + (b:ℂ)*E t ≠ 0 := no_zero 1 b (by simpa using h) (E_norm t).le
  have he := E_ne t
  apply (starRingEnd ℂ).injective
  rw [val,integrand,map_pow,map_div₀,starRingEnd_self_apply,map_add,map_add,starRingEnd_self_apply]
  unfold H L
  simp only [map_add,map_sub,map_one,map_mul,map_pow,Complex.conj_ofReal,E_conj,map_ofNat]
  field_simp [hz,he]
  ring
lemma inner (b : ℝ) (h : ‖(b:ℂ)‖ < 1) :
    av (val b) = 1-4*(b:ℂ)^2+3*(b:ℂ)^4 := by
  have hH : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (H b) z := by
    intro z hz
    have hn : 1 + (b:ℂ)*z ≠ 0 := no_zero 1 b (by simpa using h) hz
    unfold H
    fun_prop (disch:=positivity)
  have hL : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (L b) z := by
    intro z _;unfold L;fun_prop
  have hi : IntegrableOn (fun t => conj (H b (E t))) J := by
    apply Continuous.integrableOn_Icc
    apply Complex.continuous_conj.comp
    exact continuous_iff_continuousAt.mpr fun t => (hH _ (E_norm t).le).continuousAt.comp contE.continuousAt
  have hj : IntegrableOn (fun t => L b (E t)) J := by
    exact (continuous_iff_continuousAt.mpr fun t =>
      (hL _ (E_norm t).le).continuousAt.comp contE.continuousAt).integrableOn_Icc
  calc
    av (val b) = av (fun t => conj (H b (E t))) + av (fun t => L b (E t)) := by
      unfold av
      simp_rw [split b _ h]
      rw [integral_add hi hj,add_div]
    _ = _ := by
      rw [av_conj,av_mean (H b) hH,av_mean (L b) hL]
      simp [H,L,map_ofNat]
lemma outer (b : ℝ) (h : 1 < ‖(b:ℂ)‖) :
    av (val b) = 0 := by
  let f := fun z : ℂ => ((1+(b:ℂ)*z)*z/((b:ℂ)+z))^2
  have hf : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z := by
    intro z hz
    have hn : (b:ℂ)+z ≠ 0 := by simpa using no_zero b 1 (by simpa using h) hz
    unfold f
    fun_prop (disch:=positivity)
  have hex : val b = fun t => f (E t) := by
    funext t
    unfold val integrand f
    rw [map_add,map_one,map_mul,Complex.conj_ofReal,E_conj]
    congr 1
    rw [← mul_div_mul_right _ _ (E_ne t),add_mul,add_mul,one_mul,inv_mul_cancel_right₀ (E_ne t),add_comm (E t) (b:ℂ)]
  rw [hex,av_mean f hf]
  simp [f]
end Harm91
end
end

section
open MeasureTheory Real Metric Filter
noncomputable section
namespace Harm91
def radial (k x : ℝ) := k * Real.exp (-k*x) * (1-4*x+3*x^2)
def fun86 (k : ℝ) (p : ℝ × ℝ) := k * Real.exp (-k*p.1) *
  Real.cos (4*Complex.arg (1+(Real.sqrt p.1:ℂ)*E p.2)) / (2*π)
def box := Set.Ici (0:ℝ) ×ˢ J
lemma total_int {k : ℝ} (hk : 0 < k) : IntegrableOn (fun86 k) box := by
  have he : IntegrableOn (fun x : ℝ => Real.exp (-k*x)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0)
  have hc : IntegrableOn (fun _ : ℝ => k/(2*π)) J := continuous_const.integrableOn_Icc
  have ha : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-k*p.1)*(k/(2*π))) box := by
    have h := he.mul_prod hc
    rw [Measure.prod_restrict] at h
    exact h
  have hm : Measurable (fun86 k) := by
    unfold fun86 E
    fun_prop
  apply ha.mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  let t := 4*Complex.arg (1+(Real.sqrt p.1:ℂ)*E p.2)
  change ‖k * Real.exp (-k*p.1) * Real.cos t / (2*π)‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0<2*π),
    abs_of_pos (by positivity : 0<k*Real.exp (-k*p.1))]
  calc
    _ ≤ k * Real.exp (-k*p.1) * 1 / (2*π) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
        (by positivity)
    _ = _ := by ring
lemma radial_int {k : ℝ} (hk : 0 < k) :
    (∫ x in Set.Icc (0:ℝ) 1, radial k x) =
      1-4/k+6/k^2-(2/k+6/k^2)*Real.exp (-k) := by
  let P := fun x : ℝ => 1 - 4*x + 3*x^2 + (-4 + 6*x)/k + 6/k^2
  let F := fun x : ℝ => -(Real.exp (-k*x)*P x)
  have h : ∀ x, HasDerivAt F (radial k x) x := by
    intro x
    have hP : HasDerivAt P (0 - 4 + 3*(2*x) + (0+6)/k + 0) x := by
      unfold P
      convert (((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul 4)).add
        (((hasDerivAt_id' x).pow 2).const_mul 3)).add
          (((hasDerivAt_const x (-4:ℝ)).add ((hasDerivAt_id' x).const_mul 6)).div_const k)).add
           (hasDerivAt_const x (6/k^2))) using 1
      norm_num
    have hE := (((hasDerivAt_id' x).const_mul (-k)).exp.mul hP).neg
    convert hE using 1
    unfold radial P
    field_simp
    ring
  have hi : IntervalIntegrable (radial k) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold radial
    fun_prop
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) hi]
  simp only [F,P,mul_one,mul_zero,Real.exp_zero]
  ring
end Harm91
end
end

section
open MeasureTheory Real Metric Filter
open scoped ComplexConjugate
noncomputable section
namespace Harm91
lemma mean_cos {x : ℝ} (hx : 0 ≤ x) (hn : x ≠ 1) :
    (∫ t in J, Real.cos (4*Complex.arg (integrand (Real.sqrt x) t))) / (2*π) =
      if x < 1 then 1-4*x+3*x^2 else 0 := by
  let b := Real.sqrt x
  have hb : ‖(b:ℂ)‖ = b := by simp [b]
  have h₂ : b^2=x := Real.sq_sqrt hx
  have h₀ : 0 ≤ b := Real.sqrt_nonneg _
  have hne (t : ℝ) : integrand b t ≠ 0 := by
    intro h
    have h' : (1:ℂ) = -((b:ℂ)*E t) := eq_neg_of_add_eq_zero_left h
    have h'' := congrArg norm h'
    rw [norm_one,norm_neg,norm_mul,hb,E_norm,mul_one] at h''
    exact hn (by rw [← h₂,← h''];norm_num)
  have hv : av (val b) = ((if x<1 then 1-4*x+3*x^2 else 0:ℝ):ℂ) := by
    by_cases h : x < 1
    · rw [ite_eq_left h,inner b (by rw [hb];nlinarith),← h₂]
      push_cast
      ring
    · rw [ite_eq_right h,outer b (by rw [hb];nlinarith [lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)])]
      simp
  have eq (t : ℝ) : Real.cos (4*Complex.arg (integrand b t)) = (val b t).re :=
    (val_re _ (hne t)).symm
  change (∫ t in J, Real.cos (4*Complex.arg (integrand b t))) / (2*π) = _
  simp_rw [eq]
  have hi : (∫ t in J, (val b t).re) = (∫ t in J, val b t).re := integral_re (val_int b)
  rw [hi]
  have hm := congrArg Complex.re hv
  rw [av,show (2:ℂ)*π = ((2*π:ℝ):ℂ) by norm_cast,Complex.div_ofReal_re,Complex.ofReal_re] at hm
  exact hm

theorem value (k : ℝ) (hk : 0 < k) :
    IntegrableOn (fun86 k) box ∧ (∫ p in box, fun86 k p) =
      1-4/k+6/k^2-(2/k+6/k^2)*Real.exp (-k) := by
  refine ⟨total_int hk,?_⟩
  have hi : IntegrableOn (fun86 k) (Set.Ici (0:ℝ) ×ˢ J) (volume.prod volume) := total_int hk
  change (∫ p in Set.Ici (0:ℝ) ×ˢ J, fun86 k p ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi,←radial_int hk,show Set.Icc (0:ℝ) 1 = Set.Ici 0 ∩ Set.Iic 1 from rfl,
    ←setIntegral_indicator measurableSet_Iic]
  apply integral_congr_ae
  have hne : ∀ᵐ x : ℝ, x ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae hne] with x hx hn
  change (∫ t in J, k*Real.exp (-k*x)*Real.cos (4*Complex.arg (integrand (Real.sqrt x) t))/(2*π)) = _
  rw [integral_div,integral_const_mul,mul_div_assoc,mean_cos hx hn]
  by_cases h : x ≤ 1
  · rw [Set.indicator_of_mem (show x ∈ Set.Iic 1 from h),ite_eq_left (lt_of_le_of_ne h hn)]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ Set.Iic 1 from h),ite_eq_right (not_lt_of_ge (le_of_not_ge h)),mul_zero]
end Harm91
end
end

theorem Conjectures.TriangleLogSaving.Am86 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ k : ℝ, 0 < k →
 let f := fun p : ℝ × ℝ =>
   let z := 1 + (Real.sqrt p.1:ℂ)*e p.2
   k*Real.exp (-k*p.1)*Real.cos (4*Complex.arg z)/(2*Real.pi)
 let D := (Set.Ici (0:ℝ)) ×ˢ (Set.Icc (0:ℝ) (2*Real.pi))
 IntegrableOn f D ∧ (∫ p in D, f p) =
  1-4/k+6/k^2-(2/k+6/k^2)*Real.exp (-k)
) := by
  exact Harm91.value
