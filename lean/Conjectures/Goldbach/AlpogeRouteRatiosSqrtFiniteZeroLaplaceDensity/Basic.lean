import Mathlib
namespace ZeroLaplace
open Complex Set MeasureTheory
noncomputable section

def phase (y u : ℝ) := Complex.exp (-(((y*u:ℝ):ℂ)*I))
def wave (γ u : ℝ) := Complex.exp (((γ*u:ℝ):ℂ)*I)
def kernel (b y u : ℝ) := Complex.exp (-((b:ℂ)+(y:ℂ)*I)*(u:ℂ))
def density (b d u : ℝ) := (Real.exp (-b*u)-Real.exp (-d*u))/(1-Real.exp (-2*u))
def gap (η u : ℝ) := Real.exp (-η*u)-Real.exp (-(5/2)*u)

lemma phase_norm (y u : ℝ) : ‖phase y u‖ = 1 := by simp [phase,Complex.norm_exp]
lemma wave_norm (γ u : ℝ) : ‖wave γ u‖ = 1 := by simp [wave,Complex.norm_exp]
lemma kernel_intg {b : ℝ} (hb : 0<b) (y : ℝ) : IntegrableOn (kernel b y) (Ioi 0) :=
  integrableOn_exp_mul_complex_Ioi (by simpa using hb) _
lemma kernel_int {b : ℝ} (hb : 0<b) (y : ℝ) :
    (∫ u in Ioi (0:ℝ), kernel b y u) = ((b:ℂ)+(y:ℂ)*I)⁻¹ := by
  unfold kernel
  rw [integral_exp_mul_complex_Ioi (by simpa using hb)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div]
lemma real_int {b : ℝ} (hb : 0<b) :
    (∫ u in Ioi (0:ℝ), Real.exp (-b*u)) = 1/b := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
  simp
lemma phase_damp (b y u : ℝ) :
    phase y u * (Real.exp (-b*u):ℂ) = kernel b y u := by
  rw [phase, kernel, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma phase_wave (γ y u : ℝ) : phase y u * wave γ u = phase (y-γ) u := by
  unfold wave phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma density_le {b d u : ℝ} (hu : 0<u) (hbd : b≤d) (hmax : d-b≤5/2) :
    0 ≤ density b d u ∧ density b d u ≤ (5/4)*Real.exp (-b*u) := by
  let t := Real.exp (-u/2)
  have ht : 0<t := Real.exp_pos _
  have ht1 : t<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ht4 : t^4 = Real.exp (-2*u) := by dsimp only [t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have ht5 : t^5 = Real.exp (-(5/2)*u) := by dsimp only [t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hd : 0<1-Real.exp (-2*u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hnum : 0≤Real.exp (-b*u)-Real.exp (-d*u) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hbd) hu.le]))
  have hsmall : t^5 ≤ Real.exp (-(d-b)*u) := by
    rw [ht5]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmax) hu.le]
  have hpoly : 1-t^5 ≤ (5/4)*(1-t^4) := by
    have hp : 0≤ (1-t)^2*(4*t^3+3*t^2+2*t+1) := by positivity
    nlinarith only [hp]
  have hsplit : Real.exp (-d*u) = Real.exp (-b*u)*Real.exp (-(d-b)*u) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨div_nonneg hnum hd.le,(div_le_iff₀ hd).mpr ?_⟩
  change Real.exp (-b*u)-Real.exp (-d*u) ≤ _
  rw [hsplit,← ht4]
  calc
    _ = Real.exp (-b*u)*(1-Real.exp (-(d-b)*u)) := by ring
    _ ≤ Real.exp (-b*u)*((5/4)*(1-t^4)) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_left hsmall 1).trans hpoly) (Real.exp_nonneg _)
    _ = _ := by ring

lemma density_integrable {b d : ℝ} (hb : 0<b) (hbd : b≤d) (hd : d-b≤5/2) :
    IntegrableOn (density b d) (Ioi 0) := by
  have hm : Measurable (density b d) := by unfold density; fun_prop
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul (5/4:ℝ)).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  have h := density_le hu hbd hd
  simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

lemma density_int_norm {b d : ℝ} (hb : 1/2≤b) (hbd : b≤d) (hd : d-b≤5/2) :
    (∫ u in Ioi (0:ℝ), |density b d u|) ≤ 5/2 := by
  have hb0 : 0<b := by linarith
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), (5/4)*Real.exp (-b*u) := by
      apply setIntegral_mono_on (density_integrable hb0 hbd hd).abs
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb0) 0).const_mul _) measurableSet_Ioi
      intro u hu
      have h := density_le hu hbd hd
      simpa only [abs_of_nonneg h.1] using h.2
    _ = 5/4*(1/b) := by rw [integral_const_mul,real_int hb0]
    _ ≤ _ := by field_simp; linarith

end
end ZeroLaplace
