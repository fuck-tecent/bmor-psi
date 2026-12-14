import Mathlib

open Finset Filter Topology MeasureTheory Real
open scoped FourierTransform ComplexConjugate
open scoped Classical
noncomputable section
namespace SmoothCOne


/-- We use angular frequency with the negative Fourier sign. -/
def ph (s : ℝ) := Complex.exp (-(s:ℂ)*Complex.I)

def liftC (f : ℝ → ℝ) (x : ℝ) : ℂ := f x
def ft (f : ℝ → ℂ) (u : ℝ) := ∫ x : ℝ, f x * ph (x*u)

lemma ph_norm (t : ℝ) : ‖ph t‖ = 1 := by
  rw [ph,Complex.norm_exp];simp
lemma ph_add (s t : ℝ) : ph (s+t) = ph s * ph t := by
  simp only [ph,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]
lemma ph_neg (s : ℝ) : ph (-s) = conj (ph s) := by
  simp [ph,← Complex.exp_conj]
lemma ph_cont : Continuous ph := by unfold ph;fun_prop

lemma ft_eq (f : ℝ → ℂ) (u : ℝ) : ft f u = 𝓕 f (u/(2*π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,ft]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul,mul_comm,ph,show -2 * π * t * (u/(2*π)) = -(t*u) by
    field_simp, Complex.ofReal_neg]

lemma ft_norm (f : ℝ → ℂ) (u : ℝ) : ‖ft f u‖ ≤ ∫ t : ℝ, ‖f t‖ := by
  rw [ft_eq]
  exact Real.norm_fourier_le_integral_norm _ _

lemma ft_int {f : ℝ → ℂ} (hf : Integrable f) (u : ℝ) :
    Integrable (fun t : ℝ => f t * ph (t*u)) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul
    (ph_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,ph_norm,mul_one]

lemma inv {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hi : Integrable (ft f)) (x : ℝ) :
    ft (ft f) (-x) = (2*π:ℝ) * f x := by
  have hp : 0 < 2*π := by positivity
  have he (t : ℝ) : ft f (2*π*t) = 𝓕 f t := by
    rw [ft_eq,mul_div_cancel_left₀ _ hp.ne']
  have hi' : Integrable (𝓕 f) := by simpa only [he] using hi.comp_mul_left' hp.ne'
  have hx := hf.fourierInv_fourier_eq hi' (hc.continuousAt (x:=x))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hx
  let F := fun v : ℝ => 𝓕 f v * Complex.exp ((↑(-2 * π * v * -x : ℝ):ℂ) * Complex.I)
  have hF : (∫ v, F v) = f x := by simpa only [F,smul_eq_mul,mul_comm] using hx
  calc
    ft (ft f) (-x) = ∫ t : ℝ, F (t/(2*π)) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [F]
      rw [ft_eq,ph,show -2*π*(t/(2*π))*(-x) = -(t*(-x)) by field_simp,
        Complex.ofReal_neg]
    _ = _ := by
      rw [Measure.integral_comp_div,abs_of_pos hp,hF,Complex.real_smul]

lemma ft_of_even (f : ℝ → ℝ) (he : ∀ x, f (-x) = f x) (u : ℝ) :
    (↑(ft (liftC f) u).re:ℂ) = ft (liftC f) u := by
  have ht : conj (ft (liftC f) u) = ft (liftC f) u := by
    unfold ft
    rw [← integral_conj]
    refine (integral_congr_ae ?_).trans (integral_neg_eq_self _ volume)
    filter_upwards with x
    simp only [liftC,he,map_mul,Complex.conj_ofReal,neg_mul,ph_neg]
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im ht
    simp only [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

lemma ft_const (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    ft (fun x => c*f x) t = c * ft f t := by
  simp only [ft,mul_assoc,integral_const_mul]

lemma ft_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (ft f) := by
  unfold ft
  refine continuous_of_dominated (fun u => (ft_int hf u).aestronglyMeasurable) ?_ hf.norm ?_
  · intro u
    filter_upwards with x
    rw [norm_mul,ph_norm,mul_one]
  · filter_upwards with t
    exact continuous_const.mul (ph_cont.comp (continuous_const.mul continuous_id))

lemma ft_product {f g : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hi : Integrable (ft f)) (hg : Integrable g) (hd : Continuous g) (t : ℝ) :
    (∫ u : ℝ, ft f u * ft g (t-u)) = (2*π:ℝ) * ft (fun x => f x * g x) t := by
  let G := fun u x : ℝ => ft f u * (g x * ph (x*(t-u)))
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (hi.norm.mul_prod hg.norm).mono'
    · have hf' := ft_cont hf
      have hs := ph_cont
      exact (show Continuous (Function.uncurry G) by unfold G Function.uncurry; fun_prop).aestronglyMeasurable
    filter_upwards with z
    simp only [G,Function.uncurry,norm_mul,ph_norm,mul_one,le_refl]
  calc
    _ = ∫ u : ℝ, ∫ x : ℝ, G u x := by simp only [G,ft,integral_const_mul]
    _ = ∫ x : ℝ, ∫ u : ℝ, G u x := integral_integral_swap hG
    _ = _ := by
      unfold ft
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have he (u : ℝ) : G u x = ft f u * ph (u*(-x)) * (g x*ph (x*t)) := by
        unfold G
        rw [show x*(t-u) = u*(-x) + x*t by ring,ph_add]
        ring
      simp only [he,integral_mul_const]
      change ft (ft f) (-x) * _ = _
      rw [inv hf hc hi]
      ring

end SmoothCOne
