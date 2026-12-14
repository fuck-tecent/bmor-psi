import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Fourier

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


lemma sinc_int {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ u in Set.Ioc (-a) a, ph (x*u)) = ((↑(2*a):ℂ)*(sinc (a*x):ℂ)) := by
  by_cases hx : x = 0
  · subst x
    rw [show (fun u : ℝ => ph (0*u)) = fun _ => 1 by ext1; simp [ph]]
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),Complex.real_smul]
    simp [two_mul]
  have h : ∀ u : ℝ, ph (x*u) = Complex.exp (-(x:ℂ)*Complex.I*u) := by
    intro u
    unfold ph
    push_cast
    congr 1
    ring
  simp_rw [h]
  rw [← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    integral_exp_mul_complex (mul_ne_zero (neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr hx)) Complex.I_ne_zero),sinc_of_ne_zero (mul_ne_zero ha.ne' hx)]
  push_cast
  rw [Complex.sin]
  rw [show -(x:ℂ)*Complex.I*a = -((a:ℂ)*x)*Complex.I by ring,
    show -(x:ℂ)*Complex.I*(-a:ℂ) = (a:ℂ)*x*Complex.I by ring]
  have hx' := Complex.ofReal_ne_zero.mpr hx
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

def avg (a : ℝ) (k : ℝ → ℝ) (t : ℝ) := (∫ u in Set.Ioc (-a) a, k (t+u)) / (2*a)

def smear (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x * sinc (a*x)

lemma smear_int (a : ℝ) {f : ℝ → ℝ} (hf : Integrable f) : Integrable (smear a f) := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (continuous_sinc.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable)
  filter_upwards with x
  change ‖f x * sinc (a*x)‖ ≤ ‖f x‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs];exact abs_sinc_le_one _)

lemma smear_cont (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (smear a f) :=
  hf.mul (continuous_sinc.comp (continuous_const.mul continuous_id))

lemma smear_ft {a : ℝ} (ha : 0 < a) {f k : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous f) (he : ∀ t, ft (liftC f) t = (k t:ℂ)) (t : ℝ) :
    ft (liftC (smear a f)) t = avg a k t := by
  let W := Set.Ioc (-a) a
  let H := fun (u x : ℝ) => liftC f x * ph (x*(t+u))
  have hH : Integrable (Function.uncurry H) ((volume.restrict W).prod volume) := by
    have hm : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict W) :=
      integrableOn_const (by simp [W])
    refine (hm.mul_prod hf.norm).mono' ?_ ?_
    · have hs := ph_cont
      exact (show Continuous (Function.uncurry H) by unfold H Function.uncurry liftC;fun_prop).aestronglyMeasurable
    filter_upwards with v
    simp only [H,Function.uncurry,liftC,norm_mul,ph_norm,Complex.norm_real,mul_one,one_mul,le_refl]
  have hi : (∫ u in W, (k (t+u):ℂ)) = (2*(a:ℂ)) * ft (liftC (smear a f)) t := by
    calc
      _ = ∫ u in W, ∫ x, H u x :=
        integral_congr_ae (Eventually.of_forall fun u => (he (t+u)).symm)
      _ = ∫ x, ∫ u in W, H u x := integral_integral_swap hH
      _ = _ := by
        rw [ft,← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [H,mul_add,ph_add,← mul_assoc,integral_const_mul,W,sinc_int ha,liftC,smear]
        push_cast
        ring
  rw [avg,Complex.ofReal_div]
  have ho : (∫ u in W, (k (t+u):ℂ)) = (↑(∫ u in W, k (t+u)):ℂ) := integral_ofReal
  change _ = (↑(∫ u in W, k (t+u)):ℂ) / _
  rw [← ho,hi]
  push_cast
  exact (mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne'))).symm
end SmoothCOne
