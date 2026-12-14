import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Fourier
import Conjectures.Goldbach.GmSmoothedExplicitFormula

open Finset Filter Topology MeasureTheory Real GoldbachR581
open scoped ContDiff
open scoped Classical
noncomputable section
namespace SmoothCOne


def conv (v k : ℝ → ℝ) (y : ℝ) := ∫ s, v s * k (y-s)

lemma conv_smooth {v k : ℝ → ℝ} (hv : HasCompactSupport v) (hc : ContDiff ℝ ∞ v)
    (hk : Integrable k) : ContDiff ℝ ∞ (conv v k) :=
  hv.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hc hk.locallyIntegrable

lemma conv_int {v k : ℝ → ℝ} (hv : Integrable v) (hk : Integrable k) :
    Integrable (conv v k) :=
  hv.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk

lemma ft_conv {v k : ℝ → ℝ} (hv : Integrable v) (hc : Continuous v)
    (hk : Integrable k) (hd : Continuous k) (u : ℝ) :
    ft (liftC (conv v k)) u = ft (liftC v) u * ft (liftC k) u := by
  let F := fun y s : ℝ => ((v s * k (y-s):ℝ):ℂ) * ph (y*u)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (hv.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk).norm.mono'
    · have hh := ph_cont
      exact (show Continuous (Function.uncurry F) by unfold F Function.uncurry;fun_prop).aestronglyMeasurable
    filter_upwards with z
    dsimp only [Function.uncurry,F]
    rw [norm_mul,ph_norm,mul_one,Complex.norm_real]
    exact le_rfl
  calc
    _ = ∫ y : ℝ, ∫ s : ℝ, F y s := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h : (∫ s : ℝ, ((v s * k (y-s):ℝ):ℂ)) = ((conv v k y):ℂ) := integral_ofReal
      dsimp only [F,liftC]
      rw [integral_mul_const,h]
    _ = ∫ s : ℝ, ∫ y : ℝ, F y s := integral_integral_swap hF
    _ = _ := by
      rw [ft,← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have h (y : ℝ) : F y s =
          liftC v s * ph (s*u) * (liftC k (y-s)*ph ((y-s)*u)) := by
        unfold F liftC
        rw [show y*u = s*u+(y-s)*u by ring,ph_add,Complex.ofReal_mul]
        ring
      simp only [h,integral_const_mul]
      rw [integral_sub_right_eq_self (fun y => liftC k y * ph (y*u)) s]
      rfl

lemma ft_vertical (v : ℝ → ℝ) (t : ℝ) :
    ft (liftC v) t = laplaceTransform v (verticalPoint 0 (-t)) := by
  apply integral_congr_ae
  filter_upwards with y
  simp only [liftC,ph,verticalPoint,Complex.ofReal_zero,zero_add,Complex.ofReal_neg,Complex.ofReal_mul]
  ring_nf

lemma ft_int_smooth {v : ℝ → ℝ} (hc : ContDiff ℝ ∞ v) (hv : HasCompactSupport v) :
    Integrable (ft (liftC v)) := by
  have hi := (integrable_laplace_vertical hc hv 0).comp_neg
  simpa only [show ft (liftC v) = fun t => laplaceTransform v (verticalPoint 0 (-t))
    from funext (ft_vertical v)] using hi

lemma ft_cubic {v : ℝ → ℝ} (hc : ContDiff ℝ ∞ v) (hv : HasCompactSupport v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, |t|^3 * ‖ft (liftC v) t‖ ≤ C := by
  obtain ⟨C,h⟩ := laplace_vertical_decay hc hv 0 3
  refine ⟨|C|+1,by positivity,fun t => ?_⟩
  rw [ft_vertical]
  simpa only [abs_neg] using (h (-t)).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
end SmoothCOne
