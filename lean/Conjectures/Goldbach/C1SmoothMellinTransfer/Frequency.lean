import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Space
import Conjectures.Goldbach.FixedEvenSquaredWindowFrequencyTail

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def amp (m : ℕ) (w : ℝ → ℝ) (x : ℝ) := (V m w x)^2
def speed (m : ℕ) (t : ℝ) := exp (-(1/2) * exp (3*|t|-(63/2)*m))

variable {m : ℕ} {w : ℝ → ℝ}

lemma Valid.ft_scale (h : Valid w) {k : ℝ → ℝ}
    (he : ∀ t, ft (liftC (kern m)) t = (k t:ℂ)) (t : ℝ) :
    ft (liftC (V m w)) t = (coeff m:ℂ) * ((k t:ℂ)*ft (liftC (input w)) t) := by
  rw [h.v_ft,he,mul_comm _ (k t:ℂ)]

lemma Valid.v_ft_int (h : Valid w) (hm : 4 ≤ m) :
    Integrable (ft (liftC (V m w))) := by
  obtain ⟨k,hk,he⟩ := kern_band hm
  have h1 : 0 < coeff m := coeff_pos (by omega)
  exact (h.fint.norm.const_mul (coeff m)).mono'
    (ft_cont (f:=liftC (V m w)) (h.v_int m).ofReal).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [h.ft_scale he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h1,abs_of_nonneg (hk.nn _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hk.bd _)) h1.le)

lemma Valid.freq (h : Valid w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, 4 ≤ m → ∀ t : ℝ, (21/2:ℝ)*m ≤ |t| →
      ‖ft (liftC (amp m w)) t‖ ≤ D * (m:ℝ)^2 * speed m t := by
  let f := liftC (input w)
  let B := massC f
  let A := 2*(1:ℝ)*B*massC (ft f)
  have hB : 0 ≤ B := massC_nn _
  have hA : 0 ≤ A := mul_nonneg (by positivity) (massC_nn _)
  refine ⟨cst^2*A/(2*π),by positivity,?_⟩
  intro m hm t ht
  obtain ⟨k,hk,he⟩ := kern_band hm
  have hp := Conjectures.Goldbach.FixedEvenSquaredWindowFrequencyTail (ft f) k m B 1 (1/2)
    h.fint hk.ct.measurable (by positivity) hB zero_le_one (by norm_num)
    (fun u => ft_norm f u) (fun u => by rw [abs_of_nonneg (hk.nn _)]; exact hk.bd _)
    (fun _ hv => hk.fast hv) t ht
  let v := liftC (V m w)
  have hv : Integrable v := (h.v_int _).ofReal
  have hc : Continuous v := Complex.continuous_ofReal.comp (h.v_smooth _).continuous
  have hi := ft_product hv hc (h.v_ft_int hm) hv hc t
  have hvv : (fun x => v x * v x) = liftC (amp m w) := by
    ext1 x; simp only [v,liftC,amp,sq,Complex.ofReal_mul]
  rw [hvv] at hi
  have hu : (2*π:ℝ) * ft (liftC (amp m w)) t =
      (coeff m:ℂ)^2 * ∫ u : ℝ, (k u:ℂ)*ft f u*((k (t-u):ℂ)*ft f (t-u)) := by
    rw [← hi,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [v,f]
    rw [h.ft_scale he,h.ft_scale he]
    ring
  have hh := congrArg norm hu
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π),sq_abs] at hh
  have hh' : (2*π)*‖ft (liftC (amp m w)) t‖ ≤ coeff m^2 * (A * speed m t) :=
    hh.le.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  refine hh'.trans_eq ?_
  rw [coeff_eq]
  field_simp
end SmoothCOne
