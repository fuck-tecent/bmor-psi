import Conjectures.Goldbach.Anon16Fermat5p19.MixedEuclid

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped nonZeroDivisors Classical ComplexConjugate
variable {K : Type*} [Field K] [NumberField K]

def diag (t : InfinitePlace K → ℝ) : mixedSpace K →ₗ[ℝ] mixedSpace K :=
  LinearMap.prodMap
    (LinearMap.pi fun i : RV K => ((t i.val) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj i))
    (LinearMap.pi fun i : CV K => ((t i.val) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).comp (LinearMap.proj i))

theorem diag_real (t : InfinitePlace K → ℝ) (x : mixedSpace K) (w : RV K) :
    (diag t x).1 w = t w.val * x.1 w := rfl

theorem diag_complex (t : InfinitePlace K → ℝ) (x : mixedSpace K) (w : CV K) :
    (diag t x).2 w = (t w.val : ℂ) * x.2 w :=
  Complex.real_smul

theorem diag_det (t : InfinitePlace K → ℝ) :
    LinearMap.det (diag t) = ∏ v, t v ^ v.mult := by
  rw [diag, LinearMap.det_prodMap, LinearMap.det_pi,LinearMap.det_pi,
    prod_eq_prod_mul_prod (fun v : InfinitePlace K => t v ^ v.mult)]
  simp only [LinearMap.det_smul,LinearMap.det_id,mul_one,Complex.finrank_real_complex,
    Module.finrank_self,mult_isReal,mult_isComplex]

theorem diag_pos {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) :
    0 < LinearMap.det (diag t) := by
  rw [diag_det]
  exact Finset.prod_pos (fun v _ => pow_pos (ht v) _)

theorem diag_dot {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) (x y : mixedSpace K) :
    dot (diag t x) (diag t⁻¹ y) = dot x y := by
  unfold dot
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_real,diag_real,Pi.inv_apply,mul_mul_mul_comm,mul_inv_cancel₀ (ht _).ne',one_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_complex,diag_complex,Pi.inv_apply,map_mul,Complex.conj_ofReal,
      Complex.ofReal_inv,mul_mul_mul_comm,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
       (ht _).ne'),one_mul]

def tilted {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) :
    mixedSpace K ≃L[ℝ] Eucl K :=
  (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr
    (diag_pos ht).ne')).toContinuousLinearEquiv.trans (embedEucl K)

theorem tilted_apply {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) (x : mixedSpace K) :
    tilted ht x = embedEucl K (diag t x) := by
  apply congrArg (embedEucl K)
  exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr (diag_pos ht).ne') x

theorem tilted_dual {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v)
    (x y : mixedSpace K) :
    inner ℝ (tilted ht x) (tilted (t:=t⁻¹) (fun v => inv_pos.mpr (ht v)) y) = dot x y := by
  rw [tilted_apply,tilted_apply,embedEucl_inner,diag_dot ht]

theorem tilted_vol {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) :
    Measure.map (tilted ht) volume =
      ENNReal.ofReal (∏ v, t v ^ v.mult)⁻¹ • volume := by
  rw [show ⇑(tilted ht) = (embedEucl K) ∘ (diag t) from funext (tilted_apply ht)]
  have hm := (embedEucl K).continuous.measurable
  rw [← Measure.map_map hm ((diag t).continuous_of_finiteDimensional.measurable),
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (diag_pos ht).ne',
    Measure.map_smul _ hm.aemeasurable, embedEucl_preserving.map_eq,
    abs_of_pos (inv_pos.mpr (diag_pos ht)),diag_det]
end
end Fermat519.Mixed
