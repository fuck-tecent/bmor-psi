import Conjectures.Tfc.Tf052.Prior45Hessian

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042

noncomputable section
namespace TF45
variable {N : ℕ} {m : ℝ} {f h : Profile N}

def lam (N : ℕ) (m : ℝ) := m/((N:ℝ)*(2-m))
def jac (m : ℝ) (f : Profile N) (x : TfcTf000.Space N) :=
  criticalForm f-lam N m+lam N m*(m-1)*f x^(m-2)

theorem jacInt (hh : MemLp h 2 volume)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    Integrable (fun x => jac m f x*h x^2) volume := by
  apply ((hh.integrable_sq.const_mul (criticalForm f-lam N m)).add
    (hi.const_mul (lam N m*(m-1)))).congr
  filter_upwards with x
  simp only [Pi.add_apply,jac,add_mul,mul_assoc]

theorem jacExpand (hh : MemLp h 2 volume)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) :
    (∫ x, jac m f x*h x^2) = (criticalForm f-lam N m)*massL2 h +
      lam N m*(m-1)*(∫ x, f x^(m-2)*h x^2) := by
  have h2 : massL2 h = ∫ x, h x^2 := by simp only [massL2,sq_abs,lebesgue]
  rw [h2,← integral_const_mul,← integral_const_mul,← integral_add
    (hh.integrable_sq.const_mul _) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [jac,add_mul,mul_assoc]

theorem ofJacInt (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hh : MemLp h 2 volume) (hi : Integrable (fun x => jac m f x*h x^2) volume) :
    Integrable (fun x => f x^(m-2)*h x^2) volume := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hm0 := zero_lt_one.trans hm
  have hc : 0 < lam N m*(m-1) := mul_pos (div_pos hm0
    (mul_pos hn0 (sub_pos.mpr hu))) (sub_pos.mpr hm)
  apply ((hi.sub (hh.integrable_sq.const_mul (criticalForm f-lam N m))).div_const
    (lam N m*(m-1))).congr
  filter_upwards with x
  simp only [jac,Pi.sub_apply]
  rw [div_eq_iff hc.ne']
  ring

theorem jacDomain (hm : 1 < m) (hu : m < 2) (hf : Domain m f)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hh : MemLp h 2 volume) (hh' : FiniteNearForm h)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) : Domain m h := by
  have hm0 := zero_lt_one.trans hm
  refine ⟨?_,hh,hh'⟩
  apply (integrable_norm_rpow_iff hh.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hm0).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hm0.le]
  have hf' : Integrable (fun x => |f x|^m) volume := finite_power_integrable hm0 hf.lm
  apply (hf'.add hi).mono' (hh.aemeasurable.norm.pow_const m).aestronglyMeasurable
  filter_upwards [hp] with x hx
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) m),
    abs_of_pos hx]
  rcases le_or_gt |h x| (f x) with hle|hlt
  · exact (rpow_le_rpow (abs_nonneg _) hle hm0.le).trans
      (le_add_of_nonneg_right (by positivity))
  have hy := hx.trans hlt
  apply le_add_of_nonneg_of_le (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hx hlt.le (sub_nonpos.mpr hu.le)) (sq_nonneg _))
  rw [rpow_sub hy,rpow_two,sq_abs]
  exact le_of_eq (div_mul_cancel₀ _ (sq_pos_of_ne_zero (abs_pos.mp hy)).ne').symm

theorem tangent (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hh : MemLp h 2 volume) (hh' : FiniteNearForm h)
    (hi : Integrable (fun x => jac m f x*h x^2) volume) (hd : dot f h = 0) :
    Domain m h ∧ criticalForm h ≤ (∫ x, jac m f x*h x^2) ∧
      (criticalForm h = (∫ x, jac m f x*h x^2) →
        testPair m f h = 0 ∧ mixed f h = 0) := by
  have hm0 := zero_lt_one.trans hm
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hw := ofJacInt hn hm hu hh hi
  have hd' := jacDomain hm hu (domain_max hn hm0 hu hf).2 hp hh hh' hw
  have hc : 0 < m*lam N m := mul_pos hm0 (div_pos hm0 (mul_pos hn0 (sub_pos.mpr hu)))
  have he : m*lam N m*(testPair m f h)^2 ≤ (∫ x, jac m f x*h x^2)-criticalForm h := by
    rw [jacExpand hh hw]
    exact hessian hn hm hu hf hd' hd hp hw
  refine ⟨hd', sub_nonneg.mp ((mul_nonneg hc.le (sq_nonneg _)).trans he), fun eq => ?_⟩
  rw [← eq,sub_self] at he
  have hz : testPair m f h = 0 := by
    by_contra hne
    exact (mul_pos hc (sq_pos_of_ne_zero hne)).not_ge he
  have ee := Dot042.euler hn hm hu hf hd'
  rw [hd,hz,mul_zero,sub_zero,sub_zero,mul_zero] at ee
  exact ⟨hz,(mul_eq_zero.mp ee).resolve_left hn0.ne'⟩

theorem jacSelf (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hp : ∀ᵐ x ∂volume, 0 < f x) :
    (∫ x, jac m f x*f x^2) = criticalForm f-lam N m*(2-m) := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hg,hf'⟩ := domain_max hn hm0 hu hf
  have he : (fun x => f x^(m-2)*f x^2) =ᵐ[volume] absPow m f := by
    filter_upwards [hp] with x hx
    simp only [absPow,abs_of_pos hx,rpow_sub hx,rpow_two,div_mul_cancel₀ _ (sq_pos_of_pos hx).ne']
  rw [jacExpand hf'.l2 ((finite_power_integrable hm0 hf'.lm).congr he.symm),
    integral_congr_ae he, hg.1.moment_two]
  have h1 : (∫ x, absPow m f x) = 1 := hg.1.moment_m
  rw [h1]
  ring

end TF45
end
