import Conjectures.Tfc.Tf022Part01.UniformConvolution
import Conjectures.Tfc.Tf022Part01.FixedPower
import Conjectures.Tfc.Tf004.SolutionRegularity
namespace HardCap
open MeasureTheory TfcTf000 SolutionRegularity
noncomputable def kernelCost {N : ℕ} (K : Profile N) (t : ℝ) := (∫ y, |K y|^t ∂lebesgue N)/t
theorem row_from_moments {a : Parameters} {u K : Profile a.N}
    (ha : a.IsAdmissible) (hu : AdmissibleFunction a u)
    {r t B : ℝ} (hr : 1 < r) (ht : 1 < t) (hb : 1/t+1/r=1)
    (hlo : 2 ≤ a.p*r) (hhi : a.p*r ≤ a.q) (hk : MemLp K (ENNReal.ofReal t) (lebesgue a.N))
    (hB : massL2 u+localLq a.q u ≤ B) (x : Space a.N) :
    Integrable (fun y => K (x-y)*absPow a.p u y) (lebesgue a.N) ∧
    |kernelPotential K (absPow a.p u) x| ≤ kernelCost K t+B/r := by
  have hr0 := zero_lt_one.trans hr
  have hq0 : 0 < a.q := by linarith
  have h2 := hu.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hq := hu.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hmid := intermediate_integral_bound hlo hhi (by simpa only [Real.norm_eq_abs] using h2)
    (by simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hq) hu.1.aestronglyMeasurable
  have he (y : Space a.N) : |absPow a.p u y|^r = |u y|^(a.p*r) := by
    simp only [absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),Real.rpow_mul (abs_nonneg _)]
  obtain ⟨hi,hn⟩ := explicit_convolution_bound ht hr hb hk (hu.density_memLp ha hr0 hlo hhi) x
  refine ⟨hi,hn.trans ?_⟩
  simp_rw [he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (hmid.2.trans hB) hr0.le)
theorem original_two_rows {a : Parameters} {u : Profile a.N} (ha : a.IsAdmissible)
    (hu : AdmissibleFunction a u) {r s t v B : ℝ} (hr : 1<r) (hs : 1<s) (ht : 1<t) (hv : 1<v)
    (h1 : 1/t+1/r=1) (h2 : 1/v+1/s=1)
    (hn : ((a.N:ℝ)-a.alpha)*t<a.N) (hf : (a.N:ℝ)<((a.N:ℝ)-a.alpha)*v)
    (hrlo : 2≤a.p*r) (hrhi : a.p*r≤a.q) (hslo : 2≤a.p*s) (hshi : a.p*s≤a.q)
    (hB : massL2 u+localLq a.q u≤B) (x : Space a.N) :
    |potential a u x| ≤ (kernelCost (rieszNearKernel a.N a.alpha) t+B/r)+
      (kernelCost (rieszFarKernel a.N a.alpha) v+B/s) := by
  obtain ⟨ni,nb⟩ := row_from_moments ha hu hr ht h1 hrlo hrhi
    (rieszNearKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans ht) hn) hB x
  obtain ⟨fi,fb⟩ := row_from_moments ha hu hs hv h2 hslo hshi
    (rieszFarKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans hv) hf) hB x
  rw [potential_eq_split ni fi]
  exact (abs_add_le _ _).trans (add_le_add nb fb)
end HardCap
