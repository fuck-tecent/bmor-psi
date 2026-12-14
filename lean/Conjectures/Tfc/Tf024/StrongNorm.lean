import Mathlib
open MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem strong_of_integrals {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ} (hr : 0<r) {f : ℕ → X → ℝ}
    (hm : ∀ᶠ j in atTop, MemLp (f j) (ENNReal.ofReal r) μ)
    (hl : Tendsto (fun j => ∫ x, |f j x|^r ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
  have hp : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hl.rpow_const (Or.inr (inv_pos.mpr hr).le))
  have hlim' : Tendsto (fun j => ENNReal.ofReal ((∫ x, |f j x|^r ∂μ)^r⁻¹)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (inv_pos.mpr hr).ne',Function.comp_def] using hlim
  apply hlim'.congr'
  filter_upwards [hm] with j hj
  simpa only [ENNReal.toReal_ofReal hr.le,Real.norm_eq_abs] using
    (hj.eLpNorm_eq_integral_rpow_norm hp ENNReal.ofReal_ne_top).symm
end HardCap
