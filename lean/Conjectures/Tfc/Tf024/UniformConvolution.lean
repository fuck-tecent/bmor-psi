import Conjectures.Tfc.Tf004.SolutionRegularityYoung
open MeasureTheory TfcTf000
open scoped ENNReal
namespace HardCap
-- The explicit majorant in the public SolutionRegularityYoung convolution proof.
theorem explicit_convolution_bound {N : ℕ} {K rho : Profile N} {t r : ℝ}
    (ht : 1 < t) (hr : 1 < r) (hb : 1 / t + 1 / r = 1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    ∀ x : Space N,
      Integrable (fun y => K (x - y) * rho y) (lebesgue N) ∧
      |∫ y, K (x - y) * rho y ∂lebesgue N| ≤ (∫ y, |K y|^t ∂lebesgue N)/t+(∫ y, |rho y|^r ∂lebesgue N)/r := by
  dsimp only [lebesgue] at hK hrho ⊢
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconj : t.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hb⟩
  have hKP : Integrable (fun y => |K y| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hrP : Integrable (fun y => |rho y| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  let C : ℝ := (∫ y, |K y| ^ t) / t + (∫ y, |rho y| ^ r) / r
  intro x
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hkx : Integrable (fun y => |K (x - y)| ^ t) volume :=
    hmp.integrable_comp_of_integrable (g := fun y : Space N => |K y| ^ t) hKP
  have hmajorant : Integrable (fun y => |K (x - y)| ^ t / t + |rho y| ^ r / r) volume :=
    (hkx.div_const t).add (hrP.div_const r)
  have hprodMeas : AEStronglyMeasurable (fun y => K (x - y) * rho y) volume :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mul
      hrho.aestronglyMeasurable
  have hyoung : ∀ y, ‖K (x - y) * rho y‖ ≤ |K (x - y)| ^ t / t + |rho y| ^ r / r := by
    intro y
    simpa only [Real.norm_eq_abs, abs_mul] using
      Real.young_inequality_of_nonneg (abs_nonneg (K (x - y))) (abs_nonneg (rho y)) hconj
  have hi : Integrable (fun y => K (x - y) * rho y) volume :=
    hmajorant.mono' hprodMeas (Filter.Eventually.of_forall hyoung)
  refine ⟨hi, ?_⟩
  calc
    |∫ y, K (x - y) * rho y| ≤ ∫ y, ‖K (x - y) * rho y‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (x - y) * rho y)
    _ ≤ ∫ y, |K (x - y)| ^ t / t + |rho y| ^ r / r :=
      integral_mono hi.norm hmajorant hyoung
    _ = C := by
      rw [integral_add (hkx.div_const t) (hrP.div_const r), integral_div, integral_div,
        integral_sub_left_eq_self (fun y => |K y| ^ t) volume x]

end HardCap
