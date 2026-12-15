import Conjectures.Goldbach.Anon16Fermat5p19.LogIntegral

namespace Fermat519.Mixed
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical Real

variable {K : Type*} [Field K] [NumberField K]

lemma coe_norm_orbitKernel (I : Frac K) (s : ℂ) (z : K) (p : ℝ × logSpace K) :
    (‖orbitKernel I s z p‖ : ℂ) = orbitKernel I (s.re : ℂ) z p := by
  unfold orbitKernel archTerm
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul (-π), Complex.ofReal_re,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_exp]

theorem integral_norm_orbitKernel (I : Frac K) {s : ℂ} (hs : 0 < s.re) {z : K} (hz : z ≠ 0) :
    (∫ p : ℝ × logSpace K, ‖orbitKernel I s z p‖) =
      (cNorm I / normA z) ^ s.re * logJac K * ‖gammaProd K (s.re:ℂ)‖ := by
  have he := integral_orbitKernel I (s := (s.re:ℂ)) hs hz
  simp_rw [← coe_norm_orbitKernel I s z] at he
  rw [integral_complex_ofReal] at he
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (cNorm_pos I) (normA_pos hz)),
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (logJac_pos K)] at hn
  exact hn

end
end Fermat519.Mixed
