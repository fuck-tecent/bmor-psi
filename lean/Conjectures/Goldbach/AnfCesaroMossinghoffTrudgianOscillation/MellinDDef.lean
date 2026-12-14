import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinDReal
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DirBase

/-!
# Analytic continuation of the Mellin expression

The logarithmic derivative is taken after removing the zeta pole. The remaining
divided difference of the gamma function extends holomorphically across 1.
Multiplication by the pole-removed zeta function then permits the use of the
identity theorem on an entire half-plane, including any potential zeta zeros.
-/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace CesOsc

def tailP : ℂ → ℂ := mellTail P

def mellDCont (z : ℂ) : ℂ :=
  -Gamma z * logDeriv riemannZeta₁ z + dslope Gamma 1 z - tailP z

namespace MellinDDef

theorem cont_eq {z : ℂ} (hz : 1 < z.re) :
    mellDCont z = -Gamma z * logDeriv riemannZeta z - 1 / (z - 1) - tailP z := by
  exact congrArg (· - tailP z)
    (MellinDCore.regularized (by intro h; simp [h] at hz) (riemannZeta_ne_zero_of_one_lt_re hz))

theorem analytic {z : ℂ} (hz : 0 < z.re) (hn : riemannZeta₁ z ≠ 0)
    (ht : AnalyticAt ℂ tailP z) : AnalyticAt ℂ mellDCont z := by
  have hg := MellinDCore.gamma_analytic hz
  have hr := differentiable_riemannZeta₁.analyticAt z
  have hl : AnalyticAt ℂ (logDeriv riemannZeta₁) z := hr.deriv.fun_div hr hn
  exact ((hg.neg.mul hl).add (hg.dslope 1)).sub ht

theorem mellin {z : ℂ} (hz : 1 < z.re)
    (hP : good01 P z ∧ mell01 P z + mellTail P z =
      Gamma z * dir (fun n => ArithmeticFunction.vonMangoldt n) z) :
    good01 D z ∧ mellDCont z = mell01 D z := by
  obtain ⟨hi, he⟩ := MellinDCore.subtract_reciprocal hz hP.1
  have hl := hP.2
  rw [MellinDCore.dir_vonMangoldt hz] at hl
  refine ⟨hi, ?_⟩
  rw [he, cont_eq hz, tailP]
  linear_combination -hl

theorem clear_reg_one {z : ℂ} (hz : 1 < z.re) (h : mellDCont z = mell01 D z) :
    (mell01 D z + tailP z - dslope Gamma 1 z) * riemannZeta₁ z =
      -Gamma z * deriv riemannZeta₁ z := by
  have hn : riemannZeta₁ z ≠ 0 := by
    have h1 : z ≠ 1 := by intro h1; simp [h1] at hz
    rw [MellinDCore.zeta_reg_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_lt_re hz)
  rw [← h, mellDCont, sub_add_cancel, add_sub_cancel_right, logDeriv_apply, mul_assoc,
    div_mul_cancel₀ _ hn]

theorem clear_reg
    (hD : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (mell01 D) z)
    (hT : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ tailP z)
    (he : ∀ z : ℂ, 1 < z.re → mellDCont z = mell01 D z)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (mell01 D z + tailP z - dslope Gamma 1 z) * riemannZeta₁ z =
      -Gamma z * deriv riemannZeta₁ z := by
  let S : Set ℂ := {w | 1 / 2 < w.re}
  have hl : AnalyticOnNhd ℂ (fun w =>
      (mell01 D w + tailP w - dslope Gamma 1 w) * riemannZeta₁ w) S := by
    intro w hw
    have hw' : 0 < w.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hw
    exact (((hD w hw).add (hT w hw')).sub ((MellinDCore.gamma_analytic hw').dslope 1)).mul
      (differentiable_riemannZeta₁.analyticAt w)
  have hr : AnalyticOnNhd ℂ (fun w => -Gamma w * deriv riemannZeta₁ w) S := by
    intro w hw
    have hw' : 0 < w.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hw
    exact (MellinDCore.gamma_analytic hw').neg.mul
      (differentiable_riemannZeta₁.analyticAt w).deriv
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (show (2 : ℂ) ∈ S by change 1 / 2 < (2 : ℂ).re; norm_num) ?_ hz
  filter_upwards [(isOpen_re_gt 1).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)] with w hw
  exact clear_reg_one hw (he w hw)

theorem clear {z : ℂ} (hz1 : z ≠ 1)
    (h : (mell01 D z + tailP z - dslope Gamma 1 z) * riemannZeta₁ z =
      -Gamma z * deriv riemannZeta₁ z) :
    (mell01 D z + 1 / (z - 1) + tailP z) * riemannZeta z =
      -Gamma z * deriv riemannZeta z := by
  have hn := sub_ne_zero.mpr hz1
  rw [dslope_of_ne _ hz1, slope_def_field, Gamma_one] at h
  rw [riemannZeta_eq_inv_sub_mul hz1, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1]
  field_simp [hn] at h ⊢
  linear_combination h

end MellinDDef
end CesOsc
