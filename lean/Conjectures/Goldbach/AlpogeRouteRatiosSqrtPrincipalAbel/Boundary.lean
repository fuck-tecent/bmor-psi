import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/- Adapted from goldbach-proofs, AlpogeRoutePrincipalAbelEffectiveError at revision
5b29ff14, Apache-2.0. The square-root weight raises the required moments
and the integration-by-parts polynomial by one degree. -/
open Set Filter MeasureTheory
open scoped Topology
namespace SqrtAbelBoundary

private theorem expo_integrable (k : ℕ) :
    IntegrableOn (fun u : ℝ => u^k * Real.exp (20*(1-u))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (k : ℝ)) (b := (20 : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num)
  have hi : IntegrableOn (fun u : ℝ => u^k * Real.exp (-(20*u))) (Ioi 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h
  have heq : (fun u : ℝ => u^k * Real.exp (20*(1-u))) =
      fun u : ℝ => Real.exp 20 * (u^k * Real.exp (-(20*u))) := by
    funext u
    rw [show 20*(1-u) = 20 + (-(20*u)) by ring, Real.exp_add]
    ring
  rw [heq]
  exact hi.const_mul (Real.exp 20)

private theorem integrate_dominated {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (h : ∀ u > 0, |f u| ≤ g u) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  apply hg.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa [Real.norm_eq_abs] using h u hu

theorem ideal (w v : ℝ → ℝ) (hw' : ∀ u, HasDerivAt w (v u) u)
    (hcv : Continuous v) (hw : ∀ u > 0, |w u| ≤ 4*u^2*Real.exp (20*(1-u)))
    (hv : ∀ u > 0, |v u| ≤ Real.exp (20*(1-u))*(80*u^2+2*Real.pi*u)) :
    IntegrableOn (fun u => u^3*(-v u)) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), u^3*(-v u)) = 3*(∫ u in Ioi (0 : ℝ), u^2*w u) := by
  have hcw : Continuous w :=
    continuous_iff_continuousAt.mpr (fun u => (hw' u).continuousAt)
  have hi₁ : IntegrableOn (fun u => 3*u^2*w u) (Ioi (0 : ℝ)) := by
    apply integrate_dominated (g := fun u => 12*(u^4*Real.exp (20*(1-u))))
      (by fun_prop) ((expo_integrable 4).const_mul 12)
    intro u hu
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*u^2)]
    calc
      _ ≤ 3*u^2*(4*u^2*Real.exp (20*(1-u))) :=
        mul_le_mul_of_nonneg_left (hw _ hu) (by positivity)
      _ = _ := by ring
  have hi₂ : IntegrableOn (fun u => u^3*v u) (Ioi (0 : ℝ)) := by
    apply integrate_dominated (g := (fun u : ℝ => 80*(u^5*Real.exp (20*(1-u)))) +
        (fun u : ℝ => (2*Real.pi)*(u^4*Real.exp (20*(1-u)))))
      (by fun_prop) (((expo_integrable 5).const_mul 80).add ((expo_integrable 4).const_mul (2*Real.pi)))
    intro u hu
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^3)]
    calc
      _ ≤ u^3 * (Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :=
        mul_le_mul_of_nonneg_left (hv _ hu) (by positivity : 0 ≤ u^3)
      _ = _ := by simp only [Pi.add_apply]; ring
  have hzero : Tendsto (fun u => u^3 * w u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have c : Continuous (fun u : ℝ => u^3 * w u) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinfty : Tendsto (fun u => u^3*w u) atTop (𝓝 0) := by
    have he : Tendsto (fun u : ℝ => u^5*Real.exp (-(20*u))) atTop (𝓝 0) := by
      have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5 : ℕ) : ℝ) 20 (by norm_num)
      simpa only [Real.rpow_natCast, neg_mul] using ht
    have ht : Tendsto (fun u : ℝ => 4*u^5*Real.exp (20*(1-u))) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := (4*Real.exp 20 : ℝ))).mul he using 1
      · ext u
        rw [show 20*(1-u) = 20 + (-(20*u)) by ring, Real.exp_add]
        ring
      · simp
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^3)]
    calc
      _ ≤ u^3 * (4*u^2 * Real.exp (20*(1-u))) :=
        mul_le_mul_of_nonneg_left (hw _ hu) (by positivity : 0 ≤ u^3)
      _ = _ := by ring
  have hh := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun u : ℝ => u^3) (u' := fun u : ℝ => 3*u^2) (v := w) (v' := v)
    (a := (0 : ℝ)) (a' := (0 : ℝ)) (b' := (0 : ℝ))
    (fun u _ => by simpa using (hasDerivAt_pow 3 u)) (fun u _ => hw' u)
    hi₂ hi₁ hzero hinfty
  constructor
  · simp_rw [mul_neg]
    change IntegrableOn (-(fun u : ℝ => u^3*v u)) (Ioi 0)
    exact hi₂.neg
  · simp_rw [mul_neg]
    rw [integral_neg, hh, sub_self, zero_sub, neg_neg]
    have hc : (∫ u in Ioi (0 : ℝ), 3*u^2*w u) =
        3*(∫ u in Ioi (0 : ℝ), u^2*w u) := by
      simp_rw [mul_assoc, integral_const_mul]
    exact hc

end SqrtAbelBoundary
