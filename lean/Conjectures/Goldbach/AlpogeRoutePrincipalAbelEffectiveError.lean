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

namespace SelectorDraft

open MeasureTheory Set
open scoped Topology

noncomputable def sinc (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

noncomputable def w (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (sinc u)^2

private noncomputable def sincKernel (u t : ℝ) : ℝ :=
  Real.cos (Real.pi * (u - 1) * t)

private noncomputable def sincKernelDeriv (u t : ℝ) : ℝ :=
  -(Real.pi * t) * Real.sin (Real.pi * (u - 1) * t)

private theorem sinc_eq_integral : sinc = fun u => ∫ t in (0 : ℝ)..1, sincKernel u t := by
  funext u
  by_cases hu : u = 1
  · simp [hu, sinc, sincKernel]
  · have hc : Real.pi * (u - 1) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)
    simp only [sinc, ite_eq_right hu, sincKernel]
    simp_rw [mul_comm (Real.pi * (u - 1))]
    rw [intervalIntegral.integral_comp_mul_right Real.cos hc]
    simp [integral_cos, div_eq_mul_inv, mul_comm]

private theorem sincKernel_hasDerivAt (u t : ℝ) :
    HasDerivAt (fun x => sincKernel x t) (sincKernelDeriv u t) u := by
  have hphase : HasDerivAt (fun x : ℝ => Real.pi * (x - 1) * t) (Real.pi * t) u := by
    simpa using (((hasDerivAt_id u).sub_const 1).const_mul Real.pi).mul_const t
  convert hphase.cos using 1
  · rfl
  · unfold sincKernelDeriv
    ring

private theorem norm_sincKernelDeriv_le (u t : ℝ) :
    ‖sincKernelDeriv u t‖ ≤ Real.pi * |t| := by
  rw [sincKernelDeriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
    abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem sinc_hasDerivAt_integral (u : ℝ) :
    HasDerivAt sinc (∫ t in (0 : ℝ)..1, sincKernelDeriv u t) u := by
  rw [sinc_eq_integral]
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hker (x : ℝ) : Continuous (sincKernel x) := by
    unfold sincKernel
    fun_prop
  have hker' : Continuous (sincKernelDeriv u) := by
    unfold sincKernelDeriv
    fun_prop
  have hbound : Continuous (fun t : ℝ => Real.pi * |t|) := by fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := sincKernel) (F' := sincKernelDeriv)
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := univ) (x₀ := u)
    (bound := fun t => Real.pi * |t|) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hker x).aestronglyMeasurable)
    (hker u).integrableOn_Ioc hker'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t x _ => norm_sincKernelDeriv_le x t)
    hbound.integrableOn_Ioc
    (Filter.Eventually.of_forall fun t x _ => sincKernel_hasDerivAt x t)).2

private theorem abs_deriv_sinc_le (u : ℝ) : |deriv sinc u| ≤ Real.pi / 2 := by
  rw [(sinc_hasDerivAt_integral u).deriv, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1, sincKernelDeriv u t‖
        ≤ ∫ t in (0 : ℝ)..1, Real.pi * t := by
          apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          · exact Filter.Eventually.of_forall fun t ht =>
              (norm_sincKernelDeriv_le u t).trans_eq
                (by rw [abs_of_nonneg ht.1.le])
          · exact (show Continuous (fun t : ℝ => Real.pi * t) by fun_prop).intervalIntegrable 0 1
    _ = Real.pi / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private theorem abs_sinc_le (u : ℝ) (hu : 0 < u) : |sinc u| ≤ 2 * u := by
  by_cases h : (1 : ℝ) / 2 ≤ u
  · have hs : sinc u = Real.sinc (Real.pi * (u - 1)) := by
      by_cases hu' : u = 1
      · simp [sinc, hu']
      · simp [sinc, Real.sinc, hu', Real.pi_ne_zero, sub_ne_zero.mpr hu']
    rw [hs]
    exact (Real.abs_sinc_le_one _).trans (by linarith)
  · have hu' : u < 1 := by linarith
    have hsin : Real.sin (Real.pi * (u - 1)) = -Real.sin (Real.pi * u) := by
      rw [show Real.pi * (u - 1) = Real.pi * u - Real.pi by ring, Real.sin_sub_pi]
    rw [sinc, ite_eq_right hu'.ne, abs_div, hsin, abs_neg, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_neg (sub_neg.mpr hu')]
    apply (div_le_iff₀ (mul_pos Real.pi_pos (neg_pos.mpr (sub_neg.mpr hu')))).2
    calc
      |Real.sin (Real.pi * u)| ≤ Real.pi * u :=
        Real.abs_sin_le_abs.trans_eq (abs_of_pos (mul_pos Real.pi_pos hu))
      _ ≤ (2 * u) * (Real.pi * -(u - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * -(u - 1) by linarith)
          (mul_nonneg Real.pi_pos.le hu.le)
        nlinarith only [hmul]

private theorem w_hasDerivAt (u : ℝ) :
    HasDerivAt w
      (Real.exp (20 * (1 - u)) * (-20 * (sinc u)^2 + 2 * sinc u * deriv sinc u)) u := by
  have hs : HasDerivAt sinc (deriv sinc u) u :=
    (sinc_hasDerivAt_integral u).deriv.symm ▸ sinc_hasDerivAt_integral u
  have he : HasDerivAt (fun x : ℝ => 20 * (1 - x)) (-20) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 20
  convert he.exp.mul (hs.pow 2) using 1
  · rfl
  · norm_num [Pi.pow_apply]
    ring

theorem w_hasDeriv (u : ℝ) : DifferentiableAt ℝ w u :=
  (w_hasDerivAt u).differentiableAt

theorem w_deriv_bound (u : ℝ) (hu : 0 < u) :
    |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u^2 + 2 * Real.pi * u) := by
  rw [(w_hasDerivAt u).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonpos (by norm_num : (-20 : ℝ) ≤ 0), neg_neg,
    abs_pow, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : |sinc u|^2 ≤ (2 * u)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le u hu) 2
  have hprod : 2 * |sinc u| * |deriv sinc u| ≤ 2 * (2 * u) * (Real.pi / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (abs_sinc_le u hu) (by norm_num))
      (abs_deriv_sinc_le u) (abs_nonneg _) (by positivity)
  have hsq' := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 20 by norm_num)
  nlinarith only [hsq', hprod]

private theorem sinc_contDiff : ContDiff ℝ 1 sinc := by
  rw [sinc_eq_integral]
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact ContDiff.parametric_integral (f := sincKernel) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (by unfold Function.uncurry sincKernel; fun_prop)

theorem w_deriv_cont : Continuous (deriv w) := by
  apply ContDiff.continuous_deriv_one
  unfold w
  exact (show ContDiff ℝ 1 (fun u : ℝ => Real.exp (20 * (1 - u))) by fun_prop).mul
    (sinc_contDiff.pow 2)

theorem w_abs_bound (u : ℝ) (hu : 0 < u) :
    |w u| ≤ 4*u^2*Real.exp (20*(1-u)) := by
  unfold w
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_pow]
  calc
    _ ≤ Real.exp (20*(1-u)) * (2*u)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le u hu) 2)
        (Real.exp_nonneg _)
    _ = _ := by ring

end SelectorDraft

open MeasureTheory Set

namespace SelectorMoments

private noncomputable def atom (k : ℕ) (u : ℝ) : ℝ :=
  u ^ k * Real.exp (-(20 * u))

private theorem atom_integrable (k : ℕ) : IntegrableOn (atom k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (k : ℝ)) (b := (20 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num)
  change IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(20 * u))) (Ioi 0)
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

private theorem atom_integral (k : ℕ) :
    (∫ u in Ioi (0 : ℝ), atom k u) = (k.factorial : ℝ) / 20 ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (r := (20 : ℝ)) (by positivity) (by norm_num)
  change (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(20 * u))) = _
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simpa only [← Nat.cast_succ, Real.rpow_natCast, one_div_pow, one_div, one_mul, inv_pow, div_eq_mul_inv, mul_comm] using h

private noncomputable def firstCoefficients : ℕ → ℝ
  | 2 => 88 / 63
  | 3 => 387 / 14
  | 4 => 2963 / 21
  | 5 => 25811 / 126
  | 6 => 90
  | _ => 0

private noncomputable def secondCoefficients : ℕ → ℝ
  | 2 => 44 / 7
  | 3 => 736 / 7
  | 4 => 2504 / 7
  | 5 => 3536 / 7
  | 6 => 2284 / 7
  | 7 => 80
  | _ => 0

private noncomputable def bound (coefficients : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp 20 * (∑ k ∈ Finset.range 8, coefficients k * atom k u)

private theorem bound_integrable (coefficients : ℕ → ℝ) :
    IntegrableOn (bound coefficients) (Ioi 0) := by
  exact (integrable_finsetSum _ (fun k _ =>
    (atom_integrable k).const_mul (coefficients k))).const_mul (Real.exp 20)

private theorem bound_integral (coefficients : ℕ → ℝ) :
    (∫ u in Ioi (0 : ℝ), bound coefficients u) =
      Real.exp 20 * (∑ k ∈ Finset.range 8, coefficients k * ((k.factorial : ℝ) / 20 ^ (k + 1))) := by
  unfold bound
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, atom_integral]
  · intro k _
    exact (atom_integrable k).const_mul (coefficients k)

private theorem exp_twenty_lt : Real.exp 20 < 486000000 := by
  have h : Real.exp 1 < (271829 / 100000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hh := pow_lt_pow_left₀ h (Real.exp_pos 1).le (by decide : (20 : ℕ) ≠ 0)
  have he : Real.exp 20 = (Real.exp 1) ^ (20 : ℕ) := by
    norm_num [← Real.exp_nat_mul]
  rw [he]
  exact hh.trans (by norm_num)

private theorem first_formula (u : ℝ) :
    bound firstCoefficients u =
      Real.exp (20 * (1 - u)) *
        ((1 + u) ^ 2 * (u * (2/9 + 9/8 * u)) * (80 * u^2 + (44/7) * u)) := by
  have h : Real.exp (20 * (1-u)) = Real.exp 20 * Real.exp (-(20*u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  norm_num [bound, Finset.sum_range_succ, firstCoefficients, atom]
  ring

private theorem second_formula (u : ℝ) :
    bound secondCoefficients u =
      Real.exp (20 * (1 - u)) *
        ((1 + u) ^ 4 * u * (80 * u^2 + (44/7) * u)) := by
  have h : Real.exp (20 * (1-u)) = Real.exp 20 * Real.exp (-(20*u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  norm_num [bound, Finset.sum_range_succ, secondCoefficients, atom]
  ring

private theorem rpow_bound {u : ℝ} (hu : 0 < u) :
    u ^ (3/2 : ℝ) ≤ u * (2/9 + 9/8 * u) := by
  have hp : u ^ (3/2 : ℝ) = u * Real.sqrt u := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hu, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ hu.le
  nlinarith [sq_nonneg (Real.sqrt u - 4/9), Real.sq_sqrt hu.le]

private theorem pi_bound {u : ℝ} (hu : 0 < u) :
    80*u^2+2*Real.pi*u ≤ 80*u^2+(44/7)*u := by
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d20] :
    2 * Real.pi ≤ (44/7 : ℝ)) hu.le) _

private theorem dominate {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (hfn : ∀ u > 0, 0 ≤ f u)
    (h : ∀ u > 0, f u ≤ g u) :
    IntegrableOn f (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), f u) ≤ ∫ u in Ioi (0 : ℝ), g u := by
  have hi : IntegrableOn f (Ioi (0 : ℝ)) := by
    apply hg.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn u hu)]
    exact h u hu
  exact ⟨hi, setIntegral_mono_on hi hg measurableSet_Ioi h⟩

theorem first (v : ℝ → ℝ) (hc : Continuous v)
    (hv : ∀ u > 0, |v u| ≤ Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :
    IntegrableOn (fun u : ℝ => (1+u)^2 * u^(3/2 : ℝ) * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^2 * u^(3/2 : ℝ) * |v u|) ≤ 1400000 := by
  have h₁ : IntegrableOn (fun u : ℝ => (1+u)^2 * u^(3/2 : ℝ) * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^2 * u^(3/2 : ℝ) * |v u|) ≤
      ∫ u in Ioi (0 : ℝ), bound firstCoefficients u := by
    apply dominate (g := bound firstCoefficients) (by fun_prop)
      (bound_integrable firstCoefficients) (fun u hu => by positivity)
    intro u hu
    rw [first_formula]
    calc
      _ ≤ (1+u)^2 * u^(3/2 : ℝ) *
        (Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :=
          mul_le_mul_of_nonneg_left (hv u hu) (by positivity)
      _ = Real.exp (20*(1-u)) * ((1+u)^2 * u^(3/2 : ℝ) * (80*u^2+2*Real.pi*u)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_bound hu) (by positivity))
          (pi_bound hu) (by positivity) (by positivity)
  refine ⟨h₁.1, h₁.2.trans ?_⟩
  rw [bound_integral]
  norm_num [Finset.sum_range_succ, firstCoefficients, Nat.factorial]
  nlinarith [exp_twenty_lt]

theorem second (v : ℝ → ℝ) (hc : Continuous v)
    (hv : ∀ u > 0, |v u| ≤ Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :
    IntegrableOn (fun u : ℝ => (1+u)^4 * u * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^4 * u * |v u|) ≤ 4700000 := by
  have h₁ : IntegrableOn (fun u : ℝ => (1+u)^4 * u * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^4 * u * |v u|) ≤
      ∫ u in Ioi (0 : ℝ), bound secondCoefficients u := by
    apply dominate (g := bound secondCoefficients) (by fun_prop)
      (bound_integrable secondCoefficients) (fun u hu => by positivity)
    intro u hu
    rw [second_formula]
    calc
      _ ≤ (1+u)^4 * u *
        (Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :=
          mul_le_mul_of_nonneg_left (hv u hu) (by positivity)
      _ = Real.exp (20*(1-u)) * ((1+u)^4 * u * (80*u^2+2*Real.pi*u)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left (pi_bound hu) (by positivity)
  refine ⟨h₁.1, h₁.2.trans ?_⟩
  rw [bound_integral]
  norm_num [Finset.sum_range_succ, secondCoefficients, Nat.factorial]
  nlinarith [exp_twenty_lt]

end SelectorMoments

open Set MeasureTheory Filter
open scoped Topology

namespace AbelBoundary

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

theorem w_tendsto (w : ℝ → ℝ)
    (hw : ∀ u > 0, |w u| ≤ 4*u^2*Real.exp (20*(1-u))) :
    Tendsto w atTop (𝓝 0) := by
  have he : Tendsto (fun u : ℝ => u^2*Real.exp (-(20*u))) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) 20 (by norm_num))
  have ht : Tendsto (fun u : ℝ => 4*u^2*Real.exp (20*(1-u))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (4*Real.exp 20 : ℝ))).mul he using 1
    · ext u
      rw [show 20*(1-u) = 20 + (-(20*u)) by ring, Real.exp_add]
      ring
    · simp
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simpa [Real.norm_eq_abs] using hw u hu

theorem ideal (w v : ℝ → ℝ) (hw' : ∀ u, HasDerivAt w (v u) u)
    (hcv : Continuous v) (hw : ∀ u > 0, |w u| ≤ 4*u^2*Real.exp (20*(1-u)))
    (hv : ∀ u > 0, |v u| ≤ Real.exp (20*(1-u))*(80*u^2+2*Real.pi*u)) :
    IntegrableOn (fun u => u^2*(-v u)) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), u^2*(-v u)) = 2*(∫ u in Ioi (0 : ℝ), u*w u) := by
  have hcw : Continuous w :=
    continuous_iff_continuousAt.mpr (fun u => (hw' u).continuousAt)
  have hi₁ : IntegrableOn (fun u => 2*u*w u) (Ioi (0 : ℝ)) := by
    apply integrate_dominated (g := fun u => 8*(u^3*Real.exp (20*(1-u))))
      (by fun_prop) ((expo_integrable 3).const_mul 8)
    intro u hu
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*u)]
    calc
      _ ≤ 2*u*(4*u^2*Real.exp (20*(1-u))) :=
        mul_le_mul_of_nonneg_left (hw _ hu) (by positivity)
      _ = _ := by ring
  have hi₂ : IntegrableOn (fun u => u^2*v u) (Ioi (0 : ℝ)) := by
    apply integrate_dominated (g := (fun u : ℝ => 80*(u^4*Real.exp (20*(1-u)))) +
        (fun u : ℝ => (2*Real.pi)*(u^3*Real.exp (20*(1-u)))))
      (by fun_prop) (((expo_integrable 4).const_mul 80).add ((expo_integrable 3).const_mul (2*Real.pi)))
    intro u hu
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc
      _ ≤ u^2 * (Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :=
        mul_le_mul_of_nonneg_left (hv _ hu) (sq_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring
  have hzero : Tendsto (fun u => u^2 * w u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have c : Continuous (fun u : ℝ => u^2 * w u) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinfty : Tendsto (fun u => u^2*w u) atTop (𝓝 0) := by
    have he : Tendsto (fun u : ℝ => u^4*Real.exp (-(20*u))) atTop (𝓝 0) := by
      have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4 : ℕ) : ℝ) 20 (by norm_num)
      simpa only [Real.rpow_natCast, neg_mul] using ht
    have ht : Tendsto (fun u : ℝ => 4*u^4*Real.exp (20*(1-u))) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := (4*Real.exp 20 : ℝ))).mul he using 1
      · ext u
        rw [show 20*(1-u) = 20 + (-(20*u)) by ring, Real.exp_add]
        ring
      · simp
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc
      _ ≤ u^2 * (4*u^2 * Real.exp (20*(1-u))) :=
        mul_le_mul_of_nonneg_left (hw _ hu) (sq_nonneg _)
      _ = _ := by ring
  have hh := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun u : ℝ => u^2) (u' := fun u : ℝ => 2*u) (v := w) (v' := v)
    (a := (0 : ℝ)) (a' := (0 : ℝ)) (b' := (0 : ℝ))
    (fun u _ => by simpa using (hasDerivAt_pow 2 u)) (fun u _ => hw' u)
    hi₂ hi₁ hzero hinfty
  constructor
  · simp_rw [mul_neg]
    change IntegrableOn (-(fun u : ℝ => u^2*v u)) (Ioi 0)
    exact hi₂.neg
  · simp_rw [mul_neg]
    rw [integral_neg, hh, sub_self, zero_sub, neg_neg]
    have hc : (∫ u in Ioi (0 : ℝ), 2*u*w u) =
        2*(∫ u in Ioi (0 : ℝ), u*w u) := by
      simp_rw [mul_assoc, integral_const_mul]
    exact hc

end AbelBoundary

open Set MeasureTheory Filter
open scoped Topology

namespace AbelJoin

private theorem log_scale {N u : ℝ} (hN : 1 ≤ N) (hu : 0 < u) :
    1 + Real.log (1 + N*u) ≤ (1+Real.log N)*(1+u) := by
  have hN0 : 0 < N := by linarith
  have hmul : 1 + N*u ≤ N*(1+u) := by nlinarith only [hN]
  have hp : 0 < 1+N*u := by positivity
  have hl := Real.log_le_log hp hmul
  rw [Real.log_mul hN0.ne' (by positivity : (1+u) ≠ 0)] at hl
  have hs : Real.log (1+u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+u)]
  nlinarith [mul_nonneg (Real.log_nonneg hN) hu.le]

private theorem scaled_error {G : ℝ → ℝ} {K N u : ℝ} (hK : 0 ≤ K)
    (hN : 1 ≤ N) (hu : 0 < u)
    (hG : ∀ x ≥ 0, |G x - x^2/2| ≤
      2*K*x^(3/2 : ℝ)*(1+Real.log (1+x))^2 + K^2*x*(1+Real.log (1+x))^4) :
    |G (N*u) - (N*u)^2/2| ≤
      (2*K*N^(3/2 : ℝ)*(1+Real.log N)^2) * ((1+u)^2*u^(3/2 : ℝ)) +
      (K^2*N*(1+Real.log N)^4) * ((1+u)^4*u) := by
  have hN0 : 0 < N := by linarith
  have hNu : 0 ≤ N*u := by positivity
  have hl0 : 0 ≤ 1 + Real.log (1 + N*u) := by
    have h : 0 ≤ Real.log (1+N*u) := Real.log_nonneg (by linarith)
    linarith
  have hl := log_scale hN hu
  refine (hG _ hNu).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2)
    (show 0 ≤ 2*K*(N*u)^(3/2 : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 4)
    (show 0 ≤ K^2*(N*u) by positivity)
  calc
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [Real.mul_rpow hN0.le hu.le, mul_pow, mul_pow]
      ring

theorem integrated_error (G v : ℝ → ℝ) (K N : ℝ)
    (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hG : ∀ x ≥ 0, |G x - x^2/2| ≤
      2*K*x^(3/2 : ℝ)*(1+Real.log (1+x))^2 + K^2*x*(1+Real.log (1+x))^4)
    (hiG : IntegrableOn (fun u => G (N*u)*(-v u)) (Ioi (0 : ℝ)))
    (hiv : IntegrableOn (fun u => u^2 * (-v u)) (Ioi (0 : ℝ)))
    (hi1 : IntegrableOn (fun u => (1+u)^2*u^(3/2 : ℝ)*|v u|) (Ioi (0 : ℝ)))
    (hi2 : IntegrableOn (fun u => (1+u)^4*u*|v u|) (Ioi (0 : ℝ)))
    (hm1 : (∫ u in Ioi (0 : ℝ), (1+u)^2*u^(3/2 : ℝ)*|v u|) ≤ 1400000)
    (hm2 : (∫ u in Ioi (0 : ℝ), (1+u)^4*u*|v u|) ≤ 4700000) :
    |(∫ u in Ioi (0 : ℝ), G (N*u)*(-v u)) -
      N^2/2*(∫ u in Ioi (0 : ℝ), u^2*(-v u))| ≤
      2800000*K*N^(3/2 : ℝ)*(1+Real.log N)^2 +
      4700000*K^2*N*(1+Real.log N)^4 := by
  let A := 2*K*N^(3/2 : ℝ)*(1+Real.log N)^2
  let B := K^2*N*(1+Real.log N)^4
  let P := fun u : ℝ => (1+u)^2*u^(3/2 : ℝ)*|v u|
  let Q := fun u : ℝ => (1+u)^4*u*|v u|
  let E := fun u : ℝ => G (N*u)*(-v u) - N^2/2*(u^2*(-v u))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : IntegrableOn E (Ioi (0 : ℝ)) := hiG.sub (hiv.const_mul (N^2/2))
  have hPt : ∀ u ∈ Ioi (0 : ℝ), |E u| ≤ A*P u + B*Q u := by
    intro u hu
    have hu' : 0 < u := hu
    change |G (N*u)*(-v u) - N^2/2*(u^2*(-v u))| ≤ A*P u+B*Q u
    rw [show G (N*u)*(-v u) - N^2/2*(u^2*(-v u)) =
      (G (N*u) - (N*u)^2/2)*(-v u) by ring, abs_mul, abs_neg]
    calc
      _ ≤ (A*((1+u)^2*u^(3/2 : ℝ)) + B*((1+u)^4*u)) * |v u| :=
        mul_le_mul_of_nonneg_right (scaled_error hK hN hu' hG) (abs_nonneg _)
      _ = A*P u+B*Q u := by dsimp [P,Q]; ring
  have hcompare := setIntegral_mono_on hE.abs
    ((hi1.const_mul A).add (hi2.const_mul B)) measurableSet_Ioi hPt
  calc
    _ = |∫ u in Ioi (0 : ℝ), E u| := by
      rw [show (∫ u in Ioi (0 : ℝ), E u) =
          (∫ u in Ioi (0 : ℝ), G (N*u)*(-v u)) -
          N^2/2*(∫ u in Ioi (0 : ℝ), u^2*(-v u)) by
        unfold E
        rw [integral_sub hiG (hiv.const_mul (N^2/2)), integral_const_mul]]
    _ ≤ ∫ u in Ioi (0 : ℝ), |E u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi (0 : ℝ), A*P u+B*Q u := hcompare
    _ = A*(∫ u in Ioi (0 : ℝ), P u)+B*(∫ u in Ioi (0 : ℝ), Q u) := by
      rw [integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul, integral_const_mul]
    _ ≤ A*1400000+B*4700000 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm1 hA) (mul_le_mul_of_nonneg_left hm2 hB)
    _ = _ := by dsimp [A,B]; ring

end AbelJoin

open Finset MeasureTheory

namespace AbelCumulative

noncomputable def G (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (⌊x⌋₊+1), ∑ j ∈ Finset.range (⌊x⌋₊+1),
    if (i:ℝ)+(j:ℝ) ≤ x then ArithmeticFunction.vonMangoldt i * ArithmeticFunction.vonMangoldt j else 0

theorem G_nonneg (x : ℝ) : 0 ≤ G x := by
  unfold G
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private theorem mem_range_floor_iff {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    i ∈ Finset.range (⌊x⌋₊ + 1) ↔ (i : ℝ) ≤ x := by
  rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]

private theorem psi_eq_sum_range (x : ℝ) :
    Chebyshev.psi x = ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt i := by
  rw [Chebyshev.psi_eq_sum_Icc, Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc]

private theorem sum_cutoff_eq_psi {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (∑ i ∈ Finset.range (⌊x⌋₊ + 1), if (i : ℝ) ≤ y then ArithmeticFunction.vonMangoldt i else 0) =
      Chebyshev.psi y := by
  rw [psi_eq_sum_range, ← Finset.sum_filter]
  congr 1
  ext i
  rw [Finset.mem_filter, mem_range_floor_iff (hy.trans hyx), mem_range_floor_iff hy]
  exact ⟨And.right, fun hi ↦ ⟨hi.trans hyx, hi⟩⟩

private theorem G_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    G x = ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt i * Chebyshev.psi (x - i) := by
  unfold G
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := (mem_range_floor_iff hx i).mp hi
  rw [← sum_cutoff_eq_psi (sub_nonneg.mpr hi') (sub_le_self x (Nat.cast_nonneg i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [le_sub_iff_add_le, add_comm (j : ℝ) (i : ℝ), mul_ite, mul_zero]

private theorem integral_threshold {x : ℝ} (hx : 0 ≤ x) (i : ℕ) (hi : (i : ℝ) ≤ x) :
    (∫ t in 0..x, (Set.Ici (i : ℝ)).indicator (fun _ ↦ ArithmeticFunction.vonMangoldt i) t) = ArithmeticFunction.vonMangoldt i * (x - i) := by
  by_cases hi0 : i = 0
  · subst i
    simp
  have hiPos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
  have hinter : Set.Ioc (0 : ℝ) x ∩ Set.Ici (i : ℝ) = Set.Icc (i : ℝ) x := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hiPos.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [intervalIntegral.integral_of_le hx, setIntegral_indicator measurableSet_Ici, hinter,
    setIntegral_const, Real.volume_real_Icc_of_le hi, smul_eq_mul, mul_comm]

private theorem sum_linear_eq_integral_psi {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt i * (x - i : ℝ)) =
      ∫ t in 0..x, Chebyshev.psi t := by
  calc
    _ = ∑ i ∈ Finset.range (⌊x⌋₊ + 1),
        ∫ t in 0..x, (Set.Ici (i : ℝ)).indicator (fun _ ↦ ArithmeticFunction.vonMangoldt i) t :=
      Finset.sum_congr rfl fun i hi ↦
        (integral_threshold hx i ((mem_range_floor_iff hx i).mp hi)).symm
    _ = ∫ t in 0..x, ∑ i ∈ Finset.range (⌊x⌋₊ + 1),
        (Set.Ici (i : ℝ)).indicator (fun _ ↦ ArithmeticFunction.vonMangoldt i) t := by
      symm
      apply intervalIntegral.integral_finsetSum
      intro i _
      rw [intervalIntegrable_iff]
      exact (intervalIntegrable_const (c := ArithmeticFunction.vonMangoldt i) (a := 0) (b := x) (μ := volume)).def'.indicator
        measurableSet_Ici
    _ = ∫ t in 0..x, Chebyshev.psi t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      simpa only [Set.indicator_apply, Set.mem_Ici] using sum_cutoff_eq_psi ht.1 ht.2

private noncomputable def psiError (K y : ℝ) : ℝ :=
  K * Real.sqrt y * (1 + Real.log (1 + y)) ^ 2

private theorem psiError_le {K y x : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) (hyx : y ≤ x) :
    psiError K y ≤ psiError K x := by
  have hlog : Real.log (1 + y) ≤ Real.log (1 + x) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  unfold psiError
  gcongr

theorem bound (K x : ℝ) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hψ : ∀ y : ℝ, 0 ≤ y → |Chebyshev.psi y-y| ≤ K*Real.sqrt y*(1+Real.log (1+y))^2) :
    |G x-x^2/2| ≤ 2*K*x^(3/2:ℝ)*(1+Real.log (1+x))^2 + K^2*x*(1+Real.log (1+x))^4 := by
  let E := psiError K x
  have hlog0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hE : 0 ≤ E := by
    dsimp [E, psiError]
    positivity
  have herror (y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) : |Chebyshev.psi y - y| ≤ E :=
    (hψ y hy).trans (psiError_le hK hy hyx)
  let linearSum := ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt i * (x - i : ℝ)
  have hsum : |G x - linearSum| ≤ Chebyshev.psi x * E := by
    rw [G_eq_sum_psi hx]
    dsimp only [linearSum]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ i ∈ Finset.range (⌊x⌋₊ + 1), |ArithmeticFunction.vonMangoldt i * (Chebyshev.psi (x - i) - (x - i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt i * E := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left
          (herror (x - i) (sub_nonneg.mpr ((mem_range_floor_iff hx i).mp hi))
            (sub_le_self x (Nat.cast_nonneg i))) ArithmeticFunction.vonMangoldt_nonneg
      _ = Chebyshev.psi x * E := by rw [psi_eq_sum_range, Finset.sum_mul]
  have hint : |linearSum - x ^ 2 / 2| ≤ E * x := by
    have hψint : IntervalIntegrable Chebyshev.psi volume 0 x :=
      Chebyshev.psi_mono.intervalIntegrable
    have hidint : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 x :=
      continuous_id.intervalIntegrable _ _
    have hid : (∫ t in (0 : ℝ)..x, t) = x ^ 2 / 2 := by simp
    dsimp only [linearSum]
    rw [sum_linear_eq_integral_psi hx, ← hid, ← intervalIntegral.integral_sub hψint hidint]
    have hnorm : ‖∫ t in (0 : ℝ)..x, Chebyshev.psi t - t‖ ≤ E * |x - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le hx] at ht
      simpa only [Real.norm_eq_abs] using herror t ht.1.le ht.2
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] using hnorm
  have hpsi : Chebyshev.psi x ≤ x + E := by
    linarith [(le_abs_self (Chebyshev.psi x - x)).trans (herror x hx le_rfl)]
  have hsqrt : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  calc
    |G x - x ^ 2 / 2| = |(G x - linearSum) + (linearSum - x ^ 2 / 2)| := by
      congr 1
      ring
    _ ≤ |G x - linearSum| + |linearSum - x ^ 2 / 2| := abs_add_le _ _
    _ ≤ (x + E) * E + E * x := by
      exact add_le_add (hsum.trans (mul_le_mul_of_nonneg_right hpsi hE)) hint
    _ = _ := by
      calc
        _ = 2 * K * (x * Real.sqrt x) * (1 + Real.log (1 + x)) ^ 2 +
            K ^ 2 * (Real.sqrt x) ^ 2 * (1 + Real.log (1 + x)) ^ 4 := by
          dsimp only [E, psiError]
          ring
        _ = _ := by rw [hsqrt, Real.sq_sqrt hx]

end AbelCumulative

namespace AbelWeighted

open ArithmeticFunction Filter MeasureTheory Set
open scoped ArithmeticFunction BigOperators Topology

noncomputable def G (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
    if (i : ℝ) + (j : ℝ) ≤ x then vonMangoldt i * vonMangoldt j else 0

private noncomputable def coeffAt (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  if (p.1 : ℝ) + (p.2 : ℝ) ≤ x then vonMangoldt p.1 * vonMangoldt p.2 else 0

private theorem coeffAt_nonneg (x : ℝ) (p : ℕ × ℕ) : 0 ≤ coeffAt x p := by
  unfold coeffAt
  split_ifs
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

private theorem hasSum_coeffAt (x : ℝ) : HasSum (coeffAt x) (G x) := by
  let s := Finset.range (⌊x⌋₊ + 1)
  have h : HasSum (coeffAt x) (∑ p ∈ s ×ˢ s, coeffAt x p) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    unfold coeffAt
    apply ite_eq_right
    intro hpx
    apply hp
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg p.2)).trans hpx)))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg p.1)).trans hpx)))
  simpa only [Finset.sum_product, G, s, coeffAt] using h

theorem G_nonneg (x : ℝ) : 0 ≤ G x := by
  unfold G
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => coeffAt_nonneg x (i, j)

private theorem vonMangoldt_le_natCast (n : ℕ) : vonMangoldt n ≤ (n : ℝ) :=
  vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))

theorem G_le_floor (x : ℝ) : G x ≤ ((⌊x⌋₊ : ℝ) + 1) ^ 4 := by
  let m := ⌊x⌋₊ + 1
  have h (n : ℕ) (hn : n ∈ Finset.range m) : vonMangoldt n ≤ (m : ℝ) :=
    (vonMangoldt_le_natCast n).trans (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)
  calc
    G x ≤ ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, (m : ℝ) * (m : ℝ) := by
      unfold G
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact mul_le_mul (h i hi) (h j hj) vonMangoldt_nonneg (Nat.cast_nonneg _)
      · positivity
    _ = ((⌊x⌋₊ : ℝ) + 1) ^ 4 := by simp [m]; ring

theorem G_le (x : ℝ) (hx : 0 ≤ x) : G x ≤ (x + 1) ^ 4 :=
  (G_le_floor x).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.floor_le hx) le_rfl) 4)

private theorem coeffAt_measurable (p : ℕ × ℕ) : Measurable (fun x => coeffAt x p) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem G_mono : Monotone G := by
  intro x y hxy
  rw [← (hasSum_coeffAt x).tsum_eq, ← (hasSum_coeffAt y).tsum_eq]
  refine (hasSum_coeffAt x).summable.tsum_le_tsum (fun p => ?_) (hasSum_coeffAt y).summable
  by_cases hp : (p.1 : ℝ) + (p.2 : ℝ) ≤ x
  · simp [coeffAt, hp, hp.trans hxy]
  · simpa only [coeffAt, ite_eq_right hp] using coeffAt_nonneg y p

theorem G_measurable : Measurable G := G_mono.measurable

private theorem integrableOn_G_mul {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Measurable f)
    (hWeighted : IntegrableOn (fun u => (N * u + 1) ^ 4 * ‖f u‖) (Ioi 0)) :
    IntegrableOn (fun u => G (N * u) * f u) (Ioi 0) := by
  apply hWeighted.mono' (((G_measurable.comp (by fun_prop)).mul hf).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  change ‖G (N * u) * f u‖ ≤ (N * u + 1) ^ 4 * ‖f u‖
  rw [norm_mul, Real.norm_of_nonneg (G_nonneg _)]
  exact mul_le_mul_of_nonneg_right (G_le _ (mul_nonneg hN.le (mem_Ioi.mp hu).le)) (norm_nonneg _)

private theorem integral_coeffAt {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hd : Differentiable ℝ w) (hDecay : Tendsto w atTop (𝓝 0))
    (hD : IntegrableOn (deriv w) (Ioi 0)) (p : ℕ × ℕ) :
    (∫ u in Ioi (0 : ℝ), coeffAt (N * u) p * (-deriv w u)) =
      vonMangoldt p.1 * vonMangoldt p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N) := by
  let a : ℝ := ((p.1 : ℝ) + (p.2 : ℝ)) / N
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hfun : (fun u => coeffAt (N * u) p * (-deriv w u)) =
      (Ici a).indicator (fun u => (vonMangoldt p.1 * vonMangoldt p.2) * (-deriv w u)) := by
    funext u
    simp only [coeffAt, indicator_apply, Set.mem_Ici, a]
    simp only [div_le_iff₀ hN, mul_comm u N, ite_mul, zero_mul]
  have hrestrict :
      (volume.restrict (Ioi (0 : ℝ))).restrict (Ici a) = volume.restrict (Ioi a) := by
    rw [Measure.restrict_restrict measurableSet_Ici]
    apply Measure.restrict_congr_set
    filter_upwards [Ioi_ae_eq_Ici (μ := volume) (a := a)] with u hu
    constructor
    · intro h
      exact hu.mpr h.1
    · intro h
      exact ⟨hu.mp h, ha.trans_lt h⟩
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (fun u _ => (hd u).hasDerivAt) (hD.mono_set (fun _ hu => ha.trans_lt hu)) hDecay
  rw [hfun, integral_indicator measurableSet_Ici, hrestrict, integral_const_mul,
    integral_neg, hint, zero_sub, neg_neg]

/-- Abel summation under integrability of the polynomially weighted derivative. -/
theorem hasSum_weighted_of_integrable {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hd : Differentiable ℝ w) (hc : Continuous (deriv w))
    (hDecay : Tendsto w atTop (𝓝 0))
    (hWeighted : IntegrableOn (fun u => (N * u + 1) ^ 4 * |deriv w u|) (Ioi 0)) :
    HasSum (fun p : ℕ × ℕ =>
      vonMangoldt p.1 * vonMangoldt p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N))
      (∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u)) := by
  have hD : IntegrableOn (deriv w) (Ioi 0) := by
    apply hWeighted.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    rw [Real.norm_eq_abs]
    have hbase : (1 : ℝ) ≤ N * u + 1 := by
      linarith [mul_nonneg hN.le (mem_Ioi.mp hu).le]
    have hpow : (1 : ℝ) ≤ (N * u + 1) ^ 4 := by
      simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hbase 4
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (abs_nonneg (deriv w u))
  have hG : IntegrableOn (fun u => G (N * u) * |deriv w u|) (Ioi 0) := by
    apply integrableOn_G_mul hN hc.abs.measurable
    simpa only [Real.norm_eq_abs, abs_abs] using hWeighted
  have hseries : HasSum (fun p : ℕ × ℕ =>
      ∫ u in Ioi (0 : ℝ), coeffAt (N * u) p * (-deriv w u))
      (∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u)) := by
    -- For each u, only pairs in the square of side floor(N*u)+1 contribute.
    refine hasSum_integral_of_dominated_convergence
      (fun p u => coeffAt (N * u) p * |deriv w u|) ?_ ?_ ?_ ?_ ?_
    · intro p
      exact (((coeffAt_measurable p).comp (by fun_prop)).mul
        hc.neg.measurable).aestronglyMeasurable
    · intro p
      exact Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (coeffAt_nonneg _ _)]
    · exact Eventually.of_forall fun u => ((hasSum_coeffAt (N * u)).mul_right |deriv w u|).summable
    · have hfun : (fun u : ℝ => ∑' p : ℕ × ℕ, coeffAt (N * u) p * |deriv w u|) =
          (fun u => G (N * u) * |deriv w u|) :=
        funext fun u => ((hasSum_coeffAt (N * u)).mul_right |deriv w u|).tsum_eq
      rw [hfun]
      exact hG
    · exact Eventually.of_forall fun u => (hasSum_coeffAt (N * u)).mul_right (-deriv w u)
  simpa only [integral_coeffAt hN hd hDecay hD] using hseries

private theorem integrableOn_polynomial_mul_exp (P : Polynomial ℝ) :
    IntegrableOn (fun u : ℝ => P.eval u * Real.exp (20 * (1 - u))) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have h := hP.add hQ
    change IntegrableOn (fun u : ℝ => P.eval u * Real.exp (20 * (1 - u)) +
      Q.eval u * Real.exp (20 * (1 - u))) (Ioi 0) at h
    simpa only [Polynomial.eval_add, add_mul] using h
  | monomial n c =>
    have hs : (-1 : ℝ) < (n : ℝ) :=
      (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg n)
    have h : IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-(20 : ℝ) * u)) (Ioi 0) := by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := 20)
          hs one_pos (by norm_num))
    have hfun : (fun u : ℝ => (Polynomial.monomial n c).eval u * Real.exp (20 * (1 - u))) =
        (fun u : ℝ => (c * Real.exp 20) * (u ^ n * Real.exp (-(20 : ℝ) * u))) := by
      funext u
      rw [Polynomial.eval_monomial, show 20 * (1 - u) = 20 + -(20 : ℝ) * u by ring,
        Real.exp_add]
      ring
    rw [hfun]
    exact h.const_mul _

private theorem integrableOn_weighted_envelope (N : ℝ) :
    IntegrableOn (fun u : ℝ =>
      (N * u + 1) ^ 4 * (Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u))) (Ioi 0) := by
  let P : Polynomial ℝ := (Polynomial.C N * Polynomial.X + 1) ^ 4 *
    (Polynomial.C 80 * Polynomial.X ^ 2 + Polynomial.C (2 * Real.pi) * Polynomial.X)
  have hfun : (fun u : ℝ => P.eval u * Real.exp (20 * (1 - u))) =
      (fun u : ℝ =>
        (N * u + 1) ^ 4 * (Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u))) := by
    funext u
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [← hfun]
  exact integrableOn_polynomial_mul_exp P

private theorem integrableOn_weighted_deriv (N : ℝ) {w : ℝ → ℝ}
    (hc : Continuous (deriv w))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    IntegrableOn (fun u => (N * u + 1) ^ 4 * |deriv w u|) (Ioi 0) := by
  have hMeas : Continuous (fun u : ℝ => (N * u + 1) ^ 4 * |deriv w u|) := by fun_prop
  apply (integrableOn_weighted_envelope N).mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hBound u hu) (by positivity)

/-- The integrand in the weighted Abel formula is integrable on the positive half-line. -/
theorem integrableOn_G_mul_neg_deriv {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hc : Continuous (deriv w))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    IntegrableOn (fun u => G (N * u) * (-deriv w u)) (Ioi 0) := by
  apply integrableOn_G_mul (f := fun u => -deriv w u) hN hc.neg.measurable
  simpa only [Real.norm_eq_abs, abs_neg] using integrableOn_weighted_deriv N hc hBound

/-- The exponential derivative envelope suffices for Abel summation over all pairs. -/
theorem hasSum_weighted {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hd : Differentiable ℝ w) (hc : Continuous (deriv w))
    (hDecay : Tendsto w atTop (𝓝 0))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    HasSum (fun p : ℕ × ℕ =>
      vonMangoldt p.1 * vonMangoldt p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N))
      (∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u)) :=
  hasSum_weighted_of_integrable hN hd hc hDecay (integrableOn_weighted_deriv N hc hBound)

theorem summable_and_tsum_weighted {N : ℝ} (hN : 0 < N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hDecay : Tendsto w atTop (𝓝 0))
    (hBound : ∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :
    (Summable (fun p : ℕ × ℕ =>
      vonMangoldt p.1 * vonMangoldt p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N))) ∧
    (∑' p : ℕ × ℕ, vonMangoldt p.1 * vonMangoldt p.2 * w (((p.1 : ℝ) + (p.2 : ℝ)) / N)) =
      ∫ u in Ioi (0 : ℝ), G (N * u) * (-deriv w u) := by
  have h := hasSum_weighted hN (hw.differentiable one_ne_zero)
    (ContDiff.continuous_deriv_one hw) hDecay hBound
  exact ⟨h.summable, h.tsum_eq⟩

end AbelWeighted

theorem Conjectures.Goldbach.AlpogeRoutePrincipalAbelEffectiveError : (∀ (K N : ℝ), 0 ≤ K → 1 ≤ N →
  (∀ x : ℝ, 0 ≤ x →
    |Chebyshev.psi x-x| ≤ K*Real.sqrt x*(1+Real.log (1+x))^2) →
  let sinc : ℝ → ℝ := fun u =>
    if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
  let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
  let count : ℕ × ℕ → ℝ := fun m =>
    ArithmeticFunction.vonMangoldt m.1 * ArithmeticFunction.vonMangoldt m.2 *
      w (((m.1 : ℝ)+(m.2 : ℝ))/N)
  Summable count ∧
  |(∑' m : ℕ × ℕ, count m)-N^2*(∫ u in Set.Ioi (0 : ℝ), u*w u)| ≤
    2800000*K*N^(3/2 : ℝ)*(1+Real.log N)^2 +
      4700000*K^2*N*(1+Real.log N)^4) := by
  intro K N hK hN hpsi
  change (Summable (fun p : ℕ × ℕ =>
    ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
      SelectorDraft.w (((p.1 : ℝ)+(p.2 : ℝ))/N))) ∧
      |(∑' p : ℕ × ℕ, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        SelectorDraft.w (((p.1 : ℝ)+(p.2 : ℝ))/N)) -
          N^2*(∫ u in Set.Ioi (0 : ℝ), u*SelectorDraft.w u)| ≤
          2800000*K*N^(3/2 : ℝ)*(1+Real.log N)^2 +
          4700000*K^2*N*(1+Real.log N)^4
  have hNp : 0 < N := by linarith
  have hD : Differentiable ℝ SelectorDraft.w := SelectorDraft.w_hasDeriv
  have hC := SelectorDraft.w_deriv_cont
  have hB := SelectorDraft.w_deriv_bound
  have hDecay := AbelBoundary.w_tendsto SelectorDraft.w SelectorDraft.w_abs_bound
  have hSum := AbelWeighted.hasSum_weighted hNp hD hC hDecay hB
  have hI := AbelBoundary.ideal SelectorDraft.w (deriv SelectorDraft.w)
    (fun u => (hD u).hasDerivAt) hC SelectorDraft.w_abs_bound hB
  have hm1 := SelectorMoments.first (deriv SelectorDraft.w) hC hB
  have hm2 := SelectorMoments.second (deriv SelectorDraft.w) hC hB
  refine ⟨hSum.summable, ?_⟩
  rw [hSum.tsum_eq]
  calc
    _ = |(∫ u in Set.Ioi (0 : ℝ), AbelWeighted.G (N*u)*(-deriv SelectorDraft.w u)) -
      N^2/2*(∫ u in Set.Ioi (0 : ℝ), u^2*(-deriv SelectorDraft.w u))| := by
      rw [hI.2]
      congr 1
      ring
    _ ≤ _ := AbelJoin.integrated_error AbelWeighted.G (deriv SelectorDraft.w) K N hK hN
      (fun x hx => AbelCumulative.bound K x hK hx hpsi)
      (AbelWeighted.integrableOn_G_mul_neg_deriv hNp hC hB)
      hI.1 hm1.1 hm2.1 hm1.2 hm2.2
