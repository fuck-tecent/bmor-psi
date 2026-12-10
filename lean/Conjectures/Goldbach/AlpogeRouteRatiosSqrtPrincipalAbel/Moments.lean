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
namespace SqrtAbelMoments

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
  | 3 => 88 / 63
  | 4 => 387 / 14
  | 5 => 2963 / 21
  | 6 => 25811 / 126
  | 7 => 90
  | _ => 0

private noncomputable def secondCoefficients : ℕ → ℝ
  | 3 => 44 / 7
  | 4 => 736 / 7
  | 5 => 2504 / 7
  | 6 => 3536 / 7
  | 7 => 2284 / 7
  | 8 => 80
  | _ => 0

private noncomputable def bound (coefficients : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp 20 * (∑ k ∈ Finset.range 9, coefficients k * atom k u)

private theorem bound_integrable (coefficients : ℕ → ℝ) :
    IntegrableOn (bound coefficients) (Ioi 0) := by
  exact (integrable_finsetSum _ (fun k _ =>
    (atom_integrable k).const_mul (coefficients k))).const_mul (Real.exp 20)

private theorem bound_integral (coefficients : ℕ → ℝ) :
    (∫ u in Ioi (0 : ℝ), bound coefficients u) =
      Real.exp 20 * (∑ k ∈ Finset.range 9, coefficients k * ((k.factorial : ℝ) / 20 ^ (k + 1))) := by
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
        ((1 + u) ^ 2 * (u^2 * (2/9 + 9/8 * u)) * (80 * u^2 + (44/7) * u)) := by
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
        ((1 + u) ^ 4 * u^2 * (80 * u^2 + (44/7) * u)) := by
  have h : Real.exp (20 * (1-u)) = Real.exp 20 * Real.exp (-(20*u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  norm_num [bound, Finset.sum_range_succ, secondCoefficients, atom]
  ring

private theorem rpow_bound {u : ℝ} (hu : 0 < u) :
    u ^ (5/2 : ℝ) ≤ u^2 * (2/9 + 9/8 * u) := by
  have hp : u ^ (5/2 : ℝ) = u^2 * Real.sqrt u := by
    rw [show (5/2:ℝ) = (2:ℝ)+1/2 by norm_num,Real.rpow_add hu,Real.rpow_two,←Real.sqrt_eq_rpow]
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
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
    IntegrableOn (fun u : ℝ => (1+u)^2 * u^(5/2 : ℝ) * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^2 * u^(5/2 : ℝ) * |v u|) ≤ 320000 := by
  have h₁ : IntegrableOn (fun u : ℝ => (1+u)^2 * u^(5/2 : ℝ) * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^2 * u^(5/2 : ℝ) * |v u|) ≤
      ∫ u in Ioi (0 : ℝ), bound firstCoefficients u := by
    apply dominate (g := bound firstCoefficients) (by fun_prop)
      (bound_integrable firstCoefficients) (fun u hu => by positivity)
    intro u hu
    rw [first_formula]
    calc
      _ ≤ (1+u)^2 * u^(5/2 : ℝ) *
        (Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :=
          mul_le_mul_of_nonneg_left (hv u hu) (by positivity)
      _ = Real.exp (20*(1-u)) * ((1+u)^2 * u^(5/2 : ℝ) * (80*u^2+2*Real.pi*u)) := by ring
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
    IntegrableOn (fun u : ℝ => (1+u)^4 * u^2 * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^4 * u^2 * |v u|) ≤ 1030000 := by
  have h₁ : IntegrableOn (fun u : ℝ => (1+u)^4 * u^2 * |v u|) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), (1+u)^4 * u^2 * |v u|) ≤
      ∫ u in Ioi (0 : ℝ), bound secondCoefficients u := by
    apply dominate (g := bound secondCoefficients) (by fun_prop)
      (bound_integrable secondCoefficients) (fun u hu => by positivity)
    intro u hu
    rw [second_formula]
    calc
      _ ≤ (1+u)^4 * u^2 *
        (Real.exp (20*(1-u)) * (80*u^2+2*Real.pi*u)) :=
          mul_le_mul_of_nonneg_left (hv u hu) (by positivity)
      _ = Real.exp (20*(1-u)) * ((1+u)^4 * u^2 * (80*u^2+2*Real.pi*u)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left (pi_bound hu) (by positivity)
  refine ⟨h₁.1, h₁.2.trans ?_⟩
  rw [bound_integral]
  norm_num [Finset.sum_range_succ, secondCoefficients, Nat.factorial]
  nlinarith [exp_twenty_lt]

end SqrtAbelMoments
