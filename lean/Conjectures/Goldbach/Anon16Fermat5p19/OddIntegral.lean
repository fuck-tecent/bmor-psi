import Conjectures.Goldbach.Anon16Fermat5p19.ArchEstimate
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace Fermat519.Analytic

open Real MeasureTheory Set

theorem integral_x_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ x in Ioi (0:ℝ), x * exp (-(r*x)) = 1 / r^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hr
  have hΓ : Gamma 2 = 1 := by
    simpa [← one_add_one_eq_two] using Real.Gamma_add_one (s := 1) one_ne_zero
  have hp : (1/r)^(2:ℝ) = 1/r^2 := by
    simp
  simpa only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, hΓ, hp, mul_one] using h

theorem integrableOn_x_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => x * exp (-(r*x))) (Ioi (0:ℝ)) := by
  by_contra h
  exact (show (1:ℝ)/r^2 ≠ 0 by positivity) ((integral_x_exp_neg_mul hr).symm.trans
    (integral_undef h))

private theorem odd_zeta_two :
    HasSum (fun n : ℕ => 1 / (↑(2*n+1):ℝ)^2) (π^2/8) := by
  have he : HasSum (fun n : ℕ => 1 / (↑(2*n):ℝ)^2) ((1/4)*(π^2/6)) := by
    apply (hasSum_zeta_two.mul_left (1/4)).congr_fun
    intro n
    push_cast
    rw [mul_pow, div_mul_div_comm]
    norm_num
  have ho : Summable (fun n : ℕ => 1 / (↑(2*n+1):ℝ)^2) :=
    hasSum_zeta_two.summable.comp_injective (i := fun n => 2*n+1)
      (by intro a b h; dsimp at h; omega)
  have hsum := tsum_even_add_odd (f := fun n : ℕ => 1 / (n:ℝ)^2) he.summable ho
  rw [he.tsum_eq, hasSum_zeta_two.tsum_eq] at hsum
  have h : (∑' n : ℕ, 1 / (↑(2*n+1):ℝ)^2) = π^2/8 := by linarith
  exact h ▸ ho.hasSum

private noncomputable def oddKernel (n : ℕ) (x : ℝ) :=
  x * exp (-(↑(2*n+1) * x))

private theorem hasSum_oddKernel {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => oddKernel n x) (x * oddExp x) := by
  have hlt : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsq : exp (-x)^2 < 1 := by nlinarith [exp_pos (-x)]
  have hg := ((hasSum_geometric_of_lt_one (sq_nonneg _) hsq).mul_left (exp (-x))).mul_left x
  rw [oddExp, div_eq_mul_inv]
  apply hg.congr_fun
  intro n
  unfold oddKernel
  rw [show -(↑(2*n+1) * x) = ↑(2*n+1) * (-x) by ring,
    Real.exp_nat_mul, pow_succ', pow_mul]

theorem integral_x_oddExp :
    ∫ x in Ioi (0:ℝ), x * oddExp x = π^2/8 := by
  have hi (n : ℕ) : IntegrableOn (oddKernel n) (Ioi 0) :=
    integrableOn_x_exp_neg_mul (r := ↑(2*n+1)) (by positivity)
  have hsum : HasSum (fun n => ∫ x in Ioi (0:ℝ), oddKernel n x) (π^2/8) := by
    apply odd_zeta_two.congr_fun
    intro n
    exact integral_x_exp_neg_mul (r := ↑(2*n+1)) (by positivity)
  have hs : Summable (fun n => ∫ x in Ioi (0:ℝ), ‖oddKernel n x‖) := by
    apply hsum.summable.congr
    intro n
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have h : 0 < x := hx
    exact (Real.norm_of_nonneg (mul_nonneg h.le (exp_pos _).le)).symm
  calc
    _ = ∫ x in Ioi (0:ℝ), ∑' n, oddKernel n x := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro x hx
      exact (hasSum_oddKernel hx).tsum_eq.symm
    _ = _ := (integral_tsum_of_summable_integral_norm hi hs).symm.trans hsum.tsum_eq

theorem integrableOn_x_oddExp :
    IntegrableOn (fun x => x * oddExp x) (Ioi (0:ℝ)) := by
  by_contra h
  exact (show π^2/8 ≠ 0 by positivity) (integral_x_oddExp.symm.trans (integral_undef h))

end Fermat519.Analytic
