import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxMellin
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxWeights
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxPowers

/-!
An explicit error bound for Borwein's Chebyshev approximation on the critical line.
The Mellin transform of the residual kernel is dominated by the Euler integral at
one half. Euler's reflection formula bounds the loss from dividing by the gamma factor.
-/

noncomputable section

open Complex MeasureTheory Set
open scoped Real ComplexConjugate

namespace CesOsc.ZetaApprox

private theorem hasMellin_finset {s : ℂ} (S : Finset ℕ) (F : ℕ → ℝ → ℂ) (m : ℕ → ℂ)
    (h : ∀ j, HasMellin (F j) s (m j)) :
    HasMellin (fun t => ∑ j ∈ S, F j t) s (∑ j ∈ S, m j) := by
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← (h j).2, ← ih.2]
    exact hasMellin_add (h j).1 ih.1

private def expTerm (n j : ℕ) (t : ℝ) : ℂ :=
  (sweight n j : ℂ) * (↑(Real.exp (-t) ^ (j + 1)) : ℂ)

private theorem hasMellin_expTerm (n j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (expTerm n j) s (Gamma s * ((sweight n j : ℂ) * ((j : ℂ) + 1) ^ (-s))) := by
  let f := fun t : ℝ => (Real.exp (-t) : ℂ)
  have hf : MellinConvergent f s := by
    simpa only [MellinConvergent, smul_eq_mul, f, mul_comm] using
      GammaIntegral_convergent hs
  have hf' : mellin f s = Gamma s := by rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have h := hasMellin_const_smul ((MellinConvergent.comp_mul_left hj).mpr hf)
    (sweight n j : ℂ)
  rw [mellin_comp_mul_left f s hj, hf'] at h
  simp only [f, smul_eq_mul, ← mul_neg, Real.exp_nat_mul, ofReal_natCast] at h
  simp only [Nat.cast_add, Nat.cast_one] at h
  convert h using 1
  · rfl
  ring

private def residual (n : ℕ) (t : ℝ) : ℂ :=
  (denom n : ℂ) * kernel t - ∑ j ∈ Finset.range n, expTerm n j t

private theorem residual_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖residual n t‖ ≤ Real.exp (-t) := by
  let x := Real.exp (-t)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx' : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have hh := congrArg ((↑) : ℝ → ℂ) (kernel_eq n hx)
  have hr : residual n t =
      kernel t * (↑(∑ k ∈ Finset.range (n + 1), (coeff n k : ℝ) * (-x) ^ k) : ℂ) := by
    simpa only [residual, expTerm, kernel, x, ofReal_sub, ofReal_mul, ofReal_sum,
      ofReal_intCast, ofReal_natCast] using hh
  rw [hr, norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (coeff_abs_le_one n hx hx')).trans (kernel_le t)

private theorem mellin_residual (n : ℕ) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    mellin (residual n) s = Gamma s * ((denom n : ℂ) * eta s - approx n s) := by
  have h₁ := hasMellin_const_smul (kernel_convergent hs) (denom n : ℂ)
  have h₂ := hasMellin_finset (Finset.range n) (expTerm n) _ (fun j => hasMellin_expTerm n j hs)
  have h := (hasMellin_sub h₁.1 h₂.1).2
  rw [h₁.2, h₂.2, mellin_kernel hs hs', ← Finset.mul_sum] at h
  refine h.trans ?_
  simp only [smul_eq_mul, approx]
  ring

private theorem rho_re (u : ℝ) : (rho u).re = 1 / 2 := by simp [rho]

private theorem residual_bound (n : ℕ) (u : ℝ) :
    ‖mellin (residual n) (rho u)‖ ≤ √π := by
  rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num), mellin]
  refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent (by norm_num)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, rho_re, mul_comm]
  exact mul_le_mul_of_nonneg_right (residual_le n ht) (Real.rpow_nonneg (le_of_lt ht) _)

theorem gamma_norm_sq (u : ℝ) : ‖Gamma (rho u)‖ ^ 2 = π / Real.cosh (π * u) := by
  have h₁ : 1 - rho u = conj (rho u) := by
    simp only [rho, map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
    ring
  have h₂ : Complex.sin (π * rho u) = (Real.cosh (π * u) : ℂ) := by
    rw [show (π : ℂ) * rho u = (π : ℂ) / 2 + ((π * u : ℝ) : ℂ) * I by
      rw [rho, ofReal_mul]
      ring, sin_add, sin_pi_div_two, cos_pi_div_two, cos_mul_I, ofReal_cosh]
    ring
  have h := congrArg (fun z : ℂ => ‖z‖) (Gamma_mul_Gamma_one_sub (rho u))
  simp only [h₁, h₂, Gamma_conj, norm_mul, norm_conj, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)] at h
  exact (sq _).trans h

private theorem gamma_norm_bound (u : ℝ) :
    √π ≤ ‖Gamma (rho u)‖ * Real.exp (π * |u| / 2) := by
  have h : Real.cosh (π * u) ≤ Real.exp (π * |u|) := by
    rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self (π * u)),
      Real.exp_le_exp.mpr (neg_le_abs (π * u))]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, gamma_norm_sq, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
  calc
    π = π / Real.cosh (π * u) * Real.cosh (π * u) :=
      (div_mul_cancel₀ _ (Real.cosh_pos _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h
      (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)

/-- Uniform Mellin remainder on the critical line, before dividing by the common
integer denominator. -/
theorem error (n : ℕ) (u : ℝ) :
    ‖(denom n : ℂ) * eta (rho u) - approx n (rho u)‖ ≤ Real.exp (π * |u| / 2) := by
  have hs : 0 < (rho u).re := by rw [rho_re]; norm_num
  have hs' : (rho u).re < 1 := by rw [rho_re]; norm_num
  have h := residual_bound n u
  rw [mellin_residual n hs hs', norm_mul] at h
  exact le_of_mul_le_mul_left (h.trans (gamma_norm_bound u))
    (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hs))

/-- A power-of-two bound convenient for fixed-point evaluation. -/
theorem error_pow {n b : ℕ} {u : ℝ} (hu : 227 * |u| ≤ 100 * (b : ℝ)) :
    ‖(denom n : ℂ) * eta (rho u) - approx n (rho u)‖ ≤ 2 ^ b := by
  refine (error n u).trans ?_
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (abs_nonneg u)
  have hlog := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg b)
  have h : π * |u| / 2 ≤ (b : ℝ) * Real.log 2 := by linarith [abs_nonneg u]
  simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
    Real.exp_le_exp.mpr h

end CesOsc.ZetaApprox
