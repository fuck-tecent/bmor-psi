import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtDirich
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtDirCont

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This adaptation selects dependencies, reorganizes declarations and supports version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

private lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [intervalIntegral.integral_const]
  · have hk_ne : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) / ((k : ℂ) * Complex.I))
      (f' := fun θ : ℝ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I))
      (fun θ _ => by
        have h1 : HasDerivAt (fun x : ℝ => ((k : ℂ) * (x : ℂ)) * Complex.I) ((k : ℂ) * Complex.I) θ := by
          have ha : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := by simpa using (hasDerivAt_id θ).ofReal_comp
          simpa [mul_one] using (ha.const_mul (k : ℂ)).mul_const Complex.I
        have h2 := h1.cexp.div_const ((k : ℂ) * Complex.I)
        convert h2 using 1
        field_simp [hk_ne])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2pi : Complex.exp (((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I) = 1 := by
      have h1 : ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    rw [hftc, h2pi, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self]

private lemma bessel_circle_holomorphic {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (M : ℕ) :
    let a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
    2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  dsimp only
  set a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
  set f : ℝ → ℂ := fun θ => deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  set S : ℝ → ℂ := fun θ =>
    ∑ k ∈ Finset.Icc 1 M, ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) *
      Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
  -- Step 1: Fourier coefficient of `f` at frequency `k - 1` equals `k * a k * ρ^(k - 1)` by Cauchy's formula
  have hcoeff : ∀ k ∈ Finset.Icc 1 M,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hGan : AnalyticOnNhd ℂ G (Metric.ball 0 1) := hG.analyticOnNhd Metric.isOpen_ball
    have hG'diff : DifferentiableOn ℂ (deriv G) (Metric.closedBall 0 ρ) :=
      hGan.deriv.differentiableOn.mono (Metric.closedBall_subset_ball hρ1)
    have hderiv_k : iteratedDeriv (k - 1) (deriv G) 0 = iteratedDeriv k G 0 := by
      have h1 : iteratedDeriv (k - 1 + 1) G = iteratedDeriv (k - 1) (deriv G) :=
        iteratedDeriv_succ' (f := G) (n := k - 1)
      rw [← h1, Nat.sub_add_cancel hk1]
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hcoeff_cauchy :
        ((k - 1).factorial : ℂ)⁻¹ * iteratedDeriv (k - 1) (deriv G) 0 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (∮ z in C(0, ρ), (z - 0)⁻¹ ^ (k - 1 + 1) * deriv G z) := by
      have hq := (hG'diff.diffContOnCl_ball subset_rfl).circleIntegral_one_div_sub_center_pow_smul hρ0 (k - 1)
      simp only [smul_eq_mul, one_div, ← inv_pow] at hq
      rw [hq]
      have hfac_ne : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
      field_simp [h2pi_ne, hfac_ne]
    -- Convert `∮ z in C(0, ρ), z⁻¹^k * deriv G z` to `∫_0^{2π} f θ * exp(-i (k-1) θ) dθ`
    have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ0
    have hcirc : (∮ z in C(0, ρ), (z - 0)⁻¹ ^ (k - 1 + 1) * deriv G z) =
        Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [circleMap, zero_add, sub_zero, deriv_circleMap, smul_eq_mul, f]
      have hexp_inv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (k - 1) =
          Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
        congr 1; ring
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [mul_inv, mul_pow, pow_succ, pow_succ]
      calc
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            (((ρ : ℂ)⁻¹ ^ (k - 1) * (ρ : ℂ)⁻¹) *
              ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (k - 1) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = Complex.I * ((ρ : ℂ)⁻¹ ^ (k - 1)) *
                (deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (k - 1)) *
                ((ρ : ℂ) * (ρ : ℂ)⁻¹) *
                (Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by ring
        _ = Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ *
              (deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) := by
              rw [mul_inv_cancel₀ hρ_ne, mul_inv_cancel₀ hexp_ne, mul_one, mul_one, inv_pow, hexp_inv]
    rw [hcirc, hderiv_k] at hcoeff_cauchy
    have hfac_eq : (k : ℂ) * ((k.factorial : ℂ)⁻¹) = ((k - 1).factorial : ℂ)⁻¹ := by
      have hk_eq : k.factorial = k * (k - 1).factorial := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hk1]
      rw [hk_eq]
      push_cast
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hf0 : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
      field_simp [hk0, hf0]
    have hpow_ne : (ρ : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hρ_ne
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    set I0 : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))
    have h1 : ((k : ℂ) * a k) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * (Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ * I0) := by
      dsimp [a]
      rw [← mul_assoc, hfac_eq]
      exact hcoeff_cauchy
    calc
      I0 = ((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ (k - 1)) *
              ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ * I0)) := by
            push_cast
            field_simp [h2pi_ne, hI_ne, hpow_ne]
      _ = ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) := by
            rw [← h1]; ring
  -- Step 2: Bessel expansion `0 ≤ ∫ ‖f θ - S θ‖² dθ = ∫ ‖f‖² - 2π ∑ k² ‖a k‖² ρ^(2(k-1))`
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hmaps : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ1
    exact ((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).comp_continuous h1 hmaps
  have hS_cont : Continuous S := by
    refine continuous_finsetSum _ (fun k _ => ?_)
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ - S θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have hexpand : ∀ θ : ℝ,
      ‖f θ - S θ‖ ^ 2 = ‖f θ‖ ^ 2 - 2 * (f θ * star (S θ)).re + ‖S θ‖ ^ 2 := fun θ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ * star (S θ)) =
      (((2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ)) : ℂ) := by
    have hterm : ∀ θ : ℝ, f θ * star (S θ) =
        ∑ k ∈ Finset.Icc 1 M,
          star ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) *
            (f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) := fun θ => by
      dsimp [S]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
          -((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj, ← Complex.star_def]
      ring
    simp_rw [hterm]
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          star ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) *
            (f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) =
        ∑ k ∈ Finset.Icc 1 M,
          ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [intervalIntegral.integral_const_mul, hcoeff k hk]
      set c := (k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))
      have hcs : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]
        have h1 := Complex.mul_conj c
        rw [Complex.normSq_eq_norm_sq] at h1; exact h1
      have hcnorm : ‖c‖ ^ 2 = (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
        dsimp [c]
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) 2]
      calc
        star c * (((2 * Real.pi : ℝ) : ℂ) * c)
            = ((2 * Real.pi : ℝ) : ℂ) * (star c * c) := by ring
        _ = ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ) : ℂ) := by
              rw [hcs, hcnorm]
    rw [hsum_eq, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  have hSsq : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
    have hcomplex : ∫ θ in (0 : ℝ)..(2 * Real.pi), (S θ * star (S θ)) =
        (((2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ)) : ℂ) := by
      have hexp : ∀ θ : ℝ, S θ * star (S θ) =
          ∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 M,
            (((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1))) *
              Complex.exp (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := fun θ => by
        dsimp [S]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ ((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
            -((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [hconj, ← Complex.star_def]
        have he : Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) *
            Complex.exp (-((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) =
            Complex.exp (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          ((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) *
              (star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1)) *
                Complex.exp (-((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)))
              = (((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1))) *
                  (Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) *
                    Complex.exp (-((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) := by ring
          _ = _ := by rw [he]
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum (fun k _ =>
        (continuous_finsetSum _ (fun l _ => by fun_prop)).intervalIntegrable _ _)]
      have hinner : ∀ k ∈ Finset.Icc 1 M,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ l ∈ Finset.Icc 1 M,
            (((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1))) *
              Complex.exp (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I)) =
          ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ) : ℂ) := by
        intro k hk
        rw [intervalIntegral.integral_finsetSum (fun l _ => by
          exact (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _)]
        rw [Finset.sum_eq_single k]
        · rw [intervalIntegral.integral_const_mul]
          have h0 := integral_exp_int_mul_I ((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)))
          simp only [sub_self, Int.cast_zero, ↓reduceIte] at h0
          rw [show ((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) : ℂ)) = (((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) : ℤ) : ℂ)) by push_cast; rfl]
          rw [integral_exp_int_mul_I]
          simp only [sub_self, ↓reduceIte]
          set c := (k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))
          have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            have h1 := Complex.mul_conj c; rw [Complex.normSq_eq_norm_sq] at h1; exact h1
          have hcnorm : ‖c‖ ^ 2 = (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
            dsimp [c]
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hρ0), mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) 2]
          rw [hcs, hcnorm, mul_comm]
        · intro l hl hlk
          rw [intervalIntegral.integral_const_mul]
          rw [show ((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ)) = (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℤ) : ℂ)) by push_cast; rfl]
          rw [integral_exp_int_mul_I]
          have hne : ((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) ≠ 0 := by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
            omega
          rw [ite_eq_right hne, mul_zero]
        · intro hk'; exact absurd hk hk'
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    have hre := congr_arg Complex.re hcomplex
    change Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * star (S θ)) = _ at hre
    rw [Complex.ofReal_re, ← Complex.reCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hre
    rw [← hre]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have h1 := Complex.mul_conj (S θ)
    rw [Complex.normSq_eq_norm_sq] at h1
    simp only [Complex.reCLM_apply, Complex.star_def, h1, Complex.ofReal_re]
  have hcross_re : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ * star (S θ)).re =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
    have hre := congr_arg Complex.re hcross
    change Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * star (S θ)) = _ at hre
    rw [Complex.ofReal_re, ← Complex.reCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hre
    exact hre
  simp_rw [hexpand] at hnonneg
  have hi1 : IntervalIntegrable (fun θ => ‖f θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hf_cont.norm.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => 2 * (f θ * star (S θ)).re) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp (hf_cont.mul (Complex.continuous_conj.comp hS_cont)))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ => ‖S θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hS_cont.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, hcross_re, hSsq] at hnonneg
  linarith

lemma integral_pow_real (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, x ^ n) = (b ^ (n + 1) - a ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := fun x _ => by
    have h1 := (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ)
    refine h1.congr_deriv ?_
    simp [mul_div_cancel_left₀ _ hn']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow n).intervalIntegrable a b)
  rw [hftc, sub_div]

private lemma continuousOn_intervalIntegral_of_continuousOn {a b c d : ℝ} (_hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x : ℝ => ∫ y in c..d, F (x, y)) (Set.Icc a b) := by
  have heq : (fun x : ℝ => ∫ y in c..d, F (x, y)) = fun x : ℝ => ∫ y in Set.Ioc c d, F (x, y) :=
    funext fun x => intervalIntegral.integral_of_le hcd
  rw [heq]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro x hx
    exact (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx, Set.Ioc_subset_Icc_self hy⟩)).aestronglyMeasurable measurableSet_Ioc
  · intro x hx
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
      hM (x, y) ⟨hx, Set.Ioc_subset_Icc_self hy⟩
  · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
      hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, Set.Ioc_subset_Icc_self hy⟩)

set_option maxHeartbeats 650000 in
lemma dirichlet_annulus_taylor_parseval {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr1 : r < 1) (M : ℕ) :
    let a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
    Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖a k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
      ∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, ‖deriv G w‖ ^ 2 := by
  dsimp only
  set a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
  have hG'cont : ContinuousOn (fun w => ((‖deriv G w‖ ^ 2 : ℝ) : ℂ)) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r} :=
    Complex.continuous_ofReal.comp_continuousOn
      (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.mono
        (fun w hw => by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hw.2 hr1)).norm.pow 2)
  have hpol := integral_annulus_polar hr₀ hr₀r _ hG'cont
  have hpol_re := congr_arg Complex.re hpol
  have hlhs_re : (∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, ((‖deriv G w‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, ‖deriv G w‖ ^ 2 := by
    have hint : IntegrableOn (fun w => ‖deriv G w‖ ^ 2) {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r} volume := by
      have hc : ContinuousOn (fun w => ‖deriv G w‖ ^ 2) (Metric.closedBall 0 r) :=
        (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.mono
          (Metric.closedBall_subset_ball hr1)).norm.pow 2)
      exact (hc.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
        (fun w hw => by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hw.2)
    change (∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, Complex.ofRealCLM (‖deriv G w‖ ^ 2)).re = _
    rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, Complex.ofReal_re]
  rw [hlhs_re] at hpol_re
  have hrhs_re : (∫ ρ in r₀..r, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((ρ : ℝ) : ℂ) * ((‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ ρ in r₀..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
    have hinner : ∀ ρ ∈ Set.uIcc r₀ r,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((ρ : ℝ) : ℂ) * ((‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) =
        (((ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ)) : ℂ) := by
      intro ρ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Complex.ofReal_mul]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hrhs_re] at hpol_re
  rw [hpol_re]
  have hcont_ρ_all : ContinuousOn (fun ρ : ℝ => ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) (Set.uIcc r₀ r) := by
    rw [Set.uIcc_of_le (le_of_lt hr₀r)]
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ => ‖deriv G ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2)
        (Set.Icc r₀ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc r₀ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball 0 1) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hr₀ h1)),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hr1
      exact (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const))).continuousOn hmaps).norm.pow 2
    have hslice := continuousOn_intervalIntegral_of_continuousOn
      (F := fun p : ℝ × ℝ =>
        ‖deriv G ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2)
      hr₀r.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hcont2
    exact continuousOn_id.mul hslice
  have hmono :
      ∫ ρ in r₀..r, (2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * k - 1)) ≤
      ∫ ρ in r₀..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (le_of_lt hr₀r)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hcont_ρ_all.intervalIntegrable ?_
    · intro ρ hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀ hρ.1
      have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ.2 hr1
      have hb := bessel_circle_holomorphic hG hρ_pos hρ_lt1 M
      have hmul := mul_le_mul_of_nonneg_left hb (le_of_lt hρ_pos)
      have hpow : ρ * (2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1))) =
          2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * k - 1) := by
        rw [← mul_assoc, mul_comm ρ (2 * Real.pi), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpe : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [hpe, pow_succ]
        ring
      linarith
  have heval :
      (∫ ρ in r₀..r, (2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * k - 1))) =
        Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖a k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [show (2 * Real.pi) = Real.pi * 2 by ring, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul]
    have hpow_int : (∫ ρ in r₀..r, ρ ^ (2 * k - 1)) = (r ^ (2 * k) - r₀ ^ (2 * k)) / (2 * (k : ℝ)) := by
      have h1 := integral_pow_real r₀ r (2 * k - 1)
      have h2 : 2 * k - 1 + 1 = 2 * k := by omega
      rw [h2] at h1
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
    rw [hpow_int]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk_ne]
  linarith

lemma parseval_laurent_boundary {N : ℕ} (c : ℕ → ℂ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let g : ℂ → ℂ := fun ζ => (∑ n ∈ Finset.Icc 1 N, c n * ζ⁻¹ ^ n) + H ζ
    (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        star (g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re ≤
      Real.pi * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 * t⁻¹ ^ (2 * n) := by
  dsimp only
  set P : ℂ → ℂ := fun ζ => ∑ n ∈ Finset.Icc 1 N, c n * ζ⁻¹ ^ n
  set g : ℂ → ℂ := fun ζ => P ζ + H ζ
  have hHan : AnalyticOnNhd ℂ H (Metric.ball 0 1) := hH.analyticOnNhd Metric.isOpen_ball
  -- Taylor local sums `H_M` of `H` converge uniformly with derivative to `H, deriv H` on `sphere 0 t`
  set a : ℕ → ℂ := fun l => ((l.factorial : ℂ)⁻¹) * iteratedDeriv l H 0
  set HM : ℕ → ℂ → ℂ := fun M ζ => ∑ l ∈ Finset.range (M + 1), a l * ζ ^ l
  set HM' : ℕ → ℂ → ℂ := fun M ζ => ∑ l ∈ Finset.Icc 1 M, ((l : ℂ) * a l) * ζ ^ (l - 1)
  have hP'_eq : ∀ ζ : ℂ, ζ ≠ 0 →
      deriv P ζ = ∑ n ∈ Finset.Icc 1 N, (-(n : ℂ) * c n) * ζ⁻¹ ^ (n + 1) := by
    intro ζ hζ
    have hd : HasDerivAt P (∑ n ∈ Finset.Icc 1 N, (-(n : ℂ) * c n) * ζ⁻¹ ^ (n + 1)) ζ := by
      refine HasDerivAt.fun_sum (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h1 : HasDerivAt (fun z : ℂ => z⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ
      have h2 := (h1.fun_pow n).const_mul (c n)
      refine h2.congr_deriv ?_
      rw [inv_pow, inv_pow]
      have hpow : ζ ^ (n - 1) * ζ ^ 2 = ζ ^ (n + 1) := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      field_simp [hζ]
      linear_combination (n : ℂ) * c n * hpow
    exact hd.deriv
  -- Exact identity for finite truncation `P + HM M`:
  have htrunc : ∀ M : ℕ,
      (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))).re =
      Real.pi * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 * t⁻¹ ^ (2 * n) -
        ∑ l ∈ Finset.Icc 1 M, (l : ℝ) * ‖a l‖ ^ 2 * t ^ (2 * l)) := by
    intro M
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    -- Write `(t e^{iθ}) * (P' + HM')` and `star(P + HM)` as finite Fourier sums over `ℤ`
    set idx : Finset ℤ := (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)) ∪
      (Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))
    let coeff : ℤ → ℂ := fun k =>
      if k < 0 then c k.natAbs * (t : ℂ)⁻¹ ^ k.natAbs
      else a k.toNat * (t : ℂ) ^ k.toNat
    have hval_sum : ∀ θ : ℝ,
        P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ∑ k ∈ idx, coeff k * Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) := by
      intro θ
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)))
          ((Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨n, hn, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨l, _, hnl⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        omega
      dsimp [idx]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun n₁ _ n₂ _ h => by omega),
        Finset.sum_image (fun l₁ _ l₂ _ h => by omega)]
      congr 1
      · refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        dsimp [coeff]
        rw [ite_eq_left (by omega : -(n : ℤ) < 0)]
        have habs : (-(n : ℤ)).natAbs = n := by omega
        rw [habs, mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        push_cast; ring_nf
      · dsimp [HM]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp [coeff]
        rw [ite_eq_right (by omega : ¬ (l : ℤ) < 0), mul_pow, ← Complex.exp_nat_mul]
        push_cast; ring_nf
    have hderiv_sum : ∀ θ : ℝ,
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∑ k ∈ idx, ((k : ℂ) * coeff k) * Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) := by
      intro θ
      set ζ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hζ_ne : ζ ≠ 0 := mul_ne_zero ht_ne (Complex.exp_ne_zero _)
      rw [hP'_eq ζ hζ_ne, mul_add]
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)))
          ((Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨n, hn, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨l, _, hnl⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        omega
      dsimp [idx]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun n₁ _ n₂ _ h => by omega),
        Finset.sum_image (fun l₁ _ l₂ _ h => by omega)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        dsimp [coeff]
        rw [ite_eq_left (by omega : -(n : ℤ) < 0)]
        have habs : (-(n : ℤ)).natAbs = n := by omega
        rw [habs, pow_succ, show ζ * (-(n : ℂ) * c n * (ζ⁻¹ ^ n * ζ⁻¹)) =
          (-(n : ℂ) * c n) * ζ⁻¹ ^ n * (ζ * ζ⁻¹) by ring, mul_inv_cancel₀ hζ_ne, mul_one]
        dsimp [ζ]
        rw [mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        push_cast; ring_nf
      · dsimp [HM']
        rw [Finset.mul_sum, Finset.sum_range_succ']
        simp only [Nat.cast_zero, Int.cast_zero, zero_mul, add_zero]
        have hbij : ∑ l ∈ Finset.Icc 1 M, ζ * ((l : ℂ) * a l * ζ ^ (l - 1)) =
            ∑ l ∈ Finset.range M, ζ * (((l + 1 : ℕ) : ℂ) * a (l + 1) * ζ ^ l) := by
          refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
          · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
          · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
          · intro l hl; rw [Finset.mem_range] at hl
            exact ⟨l + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l hl; rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel hl.1]
        rw [hbij]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp [coeff]
        have hnot : ¬ ((l : ℤ) + 1) < 0 := by omega
        rw [ite_eq_right hnot]
        have hpow : ζ * (((l + 1 : ℕ) : ℂ) * a (l + 1) * ζ ^ l) =
            ((l + 1 : ℕ) : ℂ) * a (l + 1) * ζ ^ (l + 1) := by rw [pow_succ]; ring
        rw [hpow]
        dsimp [ζ]
        rw [mul_pow, ← Complex.exp_nat_mul]
        push_cast; ring_nf
    -- Integrate product of Fourier sums via `integral_exp_int_mul_I`
    have hint_eq :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ((2 * Real.pi : ℝ) : ℂ) * ∑ k ∈ idx, (k : ℂ) * ((‖coeff k‖ ^ 2 : ℝ) : ℂ) := by
      have hintegrand : ∀ θ : ℝ,
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∑ k ∈ idx, ∑ j ∈ idx,
            (star (coeff j) * ((k : ℂ) * coeff k)) *
              Complex.exp ((((k - j : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := fun θ => by
        rw [show ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) by ring,
          hval_sum θ, hderiv_sum θ, Complex.star_def, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (((k : ℂ) * (θ : ℂ)) * Complex.I) = -(((k : ℂ) * (θ : ℂ)) * Complex.I) := by
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [hconj]
        have he : Complex.exp (-(((k : ℂ) * (θ : ℂ)) * Complex.I)) *
            Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I) =
            Complex.exp ((((j - k : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          starRingEnd ℂ (coeff k) * Complex.exp (-(((k : ℂ) * (θ : ℂ)) * Complex.I)) *
              ((j : ℂ) * coeff j * Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I))
              = (starRingEnd ℂ (coeff k) * ((j : ℂ) * coeff j)) *
                  (Complex.exp (-(((k : ℂ) * (θ : ℂ)) * Complex.I)) *
                    Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
          _ = _ := by rw [he]
      simp_rw [hintegrand]
      rw [intervalIntegral.integral_finsetSum (fun k _ =>
        (continuous_finsetSum _ (fun j _ => by fun_prop)).intervalIntegrable _ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        (by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [Finset.sum_eq_single k]
      · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        simp only [sub_self, ↓reduceIte]
        have hcs : star (coeff k) * coeff k = ((‖coeff k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]; have h1 := Complex.mul_conj (coeff k); rw [Complex.normSq_eq_norm_sq] at h1; exact h1
        calc
          star (coeff k) * ((k : ℂ) * coeff k) * ((2 * Real.pi : ℝ) : ℂ)
              = ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * (star (coeff k) * coeff k)) := by ring
          _ = ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * ((‖coeff k‖ ^ 2 : ℝ) : ℂ)) := by rw [hcs]
      · intro j _ hjk
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I, ite_eq_right (sub_ne_zero.mpr hjk.symm), mul_zero]
      · intro hk'; exact absurd hk hk'
    rw [hint_eq]
    have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)))
        ((Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_image.mp hk1 with ⟨n, hn, rfl⟩
      rcases Finset.mem_image.mp hk2 with ⟨l, _, hnl⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      omega
    dsimp [idx]
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun n₁ _ n₂ _ h => by omega),
      Finset.sum_image (fun l₁ _ l₂ _ h => by omega)]
    have h1 : ∑ n ∈ Finset.Icc 1 N, (-(n : ℤ) : ℂ) * ((‖coeff (-(n : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        -(((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 * t⁻¹ ^ (2 * n) : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      dsimp [coeff]
      rw [ite_eq_left (by omega : -(n : ℤ) < 0)]
      have habs : (-(n : ℤ)).natAbs = n := by omega
      rw [habs, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
        mul_pow, ← pow_mul, mul_comm n 2]
      push_cast; ring
    have h2 : ∑ l ∈ Finset.range (M + 1), ((l : ℤ) : ℂ) * ((‖coeff (l : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        (((∑ l ∈ Finset.Icc 1 M, (l : ℝ) * ‖a l‖ ^ 2 * t ^ (2 * l) : ℝ)) : ℂ) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, Int.cast_zero, zero_mul, add_zero, Complex.ofReal_sum]
      have hbij : ∑ l ∈ Finset.range M, (((l + 1 : ℕ) : ℤ) : ℂ) * ((‖coeff ((l + 1 : ℕ) : ℤ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ l ∈ Finset.Icc 1 M, ((l : ℂ) * ((‖a l * (t : ℂ) ^ l‖ ^ 2 : ℝ) : ℂ)) := by
        refine Finset.sum_bij (fun l _ => l + 1) ?_ ?_ ?_ ?_
        · intro l hl; rw [Finset.mem_range] at hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro l₁ _ l₂ _ h; omega
        · intro l hl; rw [Finset.mem_Icc] at hl
          exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro l _
          dsimp [coeff]
          have hnot : ¬ ((l : ℤ) + 1) < 0 := by omega
          rw [ite_eq_right hnot]
          push_cast; rfl
      rw [hbij]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
        mul_pow, ← pow_mul, mul_comm l 2]
      push_cast; ring
    simp only [Int.cast_neg, Int.cast_natCast] at h1 h2 ⊢
    rw [h1, h2]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  -- Pass `M → ∞` using uniform convergence of Taylor series `HM M → H` and `HM' M → deriv H` on `sphere 0 t`
  set s := (t + 1) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs0 : 0 < s := lt_trans ht0 hts
  have hsum_H : ∀ ζ ∈ Metric.sphere (0 : ℂ) t,
      Tendsto (fun M => HM M ζ) atTop (𝓝 (H ζ)) := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    have hs_sum := Complex.hasSum_taylorSeries_on_ball hH hζ_ball
    have hterm : ∀ l : ℕ, ((l.factorial : ℂ)⁻¹ • (ζ - 0) ^ l • iteratedDeriv l H 0) = a l * ζ ^ l := by
      intro l
      dsimp [a]
      simp only [sub_zero]
      ring
    exact (hs_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
      (fun M => Finset.sum_congr rfl (fun l _ => hterm l))
  have hsum_H' : ∀ ζ ∈ Metric.sphere (0 : ℂ) t,
      Tendsto (fun M => HM' M ζ) atTop (𝓝 (deriv H ζ)) := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    have hs_sum := Complex.hasSum_taylorSeries_on_ball hHan.deriv.differentiableOn hζ_ball
    have hterm : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹ • (ζ - 0) ^ m • iteratedDeriv m (deriv H) 0) =
        ((m + 1 : ℕ) : ℂ) * a (m + 1) * ζ ^ m := by
      intro m
      have h2 : iteratedDeriv m (deriv H) 0 = iteratedDeriv (m + 1) H 0 :=
        congr_fun (iteratedDeriv_succ' (f := H) (n := m)).symm 0
      have hfac_ne : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hm1_ne : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      dsimp [a]
      simp only [sub_zero, h2, Nat.factorial_succ]
      push_cast
      field_simp [hfac_ne, hm1_ne]
    have hbij : ∀ M : ℕ, HM' M ζ = ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) * a (m + 1) * ζ ^ m := by
      intro M; dsimp [HM']
      refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
      · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l hl; rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel hl.1]
    simp_rw [hbij]
    exact hs_sum.tendsto_sum_nat.congr (fun M => Finset.sum_congr rfl (fun m _ => hterm m))
  -- Uniform bound on `HM M` and `HM' M` on `sphere 0 t` via Cauchy estimates on `ball 0 s`
  have hbound_H : ∃ B : ℝ, ∀ (M : ℕ) (ζ : ℂ), ‖ζ‖ = t → ‖HM M ζ‖ ≤ B ∧ ‖HM' M ζ‖ ≤ B := by
    obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hH.continuousOn.mono (Metric.closedBall_subset_ball hs1))).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨B₂, hB₂⟩ := ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hHan.deriv.continuousOn.mono (Metric.closedBall_subset_ball hs1))).isBounded.subset_closedBall (0 : ℂ)
    set B₀ := max (max B₁ B₂) 0
    have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
    have hts_ratio : t / s < 1 := (div_lt_one hs0).mpr hts
    have h1m_pos : 0 < 1 - t / s := sub_pos.mpr hts_ratio
    refine ⟨B₀ / (1 - t / s), fun M ζ hζ => ?_⟩
    have ha_le : ∀ l : ℕ, ‖a l‖ ≤ B₀ / s ^ l := by
      intro l
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hs0
        (hH.diffContOnCl_ball (Metric.closedBall_subset_ball hs1)) (C := B₀)
        (fun w hw => le_trans (by
          have h := hB₁ ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using h) (le_trans (le_max_left B₁ B₂) (le_max_left (max B₁ B₂) 0)))
      dsimp [a]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
      calc
        (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l H 0‖
            ≤ (l.factorial : ℝ)⁻¹ * ((l.factorial : ℝ) * B₀ / s ^ l) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
        _ = B₀ / s ^ l := by field_simp [ne_of_gt hfac_pos]
    have ha'_le : ∀ l : ℕ, 1 ≤ l → ‖((l : ℂ) * a l)‖ ≤ B₀ / s ^ (l - 1) := by
      intro l hl
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (l - 1) hs0
        (hHan.deriv.differentiableOn.diffContOnCl_ball (Metric.closedBall_subset_ball hs1)) (C := B₀)
        (fun w hw => le_trans (by
          have h := hB₂ ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using h) (le_trans (le_max_right B₁ B₂) (le_max_left (max B₁ B₂) 0)))
      have hiter : iteratedDeriv (l - 1) (deriv H) 0 = iteratedDeriv l H 0 := by
        have := iteratedDeriv_succ' (f := H) (n := l - 1)
        rw [← this, Nat.sub_add_cancel hl]
      rw [hiter] at h1
      have hfac_eq : (l : ℂ) * ((l.factorial : ℂ)⁻¹) = ((l - 1).factorial : ℂ)⁻¹ := by
        have hk_eq : l.factorial = l * (l - 1).factorial := by
          conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hl]
        rw [hk_eq]; push_cast
        field_simp [show (l : ℂ) ≠ 0 by exact_mod_cast (by omega : l ≠ 0),
          show (((l - 1).factorial : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (l - 1)]
      dsimp [a]
      rw [← mul_assoc, hfac_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < ((l - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (l - 1)
      calc
        ((l - 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv l H 0‖
            ≤ ((l - 1).factorial : ℝ)⁻¹ * (((l - 1).factorial : ℝ) * B₀ / s ^ (l - 1)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
        _ = B₀ / s ^ (l - 1) := by field_simp [ne_of_gt hfac_pos]
    constructor
    · calc
        ‖HM M ζ‖ ≤ ∑ l ∈ Finset.range (M + 1), ‖a l * ζ ^ l‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range (M + 1), B₀ * (t / s) ^ l := by
            refine Finset.sum_le_sum (fun l _ => ?_)
            rw [norm_mul, norm_pow, hζ, div_pow]
            calc
              ‖a l‖ * t ^ l ≤ (B₀ / s ^ l) * t ^ l :=
                mul_le_mul_of_nonneg_right (ha_le l) (pow_nonneg (le_of_lt ht0) l)
              _ = B₀ * (t ^ l / s ^ l) := by ring
        _ = B₀ * ∑ l ∈ Finset.range (M + 1), (t / s) ^ l := (Finset.mul_sum _ _ _).symm
        _ ≤ B₀ * (1 - t / s)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hB₀_nn
            rw [geom_sum_eq (ne_of_lt hts_ratio)]
            have h1 : ((t / s) ^ (M + 1) - 1) / (t / s - 1) = (1 - (t / s) ^ (M + 1)) / (1 - t / s) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [h1, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg (le_of_lt ht0) (le_of_lt hs0)) (M + 1)])
              (le_of_lt h1m_pos)
        _ = B₀ / (1 - t / s) := by ring
    · calc
        ‖HM' M ζ‖ ≤ ∑ l ∈ Finset.Icc 1 M, ‖((l : ℂ) * a l) * ζ ^ (l - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Icc 1 M, B₀ * (t / s) ^ (l - 1) := by
            refine Finset.sum_le_sum (fun l hl => ?_)
            rw [norm_mul, norm_pow, hζ, div_pow]
            calc
              ‖((l : ℂ) * a l)‖ * t ^ (l - 1) ≤ (B₀ / s ^ (l - 1)) * t ^ (l - 1) :=
                mul_le_mul_of_nonneg_right (ha'_le l (Finset.mem_Icc.mp hl).1) (pow_nonneg (le_of_lt ht0) _)
              _ = B₀ * (t ^ (l - 1) / s ^ (l - 1)) := by ring
        _ = B₀ * ∑ m ∈ Finset.range M, (t / s) ^ m := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
            · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
            · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
        _ ≤ B₀ * (1 - t / s)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hB₀_nn
            rw [geom_sum_eq (ne_of_lt hts_ratio)]
            have h1 : ((t / s) ^ M - 1) / (t / s - 1) = (1 - (t / s) ^ M) / (1 - t / s) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [h1, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg (le_of_lt ht0) (le_of_lt hs0)) M])
              (le_of_lt h1m_pos)
        _ = B₀ / (1 - t / s) := by ring
  obtain ⟨B, hB⟩ := hbound_H
  -- Dominated convergence on `[0, 2π]` as `M → ∞`
  have htend_int :
      Tendsto (fun M => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
        atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
    set MP := ∑ n ∈ Finset.Icc 1 N, ‖c n‖ * t⁻¹ ^ n
    set MP' := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ * t⁻¹ ^ (n + 1)
    have hP_le : ∀ θ : ℝ, ‖P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP := fun θ => by
      dsimp [P, MP]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
      rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht0), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hP'_le : ∀ θ : ℝ, ‖deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP' := fun θ => by
      have hne : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast ne_of_gt ht0) (Complex.exp_ne_zero _)
      rw [hP'_eq _ hne]
      dsimp [MP']
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (t : ℂ) (by simp [abs_of_pos ht0])).1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => t * (MP + B) * (MP' + B)) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall (fun M => ?_)
      have hcont : Continuous (fun θ : ℝ =>
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
        have hζc : Continuous (fun θ : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        have hζne : ∀ θ : ℝ, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ =>
          mul_ne_zero (by exact_mod_cast ne_of_gt ht0) (Complex.exp_ne_zero _)
        have hPc : Continuous (fun θ : ℝ => P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          continuous_finsetSum _ (fun n _ => continuous_const.mul ((hζc.inv₀ hζne).pow n))
        have hP'c : Continuous (fun θ : ℝ => deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          have heq : (fun θ : ℝ => deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
              fun θ : ℝ => ∑ n ∈ Finset.Icc 1 N, (-(n : ℂ) * c n) * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (n + 1) :=
            funext (fun θ => hP'_eq _ (hζne θ))
          rw [heq]
          exact continuous_finsetSum _ (fun n _ => continuous_const.mul ((hζc.inv₀ hζne).pow (n + 1)))
        have hHMc : Continuous (fun θ : ℝ => HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          continuous_finsetSum _ (fun l _ => continuous_const.mul (hζc.pow l))
        have hHM'c : Continuous (fun θ : ℝ => HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          continuous_finsetSum _ (fun l _ => continuous_const.mul (hζc.pow (l - 1)))
        exact (hζc.mul (Complex.continuous_conj.comp (hPc.add hHMc))).mul (hP'c.add hHM'c)
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun M => Filter.Eventually.of_forall (fun θ _ => ?_))
      have hnorm : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [norm_mul, norm_mul, hnorm, norm_star]
      have h1 : ‖P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP + B :=
        le_trans (norm_add_le _ _) (add_le_add (hP_le θ) (hB M _ hnorm).1)
      have h2 : ‖deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP' + B :=
        le_trans (norm_add_le _ _) (add_le_add (hP'_le θ) (hB M _ hnorm).2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (le_of_lt ht0)) h2 (norm_nonneg _)
        (mul_nonneg (le_of_lt ht0) (add_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) hB_nn))
    · refine Filter.Eventually.of_forall (fun θ _ => ?_)
      set ζ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) t := by
        rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht0), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_sphere, dist_zero_right] at hζ_sph; linarith
      have hζ_ne : ζ ≠ 0 := mul_ne_zero (by exact_mod_cast ne_of_gt ht0) (Complex.exp_ne_zero _)
      have hdg : deriv g ζ = deriv P ζ + deriv H ζ := by
        have hPd : DifferentiableAt ℂ P ζ := by
          dsimp [P]
          exact DifferentiableAt.fun_sum (fun n _ =>
            (((differentiableAt_id (𝕜 := ℂ) (x := ζ)).inv hζ_ne).pow n).const_mul (c n))
        have hHd : DifferentiableAt ℂ H ζ := hH.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
        exact deriv_add hPd hHd
      rw [hdg]
      exact (tendsto_const_nhds.mul
        ((Complex.continuous_conj.tendsto _).comp (tendsto_const_nhds.add (hsum_H ζ hζ_sph)))).mul
        (tendsto_const_nhds.add (hsum_H' ζ hζ_sph))
  have htend_re :
      Tendsto (fun M => (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))).re)
        atTop
        (𝓝 ((-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re)) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.mul htend_int)
  refine le_of_tendsto htend_re (Filter.Eventually.of_forall (fun M => ?_))
  rw [htrunc M]
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ) * ‖a l‖ ^ 2 * t ^ (2 * l) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [Real.pi_pos]

end DualSmale.Proofs
end
