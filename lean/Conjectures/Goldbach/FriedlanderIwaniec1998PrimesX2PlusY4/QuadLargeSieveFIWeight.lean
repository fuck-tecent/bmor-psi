import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIGauss

/-!
# Smooth One-Sided Weight `wSix`, Twisted Poisson Summation, and Fresnel Identity

This module defines the smooth one-sided weight
`wSix x = if 0 < x then x^6 * exp (-2π x) else 0`,
whose exact Fourier transform is the rational function
`wSixHat ξ = 720 / ((2π)^7 * (1 + i ξ)^7)`.

We prove:
1. Pointwise positivity, lower bound on `[1, 2]`, continuity, and `O((1 + x^2)^(-2))` decay of `wSix`.
2. Exact Fourier transform `fourier_wSix` and `O((1 + ξ^2)^(-3))` decay of `wSixHat`.
3. Twisted Poisson summation `poisson_wSix_primitive_char` for every primitive Dirichlet
   character `χ` mod `q ≥ 1`, together with its real-even specialization `poisson_wSix_even_real_char`.
4. The exact even Fresnel identity `fresnel_wSix_even`:
   `∫_{t > 0} wSixHat_even (t^2) dt = ∫_{t > 0} wSix (t^2) dt`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 1: The one-sided weight `wSix` and its decay -/

/-- Smooth one-sided weight `W(x) = 1_{x > 0} x^6 exp(-2π x)`. -/
noncomputable def wSix (x : ℝ) : ℝ :=
  if 0 < x then x ^ 6 * Real.exp (-2 * Real.pi * x) else 0

lemma wSix_nonneg (x : ℝ) : 0 ≤ wSix x := by
  unfold wSix
  split_ifs
  · positivity
  · exact le_rfl

lemma wSix_of_nonpos {x : ℝ} (hx : x ≤ 0) : wSix x = 0 := by
  unfold wSix
  simp [not_lt.mpr hx]

lemma wSix_pos_eq {x : ℝ} (hx : 0 < x) : wSix x = x ^ 6 * Real.exp (-2 * Real.pi * x) := by
  unfold wSix
  simp [hx]

lemma wSix_ge_on_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.exp (-4 * Real.pi) ≤ wSix x := by
  rw [wSix_pos_eq (by linarith)]
  have hx6 : (1 : ℝ) ≤ x ^ 6 := one_le_pow₀ hx1
  have hexp : Real.exp (-4 * Real.pi) ≤ Real.exp (-2 * Real.pi * x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  calc Real.exp (-4 * Real.pi) = 1 * Real.exp (-4 * Real.pi) := (one_mul _).symm
    _ ≤ x ^ 6 * Real.exp (-2 * Real.pi * x) :=
        mul_le_mul hx6 hexp (Real.exp_pos _).le (by positivity)

lemma wSix_continuous : Continuous wSix := by
  have h1 : ContinuousOn (fun x : ℝ => x ^ 6 * Real.exp (-2 * Real.pi * x)) (Set.Ici 0) :=
    ((continuous_pow 6).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have h2 : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Iic 0) := continuousOn_const
  have hmatch : ∀ x ∈ Set.Ici (0 : ℝ) ∩ Set.Iic (0 : ℝ),
      x ^ 6 * Real.exp (-2 * Real.pi * x) = 0 := by
    intro x ⟨hge, hle⟩
    have hx0 : x = 0 := le_antisymm hle hge
    simp [hx0]
  have hcont : Continuous (fun x : ℝ => if 0 ≤ x then x ^ 6 * Real.exp (-2 * Real.pi * x) else 0) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    by_cases hx : 0 < x
    · have hev : (fun y : ℝ => if 0 ≤ y then y ^ 6 * Real.exp (-2 * Real.pi * y) else 0) =ᶠ[𝓝 x]
          (fun y : ℝ => y ^ 6 * Real.exp (-2 * Real.pi * y)) := by
        filter_upwards [lt_mem_nhds hx] with y hy
        simp [hy.le]
      exact (((continuous_pow 6).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt).congr hev.symm
    · by_cases hlt : x < 0
      · have hev : (fun y : ℝ => if 0 ≤ y then y ^ 6 * Real.exp (-2 * Real.pi * y) else 0) =ᶠ[𝓝 x]
            (fun _ : ℝ => (0 : ℝ)) := by
          filter_upwards [gt_mem_nhds hlt] with y hy
          simp [not_le.mpr hy]
        exact continuousAt_const.congr hev.symm
      · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hlt)
        subst hx0
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hcont_f : Continuous (fun y : ℝ => y ^ 6 * Real.exp (-2 * Real.pi * y)) :=
          (continuous_pow 6).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have hpos_lim : Filter.Tendsto (fun y : ℝ => y ^ 6 * Real.exp (-2 * Real.pi * y)) (𝓝 0) (𝓝 0) := by
          simpa using (hcont_f.continuousAt (x := (0 : ℝ))).tendsto
        filter_upwards [Metric.tendsto_nhds.mp hpos_lim ε hε] with y hy
        by_cases hy0 : 0 ≤ y
        · simpa [hy0] using hy
        · simp [hy0, hε]
  refine hcont.congr (fun x => ?_)
  unfold wSix
  by_cases hx : 0 < x
  · simp [hx, hx.le]
  · by_cases hx0 : x = 0
    · simp [hx0]
    · have hlt : ¬ 0 ≤ x := by push Not; exact lt_of_le_of_ne (not_lt.mp hx) hx0
      simp [hx, hlt]

/-- Explicit upper bound `x^k * exp(-2π x) ≤ k! / (2π)^k` for `x > 0`. -/
lemma pow_mul_exp_neg_two_pi_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k * Real.exp (-2 * Real.pi * x) ≤ (k.factorial : ℝ) / (2 * Real.pi) ^ k := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 : (2 * Real.pi * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * Real.pi * x) :=
    Real.pow_div_factorial_le_exp (2 * Real.pi * x) (by positivity) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (2 * Real.pi) ^ k * x ^ k ≤ (k.factorial : ℝ) * Real.exp (2 * Real.pi * x) := by
    rw [← mul_pow]; linarith [(div_le_iff₀ hfac).mp h1]
  have hexp_pos : 0 < Real.exp (2 * Real.pi * x) := Real.exp_pos _
  have h3 : x ^ k * Real.exp (-2 * Real.pi * x) = x ^ k / Real.exp (2 * Real.pi * x) := by
    rw [show -2 * Real.pi * x = -(2 * Real.pi * x) by ring, Real.exp_neg, div_eq_mul_inv]
  rw [h3, div_le_div_iff₀ hexp_pos (pow_pos h2pi k)]
  linarith

/-- Sharp uniform decay: `wSix x ≤ 1 / (1 + x^2)^2` for all `x : ℝ`. -/
lemma wSix_le_inv_sq_sq (x : ℝ) : wSix x ≤ 1 / (1 + x ^ 2) ^ 2 := by
  by_cases hx : 0 < x
  · rw [wSix_pos_eq hx]
    have hden : 0 < (1 + x ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hexpand : x ^ 6 * Real.exp (-2 * Real.pi * x) * (1 + x ^ 2) ^ 2 =
        x ^ 6 * Real.exp (-2 * Real.pi * x) +
        2 * (x ^ 8 * Real.exp (-2 * Real.pi * x)) +
        x ^ 10 * Real.exp (-2 * Real.pi * x) := by ring
    rw [hexpand]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h6 : (6 : ℝ) < 2 * Real.pi := by linarith
    have hb6 : x ^ 6 * Real.exp (-2 * Real.pi * x) ≤ (Nat.factorial 6 : ℝ) / (2 * Real.pi) ^ 6 :=
      pow_mul_exp_neg_two_pi_le hx 6
    have hb8 : x ^ 8 * Real.exp (-2 * Real.pi * x) ≤ (Nat.factorial 8 : ℝ) / (2 * Real.pi) ^ 8 :=
      pow_mul_exp_neg_two_pi_le hx 8
    have hb10 : x ^ 10 * Real.exp (-2 * Real.pi * x) ≤ (Nat.factorial 10 : ℝ) / (2 * Real.pi) ^ 10 :=
      pow_mul_exp_neg_two_pi_le hx 10
    have hc6 : (Nat.factorial 6 : ℝ) / (2 * Real.pi) ^ 6 ≤ 720 / 6 ^ 6 := by
      have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [this]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) h6.le 6)
    have hc8 : (Nat.factorial 8 : ℝ) / (2 * Real.pi) ^ 8 ≤ 40320 / 6 ^ 8 := by
      have : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
      rw [this]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) h6.le 8)
    have hc10 : (Nat.factorial 10 : ℝ) / (2 * Real.pi) ^ 10 ≤ 3628800 / 6 ^ 10 := by
      have : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
      rw [this]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) h6.le 10)
    linarith [hb6.trans hc6, hb8.trans hc8, hb10.trans hc10]
  · rw [wSix_of_nonpos (not_lt.mp hx)]
    positivity

lemma wSix_le_inv_one_add_sq (x : ℝ) : wSix x ≤ 1 / (1 + x ^ 2) := by
  have h1 := wSix_le_inv_sq_sq x
  have hge : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hge)

/-! ## Section 2: Exact Fourier transform `wSixHat` -/

/-- Exact Fourier transform of `wSix`: `wSixHat ξ = 720 / ((2π)^7 (1 + i ξ)^7)`. -/
noncomputable def wSixHat (ξ : ℝ) : ℂ :=
  (720 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 7 * ((1 : ℂ) + Complex.I * (ξ : ℂ)) ^ 7)

/-- Even real part `wSixHat ξ + wSixHat (-ξ) ∈ ℝ`. -/
noncomputable def wSixHat_even (ξ : ℝ) : ℝ :=
  (wSixHat ξ + wSixHat (-ξ)).re

lemma wSixHat_neg (ξ : ℝ) : wSixHat (-ξ) = starRingEnd ℂ (wSixHat ξ) := by
  unfold wSixHat
  simp only [map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I, Complex.ofReal_neg]
  have h1 : (1 : ℂ) + Complex.I * -(ξ : ℂ) = 1 + -Complex.I * (ξ : ℂ) := by ring
  rw [h1]

lemma wSixHat_even_ofReal (ξ : ℝ) : (wSixHat_even ξ : ℂ) = wSixHat ξ + wSixHat (-ξ) := by
  unfold wSixHat_even
  rw [wSixHat_neg, Complex.add_conj]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
  simp

lemma wSixHat_even_neg (ξ : ℝ) : wSixHat_even (-ξ) = wSixHat_even ξ := by
  unfold wSixHat_even
  rw [neg_neg, add_comm]

lemma one_add_I_mul_ne_zero (ξ : ℝ) : (1 : ℂ) + Complex.I * (ξ : ℂ) ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  simp at hre

lemma norm_one_add_I_mul (ξ : ℝ) : ‖(1 : ℂ) + Complex.I * (ξ : ℂ)‖ = Real.sqrt (1 + ξ ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

lemma norm_wSixHat_eq (ξ : ℝ) :
    ‖wSixHat ξ‖ = 720 / ((2 * Real.pi) ^ 7 * (1 + ξ ^ 2) ^ ((7 : ℝ) / 2)) := by
  unfold wSixHat
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_one_add_I_mul]
  have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = (((2 * Real.pi : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h720 : ‖(720 : ℂ)‖ = 720 := by norm_num
  have hpow : Real.sqrt (1 + ξ ^ 2) ^ 7 = (1 + ξ ^ 2) ^ ((7 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h2pi, h720, hpow]

lemma norm_wSixHat_le_inv_cube (ξ : ℝ) : ‖wSixHat ξ‖ ≤ 1 / (1 + ξ ^ 2) ^ 3 := by
  rw [norm_wSixHat_eq]
  have hge1 : (1 : ℝ) ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg ξ]
  have hpow : (1 + ξ ^ 2) ^ (3 : ℕ) ≤ (1 + ξ ^ 2) ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
  have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h720 : (720 : ℝ) ≤ (2 * Real.pi) ^ 7 := by
    have h67 : (720 : ℝ) ≤ 6 ^ 7 := by norm_num
    exact h67.trans (pow_le_pow_left₀ (by norm_num) hpi 7)
  have hden_pos : 0 < (2 * Real.pi) ^ 7 * (1 + ξ ^ 2) ^ ((7 : ℝ) / 2) := by positivity
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  calc 720 * (1 + ξ ^ 2) ^ 3 ≤ (2 * Real.pi) ^ 7 * (1 + ξ ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_right h720 (by positivity)
    _ ≤ (2 * Real.pi) ^ 7 * (1 + ξ ^ 2) ^ ((7 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 1 * ((2 * Real.pi) ^ 7 * (1 + ξ ^ 2) ^ ((7 : ℝ) / 2)) := (one_mul _).symm

lemma abs_wSixHat_even_le (ξ : ℝ) : |wSixHat_even ξ| ≤ 2 / (1 + ξ ^ 2) ^ 3 := by
  have h1 : |wSixHat_even ξ| = ‖(wSixHat_even ξ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, wSixHat_even_ofReal]
  calc ‖wSixHat ξ + wSixHat (-ξ)‖ ≤ ‖wSixHat ξ‖ + ‖wSixHat (-ξ)‖ := norm_add_le _ _
    _ ≤ 1 / (1 + ξ ^ 2) ^ 3 + 1 / (1 + (-ξ) ^ 2) ^ 3 := by
        linarith [norm_wSixHat_le_inv_cube ξ, norm_wSixHat_le_inv_cube (-ξ)]
    _ = 2 / (1 + ξ ^ 2) ^ 3 := by ring

lemma wSixHat_continuous : Continuous wSixHat := by
  unfold wSixHat
  have hnum : Continuous (fun _ : ℝ => (720 : ℂ)) := continuous_const
  have hden : Continuous (fun ξ : ℝ =>
      (2 * (Real.pi : ℂ)) ^ 7 * ((1 : ℂ) + Complex.I * (ξ : ℂ)) ^ 7) :=
    continuous_const.mul
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow 7)
  refine hnum.div hden (fun ξ => ?_)
  exact mul_ne_zero (pow_ne_zero 7 (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')))
    (pow_ne_zero 7 (one_add_I_mul_ne_zero ξ))

/-- Exponential-polynomial integral on `(0, ∞)` for `Re(c) > 0`. -/
lemma integral_Ioi_pow_mul_cexp_neg {c : ℂ} (hc : 0 < c.re) :
    ∀ k : ℕ, ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)) =
      (k.factorial : ℂ) / c ^ (k + 1) := by
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hc; exact lt_irrefl 0 hc
  have hdom : ∀ k : ℕ, IntegrableOn (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))) (Set.Ioi 0) := by
    intro k
    have hcont : Continuous (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))) :=
      (Complex.continuous_ofReal.pow k).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hC : ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ),
        ‖(x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))‖ ≤ C / (1 + x ^ 2) := by
      refine ⟨((k.factorial : ℝ) / c.re ^ k) + (((k + 2).factorial : ℝ) / c.re ^ (k + 2)), ?_⟩
      intro x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      have hnorm : ‖(x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))‖ = x ^ k * Real.exp (-c.re * x) := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, Complex.norm_exp]
        congr 2
        simp [Complex.mul_re]
      rw [hnorm, le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]
      have hbd : ∀ m : ℕ, x ^ m * Real.exp (-c.re * x) ≤ (m.factorial : ℝ) / c.re ^ m := by
        intro m
        have hm1 : (c.re * x) ^ m / (m.factorial : ℝ) ≤ Real.exp (c.re * x) :=
          Real.pow_div_factorial_le_exp (c.re * x) (by positivity) m
        have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hm2 : c.re ^ m * x ^ m ≤ (m.factorial : ℝ) * Real.exp (c.re * x) := by
          rw [← mul_pow]; linarith [(div_le_iff₀ hfac).mp hm1]
        have h3 : x ^ m * Real.exp (-c.re * x) = x ^ m / Real.exp (c.re * x) := by
          rw [show -c.re * x = -(c.re * x) by ring, Real.exp_neg, div_eq_mul_inv]
        rw [h3, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc m)]
        linarith
      have hmul : x ^ k * Real.exp (-c.re * x) * (1 + x ^ 2) =
          x ^ k * Real.exp (-c.re * x) + x ^ (k + 2) * Real.exp (-c.re * x) := by ring
      rw [hmul]
      exact add_le_add (hbd k) (hbd (k + 2))
    rcases hC with ⟨C, hC⟩
    have hint_inv : IntegrableOn (fun x : ℝ => C / (1 + x ^ 2)) (Set.Ioi 0) := by
      have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
      exact ((h1.const_mul C).congr (Filter.Eventually.of_forall (fun x => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hint_inv hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hC x hx
  have htend : ∀ k : ℕ, Tendsto (fun x : ℝ => -((x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))) / c)
      atTop (𝓝 0) := by
    intro k
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ x : ℝ in atTop,
        ‖-((x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))) / c‖ ≤
          (((k + 1).factorial : ℝ) / (c.re ^ (k + 1) * ‖c‖)) * x⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le,
        Complex.norm_exp]
      have hre : (-c * (x : ℂ)).re = -(c.re * x) := by simp [Complex.mul_re]
      rw [hre, Real.exp_neg]
      have h1 : (c.re * x) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c.re * x) :=
        Real.pow_div_factorial_le_exp (c.re * x) (by positivity) (k + 1)
      have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      have h2 : c.re ^ (k + 1) * x ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (c.re * x) := by
        rw [← mul_pow]; linarith [(div_le_iff₀ hfac).mp h1]
      have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      have hexp_pos : 0 < Real.exp (c.re * x) := Real.exp_pos _
      rw [show x ^ k * (Real.exp (c.re * x))⁻¹ / ‖c‖ = x ^ k / (Real.exp (c.re * x) * ‖c‖) by ring,
        show ((k + 1).factorial : ℝ) / (c.re ^ (k + 1) * ‖c‖) * x⁻¹ =
          ((k + 1).factorial : ℝ) / (c.re ^ (k + 1) * ‖c‖ * x) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : x ^ k * (c.re ^ (k + 1) * ‖c‖ * x) = (c.re ^ (k + 1) * x ^ (k + 1)) * ‖c‖ := by ring
      rw [hpow]
      nlinarith
    have hlim0 : Tendsto (fun x : ℝ => (((k + 1).factorial : ℝ) / (c.re ^ (k + 1) * ‖c‖)) * x⁻¹)
        atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (((k + 1).factorial : ℝ) / (c.re ^ (k + 1) * ‖c‖))
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbd hlim0
  intro k
  induction k with
  | zero =>
    have hF : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(Complex.exp (-c * (t : ℂ))) / c)
        (Complex.exp (-c * (x : ℂ))) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-c * (t : ℂ)))
          (Complex.exp (-c * (x : ℂ)) * (-c)) x := hd1.cexp
      have hd3 : HasDerivAt (fun t : ℝ => -(Complex.exp (-c * (t : ℂ))) / c)
          (-(Complex.exp (-c * (x : ℂ)) * (-c)) / c) x := (hd2.neg).div_const c
      have hval : -(Complex.exp (-c * (x : ℂ)) * (-c)) / c = Complex.exp (-c * (x : ℂ)) := by
        field_simp [hc_ne]
      rwa [hval] at hd3
    have hcont0 : ContinuousWithinAt (fun t : ℝ => -(Complex.exp (-c * (t : ℂ))) / c) (Set.Ici 0) 0 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg.div_const c).continuousWithinAt
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hF
      (by simpa using hdom 0) (by simpa using htend 0)
    simp only [Nat.factorial, Nat.cast_one, zero_add, pow_one, one_div]
    rw [show (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 0 * Complex.exp (-c * (x : ℂ))) =
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-c * (x : ℂ)) by simp, hint]
    simp [neg_div, one_div]
  | succ k ih =>
    have hF : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (k + 1) * Complex.exp (-c * (t : ℂ))) / c)
          ((x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)) -
            (((k + 1 : ℕ) : ℂ) / c) * ((x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)))) x := by
      intro x _
      have hd_pow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := by
        simpa using (hasDerivAt_pow (k + 1) (x : ℂ)).comp_ofReal
      have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-c * (t : ℂ)))
          (Complex.exp (-c * (x : ℂ)) * (-c)) x := by
        have hd1 : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
        exact hd1.cexp
      have hd_prod := hd_pow.mul hd_exp
      have hd_div := (hd_prod.neg).div_const c
      have hval : -((((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) * Complex.exp (-c * (x : ℂ)) +
          (x : ℂ) ^ (k + 1) * (Complex.exp (-c * (x : ℂ)) * (-c))) / c =
          (x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)) -
            (((k + 1 : ℕ) : ℂ) / c) * ((x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))) := by
        field_simp [hc_ne]; ring
      rwa [hval] at hd_div
    have hcont0 : ContinuousWithinAt
        (fun t : ℝ => -((t : ℂ) ^ (k + 1) * Complex.exp (-c * (t : ℂ))) / c) (Set.Ici 0) 0 :=
      ((((Complex.continuous_ofReal.pow (k + 1)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).neg).div_const c).continuousWithinAt
    have hint_diff : IntegrableOn (fun x : ℝ =>
        (x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)) -
          (((k + 1 : ℕ) : ℂ) / c) * ((x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)))) (Set.Ioi 0) :=
      (hdom (k + 1)).sub ((hdom k).const_mul _)
    have h0 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hF hint_diff (htend (k + 1))
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero, zero_div, sub_zero] at h0
    rw [integral_sub (hdom (k + 1)) ((hdom k).const_mul _), integral_const_mul, ih] at h0
    have heq : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)) =
        (((k + 1 : ℕ) : ℂ) / c) * ((k.factorial : ℂ) / c ^ (k + 1)) := sub_eq_zero.mp h0
    rw [heq, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hc_ne]; ring

/-- Exact Fourier transform of `wSix`. -/
theorem fourier_wSix (ξ : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (wSix x : ℂ)) ξ = wSixHat ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hzero : ∀ x : ℝ, x ≤ 0 →
      Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ) = 0 := by
    intro x hx; rw [wSix_of_nonpos hx]; simp
  have hsplit : (∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ) := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    have hEq : (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) =
        Set.indicator (Set.Ioi 0) (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) := by
      ext x
      by_cases hx : 0 < x
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, wSix_of_nonpos (not_lt.mp hx)]
    conv_lhs => rw [hEq]
    exact MeasureTheory.integral_indicator measurableSet_Ioi
  rw [hsplit]
  set c : ℂ := 2 * (Real.pi : ℂ) * ((1 : ℂ) + Complex.I * (ξ : ℂ))
  have hc_re : 0 < c.re := by
    have : c.re = 2 * Real.pi := by
      dsimp only [c]
      simp [Complex.mul_re, Complex.add_re]
    rw [this]; positivity
  have heq_on : Set.EqOn
      (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ))
      (fun x : ℝ => (x : ℂ) ^ 6 * Complex.exp (-c * (x : ℂ))) (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [wSix_pos_eq (Set.mem_Ioi.mp hx), smul_eq_mul]
    rw [Complex.ofReal_mul (x ^ 6), Complex.ofReal_pow, Complex.ofReal_exp]
    rw [mul_left_comm, ← Complex.exp_add]
    refine congrArg ((x : ℂ) ^ 6 * ·) (congrArg Complex.exp ?_)
    dsimp only [c]; push_cast; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_on, integral_Ioi_pow_mul_cexp_neg hc_re 6]
  unfold wSixHat
  have hfac6 : ((Nat.factorial 6 : ℕ) : ℂ) = 720 := by norm_num [Nat.factorial]
  rw [hfac6, mul_pow]

/-- Scaling property of the Fourier transform of `wSix`. -/
lemma fourier_wSix_scale {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (wSix (a * x) : ℂ)) ξ =
      ((a⁻¹ : ℝ) : ℂ) * wSixHat (ξ / a) := by
  rw [← fourier_wSix (ξ / a), Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun u : ℝ => Complex.exp (((-2 * Real.pi * u * (ξ / a) : ℝ) : ℂ) * Complex.I) • (wSix u : ℂ)) a
  rw [abs_of_pos (inv_pos.mpr ha), Complex.real_smul] at hcomp
  rw [← hcomp]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  congr 1; congr 1; congr 1
  have : -2 * Real.pi * (a * x) * (ξ / a) = -2 * Real.pi * x * ξ := by field_simp [ha.ne']
  rw [this]

/-! ## Section 3: Twisted Poisson summation for primitive characters -/

/-- Big-O decay of `wSix (a * x)` at `cocompact ℝ` with exponent `b = 2`. -/
private lemma wSix_scale_isBigO {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => (wSix (a * x) : ℂ)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨a⁻¹ ^ 2, ?_⟩
  have hmem : (Set.Icc (-1 : ℝ) 1)ᶜ ∈ cocompact ℝ :=
    isCompact_Icc.compl_mem_cocompact
  filter_upwards [hmem] with x hx
  have h1 : 1 < |x| := by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h2 := wSix_le_inv_one_add_sq (a * x)
  have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
  have hax_pos : 0 < (a * x) ^ 2 := by
    have hx0 : x ≠ 0 := by intro h0; rw [h0, abs_zero] at h1; linarith
    positivity
  have h3 : 1 / (1 + (a * x) ^ 2) ≤ 1 / (a * x) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hax_pos hax
  have hrpow : |x| ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg x), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [hrpow]
  calc wSix (a * x) ≤ 1 / (1 + (a * x) ^ 2) := h2
    _ ≤ 1 / (a * x) ^ 2 := h3
    _ = a⁻¹ ^ 2 * (x ^ 2)⁻¹ := by field_simp [ha.ne']

/-- Big-O decay of `fourier (wSix (a * ·))` at `cocompact ℝ` with exponent `b = 2`. -/
private lemma fourier_wSix_scale_isBigO {a : ℝ} (ha : 0 < a) :
    FourierTransform.fourier (fun x : ℝ => (wSix (a * x) : ℂ)) =O[cocompact ℝ]
      (fun ξ : ℝ => |ξ| ^ (-(2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨a ^ 5, ?_⟩
  have hmem : (Set.Icc (-1 : ℝ) 1)ᶜ ∈ cocompact ℝ :=
    isCompact_Icc.compl_mem_cocompact
  filter_upwards [hmem] with ξ hξ
  have h1 : 1 < |ξ| := by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hξ
    rcases hξ with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hξ_ne : ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at h1; linarith
  rw [fourier_wSix_scale ha ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    Real.norm_of_nonneg (by positivity)]
  have h2 := norm_wSixHat_le_inv_cube (ξ / a)
  have h3 : 1 / (1 + (ξ / a) ^ 2) ^ 3 ≤ 1 / ((ξ / a) ^ 2) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  have hrpow : |ξ| ^ (-(2 : ℝ)) = (ξ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg ξ), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [hrpow]
  have hξ4 : (1 : ℝ) ≤ ξ ^ 4 := by
    have hsq : 1 ≤ ξ ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith
  calc a⁻¹ * ‖wSixHat (ξ / a)‖ ≤ a⁻¹ * (1 / ((ξ / a) ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr ha.le)
    _ = a ^ 5 * (ξ ^ 6)⁻¹ := by field_simp [ha.ne', hξ_ne]
    _ ≤ a ^ 5 * (ξ ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ξ]

/-- Summability of `wSixHat (h * c)` over `h : ℤ` for `c > 0`. -/
lemma summable_wSixHat_int {c : ℝ} (hc : 0 < c) :
    Summable (fun h : ℤ => ‖wSixHat ((h : ℝ) * c)‖) := by
  have hinv_sum : Summable (fun h : ℤ => (1 : ℝ) / (1 + ((h : ℝ) * c) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + ((n : ℝ) * c) ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (c ^ 2)⁻¹ |>.comp_injective Nat.succ_injective)
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc (1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) * c) ^ 2)
          ≤ 1 / (((n + 1 : ℕ) : ℝ) * c) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = (c ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hc.ne', hn.ne']
    refine ⟨hnat, hnat.congr (fun n => by push_cast; ring)⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hinv_sum
  have hge : 1 + ((h : ℝ) * c) ^ 2 ≤ (1 + ((h : ℝ) * c) ^ 2) ^ 3 := by
    have h1 : (1 : ℝ) ≤ 1 + ((h : ℝ) * c) ^ 2 := by nlinarith [sq_nonneg ((h : ℝ) * c)]
    calc 1 + ((h : ℝ) * c) ^ 2 = (1 + ((h : ℝ) * c) ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (1 + ((h : ℝ) * c) ^ 2) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  exact (norm_wSixHat_le_inv_cube _).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hge)

/-- Summability of `wSix (n / X)` over `n : ℤ` for `X > 0`. -/
lemma summable_wSix_int {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℤ => ‖(wSix ((n : ℝ) / X) : ℂ)‖) := by
  have hinv_sum : Summable (fun n : ℤ => (1 : ℝ) / (1 + ((n : ℝ) / X) ^ 2)) := by
    have := (summable_wSixHat_int (inv_pos.mpr hX))
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + ((n : ℝ) / X) ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (X ^ 2) |>.comp_injective Nat.succ_injective)
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc (1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) / X) ^ 2)
          ≤ 1 / (((n + 1 : ℕ) : ℝ) / X) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = X ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hX.ne', hn.ne']
    refine ⟨hnat, hnat.congr (fun n => by push_cast; ring)⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hinv_sum
  rw [Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _)]
  exact wSix_le_inv_one_add_sq _

/-- **Twisted Poisson Summation** for `wSix` and any primitive Dirichlet character `χ` mod `q ≥ 1`. -/
theorem poisson_wSix_primitive_char {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℕ, χ (n : ZMod q) * (wSix ((n : ℝ) / X) : ℂ)) =
      ((X / (q : ℝ) : ℝ) : ℂ) * gaussSum χ ZMod.stdAddChar *
        ∑' h : ℤ, χ⁻¹ (h : ZMod q) * wSixHat ((h : ℝ) * X / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ha_pos : 0 < (q : ℝ) / X := div_pos hq_pos hX
  -- Step 1: Extend `∑' n : ℕ` to `∑' n : ℤ` since `wSix (n / X) = 0` for `n ≤ 0`.
  let f : ℤ → ℂ := fun n => χ (n : ZMod q) * (wSix ((n : ℝ) / X) : ℂ)
  have hsum_int : Summable f := by
    refine Summable.of_norm_bounded (summable_wSix_int hX) (fun n => ?_)
    dsimp only [f]
    rw [norm_mul]
    have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    calc ‖χ (n : ZMod q)‖ * ‖(wSix ((n : ℝ) / X) : ℂ)‖
        ≤ 1 * ‖(wSix ((n : ℝ) / X) : ℂ)‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = ‖(wSix ((n : ℝ) / X) : ℂ)‖ := one_mul _
  have hnat_eq_int : (∑' n : ℕ, χ (n : ZMod q) * (wSix ((n : ℝ) / X) : ℂ)) = ∑' n : ℤ, f n := by
    have hpos : Summable (fun n : ℕ => f (n : ℤ)) := hsum_int.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
      hsum_int.comp_injective (fun a b h => by omega)
    rw [tsum_of_nat_of_neg_add_one hpos hneg]
    have hneg0 : (∑' n : ℕ, f (-((n : ℤ) + 1))) = 0 := by
      rw [show (fun n : ℕ => f (-((n : ℤ) + 1))) = fun _ => 0 from funext (fun n => by
        dsimp only [f]
        have hle : (((-((n : ℤ) + 1) : ℤ) : ℝ) / X) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hX.le
          push_cast; linarith
        rw [wSix_of_nonpos hle, Complex.ofReal_zero, mul_zero]), tsum_zero]
    rw [hneg0, add_zero]
    refine tsum_congr (fun n => by dsimp only [f]; simp)
  -- Step 2: Partition `n = q * k + r` over `r ∈ Finset.range q`.
  have hq0 : 0 < q := NeZero.pos q
  let eQ : Fin q × ℤ ≃ ℤ :=
    { toFun := fun p => (q : ℤ) * p.2 + (p.1.1 : ℤ)
      invFun := fun n => (⟨(n % (q : ℤ)).toNat, by
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
        have h1 := Int.emod_nonneg n hqZ.ne'
        have h2 := Int.emod_lt_of_pos n hqZ
        omega⟩, n / (q : ℤ))
      left_inv := by
        intro ⟨⟨r, hr⟩, k⟩
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
        ext
        · simp only
          have h1 : ((q : ℤ) * k + (r : ℤ)) % (q : ℤ) = (r : ℤ) := by
            rw [mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [h1]; omega
        · simp only
          rw [mul_comm, Int.mul_add_ediv_right k (r : ℤ) hqZ.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      right_inv := by
        intro n
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
        have h1 := Int.emod_nonneg n hqZ.ne'
        have h2 := Int.mul_ediv_add_emod n (q : ℤ)
        have h3 : ((n % (q : ℤ)).toNat : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg h1
        simp only; linarith }
  have hpart : (∑' n : ℤ, f n) =
      ∑ r : ZMod q, χ r * ∑' k : ℤ, (wSix (((q : ℝ) / X) * ((r.val : ℝ) / (q : ℝ) + (k : ℝ))) : ℂ) := by
    rw [← Equiv.tsum_eq eQ]
    have hsp : Summable (fun p : Fin q × ℤ => f (eQ p)) :=
      hsum_int.comp_injective eQ.injective
    rw [Summable.tsum_prod' hsp (fun r => hsp.comp_injective (fun _ _ h => by simpa using h)), tsum_fintype]
    refine Finset.sum_bij (fun (r : Fin q) _ => (r.1 : ZMod q)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      have h1 := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt r₁.2, ZMod.val_natCast_of_lt r₂.2] at h1
      exact Fin.ext h1
    · intro r _
      exact ⟨⟨r.val, ZMod.val_lt r⟩, Finset.mem_univ _, ZMod.natCast_zmod_val r⟩
    · intro r _
      rw [← tsum_mul_left]
      refine tsum_congr (fun k => ?_)
      dsimp only [f]
      simp only [eQ, Equiv.coe_fn_mk]
      have hmod : (((q : ℤ) * k + (r.1 : ℤ) : ℤ) : ZMod q) = (r.1 : ZMod q) := by
        push_cast; simp
      rw [hmod, ZMod.val_natCast_of_lt r.2]
      congr 2; push_cast; field_simp [hq_pos.ne', hX.ne']; ring
  -- Step 3: Apply Poisson summation `Real.tsum_eq_tsum_fourier_of_rpow_decay` to each residue class `r`.
  have hcont_f : Continuous (fun y : ℝ => (wSix (((q : ℝ) / X) * y) : ℂ)) :=
    Complex.continuous_ofReal.comp (wSix_continuous.comp (continuous_const.mul continuous_id))
  have hpois_r : ∀ r : ZMod q,
      (∑' k : ℤ, (wSix (((q : ℝ) / X) * ((r.val : ℝ) / (q : ℝ) + (k : ℝ))) : ℂ)) =
        ∑' h : ℤ, (((X / (q : ℝ) : ℝ) : ℂ) * wSixHat ((h : ℝ) * X / (q : ℝ))) *
          ZMod.stdAddChar ((h : ZMod q) * r) := by
    intro r
    have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont_f (b := 2) (by norm_num)
      (wSix_scale_isBigO ha_pos) (fourier_wSix_scale_isBigO ha_pos) ((r.val : ℝ) / (q : ℝ))
    rw [hp]
    refine tsum_congr (fun h => ?_)
    rw [fourier_wSix_scale ha_pos (h : ℝ)]
    have harg1 : (h : ℝ) / ((q : ℝ) / X) = (h : ℝ) * X / (q : ℝ) := by field_simp [hq_pos.ne', hX.ne']
    have harg2 : (((q : ℝ) / X)⁻¹ : ℝ) = X / (q : ℝ) := inv_div _ _
    rw [harg1, harg2]
    congr 1
    rw [fourier_coe_apply, ZMod.stdAddChar_apply]
    have hmul_z : (h : ZMod q) * r = ((h * (r.val : ℤ) : ℤ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hmul_z, ZMod.toCircle_intCast]
    congr 1
    push_cast; field_simp [hq_pos.ne']
  -- Step 4: Swap finite sum over `r : ZMod q` and `tsum` over `h : ℤ`, then apply Gauss sum separability.
  have hsum_h : ∀ r : ZMod q, Summable (fun h : ℤ =>
      χ r * ((((X / (q : ℝ) : ℝ) : ℂ) * wSixHat ((h : ℝ) * X / (q : ℝ))) *
        ZMod.stdAddChar ((h : ZMod q) * r))) := by
    intro r
    have hc : 0 < X / (q : ℝ) := div_pos hX hq_pos
    refine Summable.of_norm_bounded ((summable_wSixHat_int hc).mul_left (X / (q : ℝ))) (fun h => ?_)
    have hχ1 : ‖χ r‖ ≤ 1 := DirichletCharacter.norm_le_one χ r
    have hadd1 : ‖ZMod.stdAddChar ((h : ZMod q) * r)‖ = 1 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    rw [norm_mul, norm_mul, norm_mul, hadd1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hX.le hq_pos.le)]
    have hmul_arg : (h : ℝ) * X / (q : ℝ) = (h : ℝ) * (X / (q : ℝ)) := mul_div_assoc _ _ _
    rw [hmul_arg]
    calc ‖χ r‖ * (X / (q : ℝ) * ‖wSixHat ((h : ℝ) * (X / (q : ℝ)))‖)
        ≤ 1 * (X / (q : ℝ) * ‖wSixHat ((h : ℝ) * (X / (q : ℝ)))‖) :=
          mul_le_mul_of_nonneg_right hχ1 (by positivity)
      _ = X / (q : ℝ) * ‖wSixHat ((h : ℝ) * (X / (q : ℝ)))‖ := one_mul _
  rw [hnat_eq_int, hpart]
  have hstep : (∑ r : ZMod q, χ r * ∑' k : ℤ, (wSix (((q : ℝ) / X) * ((r.val : ℝ) / (q : ℝ) + (k : ℝ))) : ℂ)) =
      ∑ r : ZMod q, ∑' h : ℤ,
        χ r * ((((X / (q : ℝ) : ℝ) : ℂ) * wSixHat ((h : ℝ) * X / (q : ℝ))) *
          ZMod.stdAddChar ((h : ZMod q) * r)) := by
    apply Finset.sum_congr rfl; intro r _
    rw [hpois_r r, ← tsum_mul_left]
  rw [hstep, ← Summable.tsum_finsetSum (fun r _ => hsum_h r), ← tsum_mul_left]
  refine tsum_congr (fun h => ?_)
  have hsep : (∑ r : ZMod q, χ r * ZMod.stdAddChar ((h : ZMod q) * r)) =
      χ⁻¹ (h : ZMod q) * gaussSum χ ZMod.stdAddChar := by
    have hgm := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (h : ZMod q)
    rw [← hgm, gaussSum]
    apply Finset.sum_congr rfl; intro r _
    rw [AddChar.mulShift_apply]
  calc ∑ r : ZMod q, χ r * ((((X / (q : ℝ) : ℝ) : ℂ) * wSixHat ((h : ℝ) * X / (q : ℝ))) *
          ZMod.stdAddChar ((h : ZMod q) * r))
      = (((X / (q : ℝ) : ℝ) : ℂ) * wSixHat ((h : ℝ) * X / (q : ℝ))) *
          ∑ r : ZMod q, χ r * ZMod.stdAddChar ((h : ZMod q) * r) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    _ = ((X / (q : ℝ) : ℝ) : ℂ) * gaussSum χ ZMod.stdAddChar *
          (χ⁻¹ (h : ZMod q) * wSixHat ((h : ℝ) * X / (q : ℝ))) := by
        rw [hsep]; ring

/-- Specialization of twisted Poisson summation to even real quadratic primitive characters
with `gaussSum χ stdAddChar = +√q` and `q ≥ 2`. -/
theorem poisson_wSix_even_real_char {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (heven : χ (-1 : ZMod q) = 1) (hreal : ∀ a : ZMod q, χ⁻¹ a = χ a)
    (hgs : gaussSum χ ZMod.stdAddChar = (Real.sqrt (q : ℝ) : ℂ))
    {X : ℝ} (hX : 0 < X) :
    (∑' n : ℕ, χ (n : ZMod q) * (wSix ((n : ℝ) / X) : ℂ)) =
      ((X / Real.sqrt (q : ℝ) : ℝ) : ℂ) *
        ∑' k : ℕ, χ (k : ZMod q) * (wSixHat_even ((k : ℝ) * X / (q : ℝ)) : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [poisson_wSix_primitive_char χ hχ hX, hgs]
  have hpref : ((X / (q : ℝ) : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ) =
      ((X / Real.sqrt (q : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hmul : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    field_simp [hq_pos.ne', hsq]
    nlinarith [hmul]
  rw [hpref]
  refine congrArg (((X / Real.sqrt (q : ℝ) : ℝ) : ℂ) * ·) ?_
  let g : ℤ → ℂ := fun h => χ⁻¹ (h : ZMod q) * wSixHat ((h : ℝ) * X / (q : ℝ))
  have hsum_int : Summable g := by
    have hc : 0 < X / (q : ℝ) := div_pos hX hq_pos
    refine Summable.of_norm_bounded (summable_wSixHat_int hc) (fun h => ?_)
    dsimp only [g]
    rw [norm_mul, hreal]
    have hχ1 : ‖χ (h : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have harg : (h : ℝ) * X / (q : ℝ) = (h : ℝ) * (X / (q : ℝ)) := mul_div_assoc _ _ _
    rw [harg]
    calc ‖χ (h : ZMod q)‖ * ‖wSixHat ((h : ℝ) * (X / (q : ℝ)))‖
        ≤ 1 * ‖wSixHat ((h : ℝ) * (X / (q : ℝ)))‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
      _ = ‖wSixHat ((h : ℝ) * (X / (q : ℝ)))‖ := one_mul _
  have hpos : Summable (fun n : ℕ => g (n : ℤ)) := hsum_int.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
    hsum_int.comp_injective (fun a b h => by omega)
  have hzero : χ (0 : ZMod q) = 0 := by
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    exact MulChar.map_zero χ
  have hpos_succ : Summable (fun n : ℕ => g (((n + 1 : ℕ) : ℤ))) :=
    hsum_int.comp_injective (fun a b h => by omega)
  change (∑' h : ℤ, g h) = _
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add]
  have h0_term : g (0 : ℤ) = 0 := by
    dsimp only [g]; rw [hreal, Int.cast_zero, hzero, zero_mul]
  have hrhs_sum : Summable (fun k : ℕ => χ (k : ZMod q) * (wSixHat_even ((k : ℝ) * X / (q : ℝ)) : ℂ)) := by
    have hc : 0 < X / (q : ℝ) := div_pos hX hq_pos
    refine Summable.of_norm_bounded (((summable_wSixHat_int hc).comp_injective Int.ofNat_injective).mul_left 2)
      (fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hχ1 : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hev_le : |wSixHat_even ((k : ℝ) * X / (q : ℝ))| ≤ 2 * ‖wSixHat ((k : ℝ) * (X / (q : ℝ)))‖ := by
      rw [show |wSixHat_even _| = ‖(wSixHat_even _ : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs],
        wSixHat_even_ofReal, wSixHat_neg, mul_div_assoc]
      calc ‖wSixHat ((k : ℝ) * (X / (q : ℝ))) + starRingEnd ℂ (wSixHat ((k : ℝ) * (X / (q : ℝ))))‖
          ≤ ‖wSixHat ((k : ℝ) * (X / (q : ℝ)))‖ + ‖starRingEnd ℂ (wSixHat ((k : ℝ) * (X / (q : ℝ))))‖ :=
            norm_add_le _ _
        _ = 2 * ‖wSixHat ((k : ℝ) * (X / (q : ℝ)))‖ := by rw [RCLike.norm_conj]; ring
    calc ‖χ (k : ZMod q)‖ * |wSixHat_even ((k : ℝ) * X / (q : ℝ))|
        ≤ 1 * (2 * ‖wSixHat ((k : ℝ) * (X / (q : ℝ)))‖) :=
          mul_le_mul hχ1 hev_le (abs_nonneg _) zero_le_one
      _ = 2 * ‖wSixHat ((k : ℝ) * (X / (q : ℝ)))‖ := one_mul _
  rw [hrhs_sum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, h0_term, zero_add, hzero, zero_mul]
  rw [← hpos_succ.tsum_add hneg]
  refine tsum_congr (fun n => ?_)
  dsimp only [g]
  have hpos_chi : χ⁻¹ ((((n + 1 : ℕ) : ℤ) : ZMod q)) = χ (((n + 1 : ℕ) : ZMod q)) := by
    rw [hreal, Int.cast_natCast]
  have hpos_arg : ((((n + 1 : ℕ) : ℤ) : ℝ) * X / (q : ℝ)) = ((n + 1 : ℕ) : ℝ) * X / (q : ℝ) := by
    simp
  have hneg_chi : χ⁻¹ (((-((n : ℤ) + 1) : ℤ) : ZMod q)) = χ (((n + 1 : ℕ) : ZMod q)) := by
    rw [hreal, show (((-((n : ℤ) + 1) : ℤ) : ZMod q)) = (-1 : ZMod q) * ((n + 1 : ℕ) : ZMod q) by push_cast; ring,
      map_mul, heven, one_mul]
  have hneg_arg : (((-((n : ℤ) + 1) : ℤ) : ℝ) * X / (q : ℝ)) = -(((n + 1 : ℕ) : ℝ) * X / (q : ℝ)) := by
    push_cast; ring
  rw [hpos_chi, hpos_arg, hneg_chi, hneg_arg, wSixHat_even_ofReal]; ring

/-! ## Section 4: The exact even Fresnel identity for `wSix` -/

/-- For `x > 0`, `(2π i x)^(-1/2) + (-2π i x)^(-1/2) = 1 / √(π x)`. -/
private lemma cpow_two_pi_I_add_conj {x : ℝ} (hx : 0 < x) :
    ((Real.pi : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2 +
    ((Real.pi : ℂ) / (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2 =
      ((1 / (2 * Real.sqrt x) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h2x : 0 < 2 * x := by positivity
  have h1 : (Real.pi : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      (((1 / (2 * x) : ℝ) : ℂ)) * (-Complex.I) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; field_simp [hpi, hxC, Complex.I_ne_zero]
    linear_combination hI2
  have h2 : (Real.pi : ℂ) / (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) =
      (((1 / (2 * x) : ℝ) : ℂ)) * Complex.I := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; field_simp [hpi, hxC, Complex.I_ne_zero]
    linear_combination -hI2
  have hcp_mul : ∀ w : ℂ, w ≠ 0 →
      ((((1 / (2 * x) : ℝ) : ℂ)) * w) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (1 / (2 * x)) : ℝ) : ℂ) * w ^ (1 / 2 : ℂ) := by
    intro w hw
    have hr_pos : 0 < 1 / (2 * x) := by positivity
    have hr_ne : (((1 / (2 * x) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hr_pos.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hw),
      Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr_pos hw, add_mul, Complex.exp_add]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos]
  have hcp_I : Complex.I ^ (1 / 2 : ℂ) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
    have hlogI : Complex.log Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log, Complex.norm_I, Real.log_one, Complex.arg_I]; simp
    rw [hlogI, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I * (1 / 2 : ℂ) =
      (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    have hc : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
    have hs : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
    rw [hc, hs]
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast; field_simp [hsq2]; linear_combination (1 + Complex.I) * h2eq
  have hcp_negI : (-Complex.I) ^ (1 / 2 : ℂ) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
    have hlog : Complex.log (-Complex.I) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.log, norm_neg, Complex.norm_I, Real.log_one, Complex.arg_neg_I]; simp
    rw [hlog, show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I * (1 / 2 : ℂ) =
      (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    have hc : Complex.cos ((-(Real.pi / 4) : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
    have hs : Complex.sin ((-(Real.pi / 4) : ℝ) : ℂ) = ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four]
    rw [hc, hs]
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast; field_simp [hsq2]; linear_combination (1 - Complex.I) * h2eq
  rw [h1, h2, hcp_mul (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero),
    hcp_mul Complex.I Complex.I_ne_zero, hcp_negI, hcp_I]
  have hsq_split : Real.sqrt (1 / (2 * x)) = 1 / (Real.sqrt 2 * Real.sqrt x) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
  rw [hsq_split]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqx : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast; field_simp [hsq2, hsqx]
  linear_combination -h2eq

/-- **Exact even Fresnel identity**:
`∫_{t > 0} wSixHat_even (t^2) dt = ∫_{t > 0} wSix (t^2) dt`. -/
theorem fresnel_wSix_even :
    (∫ t in Set.Ioi (0 : ℝ), wSixHat_even (t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), wSix (t ^ 2) := by
  -- Prove the complex equality and take real parts.
  have hint_wSix_sq : IntegrableOn (fun t : ℝ => (wSix (t ^ 2) : ℂ)) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ => (wSix (t ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (wSix_continuous.comp (continuous_pow 2))
    have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) / (1 + t ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _)]
    have hle : 1 + t ^ 2 ≤ 2 * (1 + (t ^ 2) ^ 2) := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    calc wSix (t ^ 2) ≤ 1 / (1 + (t ^ 2) ^ 2) := wSix_le_inv_one_add_sq (t ^ 2)
      _ = 2 / (2 * (1 + (t ^ 2) ^ 2)) := by field_simp
      _ ≤ 2 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
  -- Integrability of `t ↦ wSixHat_even (t^2)` on `(0, ∞)`.
  have hint_hat : IntegrableOn (fun t : ℝ => (wSixHat_even (t ^ 2) : ℂ)) (Set.Ioi 0) := by
    have hcont : Continuous (fun t : ℝ => (wSixHat_even (t ^ 2) : ℂ)) := by
      have h1 : (fun t : ℝ => (wSixHat_even (t ^ 2) : ℂ)) =
          fun t => wSixHat (t ^ 2) + wSixHat (-(t ^ 2)) := by ext t; exact wSixHat_even_ofReal _
      rw [h1]
      exact (wSixHat_continuous.comp (continuous_pow 2)).add
        (wSixHat_continuous.comp ((continuous_pow 2).neg))
    have hdom : IntegrableOn (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 4).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ 1 + (t ^ 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
    have hle1 : 1 + t ^ 2 ≤ 2 * (1 + (t ^ 2) ^ 2) := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    have hle3 : 1 + (t ^ 2) ^ 2 ≤ (1 + (t ^ 2) ^ 2) ^ 3 := by
      calc 1 + (t ^ 2) ^ 2 = (1 + (t ^ 2) ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (1 + (t ^ 2) ^ 2) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
    calc |wSixHat_even (t ^ 2)| ≤ 2 / (1 + (t ^ 2) ^ 2) ^ 3 := abs_wSixHat_even_le (t ^ 2)
      _ = 4 / (2 * (1 + (t ^ 2) ^ 2) ^ 3) := by field_simp; norm_num
      _ ≤ 4 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  suffices hC : (∫ t in Set.Ioi (0 : ℝ), (wSixHat_even (t ^ 2) : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), (wSix (t ^ 2) : ℂ) by
    have h1 := congr_arg Complex.reCLM hC
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_hat,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_wSix_sq] at h1
    simpa using h1
  -- For `δ > 0`, define `I(δ) = ∫_{t > 0} exp(-δ t^2) * wSixHat_even (t^2) dt`.
  let I : ℝ → ℂ := fun δ =>
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * (wSixHat_even (t ^ 2) : ℂ)
  -- Limit 1: `I(δ) → ∫_{t > 0} wSixHat_even (t^2) dt` as `δ → 0+` by DCT.
  have hI_lim1 : Tendsto I (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), (wSixHat_even (t ^ 2) : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖(wSixHat_even (t ^ 2) : ℂ)‖) ?_ ?_ hint_hat.norm ?_
    · refine eventually_nhdsWithin_of_forall (fun δ _ => ?_)
      have hcont_w : Continuous (fun t : ℝ => (wSixHat_even (t ^ 2) : ℂ)) := by
        have h1 : (fun t : ℝ => (wSixHat_even (t ^ 2) : ℂ)) =
            fun t => wSixHat (t ^ 2) + wSixHat (-(t ^ 2)) := by ext t; exact wSixHat_even_ofReal _
        rw [h1]
        exact (wSixHat_continuous.comp (continuous_pow 2)).add
          (wSixHat_continuous.comp ((continuous_pow 2).neg))
      have hcont_e : Continuous (fun t : ℝ => Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
      exact (hcont_e.mul hcont_w).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => ?_)
      filter_upwards with t
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(δ : ℂ) * (t : ℂ) ^ 2).re = -(δ * t ^ 2) := by
        rw [show -(δ : ℂ) * (t : ℂ) ^ 2 = (((-(δ * t ^ 2) : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]
      rw [hre]
      have hexp1 : Real.exp (-(δ * t ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Set.mem_Ioi.mp hδ).le (sq_nonneg t)))
      calc Real.exp (-(δ * t ^ 2)) * ‖(wSixHat_even (t ^ 2) : ℂ)‖
          ≤ 1 * ‖(wSixHat_even (t ^ 2) : ℂ)‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
        _ = ‖(wSixHat_even (t ^ 2) : ℂ)‖ := one_mul _
    · filter_upwards with t
      have h0 : (wSixHat_even (t ^ 2) : ℂ) = Complex.exp (-(0 : ℂ) * (t : ℂ) ^ 2) * (wSixHat_even (t ^ 2) : ℂ) := by simp
      conv_rhs => rw [h0]
      exact tendsto_nhdsWithin_of_tendsto_nhds
        (((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)).mul
          continuous_const).continuousAt)
  -- For `δ > 0`, rewrite `I(δ)` by Fubini + `integral_gaussian_complex_Ioi`.
  let G : ℝ → ℝ → ℂ := fun δ x =>
    (wSix x : ℂ) *
      (((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2 +
       ((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2)
  have hI_eq : ∀ δ : ℝ, 0 < δ → I δ = ∫ x in Set.Ioi (0 : ℝ), G δ x := by
    intro δ hδ
    have hw_rep : ∀ t : ℝ, (wSixHat_even (t ^ 2) : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) *
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)) +
           Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2)) := by
      intro t
      rw [wSixHat_even_ofReal, ← fourier_wSix (t ^ 2), ← fourier_wSix (-(t ^ 2)),
        Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have hcut : ∀ ξ : ℝ, (∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) =
          ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ) := by
        intro ξ
        have hEq : (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (wSix x : ℂ)) =
            Set.indicator (Set.Ioi 0) (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ)) := by
          ext x
          by_cases hx : 0 < x
          · simp [Set.indicator, hx, smul_eq_mul]
          · simp [Set.indicator, hx, wSix_of_nonpos (not_lt.mp hx)]
        conv_lhs => rw [hEq]
        exact MeasureTheory.integral_indicator measurableSet_Ioi
      have hint_xi : ∀ ξ : ℝ, IntegrableOn
          (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ)) (Set.Ioi 0) := by
        intro ξ
        have hdom : IntegrableOn (fun x : ℝ => (1 : ℝ) / (1 + x ^ 2)) (Set.Ioi 0) :=
          (integrable_inv_one_add_sq.congr (Eventually.of_forall (fun x => by simp [div_eq_mul_inv]))).integrableOn
        have hcont : Continuous (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (wSix x : ℂ)) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id |>.mul continuous_const)).mul continuous_const)).mul
            (Complex.continuous_ofReal.comp wSix_continuous)
        refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
        filter_upwards with x
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (wSix_nonneg x)]
        exact wSix_le_inv_one_add_sq x
      rw [hcut (t ^ 2), hcut (-(t ^ 2)), ← integral_add (hint_xi (t ^ 2)) (hint_xi (-(t ^ 2)))]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      have h1 : (((-2 * Real.pi * x * t ^ 2 : ℝ) : ℂ) * Complex.I) =
          -(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2) := by push_cast; ring
      have h2 : (((-2 * Real.pi * x * -(t ^ 2) : ℝ) : ℂ) * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) ^ 2 := by push_cast; ring
      rw [h1, h2]; ring
    dsimp only [I]
    have hrewrite : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) * (wSixHat_even (t ^ 2) : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ),
          (wSix x : ℂ) *
            (Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) +
             Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      rw [hw_rep t, ← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      rw [mul_left_comm, mul_add, ← Complex.exp_add, ← Complex.exp_add]
      refine congrArg ((wSix x : ℂ) * ·) (congrArg₂ (· + ·)
        (congrArg Complex.exp (by ring)) (congrArg Complex.exp (by ring)))
    rw [hrewrite]
    -- Apply Fubini (`integral_integral_swap`) on `(volume.restrict (Ioi 0)) × (volume.restrict (Ioi 0))`.
    have hprod_int : Integrable (Function.uncurry (fun t x : ℝ =>
        (wSix x : ℂ) *
          (Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) +
           Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2))))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hcont_f : Continuous (Function.uncurry (fun t x : ℝ =>
          (wSix x : ℂ) *
            (Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) +
             Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)))) := by
        have hc1 : Continuous (fun p : ℝ × ℝ => (wSix p.2 : ℂ)) :=
          Complex.continuous_ofReal.comp (wSix_continuous.comp continuous_snd)
        have hc2 : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ) ^ 2)) :=
          Complex.continuous_exp.comp
            (((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg).mul
              ((Complex.continuous_ofReal.comp continuous_fst).pow 2))
        have hc3 : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ) ^ 2)) :=
          Complex.continuous_exp.comp
            (((continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg).mul
              ((Complex.continuous_ofReal.comp continuous_fst).pow 2))
        exact hc1.mul (hc2.add hc3)
      have hint_t : IntegrableOn (fun t : ℝ => 2 * Real.exp (-δ * t ^ 2)) (Set.Ioi 0) :=
        ((integrable_exp_neg_mul_sq hδ).const_mul 2).integrableOn
      have hint_x : IntegrableOn (fun x : ℝ => wSix x) (Set.Ioi 0) := by
        have hdom : IntegrableOn (fun x : ℝ => (1 : ℝ) / (1 + x ^ 2)) (Set.Ioi 0) :=
          (integrable_inv_one_add_sq.congr (Eventually.of_forall (fun x => by simp [div_eq_mul_inv]))).integrableOn
        exact Integrable.mono' hdom wSix_continuous.aestronglyMeasurable
          (Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (wSix_nonneg x)]; exact wSix_le_inv_one_add_sq x))
      have hprod_dom : Integrable (fun p : ℝ × ℝ => (2 * Real.exp (-δ * p.1 ^ 2)) * wSix p.2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        hint_t.mul_prod hint_x
      refine Integrable.mono' hprod_dom hcont_f.aestronglyMeasurable ?_
      filter_upwards with ⟨t, x⟩
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg x)]
      have hre1 : (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2).re = -(δ * t ^ 2) := by
        have harg : -((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2 =
            (((-(δ * t ^ 2) : ℝ) : ℂ)) + (((-(2 * Real.pi * x * t ^ 2) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hre2 : (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2).re = -(δ * t ^ 2) := by
        have harg : -((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2 =
            (((-(δ * t ^ 2) : ℝ) : ℂ)) + (((2 * Real.pi * x * t ^ 2 : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hnorm_sum : ‖Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2) +
          Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)‖ ≤
          2 * Real.exp (-δ * t ^ 2) := by
        calc _ ≤ ‖Complex.exp (-((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)‖ +
              ‖Complex.exp (-((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (t : ℂ) ^ 2)‖ := norm_add_le _ _
          _ = Real.exp (-(δ * t ^ 2)) + Real.exp (-(δ * t ^ 2)) := by rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2]
          _ = 2 * Real.exp (-δ * t ^ 2) := by ring_nf
      calc wSix x * ‖Complex.exp _ + Complex.exp _‖
          ≤ wSix x * (2 * Real.exp (-δ * t ^ 2)) := mul_le_mul_of_nonneg_left hnorm_sum (wSix_nonneg x)
        _ = 2 * Real.exp (-δ * t ^ 2) * wSix x := mul_comm _ _
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    dsimp only [G]
    rw [integral_const_mul]
    congr 1
    have hb1 : 0 < ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re := by
      have : ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = δ := by simp [Complex.mul_re]
      rw [this]; exact hδ
    have hb2 : 0 < ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re := by
      have : ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = δ := by simp [Complex.mul_re]
      rw [this]; exact hδ
    have hint_g : ∀ b : ℂ, 0 < b.re → IntegrableOn (fun t : ℝ => Complex.exp (-b * (t : ℂ) ^ 2)) (Set.Ioi 0) := by
      intro b hb
      refine Integrable.mono' (integrable_exp_neg_mul_sq hb).integrableOn
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Complex.norm_exp]
      have : (-b * (t : ℂ) ^ 2).re = -b.re * t ^ 2 := by
        rw [show (t : ℂ) ^ 2 = (((t ^ 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re]; ring
      rw [this]
    rw [integral_add (hint_g _ hb1) (hint_g _ hb2), integral_gaussian_complex_Ioi hb1,
      integral_gaussian_complex_Ioi hb2]
  -- Limit 2: `∫_{x > 0} G δ x dx → ∫_{x > 0} wSix x / (2 √x) dx` as `δ → 0+` by DCT.
  have hI_lim2 : Tendsto I (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ))) := by
    have hdom_x : IntegrableOn (fun x : ℝ => wSix x / Real.sqrt (2 * x)) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun x : ℝ => (2 : ℝ) / (1 + x ^ 2)) (Set.Ioi 0) :=
        ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun x => by
          simp [div_eq_mul_inv]))).integrableOn
      have hmeas : AEStronglyMeasurable (fun x : ℝ => wSix x / Real.sqrt (2 * x))
          (volume.restrict (Set.Ioi 0)) :=
        (wSix_continuous.continuousOn.div
          (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
          (fun x hx => (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) (Set.mem_Ioi.mp hx))).ne')).aestronglyMeasurable
          measurableSet_Ioi
      refine Integrable.mono' hdom hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      rw [Real.norm_of_nonneg (div_nonneg (wSix_nonneg x) (Real.sqrt_nonneg _))]
      by_cases hx1 : x ≤ 1
      · rw [wSix_pos_eq hx_pos]
        have h1 : x ^ 6 * Real.exp (-2 * Real.pi * x) ≤ x ^ 6 := by
          have : Real.exp (-2 * Real.pi * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
          nlinarith [pow_nonneg hx_pos.le 6]
        have hsq : x ≤ Real.sqrt (2 * x) := by
          conv_lhs => rw [← Real.sqrt_sq hx_pos.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hx6 : x ^ 6 / Real.sqrt (2 * x) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          have hx5 : x ^ 5 ≤ 1 := pow_le_one₀ hx_pos.le hx1
          calc x ^ 6 = x ^ 5 * x := by ring
            _ ≤ 1 * Real.sqrt (2 * x) := mul_le_mul hx5 hsq hx_pos.le zero_le_one
            _ = Real.sqrt (2 * x) := one_mul _
        have hle2 : (1 : ℝ) ≤ 2 / (1 + x ^ 2) := by
          rw [le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]; nlinarith
        exact (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans (hx6.trans hle2)
      · push Not at hx1
        have hsq : 1 ≤ Real.sqrt (2 * x) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        calc wSix x / Real.sqrt (2 * x) ≤ wSix x / 1 :=
              div_le_div_of_nonneg_left (wSix_nonneg x) (by norm_num) hsq
          _ = wSix x := div_one _
          _ ≤ 1 / (1 + x ^ 2) := wSix_le_inv_one_add_sq x
          _ ≤ 2 / (1 + x ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hG_lim : Tendsto (fun δ => ∫ x in Set.Ioi (0 : ℝ), G δ x) (𝓝[>] 0)
        (𝓝 (∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x => wSix x / Real.sqrt (2 * x)) ?_ ?_ hdom_x ?_
      · refine eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => ?_)
        have hδpos : 0 < δ := Set.mem_Ioi.mp hδ
        have hcont : Continuous (G δ) := by
          unfold G
          refine (Complex.continuous_ofReal.comp wSix_continuous).mul ?_
          have hc_pos : ∀ s : ℝ, Continuous (fun x : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2) := by
            intro s
            refine Continuous.div_const (continuous_iff_continuousAt.mpr (fun x => ?_)) 2
            have hne : (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
              intro h0
              have hre := congr_arg Complex.re h0
              simp [Complex.mul_re] at hre
              linarith
            have hslit : (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ∈ Complex.slitPlane := by
              rw [Complex.mem_slitPlane_iff]; left
              rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                Complex.inv_re]
              have hre : ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = δ := by
                simp [Complex.mul_re]
              rw [hre]
              exact mul_pos Real.pi_pos (div_pos hδpos (Complex.normSq_pos.mpr hne))
            have hden_cont : Continuous (fun y : ℝ =>
                (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) :=
              continuous_const.add
                (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
            have hc_div : ContinuousAt (fun y : ℝ =>
                (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)))) x :=
              (continuousAt_const (y := (Real.pi : ℂ))).div hden_cont.continuousAt hne
            exact ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
              (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit) hc_div
          have h1 : Continuous (fun x : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2) := by
            simpa using hc_pos 1
          have h2 : Continuous (fun x : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2) := by
            simpa [sub_eq_add_neg] using hc_pos (-1)
          exact h1.add h2
        exact hcont.aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) => ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := Set.mem_Ioi.mp hx
        dsimp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg x)]
        have hcp_bd : ∀ s : ℝ, |s| = 1 →
            ‖((Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ)‖ ≤
              1 / Real.sqrt (2 * x) := by
          intro s hs
          set w : ℂ := (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))
          have hden_ne : (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
            intro h0
            have hre := congr_arg Complex.re h0
            simp [Complex.mul_re] at hre
            linarith [Set.mem_Ioi.mp hδ]
          have hw_ne : w ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_pos.ne') hden_ne
          have hnorm_half : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
            rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
            have hre_log : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ * (1 / 2) := by
              rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
            rw [hre_log, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne), ← Real.sqrt_eq_rpow]
          rw [hnorm_half, norm_div, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
          have hden_ge : 2 * Real.pi * x ≤ ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ := by
            have him : ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).im =
                s * (2 * Real.pi * x) := by simp [Complex.mul_im, Complex.mul_re]
            calc 2 * Real.pi * x = |s * (2 * Real.pi * x)| := by
                  rw [abs_mul, hs, one_mul, abs_of_pos (by positivity)]
              _ = |((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).im| := by rw [him]
              _ ≤ ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ := Complex.abs_im_le_norm _
          have hdiv_le : Real.pi / ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ ≤
              1 / (2 * x) := by
            calc Real.pi / ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖
                ≤ Real.pi / (2 * Real.pi * x) :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden_ge
              _ = 1 / (2 * x) := by field_simp [Real.pi_pos.ne', hx_pos.ne']
          calc Real.sqrt (Real.pi / ‖(δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖)
              ≤ Real.sqrt (1 / (2 * x)) := Real.sqrt_le_sqrt hdiv_le
            _ = 1 / Real.sqrt (2 * x) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        have hb1 := hcp_bd 1 (by norm_num)
        have hb2 := hcp_bd (-1) (by norm_num)
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, ← sub_eq_add_neg] at hb1 hb2
        have hsum_le : ‖((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2 +
            ((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2‖ ≤
            1 / Real.sqrt (2 * x) := by
          calc _ ≤ ‖((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2‖ +
                ‖((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ) / 2‖ :=
                norm_add_le _ _
            _ = ‖((Real.pi : ℂ) / ((δ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ)‖ / 2 +
                ‖((Real.pi : ℂ) / ((δ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ (1 / 2 : ℂ)‖ / 2 := by
                rw [norm_div, norm_div, Complex.norm_ofNat]
            _ ≤ (1 / Real.sqrt (2 * x)) / 2 + (1 / Real.sqrt (2 * x)) / 2 := by linarith
            _ = 1 / Real.sqrt (2 * x) := by ring
        calc wSix x * ‖_‖ ≤ wSix x * (1 / Real.sqrt (2 * x)) :=
              mul_le_mul_of_nonneg_left hsum_le (wSix_nonneg x)
          _ = wSix x / Real.sqrt (2 * x) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := Set.mem_Ioi.mp hx
        dsimp only [G]
        rw [← cpow_two_pi_I_add_conj hx_pos]
        refine Tendsto.const_mul (wSix x : ℂ) ?_
        have hlim_pm : ∀ s : ℝ, s ≠ 0 →
            Tendsto (fun δ : ℝ =>
              ((Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2)
              (𝓝[>] 0)
              (𝓝 (((Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) ^ (1 / 2 : ℂ) / 2)) := by
          intro s hs
          have hden_ne : (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
            refine mul_ne_zero (by exact_mod_cast hs)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
                Complex.I_ne_zero) (by exact_mod_cast hx_pos.ne'))
          have hslit : (Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff]; right
            have hsimp : (Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) =
                (((-(1 / (2 * s * x)) : ℝ) : ℂ)) * Complex.I := by
              have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
              have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
              have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
              push_cast; field_simp [hpi, hxC, hsC, Complex.I_ne_zero]
              linear_combination Complex.I_sq
            rw [hsimp, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
            simp only [mul_one, zero_mul, add_zero]
            exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hx_pos.ne'))
          have hdiv_lim : Tendsto (fun δ : ℝ =>
              (Real.pi : ℂ) / ((δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))))
              (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) / ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))))) := by
            have hden_cont : Continuous (fun δ : ℝ =>
                (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) :=
              Complex.continuous_ofReal.add continuous_const
            have hden_lim : Tendsto (fun δ : ℝ =>
                (δ : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))
                (𝓝[>] 0) (𝓝 ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))) := by
              simpa [zero_add] using tendsto_nhdsWithin_of_tendsto_nhds (hden_cont.continuousAt (x := (0 : ℝ))).tendsto
            exact (tendsto_const_nhds (x := (Real.pi : ℂ))).div hden_lim hden_ne
          exact ((continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp hdiv_lim).div_const 2
        have hp1 := hlim_pm 1 one_ne_zero
        have hm1 := hlim_pm (-1) (by norm_num)
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, ← sub_eq_add_neg] at hp1 hm1
        exact hp1.add hm1
    exact hG_lim.congr' (eventually_nhdsWithin_of_forall (fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) =>
      (hI_eq δ (Set.mem_Ioi.mp hδ)).symm))
  -- Change of variables `x = t^2` on `Ioi 0`: `∫_{x > 0} wSix x / (2 √x) dx = ∫_{t > 0} wSix (t^2) dt`.
  have hcov : (∫ x in Set.Ioi (0 : ℝ), (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), (wSix (t ^ 2) : ℂ) := by
    have himg : (fun t : ℝ => t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; positivity
      · intro hx; exact ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩
    have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ h
      have h1 := congr_arg Real.sqrt h
      simpa [Real.sqrt_sq (Set.mem_Ioi.mp ht₁).le, Real.sqrt_sq (Set.mem_Ioi.mp ht₂).le] using h1
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * t) (Set.Ioi 0) t := by
      intro t _
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun x : ℝ => (wSix x : ℂ) * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ))
    rw [himg] at hsub
    rw [hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [abs_of_pos (by positivity : 0 < 2 * t), Real.sqrt_sq ht_pos.le, Complex.real_smul]
    push_cast; field_simp [ht_pos.ne']
  rw [← hcov]
  exact tendsto_nhds_unique hI_lim1 hI_lim2

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
