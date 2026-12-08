import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import New.Main

open Finset MeasureTheory
open scoped Interval

noncomputable section

private def theta (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private def psi (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n

/-- The majorant used for the Chebyshev error: 92 t^(3/5). -/
private def E35 (t : ℝ) : ℝ := 92 * t ^ (3 / 5 : ℝ)

/-- GRH implies that the Riemann zeta function has no zeros to the right of 1/2. -/
private lemma riemannZeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1
  intro hz
  by_cases hneg : ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)
  · obtain ⟨n, hn⟩ := hneg
    have hre : s.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      simp only [Complex.mul_re]
      simp
    linarith
  · have h := New.zeta_zeros_on_line New.grh s hz hneg hs1
    linarith

/-- log t ≤ 20 t^(1/20) for positive t. -/
private lemma log_le_twenty_rpow (t : ℝ) (ht : 0 < t) :
    Real.log t ≤ t ^ (1 / 20 : ℝ) * 20 := by
  have h := Real.log_le_rpow_div ht.le (by norm_num : (0 : ℝ) < 1 / 20)
  have hinv : ((1 / 20 : ℝ))⁻¹ = 20 := by field_simp
  rw [div_eq_mul_inv, hinv] at h
  exact h

/-- The Chebyshev error is bounded by 92 t^(3/5) in the range of interest. -/
private lemma theta_err_le (t : ℝ) (ht : 73.2 ≤ t) : |theta t - t| ≤ E35 t := by
  have hx2 : (2 : ℝ) ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlg : 0 ≤ Real.log t := Real.log_nonneg ht1
  have h3 := Conjectures.Goldbach.ExplicitPsiSubTheta t hx2
  dsimp only at h3
  obtain ⟨hps0, hth0⟩ := h3
  have hps : 0 ≤ psi t - theta t := hps0
  have hth : psi t - theta t ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := hth0
  have hsch : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t|
      ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi riemannZeta_ne_zero_of_half_lt_re t ht
  have hkey : |theta t - t| ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t
        + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
    have hid : (theta t - psi t) + (psi t - t) = theta t - t := by ring
    have hid2 : theta t - psi t = -(psi t - theta t) := by ring
    calc |theta t - t|
        = |(theta t - psi t) + (psi t - t)| := by rw [hid]
      _ ≤ |theta t - psi t| + |psi t - t| := abs_add_le _ _
      _ = |theta t - psi t| + |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| := by
          rw [psi]
      _ = |-(psi t - theta t)| + |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| := by
          rw [hid2]
      _ = (psi t - theta t)
          + |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| := by
          rw [abs_neg, abs_of_nonneg hps]
      _ ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t
          + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
          have hh := hth
          have hh2 := hsch
          linarith
  have hlog : Real.log t ≤ t ^ (1 / 20 : ℝ) * 20 := log_le_twenty_rpow t ht0
  have hlogsq : (Real.log t) ^ 2 ≤ 400 * t ^ (1 / 10 : ℝ) := by
    have hsq : (Real.log t) ^ 2 ≤ (t ^ (1 / 20 : ℝ) * 20) ^ 2 :=
      (sq_le_sq₀ hlg (by positivity)).2 hlog
    have hrp : (t ^ (1 / 20 : ℝ)) ^ 2 = t ^ (1 / 10 : ℝ) := by
      have h := Real.rpow_add ht0 (1 / 20 : ℝ) (1 / 20 : ℝ)
      norm_num at h
      nlinarith [h]
    nlinarith [hsq, hrp]
  have hsqrt : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have hprod1 : t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ) = t ^ (3 / 5 : ℝ) := by
    have h := Real.rpow_add ht0 (1 / 2 : ℝ) (1 / 10 : ℝ)
    norm_num at h
    nlinarith [h]
  have hprod2 : t ^ (1 / 3 : ℝ) * t ^ (1 / 20 : ℝ) = t ^ (23 / 60 : ℝ) := by
    have h := Real.rpow_add ht0 (1 / 3 : ℝ) (1 / 20 : ℝ)
    norm_num at h
    nlinarith [h]
  have hmon1 : t ^ (1 / 2 : ℝ) ≤ t ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)
  have hmon2 : t ^ (23 / 60 : ℝ) ≤ t ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (23 / 60 : ℝ) ≤ 3 / 5)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 2
      norm_num at h
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlog4nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hpi : (1 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_three
    linarith
  have hmain :
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t
        + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ 92 * t ^ (3 / 5 : ℝ) := by
    have ht35 : 0 ≤ t ^ (3 / 5 : ℝ) := Real.rpow_nonneg ht0.le (3 / 5 : ℝ)
    have ht13 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le (1 / 3 : ℝ)
    have e1 : Real.log 4 * Real.sqrt t ≤ 2 * t ^ (3 / 5 : ℝ) := by
      calc Real.log 4 * Real.sqrt t
          ≤ Real.log 4 * t ^ (3 / 5 : ℝ) := by
            rw [hsqrt]
            exact mul_le_mul_of_nonneg_left hmon1 hlog4nonneg
        _ ≤ 2 * t ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right hlog4 ht35
    have e2 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 40 * t ^ (3 / 5 : ℝ) := by
      have hstep : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 2 * t ^ (1 / 3 : ℝ) * (t ^ (1 / 20 : ℝ) * 20) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) ht13)
      calc 2 * t ^ (1 / 3 : ℝ) * Real.log t
          ≤ 2 * t ^ (1 / 3 : ℝ) * (t ^ (1 / 20 : ℝ) * 20) := hstep
        _ = 40 * (t ^ (1 / 3 : ℝ) * t ^ (1 / 20 : ℝ)) := by ring
        _ = 40 * t ^ (23 / 60 : ℝ) := by rw [hprod2]
        _ ≤ 40 * t ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_left hmon2 (by norm_num)
    have e3 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ 50 * t ^ (3 / 5 : ℝ) := by
      have hstep : Real.sqrt t * (Real.log t) ^ 2 ≤ 400 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ)) := by
        calc Real.sqrt t * (Real.log t) ^ 2
            ≤ Real.sqrt t * (400 * t ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg _)
          _ = 400 * (Real.sqrt t * t ^ (1 / 10 : ℝ)) := by ring
          _ = 400 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ)) := by rw [hsqrt]
      have hfrac : (400 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ)) / (8 * Real.pi)
          ≤ 50 * t ^ (3 / 5 : ℝ) := by
        rw [hprod1]
        have hone : (400 : ℝ) * t ^ (3 / 5 : ℝ) / (8 * Real.pi) = 50 * t ^ (3 / 5 : ℝ) / Real.pi := by
          ring
        rw [hone]
        have hle : (1 : ℝ) / Real.pi ≤ 1 := by
          have hpos : (0 : ℝ) < Real.pi := Real.pi_pos
          simpa using (inv_le_one₀ hpos).2 hpi
        calc 50 * t ^ (3 / 5 : ℝ) / Real.pi
            = 50 * (t ^ (3 / 5 : ℝ) * (1 / Real.pi)) := by ring
          _ ≤ 50 * (t ^ (3 / 5 : ℝ) * 1) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle ht35) (by norm_num)
          _ = 50 * t ^ (3 / 5 : ℝ) := by ring
      have hdiv : (Real.sqrt t * (Real.log t) ^ 2) / (8 * Real.pi)
          ≤ ((400 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ))) / (8 * Real.pi) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos) (mul_pos (by norm_num) Real.pi_pos)]
        exact mul_le_mul_of_nonneg_right hstep (mul_nonneg (by norm_num) Real.pi_pos.le)
      calc Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)
          ≤ ((400 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ))) / (8 * Real.pi) := hdiv
        _ ≤ 50 * t ^ (3 / 5 : ℝ) := hfrac
    calc (Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t)
          + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)
        ≤ (2 * t ^ (3 / 5 : ℝ) + 2 * t ^ (1 / 3 : ℝ) * Real.log t)
          + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
            have h : Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t
                ≤ 2 * t ^ (3 / 5 : ℝ) + 2 * t ^ (1 / 3 : ℝ) * Real.log t :=
              by exact add_le_add_left e1 _
            exact add_le_add_left h _
        _ ≤ (2 * t ^ (3 / 5 : ℝ) + 40 * t ^ (3 / 5 : ℝ))
          + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
            have h : 2 * t ^ (3 / 5 : ℝ) + 2 * t ^ (1 / 3 : ℝ) * Real.log t
                ≤ 2 * t ^ (3 / 5 : ℝ) + 40 * t ^ (3 / 5 : ℝ) := add_le_add_right e2 _
            exact add_le_add_left h _
        _ ≤ (2 * t ^ (3 / 5 : ℝ) + 40 * t ^ (3 / 5 : ℝ))
          + (50 * t ^ (3 / 5 : ℝ)) := by
            exact add_le_add_right e3 _
        _ = 92 * t ^ (3 / 5 : ℝ) := by ring
  have hfinal : |theta t - t| ≤ E35 t := hkey.trans hmain
  exact hfinal

/-- For t with 3 ≤ t one has log t ≥ 1. -/
private lemma log_ge_one_of_three_le (t : ℝ) (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have hlog3 : 1 ≤ Real.log 3 := by
    have h := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr
      (le_of_lt Real.exp_one_lt_three)
    exact h
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h1 : Real.log 3 ≤ Real.log t := Real.log_le_log h3 ht
  linarith


/-- The reciprocal-prime sum over a window [x0, x0^2] equals log 2 up to an error of
the shape 644 * x0^(-2/5). -/
private lemma window_raw (x₀ : ℝ) (hx₀ : (73.2 : ℝ) ≤ x₀) :
    |(∑ p ∈ (Finset.Ioc ⌊x₀⌋₊ ⌊x₀ ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
      ≤ 644 * x₀ ^ (-(2 / 5 : ℝ)) := by
  have hx₀2 : (2 : ℝ) ≤ x₀ := by linarith
  have hx₀0 : (0 : ℝ) ≤ x₀ := by linarith
  have hx₀1 : (1 : ℝ) ≤ x₀ := by linarith
  have hx₀pos : (0 : ℝ) < x₀ := by linarith
  set x : ℝ := x₀ ^ 2 with hxdef
  have hx0 : (0 : ℝ) < x := by
    rw [hxdef, pow_two]
    exact mul_pos hx₀pos hx₀pos
  have hx0le : (0 : ℝ) ≤ x := hx0.le
  have hx₀x : x₀ ≤ x := by
    rw [hxdef, pow_two]
    have h1 : (1 : ℝ) * x₀ ≤ x₀ * x₀ := mul_le_mul_of_nonneg_right (by linarith) hx₀0
    linarith
  have hlogx₀pos : (0 : ℝ) < Real.log x₀ := Real.log_pos (by linarith [hx₀1])
  have hlogx₀ne : Real.log x₀ ≠ 0 := hlogx₀pos.ne'
  have hlogx₀1 : (1 : ℝ) ≤ Real.log x₀ := log_ge_one_of_three_le x₀ (by linarith [hx₀])
  have hlogx : Real.log x = 2 * Real.log x₀ := by
    rw [hxdef, pow_two, Real.log_mul hx₀pos.ne' hx₀pos.ne']
    ring
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by rw [hlogx]; linarith
  have hmain : Real.log (Real.log x) - Real.log (Real.log x₀) = Real.log 2 := by
    rw [hlogx, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogx₀ne]
    ring
  have hE : ContinuousOn E35 (Set.Icc x₀ x) := by
    unfold E35
    exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 5)).const_mul 92).continuousOn.mono
      (Set.Icc x₀ x |>.subset_univ)
  have hbound : ∀ t ∈ Set.Icc x₀ x, |theta t - t| ≤ E35 t := by
    intro t ht
    exact theta_err_le t (by linarith [hx₀, ht.1])
  have hbridge :=
    Conjectures.Goldbach.MertensAbelBridge x₀ x E35 hx₀2 hx₀x hE hbound
  have hb1 : E35 x / (x * Real.log x) ≤ 92 * x ^ (-(2 / 5 : ℝ)) := by
    unfold E35
    have hden : (0 : ℝ) < x * Real.log x := by
      apply mul_pos hx0
      exact Real.log_pos (by linarith [hlogx1])
    rw [div_le_iff₀ hden]
    have hrp : x ^ (-(2 / 5 : ℝ)) * x = x ^ (3 / 5 : ℝ) := by
      calc x ^ (-(2 / 5 : ℝ)) * x = x ^ (-(2 / 5 : ℝ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (-(2 / 5 : ℝ) + 1) := (Real.rpow_add hx0 (-(2 / 5 : ℝ)) 1).symm
        _ = x ^ (3 / 5 : ℝ) := by rw [show (-(2 / 5 : ℝ) + 1) = (3 / 5 : ℝ) by norm_num]
    calc 92 * x ^ (3 / 5 : ℝ)
        ≤ 92 * x ^ (3 / 5 : ℝ) * Real.log x := by
          have hnonneg : (0 : ℝ) ≤ 92 * x ^ (3 / 5 : ℝ) := by positivity
          have hh := mul_le_mul_of_nonneg_left hlogx1 hnonneg
          linarith
        _ = (92 * x ^ (-(2 / 5 : ℝ))) * (x * Real.log x) := by
          rw [← hrp]
          ring
  have hb2 : E35 x₀ / (x₀ * Real.log x₀) ≤ 92 * x₀ ^ (-(2 / 5 : ℝ)) := by
    unfold E35
    have hden : (0 : ℝ) < x₀ * Real.log x₀ := by
      apply mul_pos hx₀pos
      exact hlogx₀pos
    rw [div_le_iff₀ hden]
    have hrp : x₀ ^ (-(2 / 5 : ℝ)) * x₀ = x₀ ^ (3 / 5 : ℝ) := by
      calc x₀ ^ (-(2 / 5 : ℝ)) * x₀ = x₀ ^ (-(2 / 5 : ℝ)) * x₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x₀ ^ (-(2 / 5 : ℝ) + 1) := (Real.rpow_add hx₀pos (-(2 / 5 : ℝ)) 1).symm
        _ = x₀ ^ (3 / 5 : ℝ) := by rw [show (-(2 / 5 : ℝ) + 1) = (3 / 5 : ℝ) by norm_num]
    calc 92 * x₀ ^ (3 / 5 : ℝ)
        ≤ 92 * x₀ ^ (3 / 5 : ℝ) * Real.log x₀ := by
          have hnonneg : (0 : ℝ) ≤ 92 * x₀ ^ (3 / 5 : ℝ) := by positivity
          have hh := mul_le_mul_of_nonneg_left hlogx₀1 hnonneg
          linarith
        _ = (92 * x₀ ^ (-(2 / 5 : ℝ))) * (x₀ * Real.log x₀) := by
          rw [← hrp]
          ring
  have hpoint : ∀ t ∈ Set.Icc x₀ x,
      (E35 t * (Real.log t + 1)) / (t ^ 2 * (Real.log t) ^ 2)
        ≤ 184 * t ^ (-(7 / 5 : ℝ)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by
      have h1 : (0 : ℝ) < x₀ := hx₀pos
      have h2 : x₀ ≤ t := ht.1
      linarith
    have ht1 : (1 : ℝ) ≤ t := by linarith only [ht.1, hx₀1]
    have ht1' : (1 : ℝ) < t := by linarith only [ht.1, hx₀]
    have hlogt : (1 : ℝ) ≤ Real.log t := by
      have h1 : Real.log x₀ ≤ Real.log t := Real.log_le_log hx₀pos ht.1
      linarith
    have hlogtpos : 0 < Real.log t := Real.log_pos ht1'
    have hsq : Real.log t + 1 ≤ 2 * (Real.log t) ^ 2 := by
      have hfac : (0 : ℝ) ≤ (2 * Real.log t + 1) * (Real.log t - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hpoly : 2 * (Real.log t) ^ 2 - (Real.log t) - 1
          = (2 * Real.log t + 1) * (Real.log t - 1) := by ring
      nlinarith only [hfac, hpoly]
    have hnum : (0 : ℝ) ≤ 92 * t ^ (3 / 5 : ℝ) := by positivity
    have hrp1 : t ^ (-(7 / 5 : ℝ)) * t ^ 2 = t ^ (3 / 5 : ℝ) := by
      calc t ^ (-(7 / 5 : ℝ)) * t ^ 2 = t ^ (-(7 / 5 : ℝ)) * t ^ (2 : ℝ) :=
            by rw [← Real.rpow_two]
        _ = t ^ (-(7 / 5 : ℝ) + 2) := (Real.rpow_add ht0 (-(7 / 5 : ℝ)) 2).symm
        _ = t ^ (3 / 5 : ℝ) := by rw [show (-(7 / 5 : ℝ) + 2) = (3 / 5 : ℝ) by norm_num]
    have hkey : 92 * t ^ (3 / 5 : ℝ) * (Real.log t + 1)
        ≤ 184 * t ^ (3 / 5 : ℝ) * (Real.log t) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hsq hnum
      have h2 : 92 * t ^ (3 / 5 : ℝ) * (2 * (Real.log t) ^ 2)
          = 184 * t ^ (3 / 5 : ℝ) * (Real.log t) ^ 2 := by ring
      rw [h2] at hh
      exact hh
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 2 * (Real.log t) ^ 2)]
    calc 92 * t ^ (3 / 5 : ℝ) * (Real.log t + 1)
        ≤ 184 * t ^ (3 / 5 : ℝ) * (Real.log t) ^ 2 := hkey
      _ = (184 * t ^ (-(7 / 5 : ℝ))) * (t ^ 2 * (Real.log t) ^ 2) := by
        calc 184 * t ^ (3 / 5 : ℝ) * (Real.log t) ^ 2
            = 184 * (t ^ (-(7 / 5 : ℝ)) * t ^ 2) * (Real.log t) ^ 2 := by rw [hrp1]
          _ = (184 * t ^ (-(7 / 5 : ℝ))) * (t ^ 2 * (Real.log t) ^ 2) := by ring
  have hlogC : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc x₀ x) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have h1 : (0 : ℝ) < x₀ := hx₀pos
      have h2 : x₀ ≤ t := ht.1
      linarith
    exact (Real.continuousAt_log ht0).continuousWithinAt
  have hnumC : ContinuousOn (fun t : ℝ => E35 t * (Real.log t + 1)) (Set.Icc x₀ x) :=
    hE.mul (hlogC.add continuousOn_const)
  have hdenC : ContinuousOn (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2) (Set.Icc x₀ x) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have h1 : (0 : ℝ) < x₀ := hx₀pos
      have h2 : x₀ ≤ t := ht.1
      linarith
    have h1 : ContinuousAt (fun t : ℝ => t ^ 2) t := continuousAt_id.pow 2
    have h2 : ContinuousAt (fun t : ℝ => (Real.log t) ^ 2) t := (Real.continuousAt_log ht0).pow 2
    exact (h1.mul h2).continuousWithinAt
  have hden0 : ∀ t ∈ Set.Icc x₀ x, t ^ 2 * (Real.log t) ^ 2 ≠ 0 := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have h1 : (0 : ℝ) < x₀ := hx₀pos
      have h2 : x₀ ≤ t := ht.1
      linarith
    have ht1 : 1 < t := by linarith [ht.1, hx₀]
    have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hl)
  have hIf : IntervalIntegrable
      (fun t : ℝ => (E35 t * (Real.log t + 1)) / (t ^ 2 * (Real.log t) ^ 2)) volume x₀ x :=
    ContinuousOn.intervalIntegrable_of_Icc hx₀x (hnumC.div hdenC hden0)
  have hIg : IntervalIntegrable (fun t : ℝ => 184 * t ^ (-(7 / 5 : ℝ))) volume x₀ x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx₀x
    intro t ht
    have ht0 : t ≠ 0 := by
      have h1 : (0 : ℝ) < x₀ := hx₀pos
      have h2 : x₀ ≤ t := ht.1
      linarith
    exact ((Real.continuousAt_rpow_const t (-(7 / 5 : ℝ)) (Or.inl ht0)).const_mul 184).continuousWithinAt
  have hint : (∫ t in x₀..x, (E35 t * (Real.log t + 1)) / (t ^ 2 * (Real.log t) ^ 2))
      ≤ ∫ t in x₀..x, 184 * t ^ (-(7 / 5 : ℝ)) :=
    intervalIntegral.integral_mono_on hx₀x hIf hIg hpoint
  have hderiv : ∀ t ∈ Set.uIcc x₀ x,
      HasDerivAt (fun t : ℝ => -(460 : ℝ) * t ^ (-(2 / 5 : ℝ))) (184 * t ^ (-(7 / 5 : ℝ))) t := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rw [Set.uIcc_of_le hx₀x] at ht
      have h1 : (0 : ℝ) < x₀ := hx₀pos
      have h2 : x₀ ≤ t := ht.1
      linarith
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := -(2 / 5 : ℝ)) (Or.inl ht0)
    have hexp : (-(2 / 5) : ℝ) - 1 = -(7 / 5 : ℝ) := by ring
    have h3 : HasDerivAt (fun y : ℝ => y ^ (-(2 / 5 : ℝ)))
        ((-(2 / 5 : ℝ)) * t ^ (-(7 / 5 : ℝ))) t := by
      simpa only [hexp] using h1
    have h4 := h3.const_mul (-460)
    have hfun : (fun y : ℝ => -460 * (fun x : ℝ => x ^ (-(2 / 5 : ℝ))) y)
        = (fun y : ℝ => -(460 : ℝ) * y ^ (-(2 / 5 : ℝ))) := by rfl
    have hder : (-460 : ℝ) * ((-(2 / 5 : ℝ)) * t ^ (-(7 / 5 : ℝ)))
        = 184 * t ^ (-(7 / 5 : ℝ)) := by ring
    rw [hfun, hder] at h4
    exact h4
  have hint2 : (∫ t in x₀..x, 184 * t ^ (-(7 / 5 : ℝ)))
      = -(460 : ℝ) * x ^ (-(2 / 5 : ℝ)) - (-(460 : ℝ) * x₀ ^ (-(2 / 5 : ℝ))) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIg
  have hint3 : (∫ t in x₀..x, 184 * t ^ (-(7 / 5 : ℝ))) ≤ 460 * x₀ ^ (-(2 / 5 : ℝ)) := by
    rw [hint2]
    have hxn : (0 : ℝ) ≤ x ^ (-(2 / 5 : ℝ)) := Real.rpow_nonneg hx0le _
    have hx₀n : (0 : ℝ) ≤ x₀ ^ (-(2 / 5 : ℝ)) := Real.rpow_nonneg hx₀0 _
    linarith
  have hxpow : x ^ (-(2 / 5 : ℝ)) ≤ x₀ ^ (-(2 / 5 : ℝ)) := by
    have hsq : x = x₀ ^ (2 : ℝ) := by
      calc x = x₀ ^ 2 := hxdef
        _ = x₀ ^ (2 : ℝ) := by rw [← Real.rpow_two]
    rw [hsq]
    calc (x₀ ^ (2 : ℝ)) ^ (-(2 / 5 : ℝ)) = x₀ ^ (2 * (-(2 / 5 : ℝ))) :=
            (Real.rpow_mul hx₀0 2 (-(2 / 5 : ℝ))).symm
      _ ≤ x₀ ^ (-(2 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx₀1 (by norm_num)
  have htotal : E35 x / (x * Real.log x) + E35 x₀ / (x₀ * Real.log x₀)
      + (∫ t in x₀..x, E35 t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      ≤ 644 * x₀ ^ (-(2 / 5 : ℝ)) := by
    have h1 := hb1
    have h2 := hb2
    have h3 := hint
    have h4 := hint3
    have h5 : 92 * x ^ (-(2 / 5 : ℝ)) ≤ 92 * x₀ ^ (-(2 / 5 : ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left hxpow (show (0 : ℝ) ≤ 92 by norm_num)
      exact hh
    calc E35 x / (x * Real.log x) + E35 x₀ / (x₀ * Real.log x₀)
        + (∫ t in x₀..x, E35 t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
        ≤ 92 * x ^ (-(2 / 5 : ℝ)) + 92 * x₀ ^ (-(2 / 5 : ℝ))
            + (∫ t in x₀..x, 184 * t ^ (-(7 / 5 : ℝ))) := by linarith only [h1, h2, h3]
      _ ≤ 92 * x₀ ^ (-(2 / 5 : ℝ)) + 92 * x₀ ^ (-(2 / 5 : ℝ))
            + 460 * x₀ ^ (-(2 / 5 : ℝ)) := by linarith only [h4, h5]
      _ = 644 * x₀ ^ (-(2 / 5 : ℝ)) := by ring
  have hfinal' :
      |(∑ p ∈ (Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
        ≤ 644 * x₀ ^ (-(2 / 5 : ℝ)) := by
    rw [hmain] at hbridge
    exact hbridge.trans htotal
  simpa only [hxdef] using hfinal'


theorem kc_mertens_short :
    ∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2| ≤
        C * y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * (Real.log y) ^ 2 := by
  intro β₀ hβ₀ _
  set e : ℝ := max ((1 + β₀) / 2) (5 / 6) - 1 with he
  have hmaxlt : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
  have helow : -(1 / 6 : ℝ) ≤ e := by
    have h1 : (5 : ℝ) / 6 ≤ max ((1 + β₀) / 2) (5 / 6) := le_max_right _ _
    linarith
  have helow2 : -(1 / 2 : ℝ) ≤ e := by linarith [helow]
  have helow25 : -(2 / 5 : ℝ) ≤ e := by linarith [helow]
  refine ⟨50000, by norm_num, ?_⟩
  intro y hy3
  rw [he]
  have hset : ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)))
      = (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      have hpin : p ∈ Finset.Icc 1 (Nat.floor (y ^ 2)) := (Finset.mem_filter.mp hp).1
      have hpf : Nat.Prime p ∧ y < (p : ℝ) := (Finset.mem_filter.mp hp).2
      have hprime : Nat.Prime p := hpf.1
      have hyp : y < (p : ℝ) := hpf.2
      have hupp : p ≤ Nat.floor (y ^ 2) := (Finset.mem_Icc.mp hpin).2
      have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hlt : (⌊y⌋₊ : ℝ) < (p : ℝ) := by linarith
      have hlt' : ⌊y⌋₊ < p := by exact_mod_cast hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt', hupp⟩, hprime⟩
    · intro hp
      have hpin : p ∈ Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊ := (Finset.mem_filter.mp hp).1
      have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hlt : ⌊y⌋₊ < p := (Finset.mem_Ioc.mp hpin).1
      have hupp : p ≤ Nat.floor (y ^ 2) := (Finset.mem_Ioc.mp hpin).2
      have htwo : 2 ≤ p := Nat.Prime.two_le hprime
      have h1 : 1 ≤ p := le_trans (by norm_num) htwo
      have h2 : ⌊y⌋₊ + 1 ≤ p := Nat.succ_le_of_lt hlt
      have h3 : (⌊y⌋₊ + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      have hf : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
      have hyhyp : y < (p : ℝ) := by linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hupp⟩, hprime, hyhyp⟩
  rw [hset]
  by_cases hybig : (73.2 : ℝ) ≤ y
  · have hwin := window_raw y hybig
    have hy1 : (1 : ℝ) ≤ y := by linarith
    have hrpow : y ^ (-(2 / 5 : ℝ)) ≤ y ^ e :=
      Real.rpow_le_rpow_of_exponent_le hy1 helow25
    have hlogsq : (1 : ℝ) ≤ (Real.log y) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log y := log_ge_one_of_three_le y hy3
      have h0 : (0 : ℝ) ≤ Real.log y := Real.log_nonneg (by linarith)
      nlinarith [sq_nonneg (Real.log y - 1)]
    calc |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
        ≤ 644 * y ^ (-(2 / 5 : ℝ)) := hwin
      _ ≤ 644 * y ^ e := mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ ≤ 644 * y ^ e * (Real.log y) ^ 2 := by
          have h0 : (0 : ℝ) ≤ 644 * y ^ e := by
            have h1 : (0 : ℝ) ≤ y ^ e := Real.rpow_nonneg (by linarith) _
            exact mul_nonneg (by norm_num) h1
          calc 644 * y ^ e = 644 * y ^ e * 1 := by ring
            _ ≤ 644 * y ^ e * (Real.log y) ^ 2 := mul_le_mul_of_nonneg_left hlogsq h0
      _ ≤ 50000 * y ^ e * (Real.log y) ^ 2 := by
          have hsub : (0 : ℝ) ≤ 50000 - 644 := by norm_num
          have h0 : (0 : ℝ) ≤ y ^ e * (Real.log y) ^ 2 := by
            have h1 : (0 : ℝ) ≤ y ^ e := Real.rpow_nonneg (by linarith) _
            exact mul_nonneg h1 (sq_nonneg _)
          calc 644 * y ^ e * (Real.log y) ^ 2
              ≤ 644 * y ^ e * (Real.log y) ^ 2 + (50000 - 644) * (y ^ e * (Real.log y) ^ 2) := by
                have hh := mul_nonneg hsub h0
                linarith
            _ = 50000 * y ^ e * (Real.log y) ^ 2 := by ring
  · have hy73 : y < (73.2 : ℝ) := by linarith
    have hsum_nonneg :
        0 ≤ (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2.1
      have htwo : 2 ≤ p := Nat.Prime.two_le hpr
      have h0 : 0 < p := by omega
      have hpp : (0 : ℝ) < p := by exact_mod_cast h0
      have hh : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
      exact hh
    have hsum_le :
        (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ))
          ≤ y ^ 2 := by
      have hone : ∀ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) ≤ 1 := by
        intro p hp
        have hpr := (Finset.mem_filter.mp hp).2.1
        have htwo : 2 ≤ p := Nat.Prime.two_le hpr
        have h0 : 0 < p := by omega
        have hpp : (0 : ℝ) < p := by exact_mod_cast h0
        have h1n : (1 : ℕ) ≤ p := by omega
        have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpp).2 (by exact_mod_cast h1n)
        exact h1
      have hstep : (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ))
          ≤ ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))).card := by
        calc (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ))
            ≤ ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))).card • (1 : ℝ) :=
              Finset.sum_le_card_nsmul _ _ 1 hone
          _ = ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))).card := by simp
      have hcard :
          ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))).card
            ≤ (Nat.floor (y ^ 2) : ℕ) := by
        calc ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))).card
            ≤ (Finset.Icc 1 (Nat.floor (y ^ 2))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = (Nat.floor (y ^ 2) : ℕ) := by
            rw [Nat.card_Icc]
            omega
      have hfl : (Nat.floor (y ^ 2) : ℝ) ≤ y ^ 2 := Nat.floor_le (sq_nonneg y)
      calc (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ))
          ≤ ((Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ))).card := hstep
        _ ≤ (Nat.floor (y ^ 2) : ℝ) := by exact_mod_cast hcard
        _ ≤ y ^ 2 := hfl
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog2nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have habs :
        |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
          ≤ 5360 := by
      rw [← hset]
      rw [abs_le]
      constructor
      · have h1 : (0 : ℝ) ≤ (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) :=
          hsum_nonneg
        linarith
      · have h1 : (∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) ≤ y ^ 2 :=
          hsum_le
        have h2 : y ^ 2 ≤ 5360 := by
          have h72 : (73.2 : ℝ) * 73.2 ≤ 5360 := by norm_num
          have h4 : y * y ≤ (73.2 : ℝ) * 73.2 := by
            calc y * y ≤ 73.2 * y := mul_le_mul_of_nonneg_right (by linarith [hy73]) (by linarith [hy3])
              _ ≤ 73.2 * 73.2 := mul_le_mul_of_nonneg_left (by linarith [hy73]) (by norm_num)
          have h6 : y ^ 2 = y * y := pow_two y
          rw [h6]
          linarith
        linarith
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hy1 : (1 : ℝ) ≤ y := by linarith
    have hmono : y ^ e ≥ y ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy1 helow2
    have hsqr : Real.sqrt y ≤ 9 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith [hy73]
    have hinv : (Real.sqrt y)⁻¹ ≥ 1 / 9 := by
      have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 9) (by positivity : (0 : ℝ) < Real.sqrt y)).2 hsqr
      simpa only [inv_eq_one_div] using h
    have hhalf : y ^ (-(1 / 2 : ℝ)) = (y ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hy0 (1 / 2 : ℝ)
    have hsqrpow : y ^ (1 / 2 : ℝ) = Real.sqrt y := (Real.sqrt_eq_rpow y).symm
    have hyhalf : y ^ (-(1 / 2 : ℝ)) ≥ 1 / 9 := by
      rw [hhalf, hsqrpow]
      exact hinv
    have hmain : y ^ e ≥ 1 / 9 := by
      calc y ^ e ≥ y ^ (-(1 / 2 : ℝ)) := hmono
        _ ≥ 1 / 9 := hyhalf
    have hlogsq : (1 : ℝ) ≤ (Real.log y) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log y := log_ge_one_of_three_le y hy3
      have h0 : (0 : ℝ) ≤ Real.log y := Real.log_nonneg (by linarith)
      nlinarith [sq_nonneg (Real.log y - 1)]
    calc |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log 2|
        ≤ 5360 := habs
      _ ≤ 50000 * y ^ e * (Real.log y) ^ 2 := by
        calc (5360 : ℝ) ≤ 50000 / 9 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9)]
              norm_num
          _ ≤ 50000 * (1 / 9) * (Real.log y) ^ 2 := by
              have h1 : (1 : ℝ) ≤ (Real.log y) ^ 2 := hlogsq
              nlinarith
          _ ≤ 50000 * y ^ e * (Real.log y) ^ 2 := by
              have h1 : (1 / 9 : ℝ) ≤ y ^ e := hmain
              have h2 : (0 : ℝ) ≤ (Real.log y) ^ 2 := sq_nonneg _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2


end

open Finset

lemma kc_sqf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)
  · intro i hi
    exact (hs i hi).prime.irreducible.squarefree

lemma kc_comb (k N : ℕ) (P : Fin k → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N) (F : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)), F a)
      = ∑ f ∈ Fintype.piFinset P, F (∏ i, f i) := by
  -- facts on f in piFinset
  have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hi := Fintype.mem_piFinset.mp hf i
    have hj := Fintype.mem_piFinset.mp hf j
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
  have hprime : ∀ f ∈ Fintype.piFinset P, ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro f hf p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hP i _ (Fintype.mem_piFinset.mp hf i)
  have hprodeq : ∀ f ∈ Fintype.piFinset P, ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    intro f hf
    rw [Finset.prod_image (fun x _ y _ h => hinj f hf h)]
  have hpf : ∀ f ∈ Fintype.piFinset P, (∏ i, f i).primeFactors = Finset.univ.image f := by
    intro f hf
    rw [hprodeq f hf, Nat.primeFactors_prod (hprime f hf)]
  have hfilt : ∀ f ∈ Fintype.piFinset P, ∀ i, (Finset.univ.image f).filter (fun ℓ => ℓ ∈ P i) = {f i} := by
    intro f hf i
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      by_contra hne
      have hji : j ≠ i := fun h => hne (h ▸ rfl)
      exact Finset.disjoint_left.mp (hdisj j i hji) (Fintype.mem_piFinset.mp hf j) hj
    · rintro rfl
      exact ⟨⟨i, rfl⟩, Fintype.mem_piFinset.mp hf i⟩
  symm
  refine Finset.sum_nbij' (fun f => ∏ i, f i)
    (fun a i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hbound f hf'⟩, ?_, ?_, ?_⟩
    · rw [hprodeq f hf']
      exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime f hf' p hp).ne_zero))
    · rw [hprodeq f hf']; exact kc_sqf_prod _ (hprime f hf')
    · rw [hpf f hf', Finset.card_image_of_injective _ (hinj f hf')]; simp
    · intro i; rw [hpf f hf', hfilt f hf' i]; simp
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (ha.2.2.2 i)
    rw [hx, Finset.sum_singleton]
    have : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
    exact (Finset.mem_filter.mp this).2
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    funext i
    show (∑ p ∈ (∏ i, f i).primeFactors.filter (fun ℓ => ℓ ∈ P i), p) = f i
    rw [hpf f hf', hfilt f hf' i, Finset.sum_singleton]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨-, hsq, hcard, hone⟩ := ha
    set g : Fin k → ℕ := fun i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p with hg
    have hgmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ P i := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hone i)
      have hxm : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
      have : g i = x := by simp only [hg]; rw [hx, Finset.sum_singleton]
      rw [this]; exact Finset.mem_filter.mp hxm
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h1 := (hgmem i).2
      rw [hij] at h1
      exact Finset.disjoint_left.mp (hdisj i j hne) h1 (hgmem j).2
    have himg : Finset.univ.image g = a.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact (hgmem i).1
      · rw [Finset.card_image_of_injective _ hginj, hcard]; simp
    show ∏ i, g i = a
    rw [show ∏ i, g i = ∏ p ∈ Finset.univ.image g, p from (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hginj h)).symm, himg, Nat.prod_primeFactors_of_squarefree hsq]
  · intro f hf
    rfl

lemma kc_single (N : ℕ) (hN : 1 ≤ N) (y : ℝ) (hy : 3 ≤ y) (hyN : y ^ 2 ≤ (N : ℝ)) :
    |(∑ p ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ)) - Real.log 2|
      ≤ |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2|
        + Real.log N / (y * Real.log y) + 6 / y := by
  set Q := (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) with hQ
  set P := (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2) with hPdef
  have hy0 : 0 < y := by linarith
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have hPQ : P = Q.filter (fun p => ¬ p ∣ N) := by
    ext p
    simp only [hPdef, hQ, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hp, hd, hlt, hle⟩
      exact ⟨⟨⟨h1, Nat.le_floor hle⟩, hp, hlt⟩, hd⟩
    · rintro ⟨⟨⟨h1, hfl⟩, hp, hlt⟩, hd⟩
      have hle : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff hy2).mp hfl
      refine ⟨⟨h1, ?_⟩, hp, hd, hlt, hle⟩
      exact_mod_cast hle.trans hyN
  have hge3 : ∀ p ∈ Q, (3 : ℝ) < p := by
    intro p hp
    exact lt_of_le_of_lt hy (Finset.mem_filter.mp hp).2.2
  have hsplit : ∀ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    rw [hPQ] at hp
    have h3 := hge3 p (Finset.mem_filter.mp hp).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hQs : ∑ p ∈ Q, (1 : ℝ) / p = ∑ p ∈ P, (1 : ℝ) / p + ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p := by
    rw [hPQ, add_comm]; exact (Finset.sum_filter_add_sum_filter_not Q _ _).symm
  -- divisor part
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hdiv : 0 ≤ ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ∧
      ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ≤ Real.log N / (y * Real.log y) := by
    constructor
    · apply Finset.sum_nonneg; intro p hp; positivity
    have h1 : ∀ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ≤ Real.log p / (y * Real.log y) := by
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      have hyp : y < p := (Finset.mem_filter.mp hpQ).2.2
      have hlog : Real.log y ≤ Real.log p := Real.log_le_log hy0 hyp.le
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      calc 1 * (y * Real.log y) ≤ (p : ℝ) * Real.log p := by
            rw [one_mul]; exact mul_le_mul hyp.le hlog hlogy.le (by linarith)
        _ = Real.log p * p := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : Q.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpQ).2.1, (Finset.mem_filter.mp hp).2, by omega⟩
    calc ∑ p ∈ Q.filter (fun p => p ∣ N), Real.log p ≤ ∑ p ∈ N.primeFactors, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _; exact Real.log_natCast_nonneg p
      _ = Real.log (∏ p ∈ N.primeFactors, p : ℕ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log N := by
          apply Real.log_le_log
          · exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
          · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  -- square part
  have hsq : 0 ≤ ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ∧ ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 / y := by
    have hP3 : ∀ p ∈ P, (3 : ℝ) < p := by
      intro p hp; rw [hPQ] at hp; exact hge3 p (Finset.mem_filter.mp hp).1
    constructor
    · apply Finset.sum_nonneg; intro p hp
      have := hP3 p hp
      apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith
    have hb : ∀ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have := hP3 p hp
      rw [div_le_iff₀ (by nlinarith)]
      field_simp
      nlinarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    have hsub : P ⊆ Finset.Ioo (Nat.floor y) (N + 1) := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      rw [Finset.mem_Ioo]
      refine ⟨?_, by have := (Finset.mem_Icc.mp hm.1).2; omega⟩
      exact (Nat.floor_lt hy0.le).mpr hm.2.2.2.1
    have h2 := sum_Ioo_inv_sq_le (α := ℝ) (Nat.floor y) (N + 1)
    have h3 : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Finset.Ioo (Nat.floor y) (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h4 : 2 / ((Nat.floor y : ℝ) + 1) ≤ 2 / y := by
      apply div_le_div_of_nonneg_left (by norm_num) hy0 (Nat.lt_floor_add_one y).le
    calc 3 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 3 * (2 / y) := by linarith
      _ = 6 / y := by ring
  have hQs' : ∑ p ∈ P, (1 : ℝ) / p = ∑ p ∈ Q, (1 : ℝ) / p - ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p := by
    linarith
  rw [hQs']
  rw [abs_le]
  constructor
  · have h := neg_abs_le (∑ p ∈ Q, (1 : ℝ) / p - Real.log 2)
    linarith [hdiv.1, hdiv.2, hsq.1, hsq.2]
  · have h := le_abs_self (∑ p ∈ Q, (1 : ℝ) / p - Real.log 2)
    linarith [hdiv.1, hdiv.2, hsq.1, hsq.2]

lemma kc_prodpert (c ε : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, |x i - c| ≤ ε) →
      |∏ i, x i - c ^ n| ≤ n * 2 ^ n * ε := by
  intro n
  induction n with
  | zero => intro x _; rw [Fin.prod_univ_zero]; simp
  | succ n ih =>
    intro x hx
    rw [Fin.prod_univ_succ, pow_succ]
    have h0 := hx 0
    have hrest := ih (fun i => x i.succ) (fun i => hx i.succ)
    have hx0 : |x 0| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (x 0) c
      rw [abs_of_nonneg hc0] at this; linarith
    have hcn : |c ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hc0 n)]; exact pow_le_one₀ hc0 hc1
    have key : x 0 * ∏ i : Fin n, x i.succ - c ^ n * c
        = x 0 * (∏ i : Fin n, x i.succ - c ^ n) + c ^ n * (x 0 - c) := by ring
    rw [key]
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc |x 0 * (∏ i : Fin n, x i.succ - c ^ n) + c ^ n * (x 0 - c)|
        ≤ |x 0| * |∏ i : Fin n, x i.succ - c ^ n| + |c ^ n| * |x 0 - c| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ 2 * (n * 2 ^ n * ε) + 1 * ε := by
          gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * ε := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by positivity : (0:ℝ) ≤ 2 ^ n)) he0]

lemma kc_eval (k : ℕ) (f : Fin k → ℕ) (hinj : Function.Injective f) (hp : ∀ i, (f i).Prime) (S : ℝ) :
    S * (∏ p ∈ (∏ i, f i).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / ((∏ i, f i : ℕ) : ℝ)
      = S * ∏ i, (((f i : ℝ) - 1) / ((f i : ℝ) - 2) / (f i : ℝ)) := by
  have hprime : ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro p hp'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact hp i
  have hprodeq : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
  have hpf : (∏ i, f i).primeFactors = Finset.univ.image f := by
    rw [hprodeq, Nat.primeFactors_prod hprime]
  rw [hpf, Finset.prod_image (fun x _ y _ h => hinj h), Nat.cast_prod, mul_div_assoc,
    ← Finset.prod_div_distrib]
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.KcTargetLem105MainTerm : (∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (Γ : ℝ), 0 < Γ → ∀ (B : ℝ), 2 ≤ B → (1 - max ((1 + β₀) / 2) (5 / 6)) * B ≥ Γ + 2 →
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 3 ≤ N →
    let L := Real.log (N : ℝ);
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
  let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
    |(∑ a ∈ (Finset.Icc 1 N).filter inA, S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)) - (Real.log 2) ^ k * S| ≤
      C * L ^ (-Γ) * (Real.log 2) ^ k * S) := by
  intro β₀ hβ₀ hzf Γ hΓ B hB hcond k hk
  obtain ⟨C0, hC0, hMS⟩ := kc_mertens_short β₀ hβ₀ hzf
  have hβ1 : (5 : ℝ) / 6 ≤ max ((1 + β₀) / 2) (5 / 6) := le_max_right _ _
  have hβ1' : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
  set e : ℝ := max ((1 + β₀) / 2) (5 / 6) - 1 with he
  have hB0 : 0 < B := by linarith
  have heB : e * B ≤ -(Γ + 2) := by nlinarith
  have heneg : e < 0 := by linarith
  have hBΓ : Γ + 1 ≤ B := by nlinarith
  have h7k : (1 : ℝ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
  set K : ℝ := C0 * ((7 : ℝ) ^ k * B) ^ 2 + 7 with hK
  have hK0 : 0 < K := by positivity
  set c : ℝ := 2 * k * (7 : ℝ) ^ k * B with hc
  have hc0 : 0 ≤ c := by positivity
  set M : ℝ := max 3 (max (4 * c ^ 2) (K ^ (1 / Γ))) with hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  refine ⟨k * 2 ^ k * K / (Real.log 2) ^ k, by positivity, Nat.ceil (Real.exp M), ?_⟩
  intro N hN hEven hN3
  intro L P inA S
  -- size of L
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLM : M ≤ L := by
    have h1 : Real.exp M ≤ N := (Nat.ceil_le).mp hN
    have := Real.log_le_log (Real.exp_pos M) h1
    rwa [Real.log_exp] at this
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hLM
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLc : L ^ c ≤ (N : ℝ) := by
    have hsq : 2 * c ≤ Real.sqrt L := by
      have h4 : 4 * c ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
      rw [show 2 * c = Real.sqrt ((2 * c) ^ 2) by rw [Real.sqrt_sq (by positivity)] ]
      apply Real.sqrt_le_sqrt; nlinarith
    have hlogL : Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hL0.le (by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlogL
    have hsqrtL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hcl : c * Real.log L ≤ L := by
      have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
      calc c * Real.log L ≤ c * (Real.sqrt L / (1 / 2)) := mul_le_mul_of_nonneg_left hlogL hc0
        _ = (2 * c) * Real.sqrt L := by ring
        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hsq hs0
        _ = L := hsqrtL
    rw [Real.rpow_def_of_pos hL0]
    calc Real.exp (Real.log L * c) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = N := by simp only [L]; exact Real.exp_log hNpos
  have hLK : K * L ^ (-Γ) ≤ 1 := by
    have hKL : K ≤ L ^ Γ := by
      have h1 : K ^ (1 / Γ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLM
      have h2 := Real.rpow_le_rpow (by positivity) h1 hΓ.le
      rwa [← Real.rpow_mul hK0.le, one_div_mul_cancel hΓ.ne', Real.rpow_one] at h2
    rw [Real.rpow_neg hL0.le]
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hLG0 : 0 ≤ L ^ (-Γ) := by positivity
  -- exponents
  set a : Fin k → ℝ := fun i => (7 : ℝ) ^ ((i : ℕ) : ℝ) * B with ha
  have ha_lo : ∀ i, B ≤ a i := by
    intro i
    have : (1 : ℝ) ≤ (7 : ℝ) ^ ((i : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    simp only [ha]; nlinarith
  have ha_hi : ∀ i, a i ≤ (7 : ℝ) ^ k * B := by
    intro i
    have : (7 : ℝ) ^ ((i : ℕ) : ℝ) ≤ 7 ^ k := by
      rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) i.isLt.le
    simp only [ha]; nlinarith
  set y : Fin k → ℝ := fun i => L ^ (a i) with hy
  have hy_ge : ∀ i, L ≤ y i := by
    intro i
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ a i by linarith [ha_lo i])
    rwa [Real.rpow_one] at this
  have hy3 : ∀ i, 3 ≤ y i := fun i => le_trans hL3 (hy_ge i)
  have hy2 : ∀ i : Fin k, L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) = (y i) ^ 2 := by
    intro i
    simp only [hy, ha]
    rw [show 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) * 2 by ring,
      Real.rpow_mul hL0.le, Real.rpow_two]
  have hy2N : ∀ i, (y i) ^ 2 ≤ (N : ℝ) := by
    intro i
    rw [← hy2 i]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hL1 ?_) hLc
    have := ha_hi i
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = 2 * a i := by simp only [ha]; ring
    rw [this, hc]; nlinarith
  have hPi : ∀ i, P i = (Finset.Icc 1 N).filter
      (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y i < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ (y i) ^ 2) := by
    intro i
    simp only [P]
    rw [hy2 i]
  -- single factor estimate
  set T : Fin k → ℝ := fun i => ∑ p ∈ P i, ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ) with hT
  have hTi : ∀ i, |T i - Real.log 2| ≤ K * L ^ (-Γ) := by
    intro i
    have h1 := kc_single N (by omega) (y i) (hy3 i) (hy2N i)
    rw [← hPi i] at h1
    have h2 := hMS (y i) (hy3 i)
    have hlogy : Real.log (y i) = a i * Real.log L := Real.log_rpow hL0 (a i)
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hlogLL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    -- Mertens term
    have hm : C0 * y i ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * Real.log (y i) ^ 2 ≤ C0 * ((7 : ℝ) ^ k * B) ^ 2 * L ^ (-Γ) := by
      rw [← he]
      have hye : y i ^ e = L ^ (a i * e) := by exact (Real.rpow_mul hL0.le (a i) e).symm
      have hae : a i * e ≤ -Γ - 2 := by nlinarith [ha_lo i]
      have hye2 : y i ^ e ≤ L ^ (-Γ - 2) := by
        rw [hye]; exact Real.rpow_le_rpow_of_exponent_le hL1 hae
      have hsplitL : L ^ (-Γ - 2) * L ^ (2 : ℝ) = L ^ (-Γ) := by
        rw [← Real.rpow_add hL0]; ring_nf
      have hlog2' : Real.log (y i) ^ 2 ≤ ((7 : ℝ) ^ k * B) ^ 2 * L ^ (2 : ℝ) := by
        rw [hlogy, Real.rpow_two, mul_pow]
        have ha0 : 0 ≤ a i := by linarith [ha_lo i]
        gcongr
        exact ha_hi i
      calc C0 * y i ^ e * Real.log (y i) ^ 2 ≤ C0 * L ^ (-Γ - 2) * (((7 : ℝ) ^ k * B) ^ 2 * L ^ (2 : ℝ)) := by
            gcongr
        _ = C0 * ((7 : ℝ) ^ k * B) ^ 2 * (L ^ (-Γ - 2) * L ^ (2 : ℝ)) := by ring
        _ = C0 * ((7 : ℝ) ^ k * B) ^ 2 * L ^ (-Γ) := by rw [hsplitL]
    -- inverse power of y
    have hyinv : 1 / y i ≤ L ^ (-Γ) := by
      simp only [hy]
      rw [one_div, ← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [ha_lo i])
    have hdiv : Real.log N / (y i * Real.log (y i)) ≤ L ^ (-Γ) := by
      have hly1 : 1 ≤ Real.log (y i) := by
        rw [hlogy]
        have : 1 ≤ Real.log L := by
          rw [show (1:ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp] ]
          apply Real.log_le_log (Real.exp_pos 1)
          linarith [Real.exp_one_lt_d9]
        have := mul_le_mul (show (1:ℝ) ≤ a i by linarith [ha_lo i]) this zero_le_one (by linarith [ha_lo i])
        linarith
      have hy0 : 0 < y i := by linarith [hy3 i]
      have step1 : Real.log N / (y i * Real.log (y i)) ≤ L / y i := by
        rw [div_le_div_iff₀ (by positivity) hy0]
        show L * y i ≤ L * (y i * Real.log (y i))
        apply mul_le_mul_of_nonneg_left _ hL0.le
        exact le_mul_of_one_le_right hy0.le hly1
      have step2 : L / y i = L ^ (1 - a i) := by
        show L / L ^ a i = L ^ (1 - a i)
        rw [Real.rpow_sub hL0, Real.rpow_one]
      rw [step2] at step1
      exact step1.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [ha_lo i]))
    have h6 : 6 / y i ≤ 6 * L ^ (-Γ) := by
      rw [show 6 / y i = 6 * (1 / y i) by ring]; linarith
    have : |T i - Real.log 2| ≤ C0 * ((7 : ℝ) ^ k * B) ^ 2 * L ^ (-Γ) + L ^ (-Γ) + 6 * L ^ (-Γ) := by
      refine h1.trans ?_
      exact add_le_add (add_le_add (h2.trans hm) hdiv) h6
    calc |T i - Real.log 2| ≤ C0 * ((7 : ℝ) ^ k * B) ^ 2 * L ^ (-Γ) + L ^ (-Γ) + 6 * L ^ (-Γ) := this
      _ = K * L ^ (-Γ) := by rw [hK]; ring
  -- the combinatorial identity
  have hPprime : ∀ i, ∀ p ∈ P i, p.Prime := by
    intro i p hp; exact (Finset.mem_filter.mp hp).2.1
  have hPlt : ∀ i j : Fin k, (i : ℕ) < j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [hPi i] at hpi
    rw [hPi j] at hpj
    have h1 := (Finset.mem_filter.mp hpi).2.2.2.2
    have h2 := (Finset.mem_filter.mp hpj).2.2.2.1
    have h3 : (y i) ^ 2 ≤ y j := by
      rw [← hy2 i]
      simp only [hy, ha]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [Real.rpow_natCast, Real.rpow_natCast]
      have : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ 7 ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hij
      rw [pow_succ] at this
      have h7 : (0 : ℝ) ≤ 7 ^ (i : ℕ) := by positivity
      nlinarith
    linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hPlt i j h
    · exact (hPlt j i h).symm
  have hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N := by
    intro f hf
    have hfi : ∀ i, (f i : ℝ) ≤ L ^ (2 * a i) := by
      intro i
      have hm := Fintype.mem_piFinset.mp hf i
      have := (Finset.mem_filter.mp hm).2.2.2.2
      have e2 : 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = 2 * a i := by simp only [ha]; ring
      rwa [e2] at this
    have hprod : ((∏ i, f i : ℕ) : ℝ) ≤ L ^ (∑ i, 2 * a i) := by
      rw [Real.rpow_sum_of_pos hL0, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfi i)
    have hsum : ∑ i : Fin k, 2 * a i ≤ c := by
      calc ∑ i : Fin k, 2 * a i ≤ ∑ _i : Fin k, 2 * ((7 : ℝ) ^ k * B) :=
            Finset.sum_le_sum (fun i _ => by linarith [ha_hi i])
        _ = c := by simp [hc]; ring
    have := hprod.trans ((Real.rpow_le_rpow_of_exponent_le hL1 hsum).trans hLc)
    exact_mod_cast this
  have hcomb := kc_comb k N P hPprime hdisj hbound
    (fun a => S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ))
  have hsumeq : (∑ a ∈ (Finset.Icc 1 N).filter inA, S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ))
      = S * ∏ i, T i := by
    rw [show (Finset.Icc 1 N).filter inA = (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)) from rfl, hcomb]
    have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
      intro f hf i j hij
      by_contra hne
      have hi := Fintype.mem_piFinset.mp hf i
      have hj := Fintype.mem_piFinset.mp hf j
      rw [hij] at hi
      exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
    rw [Finset.sum_congr rfl (fun f hf => kc_eval k f (hinj f hf)
      (fun i => hPprime i (f i) (Fintype.mem_piFinset.mp hf i)) S)]
    rw [← Finset.mul_sum]
    congr 1
    simp only [hT]
    rw [Finset.prod_univ_sum]
  -- S is nonnegative
  have hS : 0 ≤ S := by
    simp only [S]
    apply mul_nonneg
    apply mul_nonneg (by norm_num)
    · apply tprod_nonneg
      intro p
      split_ifs with h
      · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h.2
        have : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      · norm_num
    · apply Finset.prod_nonneg
      intro p _
      split_ifs with h
      · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h
        apply div_nonneg <;> linarith
      · norm_num
  rw [hsumeq]
  have hpert := kc_prodpert (Real.log 2) (K * L ^ (-Γ)) hlog2.le hlog21 (by positivity) hLK k T hTi
  rw [show S * ∏ i, T i - Real.log 2 ^ k * S = S * (∏ i, T i - Real.log 2 ^ k) by ring, abs_mul,
    abs_of_nonneg hS]
  have hlk : 0 < Real.log 2 ^ k := by positivity
  calc S * |∏ i, T i - Real.log 2 ^ k| ≤ S * (k * 2 ^ k * (K * L ^ (-Γ))) := mul_le_mul_of_nonneg_left hpert hS
    _ = k * 2 ^ k * K / Real.log 2 ^ k * L ^ (-Γ) * Real.log 2 ^ k * S := by
        field_simp
