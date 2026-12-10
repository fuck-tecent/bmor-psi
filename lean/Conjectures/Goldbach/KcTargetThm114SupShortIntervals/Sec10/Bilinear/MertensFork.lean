import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import New.Main

/-! Block (b), KTb: premise-free fork of the verified module KcTargetLem105MertensShort
(Conjectures/Goldbach/KcTargetLem105MertensShort.lean on main, copied verbatim).  The
zero-free premise of its final theorem was introduced as `_` and never used; only the final
theorem is renamed (`KcSec10.Bil.mertensShortNoZF`) and its premise and first `intro` are
changed.  All other declarations are private, so the copy does not clash with the original. -/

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


theorem KcSec10.Bil.mertensShortNoZF :
    ∀ β₀ : ℝ, β₀ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2| ≤
        C * y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * (Real.log y) ^ 2 := by
  intro β₀ hβ₀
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

