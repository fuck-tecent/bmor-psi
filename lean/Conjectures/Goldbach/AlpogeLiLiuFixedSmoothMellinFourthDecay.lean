import Conjectures.Goldbach.MellinDecaySeminorm
import Conjectures.Goldbach.MellinLogIdentification
import Conjectures.Goldbach.MellinLogSupport

open MeasureTheory Set Polynomial

private lemma pow_mul_exp_neg_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    y ^ n * Real.exp (-y) ≤ ((n : ℝ) / (27 / 10 : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : y / n ≤ Real.exp (y / n - 1) := by
    linarith [Real.add_one_le_exp (y / n - 1)]
  rw [Real.exp_sub] at h1
  have h2 : y / n * Real.exp 1 ≤ Real.exp (y / n) :=
    (le_div_iff₀ (Real.exp_pos 1)).mp h1
  have h3 : (y / n * Real.exp 1) ^ n ≤ (Real.exp (y / n)) ^ n :=
    pow_le_pow_left₀ (by positivity) h2 n
  rw [← Real.exp_nat_mul, mul_div_cancel₀ y hn_pos.ne'] at h3
  have h4 : (y / n * (27 / 10 : ℝ)) ^ n ≤ (y / n * Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he (by positivity)) n
  have h5 : y ^ n * ((27 / 10 : ℝ) / n) ^ n ≤ Real.exp y := by
    calc
      y ^ n * ((27 / 10 : ℝ) / n) ^ n = (y / n * (27 / 10 : ℝ)) ^ n := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ Real.exp y := h4.trans h3
  have h6 : y ^ n ≤ ((n : ℝ) / (27 / 10 : ℝ)) ^ n * Real.exp y := by
    have hmul := mul_le_mul_of_nonneg_left h5
      (show (0 : ℝ) ≤ ((n : ℝ) / (27 / 10 : ℝ)) ^ n by positivity)
    have hcancel : ((n : ℝ) / (27 / 10 : ℝ)) ^ n * (y ^ n * ((27 / 10 : ℝ) / n) ^ n) = y ^ n := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc
        ((n : ℝ) / (27 / 10 : ℝ)) ^ n * (y ^ n * ((27 / 10 : ℝ) / n) ^ n)
            = y ^ n * (((n : ℝ) / (27 / 10 : ℝ)) * ((27 / 10 : ℝ) / n)) ^ n := by
              rw [mul_pow]; ring
        _ = y ^ n * 1 ^ n := by
              congr 2
              field_simp [hne]
        _ = y ^ n := by simp
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
  exact h6

private noncomputable def poly0 : ℝ[X] := 1
private noncomputable def poly1 : ℝ[X] := X ^ 2
private noncomputable def poly2 : ℝ[X] := X ^ 4 - 2 * X ^ 3
private noncomputable def poly3 : ℝ[X] := X ^ 6 - 6 * X ^ 5 + 6 * X ^ 4
private noncomputable def poly4 : ℝ[X] := X ^ 8 - 12 * X ^ 7 + 36 * X ^ 6 - 24 * X ^ 5

private noncomputable def glueF0 (x : ℝ) : ℝ := poly0.eval x⁻¹ * expNegInvGlue x
private noncomputable def glueF1 (x : ℝ) : ℝ := poly1.eval x⁻¹ * expNegInvGlue x
private noncomputable def glueF2 (x : ℝ) : ℝ := poly2.eval x⁻¹ * expNegInvGlue x
private noncomputable def glueF3 (x : ℝ) : ℝ := poly3.eval x⁻¹ * expNegInvGlue x
private noncomputable def glueF4 (x : ℝ) : ℝ := poly4.eval x⁻¹ * expNegInvGlue x

private lemma glueF0_eq (x : ℝ) : glueF0 x = expNegInvGlue x := by
  simp [glueF0, poly0]

private lemma hasDerivAt_glueF0 (x : ℝ) : HasDerivAt glueF0 (glueF1 x) x := by
  have hp : X ^ 2 * (poly0 - Polynomial.derivative (R := ℝ) poly0) = poly1 := by
    simp [poly0, poly1]
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul poly0 x
  rw [hp] at h
  exact h

private lemma hasDerivAt_glueF1 (x : ℝ) : HasDerivAt glueF1 (glueF2 x) x := by
  have hp : X ^ 2 * (poly1 - Polynomial.derivative (R := ℝ) poly1) = poly2 := by
    simp [poly1, poly2, Polynomial.derivative_pow, Polynomial.derivative_X, map_ofNat]
    ring
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul poly1 x
  rw [hp] at h
  exact h

private lemma hasDerivAt_glueF2 (x : ℝ) : HasDerivAt glueF2 (glueF3 x) x := by
  have hp : X ^ 2 * (poly2 - Polynomial.derivative (R := ℝ) poly2) = poly3 := by
    simp [poly2, poly3, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, map_ofNat]
    ring
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul poly2 x
  rw [hp] at h
  exact h

private lemma hasDerivAt_glueF3 (x : ℝ) : HasDerivAt glueF3 (glueF4 x) x := by
  have hp : X ^ 2 * (poly3 - Polynomial.derivative (R := ℝ) poly3) = poly4 := by
    simp [poly3, poly4, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X, map_ofNat]
    ring
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul poly3 x
  rw [hp] at h
  exact h

private lemma abs_glueF1_le (x : ℝ) : |glueF1 x| ≤ 3 / 5 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [glueF1, expNegInvGlue.zero_of_nonpos hx]
    norm_num
  · have hy : 0 < x⁻¹ := inv_pos.mpr hx
    have he : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.mpr hx]
    have hb2 : x⁻¹ ^ 2 * Real.exp (-x⁻¹) ≤ 3 / 5 :=
      (pow_mul_exp_neg_le (n := 2) (by omega) hy).trans (by norm_num)
    rw [glueF1, he]
    simp only [poly1, eval_pow, eval_X]
    rw [abs_of_nonneg (by positivity)]
    exact hb2

private lemma abs_glueF2_le (x : ℝ) : |glueF2 x| ≤ 8 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [glueF2, expNegInvGlue.zero_of_nonpos hx]
  · have hy : 0 < x⁻¹ := inv_pos.mpr hx
    have he : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.mpr hx]
    have hb4 : x⁻¹ ^ 4 * Real.exp (-x⁻¹) ≤ 5 :=
      (pow_mul_exp_neg_le (n := 4) (by omega) hy).trans (by norm_num)
    have hb3 : x⁻¹ ^ 3 * Real.exp (-x⁻¹) ≤ 3 / 2 :=
      (pow_mul_exp_neg_le (n := 3) (by omega) hy).trans (by norm_num)
    rw [glueF2, he]
    simp only [poly2, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
    set a4 := x⁻¹ ^ 4 * Real.exp (-x⁻¹)
    set a3 := x⁻¹ ^ 3 * Real.exp (-x⁻¹)
    have ha4 : 0 ≤ a4 := by positivity
    have ha3 : 0 ≤ a3 := by positivity
    have hsplit : (x⁻¹ ^ 4 - 2 * x⁻¹ ^ 3) * Real.exp (-x⁻¹) = a4 - 2 * a3 := by
      dsimp only [a4, a3]; ring
    rw [hsplit]
    have htri : |a4 - 2 * a3| ≤ |a4| + |2 * a3| := abs_sub _ _
    rw [abs_of_nonneg ha4, abs_of_nonneg (by linarith : 0 ≤ 2 * a3)] at htri
    linarith

private lemma abs_glueF3_le (x : ℝ) : |glueF3 x| ≤ 285 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [glueF3, expNegInvGlue.zero_of_nonpos hx]
  · have hy : 0 < x⁻¹ := inv_pos.mpr hx
    have he : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.mpr hx]
    have hb6 : x⁻¹ ^ 6 * Real.exp (-x⁻¹) ≤ 121 :=
      (pow_mul_exp_neg_le (n := 6) (by omega) hy).trans (by norm_num)
    have hb5 : x⁻¹ ^ 5 * Real.exp (-x⁻¹) ≤ 22 :=
      (pow_mul_exp_neg_le (n := 5) (by omega) hy).trans (by norm_num)
    have hb4 : x⁻¹ ^ 4 * Real.exp (-x⁻¹) ≤ 5 :=
      (pow_mul_exp_neg_le (n := 4) (by omega) hy).trans (by norm_num)
    rw [glueF3, he]
    simp only [poly3, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
    set a6 := x⁻¹ ^ 6 * Real.exp (-x⁻¹)
    set a5 := x⁻¹ ^ 5 * Real.exp (-x⁻¹)
    set a4 := x⁻¹ ^ 4 * Real.exp (-x⁻¹)
    have ha6 : 0 ≤ a6 := by positivity
    have ha5 : 0 ≤ a5 := by positivity
    have ha4 : 0 ≤ a4 := by positivity
    have hsplit : (x⁻¹ ^ 6 - 6 * x⁻¹ ^ 5 + 6 * x⁻¹ ^ 4) * Real.exp (-x⁻¹) =
        (a6 - 6 * a5) + 6 * a4 := by
      dsimp only [a6, a5, a4]; ring
    rw [hsplit]
    have h1 := abs_add_le (a6 - 6 * a5) (6 * a4)
    have h2 := abs_sub a6 (6 * a5)
    rw [abs_of_nonneg ha6, abs_of_nonneg (by linarith : 0 ≤ 6 * a5)] at h2
    rw [abs_of_nonneg (by linarith : 0 ≤ 6 * a4)] at h1
    linarith

private lemma abs_glueF4_le (x : ℝ) : |glueF4 x| ≤ 20500 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [glueF4, expNegInvGlue.zero_of_nonpos hx]
  · have hy : 0 < x⁻¹ := inv_pos.mpr hx
    have he : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.mpr hx]
    have hb8 : x⁻¹ ^ 8 * Real.exp (-x⁻¹) ≤ 5941 :=
      (pow_mul_exp_neg_le (n := 8) (by omega) hy).trans (by norm_num)
    have hb7 : x⁻¹ ^ 7 * Real.exp (-x⁻¹) ≤ 788 :=
      (pow_mul_exp_neg_le (n := 7) (by omega) hy).trans (by norm_num)
    have hb6 : x⁻¹ ^ 6 * Real.exp (-x⁻¹) ≤ 121 :=
      (pow_mul_exp_neg_le (n := 6) (by omega) hy).trans (by norm_num)
    have hb5 : x⁻¹ ^ 5 * Real.exp (-x⁻¹) ≤ 22 :=
      (pow_mul_exp_neg_le (n := 5) (by omega) hy).trans (by norm_num)
    rw [glueF4, he]
    simp only [poly4, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
    set a8 := x⁻¹ ^ 8 * Real.exp (-x⁻¹)
    set a7 := x⁻¹ ^ 7 * Real.exp (-x⁻¹)
    set a6 := x⁻¹ ^ 6 * Real.exp (-x⁻¹)
    set a5 := x⁻¹ ^ 5 * Real.exp (-x⁻¹)
    have ha8 : 0 ≤ a8 := by positivity
    have ha7 : 0 ≤ a7 := by positivity
    have ha6 : 0 ≤ a6 := by positivity
    have ha5 : 0 ≤ a5 := by positivity
    have hsplit : (x⁻¹ ^ 8 - 12 * x⁻¹ ^ 7 + 36 * x⁻¹ ^ 6 - 24 * x⁻¹ ^ 5) * Real.exp (-x⁻¹) =
        ((a8 - 12 * a7) + 36 * a6) - 24 * a5 := by
      dsimp only [a8, a7, a6, a5]; ring
    rw [hsplit]
    have h1 := abs_sub ((a8 - 12 * a7) + 36 * a6) (24 * a5)
    have h2 := abs_add_le (a8 - 12 * a7) (36 * a6)
    have h3 := abs_sub a8 (12 * a7)
    rw [abs_of_nonneg ha8, abs_of_nonneg (by linarith : 0 ≤ 12 * a7)] at h3
    rw [abs_of_nonneg (by linarith : 0 ≤ 36 * a6)] at h2
    rw [abs_of_nonneg (by linarith : 0 ≤ 24 * a5)] at h1
    linarith

private noncomputable def denom0 (x : ℝ) : ℝ := glueF0 x + glueF0 (1 - x)
private noncomputable def denom1 (x : ℝ) : ℝ := glueF1 x - glueF1 (1 - x)
private noncomputable def denom2 (x : ℝ) : ℝ := glueF2 x + glueF2 (1 - x)
private noncomputable def denom3 (x : ℝ) : ℝ := glueF3 x - glueF3 (1 - x)
private noncomputable def denom4 (x : ℝ) : ℝ := glueF4 x + glueF4 (1 - x)

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
  exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)

private lemma hasDerivAt_denom0 (x : ℝ) : HasDerivAt denom0 (denom1 x) x := by
  have h1 := hasDerivAt_glueF0 x
  have h2 := (hasDerivAt_glueF0 (1 - x)).comp x (hasDerivAt_one_sub x)
  exact (h1.add h2).congr_deriv (by dsimp only [denom1]; ring)

private lemma hasDerivAt_denom1 (x : ℝ) : HasDerivAt denom1 (denom2 x) x := by
  have h1 := hasDerivAt_glueF1 x
  have h2 := (hasDerivAt_glueF1 (1 - x)).comp x (hasDerivAt_one_sub x)
  exact (h1.sub h2).congr_deriv (by dsimp only [denom2]; ring)

private lemma hasDerivAt_denom2 (x : ℝ) : HasDerivAt denom2 (denom3 x) x := by
  have h1 := hasDerivAt_glueF2 x
  have h2 := (hasDerivAt_glueF2 (1 - x)).comp x (hasDerivAt_one_sub x)
  exact (h1.add h2).congr_deriv (by dsimp only [denom3]; ring)

private lemma hasDerivAt_denom3 (x : ℝ) : HasDerivAt denom3 (denom4 x) x := by
  have h1 := hasDerivAt_glueF3 x
  have h2 := (hasDerivAt_glueF3 (1 - x)).comp x (hasDerivAt_one_sub x)
  exact (h1.sub h2).congr_deriv (by dsimp only [denom4]; ring)

private lemma denom0_ge (x : ℝ) : (1 / 8 : ℝ) ≤ denom0 x := by
  have hexp2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos 1]
  have hhalf : (1 / 8 : ℝ) ≤ expNegInvGlue (1 / 2) := by
    simp only [expNegInvGlue, show ¬((1 / 2 : ℝ) ≤ 0) by norm_num, ↓reduceIte,
      show -(1 / 2 : ℝ)⁻¹ = -2 by norm_num, Real.exp_neg]
    rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
    exact hexp2
  simp only [denom0, glueF0_eq]
  rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
  · linarith [expNegInvGlue.monotone hx, expNegInvGlue.nonneg (1 - x)]
  · linarith [expNegInvGlue.monotone (show (1 / 2 : ℝ) ≤ 1 - x by linarith),
      expNegInvGlue.nonneg x]

private lemma abs_denom1_le (x : ℝ) : |denom1 x| ≤ 6 / 5 := by
  unfold denom1
  have h := abs_sub (glueF1 x) (glueF1 (1 - x))
  linarith [abs_glueF1_le x, abs_glueF1_le (1 - x)]

private lemma abs_denom2_le (x : ℝ) : |denom2 x| ≤ 16 := by
  unfold denom2
  have h := abs_add_le (glueF2 x) (glueF2 (1 - x))
  linarith [abs_glueF2_le x, abs_glueF2_le (1 - x)]

private lemma abs_denom3_le (x : ℝ) : |denom3 x| ≤ 570 := by
  unfold denom3
  have h := abs_sub (glueF3 x) (glueF3 (1 - x))
  linarith [abs_glueF3_le x, abs_glueF3_le (1 - x)]

private lemma abs_denom4_le (x : ℝ) : |denom4 x| ≤ 41000 := by
  unfold denom4
  have h := abs_add_le (glueF4 x) (glueF4 (1 - x))
  linarith [abs_glueF4_le x, abs_glueF4_le (1 - x)]

private noncomputable def phiD (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k Real.smoothTransition x

private lemma hasDerivAt_phiD (k : ℕ) (x : ℝ) :
    HasDerivAt (phiD k) (phiD (k + 1) x) x := by
  have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : Differentiable ℝ (iteratedDeriv k Real.smoothTransition) :=
    hcd.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
  have h : HasDerivAt (iteratedDeriv k Real.smoothTransition)
      (deriv (iteratedDeriv k Real.smoothTransition) x) x := (hd x).hasDerivAt
  rw [← iteratedDeriv_succ] at h
  exact h

private lemma phiD_leibniz_0 (x : ℝ) : denom0 x * phiD 0 x = glueF0 x := by
  have hdpos : 0 < denom0 x := by linarith [denom0_ge x]
  have hdne : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 := by
    simpa only [denom0, glueF0_eq] using hdpos.ne'
  simp only [phiD, iteratedDeriv_zero, Real.smoothTransition, denom0, glueF0_eq]
  exact mul_div_cancel₀ _ hdne

private lemma phiD_leibniz_1 (x : ℝ) :
    denom1 x * phiD 0 x + denom0 x * phiD 1 x = glueF1 x := by
  have hfun : (fun y => denom0 y * phiD 0 y) = glueF0 := funext phiD_leibniz_0
  have hl : HasDerivAt (fun y => denom0 y * phiD 0 y)
      (denom1 x * phiD 0 x + denom0 x * phiD 1 x) x :=
    (hasDerivAt_denom0 x).mul (hasDerivAt_phiD 0 x)
  rw [hfun] at hl
  exact hl.unique (hasDerivAt_glueF0 x)

private lemma phiD_leibniz_2 (x : ℝ) :
    denom2 x * phiD 0 x + 2 * (denom1 x * phiD 1 x) + denom0 x * phiD 2 x = glueF2 x := by
  have hfun : (fun y => denom1 y * phiD 0 y + denom0 y * phiD 1 y) = glueF1 :=
    funext phiD_leibniz_1
  have hl : HasDerivAt (fun y => denom1 y * phiD 0 y + denom0 y * phiD 1 y)
      (denom2 x * phiD 0 x + 2 * (denom1 x * phiD 1 x) + denom0 x * phiD 2 x) x := by
    have h1 := (hasDerivAt_denom1 x).mul (hasDerivAt_phiD 0 x)
    have h2 := (hasDerivAt_denom0 x).mul (hasDerivAt_phiD 1 x)
    exact (h1.add h2).congr_deriv (by ring)
  rw [hfun] at hl
  exact hl.unique (hasDerivAt_glueF1 x)

private lemma phiD_leibniz_3 (x : ℝ) :
    denom3 x * phiD 0 x + 3 * (denom2 x * phiD 1 x) + 3 * (denom1 x * phiD 2 x) +
      denom0 x * phiD 3 x = glueF3 x := by
  have hfun : (fun y => denom2 y * phiD 0 y + 2 * (denom1 y * phiD 1 y) +
      denom0 y * phiD 2 y) = glueF2 := funext phiD_leibniz_2
  have hl : HasDerivAt (fun y => denom2 y * phiD 0 y + 2 * (denom1 y * phiD 1 y) +
      denom0 y * phiD 2 y)
      (denom3 x * phiD 0 x + 3 * (denom2 x * phiD 1 x) + 3 * (denom1 x * phiD 2 x) +
        denom0 x * phiD 3 x) x := by
    have h1 := (hasDerivAt_denom2 x).mul (hasDerivAt_phiD 0 x)
    have h2 := ((hasDerivAt_denom1 x).mul (hasDerivAt_phiD 1 x)).const_mul 2
    have h3 := (hasDerivAt_denom0 x).mul (hasDerivAt_phiD 2 x)
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  rw [hfun] at hl
  exact hl.unique (hasDerivAt_glueF2 x)

private lemma phiD_leibniz_4 (x : ℝ) :
    denom4 x * phiD 0 x + 4 * (denom3 x * phiD 1 x) + 6 * (denom2 x * phiD 2 x) +
      4 * (denom1 x * phiD 3 x) + denom0 x * phiD 4 x = glueF4 x := by
  have hfun : (fun y => denom3 y * phiD 0 y + 3 * (denom2 y * phiD 1 y) +
      3 * (denom1 y * phiD 2 y) + denom0 y * phiD 3 y) = glueF3 := funext phiD_leibniz_3
  have hl : HasDerivAt (fun y => denom3 y * phiD 0 y + 3 * (denom2 y * phiD 1 y) +
      3 * (denom1 y * phiD 2 y) + denom0 y * phiD 3 y)
      (denom4 x * phiD 0 x + 4 * (denom3 x * phiD 1 x) + 6 * (denom2 x * phiD 2 x) +
        4 * (denom1 x * phiD 3 x) + denom0 x * phiD 4 x) x := by
    have h1 := (hasDerivAt_denom3 x).mul (hasDerivAt_phiD 0 x)
    have h2 := ((hasDerivAt_denom2 x).mul (hasDerivAt_phiD 1 x)).const_mul 3
    have h3 := ((hasDerivAt_denom1 x).mul (hasDerivAt_phiD 2 x)).const_mul 3
    have h4 := (hasDerivAt_denom0 x).mul (hasDerivAt_phiD 3 x)
    exact (((h1.add h2).add h3).add h4).congr_deriv (by ring)
  rw [hfun] at hl
  exact hl.unique (hasDerivAt_glueF3 x)

private lemma abs_phiD0_le (x : ℝ) : |phiD 0 x| ≤ 1 := by
  simp only [phiD, iteratedDeriv_zero]
  rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
  exact Real.smoothTransition.le_one x

private lemma abs_of_denom_mul {d v B : ℝ} (hd : 1 / 8 ≤ d) (h : |d * v| ≤ B) :
    |v| ≤ 8 * B := by
  have hdpos : 0 < d := by linarith
  rw [abs_mul, abs_of_pos hdpos] at h
  nlinarith [abs_nonneg v]

private lemma abs_phiD1_le (x : ℝ) : |phiD 1 x| ≤ 15 := by
  have heq : denom0 x * phiD 1 x = glueF1 x - denom1 x * phiD 0 x := by
    linarith [phiD_leibniz_1 x]
  have hbd : |denom0 x * phiD 1 x| ≤ 9 / 5 := by
    rw [heq]
    have htri := abs_sub (glueF1 x) (denom1 x * phiD 0 x)
    rw [abs_mul] at htri
    nlinarith [abs_glueF1_le x, abs_denom1_le x, abs_phiD0_le x, abs_nonneg (denom1 x),
      abs_nonneg (phiD 0 x)]
  linarith [abs_of_denom_mul (denom0_ge x) hbd]

private lemma abs_phiD2_le (x : ℝ) : |phiD 2 x| ≤ 480 := by
  have heq : denom0 x * phiD 2 x =
      glueF2 x - denom2 x * phiD 0 x - 2 * (denom1 x * phiD 1 x) := by
    linarith [phiD_leibniz_2 x]
  have hbd : |denom0 x * phiD 2 x| ≤ 60 := by
    rw [heq]
    have h1 := abs_sub (glueF2 x - denom2 x * phiD 0 x) (2 * (denom1 x * phiD 1 x))
    have h2 := abs_sub (glueF2 x) (denom2 x * phiD 0 x)
    rw [abs_mul] at h2
    have h3 : |2 * (denom1 x * phiD 1 x)| = 2 * (|denom1 x| * |phiD 1 x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h3] at h1
    nlinarith [abs_glueF2_le x, abs_denom2_le x, abs_phiD0_le x, abs_denom1_le x, abs_phiD1_le x,
      abs_nonneg (denom2 x), abs_nonneg (phiD 0 x), abs_nonneg (denom1 x), abs_nonneg (phiD 1 x)]
  linarith [abs_of_denom_mul (denom0_ge x) hbd]

private lemma abs_phiD3_le (x : ℝ) : |phiD 3 x| ≤ 26500 := by
  have heq : denom0 x * phiD 3 x =
      glueF3 x - denom3 x * phiD 0 x - 3 * (denom2 x * phiD 1 x) -
        3 * (denom1 x * phiD 2 x) := by
    linarith [phiD_leibniz_3 x]
  have hbd : |denom0 x * phiD 3 x| ≤ 3310 := by
    rw [heq]
    have h1 := abs_sub (glueF3 x - denom3 x * phiD 0 x - 3 * (denom2 x * phiD 1 x))
      (3 * (denom1 x * phiD 2 x))
    have h2 := abs_sub (glueF3 x - denom3 x * phiD 0 x) (3 * (denom2 x * phiD 1 x))
    have h3 := abs_sub (glueF3 x) (denom3 x * phiD 0 x)
    have ha1 : |denom3 x * phiD 0 x| = |denom3 x| * |phiD 0 x| := abs_mul _ _
    have ha2 : |3 * (denom2 x * phiD 1 x)| = 3 * (|denom2 x| * |phiD 1 x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have ha3 : |3 * (denom1 x * phiD 2 x)| = 3 * (|denom1 x| * |phiD 2 x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    rw [ha3] at h1
    rw [ha2] at h2
    rw [ha1] at h3
    nlinarith [abs_glueF3_le x, abs_denom3_le x, abs_phiD0_le x, abs_denom2_le x, abs_phiD1_le x,
      abs_denom1_le x, abs_phiD2_le x, abs_nonneg (denom3 x), abs_nonneg (phiD 0 x),
      abs_nonneg (denom2 x), abs_nonneg (phiD 1 x), abs_nonneg (denom1 x), abs_nonneg (phiD 2 x)]
  linarith [abs_of_denom_mul (denom0_ge x) hbd]

private lemma abs_phiD4_le (x : ℝ) : |phiD 4 x| ≤ 2200000 := by
  have heq : denom0 x * phiD 4 x =
      glueF4 x - denom4 x * phiD 0 x - 4 * (denom3 x * phiD 1 x) -
        6 * (denom2 x * phiD 2 x) - 4 * (denom1 x * phiD 3 x) := by
    linarith [phiD_leibniz_4 x]
  have hbd : |denom0 x * phiD 4 x| ≤ 270000 := by
    rw [heq]
    have h1 := abs_sub
      (glueF4 x - denom4 x * phiD 0 x - 4 * (denom3 x * phiD 1 x) - 6 * (denom2 x * phiD 2 x))
      (4 * (denom1 x * phiD 3 x))
    have h2 := abs_sub
      (glueF4 x - denom4 x * phiD 0 x - 4 * (denom3 x * phiD 1 x))
      (6 * (denom2 x * phiD 2 x))
    have h3 := abs_sub (glueF4 x - denom4 x * phiD 0 x) (4 * (denom3 x * phiD 1 x))
    have h4 := abs_sub (glueF4 x) (denom4 x * phiD 0 x)
    have ha1 : |denom4 x * phiD 0 x| = |denom4 x| * |phiD 0 x| := abs_mul _ _
    have ha2 : |4 * (denom3 x * phiD 1 x)| = 4 * (|denom3 x| * |phiD 1 x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have ha3 : |6 * (denom2 x * phiD 2 x)| = 6 * (|denom2 x| * |phiD 2 x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have ha4 : |4 * (denom1 x * phiD 3 x)| = 4 * (|denom1 x| * |phiD 3 x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [ha4] at h1
    rw [ha3] at h2
    rw [ha2] at h3
    rw [ha1] at h4
    nlinarith [abs_glueF4_le x, abs_denom4_le x, abs_phiD0_le x, abs_denom3_le x, abs_phiD1_le x,
      abs_denom2_le x, abs_phiD2_le x, abs_denom1_le x, abs_phiD3_le x,
      abs_nonneg (denom4 x), abs_nonneg (phiD 0 x), abs_nonneg (denom3 x), abs_nonneg (phiD 1 x),
      abs_nonneg (denom2 x), abs_nonneg (phiD 2 x), abs_nonneg (denom1 x), abs_nonneg (phiD 3 x)]
  linarith [abs_of_denom_mul (denom0_ge x) hbd]

private noncomputable def win0 (u : ℝ) : ℝ :=
  Real.smoothTransition (16 * (u - 3 / 8)) * Real.smoothTransition (16 * (5 / 8 - u))

private noncomputable def win1 (u : ℝ) : ℝ :=
  16 * phiD 1 (16 * (u - 3 / 8)) - 16 * phiD 1 (16 * (5 / 8 - u))

private noncomputable def win2 (u : ℝ) : ℝ :=
  16 ^ 2 * phiD 2 (16 * (u - 3 / 8)) + 16 ^ 2 * phiD 2 (16 * (5 / 8 - u))

private noncomputable def win3 (u : ℝ) : ℝ :=
  16 ^ 3 * phiD 3 (16 * (u - 3 / 8)) - 16 ^ 3 * phiD 3 (16 * (5 / 8 - u))

private noncomputable def win4 (u : ℝ) : ℝ :=
  16 ^ 4 * phiD 4 (16 * (u - 3 / 8)) + 16 ^ 4 * phiD 4 (16 * (5 / 8 - u))

private lemma win0_eq_add_sub (u : ℝ) :
    win0 u = phiD 0 (16 * (u - 3 / 8)) + phiD 0 (16 * (5 / 8 - u)) - 1 := by
  simp only [win0, phiD, iteratedDeriv_zero]
  by_cases hu : u ≤ 1 / 2
  · have h1 : Real.smoothTransition (16 * (5 / 8 - u)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [h1]; ring
  · have h1 : Real.smoothTransition (16 * (u - 3 / 8)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [h1]; ring

private lemma hasDerivAt_left_arg (u : ℝ) :
    HasDerivAt (fun x : ℝ => 16 * (x - 3 / 8)) 16 u := by
  exact (((hasDerivAt_id u).sub (hasDerivAt_const u (3 / 8 : ℝ))).const_mul 16).congr_deriv
    (by ring)

private lemma hasDerivAt_right_arg (u : ℝ) :
    HasDerivAt (fun x : ℝ => 16 * (5 / 8 - x)) (-16) u := by
  exact (((hasDerivAt_const u (5 / 8 : ℝ)).sub (hasDerivAt_id u)).const_mul 16).congr_deriv
    (by ring)

private lemma hasDerivAt_win0 (u : ℝ) : HasDerivAt win0 (win1 u) u := by
  have h1 : HasDerivAt (fun x => phiD 0 (16 * (x - 3 / 8))) (phiD 1 (16 * (u - 3 / 8)) * 16) u :=
    HasDerivAt.comp (h₂ := phiD 0) (h := fun x => 16 * (x - 3 / 8)) u
      (hasDerivAt_phiD 0 (16 * (u - 3 / 8))) (hasDerivAt_left_arg u)
  have h2 : HasDerivAt (fun x => phiD 0 (16 * (5 / 8 - x))) (phiD 1 (16 * (5 / 8 - u)) * (-16)) u :=
    HasDerivAt.comp (h₂ := phiD 0) (h := fun x => 16 * (5 / 8 - x)) u
      (hasDerivAt_phiD 0 (16 * (5 / 8 - u))) (hasDerivAt_right_arg u)
  exact (((h1.add h2).sub (hasDerivAt_const u (1 : ℝ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      simp only [win0_eq_add_sub, Pi.sub_apply, Pi.add_apply])).congr_deriv
    (by dsimp only [win1]; ring)

private lemma hasDerivAt_win1 (u : ℝ) : HasDerivAt win1 (win2 u) u := by
  have h1 : HasDerivAt (fun x => 16 * phiD 1 (16 * (x - 3 / 8)))
      (16 * (phiD 2 (16 * (u - 3 / 8)) * 16)) u :=
    (HasDerivAt.comp (h₂ := phiD 1) (h := fun x => 16 * (x - 3 / 8)) u
      (hasDerivAt_phiD 1 (16 * (u - 3 / 8))) (hasDerivAt_left_arg u)).const_mul 16
  have h2 : HasDerivAt (fun x => 16 * phiD 1 (16 * (5 / 8 - x)))
      (16 * (phiD 2 (16 * (5 / 8 - u)) * (-16))) u :=
    (HasDerivAt.comp (h₂ := phiD 1) (h := fun x => 16 * (5 / 8 - x)) u
      (hasDerivAt_phiD 1 (16 * (5 / 8 - u))) (hasDerivAt_right_arg u)).const_mul 16
  exact ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [win1, Pi.sub_apply])).congr_deriv (by dsimp only [win2]; ring)

private lemma hasDerivAt_win2 (u : ℝ) : HasDerivAt win2 (win3 u) u := by
  have h1 : HasDerivAt (fun x => 16 ^ 2 * phiD 2 (16 * (x - 3 / 8)))
      (16 ^ 2 * (phiD 3 (16 * (u - 3 / 8)) * 16)) u :=
    (HasDerivAt.comp (h₂ := phiD 2) (h := fun x => 16 * (x - 3 / 8)) u
      (hasDerivAt_phiD 2 (16 * (u - 3 / 8))) (hasDerivAt_left_arg u)).const_mul (16 ^ 2)
  have h2 : HasDerivAt (fun x => 16 ^ 2 * phiD 2 (16 * (5 / 8 - x)))
      (16 ^ 2 * (phiD 3 (16 * (5 / 8 - u)) * (-16))) u :=
    (HasDerivAt.comp (h₂ := phiD 2) (h := fun x => 16 * (5 / 8 - x)) u
      (hasDerivAt_phiD 2 (16 * (5 / 8 - u))) (hasDerivAt_right_arg u)).const_mul (16 ^ 2)
  exact ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [win2, Pi.add_apply])).congr_deriv (by dsimp only [win3]; ring)

private lemma hasDerivAt_win3 (u : ℝ) : HasDerivAt win3 (win4 u) u := by
  have h1 : HasDerivAt (fun x => 16 ^ 3 * phiD 3 (16 * (x - 3 / 8)))
      (16 ^ 3 * (phiD 4 (16 * (u - 3 / 8)) * 16)) u :=
    (HasDerivAt.comp (h₂ := phiD 3) (h := fun x => 16 * (x - 3 / 8)) u
      (hasDerivAt_phiD 3 (16 * (u - 3 / 8))) (hasDerivAt_left_arg u)).const_mul (16 ^ 3)
  have h2 : HasDerivAt (fun x => 16 ^ 3 * phiD 3 (16 * (5 / 8 - x)))
      (16 ^ 3 * (phiD 4 (16 * (5 / 8 - u)) * (-16))) u :=
    (HasDerivAt.comp (h₂ := phiD 3) (h := fun x => 16 * (5 / 8 - x)) u
      (hasDerivAt_phiD 3 (16 * (5 / 8 - u))) (hasDerivAt_right_arg u)).const_mul (16 ^ 3)
  exact ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [win3, Pi.sub_apply])).congr_deriv (by dsimp only [win4]; ring)

private lemma abs_win0_le (u : ℝ) : |win0 u| ≤ 1 := by
  have h0 : 0 ≤ win0 u :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : win0 u ≤ 1 := by
    calc
      win0 u ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
        (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_of_nonneg h0]
  exact h1

private lemma abs_win1_le (u : ℝ) : |win1 u| ≤ 480 := by
  unfold win1
  have h := abs_sub (16 * phiD 1 (16 * (u - 3 / 8))) (16 * phiD 1 (16 * (5 / 8 - u)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] at h
  linarith [abs_phiD1_le (16 * (u - 3 / 8)), abs_phiD1_le (16 * (5 / 8 - u))]

private lemma abs_win2_le (u : ℝ) : |win2 u| ≤ 245760 := by
  unfold win2
  have h := abs_add_le (16 ^ 2 * phiD 2 (16 * (u - 3 / 8))) (16 ^ 2 * phiD 2 (16 * (5 / 8 - u)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 ^ 2)] at h
  linarith [abs_phiD2_le (16 * (u - 3 / 8)), abs_phiD2_le (16 * (5 / 8 - u))]

private lemma abs_win3_le (u : ℝ) : |win3 u| ≤ 217088000 := by
  unfold win3
  have h := abs_sub (16 ^ 3 * phiD 3 (16 * (u - 3 / 8))) (16 ^ 3 * phiD 3 (16 * (5 / 8 - u)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 ^ 3)] at h
  linarith [abs_phiD3_le (16 * (u - 3 / 8)), abs_phiD3_le (16 * (5 / 8 - u))]

private lemma abs_win4_le (u : ℝ) : |win4 u| ≤ 288358400000 := by
  unfold win4
  have h := abs_add_le (16 ^ 4 * phiD 4 (16 * (u - 3 / 8))) (16 ^ 4 * phiD 4 (16 * (5 / 8 - u)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 ^ 4)] at h
  linarith [abs_phiD4_le (16 * (u - 3 / 8)), abs_phiD4_le (16 * (5 / 8 - u))]

private noncomputable def logG0 (v : ℝ) : ℝ :=
  Real.exp (v / 2) * win0 (Real.exp v)

private noncomputable def logG1 (v : ℝ) : ℝ :=
  Real.exp (v / 2) * (1 / 2 * win0 (Real.exp v) + Real.exp v * win1 (Real.exp v))

private noncomputable def logG2 (v : ℝ) : ℝ :=
  Real.exp (v / 2) * (1 / 4 * win0 (Real.exp v) + 2 * Real.exp v * win1 (Real.exp v) +
    Real.exp v ^ 2 * win2 (Real.exp v))

private noncomputable def logG3 (v : ℝ) : ℝ :=
  Real.exp (v / 2) * (1 / 8 * win0 (Real.exp v) + 13 / 4 * Real.exp v * win1 (Real.exp v) +
    9 / 2 * Real.exp v ^ 2 * win2 (Real.exp v) + Real.exp v ^ 3 * win3 (Real.exp v))

private noncomputable def logG4 (v : ℝ) : ℝ :=
  Real.exp (v / 2) * (1 / 16 * win0 (Real.exp v) + 5 * Real.exp v * win1 (Real.exp v) +
    29 / 2 * Real.exp v ^ 2 * win2 (Real.exp v) + 8 * Real.exp v ^ 3 * win3 (Real.exp v) +
    Real.exp v ^ 4 * win4 (Real.exp v))

private lemma hasDerivAt_exp_half (v : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (1 / 2 * Real.exp (v / 2)) v := by
  have h : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) v := (hasDerivAt_id v).div_const 2
  exact h.exp.congr_deriv (by ring)

private lemma hasDerivAt_logG0 (v : ℝ) : HasDerivAt logG0 (logG1 v) v := by
  have heh := hasDerivAt_exp_half v
  have hw0 := (hasDerivAt_win0 (Real.exp v)).comp v (Real.hasDerivAt_exp v)
  exact ((heh.mul hw0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [logG0, Pi.mul_apply, Function.comp_apply])).congr_deriv (by
    simp only [logG1, Function.comp_apply]
    ring)

private lemma hasDerivAt_logG1 (v : ℝ) : HasDerivAt logG1 (logG2 v) v := by
  have heh := hasDerivAt_exp_half v
  have he := Real.hasDerivAt_exp v
  have hw0 := (hasDerivAt_win0 (Real.exp v)).comp v he
  have hw1 := (hasDerivAt_win1 (Real.exp v)).comp v he
  have hin := (hw0.const_mul (1 / 2 : ℝ)).add (he.mul hw1)
  exact ((heh.mul hin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [logG1, Pi.mul_apply, Pi.add_apply, Function.comp_apply])).congr_deriv (by
    simp only [logG2, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    ring)

private lemma hasDerivAt_logG2 (v : ℝ) : HasDerivAt logG2 (logG3 v) v := by
  have heh := hasDerivAt_exp_half v
  have he := Real.hasDerivAt_exp v
  have hw0 := (hasDerivAt_win0 (Real.exp v)).comp v he
  have hw1 := (hasDerivAt_win1 (Real.exp v)).comp v he
  have hw2 := (hasDerivAt_win2 (Real.exp v)).comp v he
  have hin := ((hw0.const_mul (1 / 4 : ℝ)).add ((he.const_mul 2).mul hw1)).add ((he.pow 2).mul hw2)
  exact ((heh.mul hin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [logG2, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.comp_apply])).congr_deriv (by
    simp only [logG3, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring)

private lemma hasDerivAt_logG3 (v : ℝ) : HasDerivAt logG3 (logG4 v) v := by
  have heh := hasDerivAt_exp_half v
  have he := Real.hasDerivAt_exp v
  have hw0 := (hasDerivAt_win0 (Real.exp v)).comp v he
  have hw1 := (hasDerivAt_win1 (Real.exp v)).comp v he
  have hw2 := (hasDerivAt_win2 (Real.exp v)).comp v he
  have hw3 := (hasDerivAt_win3 (Real.exp v)).comp v he
  have hin := (((hw0.const_mul (1 / 8 : ℝ)).add ((he.const_mul (13 / 4 : ℝ)).mul hw1)).add
    (((he.pow 2).const_mul (9 / 2 : ℝ)).mul hw2)).add ((he.pow 3).mul hw3)
  exact ((heh.mul hin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [logG3, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.comp_apply])).congr_deriv (by
    simp only [logG4, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring)

private lemma iteratedDeriv_four_logG0 : iteratedDeriv 4 logG0 = logG4 := by
  have hd0 : deriv logG0 = logG1 := funext fun v => (hasDerivAt_logG0 v).deriv
  have hd1 : deriv logG1 = logG2 := funext fun v => (hasDerivAt_logG1 v).deriv
  have hd2 : deriv logG2 = logG3 := funext fun v => (hasDerivAt_logG2 v).deriv
  have hd3 : deriv logG3 = logG4 := funext fun v => (hasDerivAt_logG3 v).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd0, hd1, hd2, hd3]

private lemma abs_logG4_le {v : ℝ} (hv : v ≤ Real.log (5 / 8 : ℝ)) :
    |logG4 v| ≤ (2 : ℝ) ^ 36 := by
  set u := Real.exp v with hu_def
  have hu_pos : 0 < u := Real.exp_pos v
  have hu_le : u ≤ 5 / 8 := by
    rw [hu_def]
    exact (Real.exp_le_exp.mpr hv).trans_eq (Real.exp_log (by norm_num))
  have hv_neg : v ≤ 0 := hv.trans (Real.log_nonpos (by norm_num) (by norm_num))
  have heh_le : Real.exp (v / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heh_pos : 0 < Real.exp (v / 2) := Real.exp_pos _
  have hu2 : u ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
  have hu3 : u ^ 3 ≤ (5 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
  have hu4 : u ^ 4 ≤ (5 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hu_pos.le hu_le 4
  rw [logG4, abs_mul, abs_of_pos heh_pos]
  have htri : |1 / 16 * win0 u + 5 * u * win1 u + 29 / 2 * u ^ 2 * win2 u +
      8 * u ^ 3 * win3 u + u ^ 4 * win4 u| ≤
      1 / 16 * |win0 u| + 5 * u * |win1 u| + 29 / 2 * u ^ 2 * |win2 u| +
      8 * u ^ 3 * |win3 u| + u ^ 4 * |win4 u| := by
    have h1 := abs_add_le
      (1 / 16 * win0 u + 5 * u * win1 u + 29 / 2 * u ^ 2 * win2 u + 8 * u ^ 3 * win3 u)
      (u ^ 4 * win4 u)
    have h2 := abs_add_le
      (1 / 16 * win0 u + 5 * u * win1 u + 29 / 2 * u ^ 2 * win2 u)
      (8 * u ^ 3 * win3 u)
    have h3 := abs_add_le (1 / 16 * win0 u + 5 * u * win1 u) (29 / 2 * u ^ 2 * win2 u)
    have h4 := abs_add_le (1 / 16 * win0 u) (5 * u * win1 u)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 4)] at h1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * u ^ 3)] at h2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 29 / 2 * u ^ 2)] at h3
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16),
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 * u)] at h4
    linarith
  have hsum : 1 / 16 * |win0 u| + 5 * u * |win1 u| + 29 / 2 * u ^ 2 * |win2 u| +
      8 * u ^ 3 * |win3 u| + u ^ 4 * |win4 u| ≤ (2 : ℝ) ^ 36 := by
    have t0 : 1 / 16 * |win0 u| ≤ 1 / 16 * 1 := by linarith [abs_win0_le u]
    have t1 : 5 * u * |win1 u| ≤ 5 * (5 / 8) * 480 := by
      have : u * |win1 u| ≤ (5 / 8) * 480 :=
        mul_le_mul hu_le (abs_win1_le u) (abs_nonneg _) (by norm_num)
      linarith
    have t2 : 29 / 2 * u ^ 2 * |win2 u| ≤ 29 / 2 * (5 / 8) ^ 2 * 245760 := by
      have : u ^ 2 * |win2 u| ≤ (5 / 8) ^ 2 * 245760 :=
        mul_le_mul hu2 (abs_win2_le u) (abs_nonneg _) (by norm_num)
      linarith
    have t3 : 8 * u ^ 3 * |win3 u| ≤ 8 * (5 / 8) ^ 3 * 217088000 := by
      have : u ^ 3 * |win3 u| ≤ (5 / 8) ^ 3 * 217088000 :=
        mul_le_mul hu3 (abs_win3_le u) (abs_nonneg _) (by norm_num)
      linarith
    have t4 : u ^ 4 * |win4 u| ≤ (5 / 8) ^ 4 * 288358400000 :=
      mul_le_mul hu4 (abs_win4_le u) (abs_nonneg _) (by norm_num)
    norm_num at t0 t1 t2 t3 t4 ⊢
    linarith
  calc
    Real.exp (v / 2) * |1 / 16 * win0 u + 5 * u * win1 u + 29 / 2 * u ^ 2 * win2 u +
        8 * u ^ 3 * win3 u + u ^ 4 * win4 u|
        ≤ 1 * (2 : ℝ) ^ 36 := mul_le_mul heh_le (htri.trans hsum) (abs_nonneg _) zero_le_one
    _ = (2 : ℝ) ^ 36 := one_mul _

theorem Conjectures.Goldbach.AlpogeLiLiuFixedSmoothMellinFourthDecay :
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let F : ℝ → ℂ := fun t =>
      ∫ u in Set.Icc (3/8 : ℝ) (5/8),
        (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (t : ℂ))
    ∀ t : ℝ, 1 ≤ |t| → ‖F t‖ ≤ (2 : ℝ)^36 / |t|^4 := by
  dsimp only
  intro t ht
  have ha : (0 : ℝ) < 3 / 8 := by norm_num
  have hab : (3 / 8 : ℝ) < 5 / 8 := by norm_num
  have hwin_cont : Continuous win0 :=
    (Real.smoothTransition.continuous.comp (by fun_prop)).mul
      (Real.smoothTransition.continuous.comp (by fun_prop))
  have hwin_supp : ∀ u : ℝ, u < 3 / 8 ∨ 5 / 8 < u → win0 u = 0 := by
    intro u hu
    rcases hu with hu | hu
    · simp only [win0, Real.smoothTransition.zero_of_nonpos (show 16 * (u - 3 / 8) ≤ 0 by linarith),
        zero_mul]
    · simp only [win0, Real.smoothTransition.zero_of_nonpos (show 16 * (5 / 8 - u) ≤ 0 by linarith),
        mul_zero]
  have hlog_supp := Conjectures.Goldbach.MellinLogSupport win0 (3 / 8) (5 / 8) ha hab hwin_supp
  have hG0_zero : ∀ v : ℝ, v < Real.log (3 / 8) ∨ Real.log (5 / 8) < v → logG0 v = 0 :=
    hlog_supp.1
  have hG0_cs : HasCompactSupport logG0 := hlog_supp.2
  have hG0_smooth : ∀ j : ℕ, ContDiff ℝ j logG0 := by
    intro j
    have htop : ContDiff ℝ (⊤ : ℕ∞) logG0 := by
      unfold logG0 win0
      fun_prop
    exact htop.of_le (WithTop.coe_le_coe.mpr le_top)
  have hW_eq : (∫ u in Set.Icc (3 / 8 : ℝ) (5 / 8),
      (win0 u : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) =
      ∫ x : ℝ, (logG0 x : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
    have hident := Conjectures.Goldbach.MellinLogIdentification win0 (3 / 8) (5 / 8) t
      ha hab hwin_cont hwin_supp
    dsimp only at hident
    have hident' : (∫ x : ℝ, (logG0 x : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) =
        ∫ u in (3 / 8 : ℝ)..(5 / 8),
          ((win0 u / Real.sqrt u : ℝ) : ℂ) * Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I) :=
      hident
    rw [hident', intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le]
    have hsplit : (Real.log u : ℂ) * (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
        ((-(Real.log u / 2) : ℝ) : ℂ) + (((t * Real.log u : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
    have hsqrt : Real.exp (-(Real.log u / 2)) = (Real.sqrt u)⁻¹ := by
      rw [Real.exp_neg, Real.exp_half, Real.exp_log hu_pos]
    rw [hsqrt]
    push_cast
    ring
  have hdecay := Conjectures.Goldbach.MellinDecaySeminorm logG0 4 hG0_smooth hG0_cs t
  dsimp only at hdecay
  change |t| ^ 4 * ‖∫ x : ℝ, (logG0 x : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
    ∫ x : ℝ, |iteratedDeriv 4 logG0 x| at hdecay
  have hzero_out : ∀ v : ℝ, v ∉ Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8)) →
      iteratedDeriv 4 logG0 v = 0 := by
    intro v hv
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
    have hev : logG0 =ᶠ[nhds v] (fun _ => (0 : ℝ)) := by
      rcases hv with hv | hv
      · filter_upwards [Iio_mem_nhds hv] with y hy
        exact hG0_zero y (Or.inl hy)
      · filter_upwards [Ioi_mem_nhds hv] with y hy
        exact hG0_zero y (Or.inr hy)
    rw [hev.iteratedDeriv_eq 4, iteratedDeriv_const]
    simp
  have hint_le : (∫ x : ℝ, |iteratedDeriv 4 logG0 x|) ≤ (2 : ℝ) ^ 36 := by
    have hcont : Continuous (fun x : ℝ => |iteratedDeriv 4 logG0 x|) :=
      continuous_abs.comp ((hG0_smooth 4).continuous_iteratedDeriv 4 (by norm_num))
    have hset_eq : (∫ x : ℝ, |iteratedDeriv 4 logG0 x|) =
        ∫ x in Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8)), |iteratedDeriv 4 logG0 x| := by
      rw [← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (Set.subset_univ (Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8))))
        (fun v hv => by simp [hzero_out v hv.2])
    rw [hset_eq]
    have hmono : (∫ x in Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8)), |iteratedDeriv 4 logG0 x|) ≤
        ∫ _ in Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8)), (2 : ℝ) ^ 36 := by
      refine setIntegral_mono_on (hcont.continuousOn.integrableOn_compact isCompact_Icc)
        (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
      intro v hv
      rw [iteratedDeriv_four_logG0]
      exact abs_logG4_le hv.2
    have hconst : (∫ _ in Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8)), (2 : ℝ) ^ 36) =
        (Real.log (5 / 8) - Real.log (3 / 8)) * (2 : ℝ) ^ 36 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (Real.log_le_log ha hab.le), smul_eq_mul]
    have hlen : Real.log (5 / 8) - Real.log (3 / 8) ≤ 1 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have hdiv : (5 / 8 : ℝ) / (3 / 8) = 5 / 3 := by norm_num
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 3 by norm_num)]
    calc
      (∫ x in Set.Icc (Real.log (3 / 8)) (Real.log (5 / 8)), |iteratedDeriv 4 logG0 x|)
          ≤ (Real.log (5 / 8) - Real.log (3 / 8)) * (2 : ℝ) ^ 36 := hconst ▸ hmono
      _ ≤ 1 * (2 : ℝ) ^ 36 := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (2 : ℝ) ^ 36 := one_mul _
  have hmain : |t| ^ 4 * ‖∫ u in Set.Icc (3 / 8 : ℝ) (5 / 8),
      (win0 u : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ≤ (2 : ℝ) ^ 36 := by
    rw [hW_eq]
    exact hdecay.trans hint_le
  have ht4_pos : 0 < |t| ^ 4 := pow_pos (lt_of_lt_of_le zero_lt_one ht) 4
  rw [le_div_iff₀ ht4_pos, mul_comm]
  exact hmain
