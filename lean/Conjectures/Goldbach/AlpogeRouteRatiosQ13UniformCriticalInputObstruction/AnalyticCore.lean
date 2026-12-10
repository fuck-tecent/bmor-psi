import Mathlib

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

section ElementaryBounds

lemma step_real_integral_bound {F g : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hF0 : F 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt F (g t) t)
    (hcont : Continuous g)
    (hg : ∀ t : ℝ, 0 ≤ t → |g t| ≤ C * t ^ k) :
    ∀ x : ℝ, 0 ≤ x → |F x| ≤ C * x ^ (k + 1) / (k + 1) := by
  intro x hx
  have hFTC : ∫ t in (0 : ℝ)..x, g t = F x - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 x)
  rw [hF0, sub_zero] at hFTC
  rw [← hFTC]
  have hle : |∫ t in (0 : ℝ)..x, g t| ≤ ∫ t in (0 : ℝ)..x, C * t ^ k := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hx
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        exact hg t ht.1.le)
      ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 x)
    simpa [Real.norm_eq_abs] using this
  have hRHS : ∫ t in (0 : ℝ)..x, C * t ^ k = C * x ^ (k + 1) / (k + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    ring
  exact hle.trans_eq hRHS

lemma abs_sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : |Real.sin x| ≤ x := by
  have h := step_real_integral_bound (F := Real.sin) (g := Real.cos) (C := 1) (k := 0)
    Real.sin_zero Real.hasDerivAt_sin Real.continuous_cos
    (fun t _ => by simpa using Real.abs_cos_le_one t) x hx
  simpa using h

lemma abs_one_sub_cos_nonneg {x : ℝ} (hx : 0 ≤ x) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have h := step_real_integral_bound (F := fun t => 1 - Real.cos t) (g := Real.sin) (C := 1) (k := 1)
    (by simp) (fun t => by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t))
    Real.continuous_sin (fun t ht => by simpa using abs_sin_le_self_nonneg ht) x hx
  exact h.trans_eq (by norm_num)

lemma abs_sub_sin_nonneg {x : ℝ} (hx : 0 ≤ x) : |x - Real.sin x| ≤ x ^ 3 / 6 := by
  have h := step_real_integral_bound (F := fun t => t - Real.sin t) (g := fun t => 1 - Real.cos t)
    (C := 1 / 2) (k := 2) (by simp)
    (fun t => (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t))
    (continuous_const.sub Real.continuous_cos)
    (fun t ht => (abs_one_sub_cos_nonneg ht).trans_eq (by ring)) x hx
  exact h.trans_eq (by norm_num; ring)

lemma abs_sq_sub_one_add_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |x ^ 2 / 2 - 1 + Real.cos x| ≤ x ^ 4 / 24 := by
  have h := step_real_integral_bound (F := fun t => t ^ 2 / 2 - 1 + Real.cos t)
    (g := fun t => t - Real.sin t) (C := 1 / 6) (k := 3) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_pow 2 t).div_const 2).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_add
        (Real.hasDerivAt_cos t)
      exact hd.congr_deriv (by norm_num; ring))
    (continuous_id.sub Real.continuous_sin)
    (fun t ht => (abs_sub_sin_nonneg ht).trans_eq (by ring)) x hx
  exact h.trans_eq (by norm_num; ring)

lemma abs_cube_sub_sin_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |x ^ 3 / 6 - x + Real.sin x| ≤ x ^ 5 / 120 := by
  have h := step_real_integral_bound (F := fun t => t ^ 3 / 6 - t + Real.sin t)
    (g := fun t => t ^ 2 / 2 - 1 + Real.cos t) (C := 1 / 24) (k := 4) (by simp)
    (fun t => by
      have hd := (((hasDerivAt_pow 3 t).div_const 6).fun_sub (hasDerivAt_id t)).fun_add
        (Real.hasDerivAt_sin t)
      exact hd.congr_deriv (by norm_num; ring))
    (((continuous_pow 2).div_const 2).sub continuous_const |>.add Real.continuous_cos)
    (fun t ht => (abs_sq_sub_one_add_cos_nonneg ht).trans_eq (by ring)) x hx
  exact h.trans_eq (by norm_num; ring)

lemma abs_quart_add_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |x ^ 4 / 24 - x ^ 2 / 2 + 1 - Real.cos x| ≤ x ^ 6 / 720 := by
  have h := step_real_integral_bound (F := fun t => t ^ 4 / 24 - t ^ 2 / 2 + 1 - Real.cos t)
    (g := fun t => t ^ 3 / 6 - t + Real.sin t) (C := 1 / 120) (k := 5) (by simp)
    (fun t => by
      have hd := ((((hasDerivAt_pow 4 t).div_const 24).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)).fun_add (hasDerivAt_const t (1 : ℝ))).fun_sub
        (Real.hasDerivAt_cos t)
      exact hd.congr_deriv (by norm_num; ring))
    ((((continuous_pow 3).div_const 6).sub continuous_id).add Real.continuous_sin)
    (fun t ht => (abs_cube_sub_sin_nonneg ht).trans_eq (by ring)) x hx
  exact h.trans_eq (by norm_num; ring)

lemma abs_sin_sub_poly_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ x ^ 7 / 5040 := by
  have h := step_real_integral_bound (F := fun t => t ^ 5 / 120 - t ^ 3 / 6 + t - Real.sin t)
    (g := fun t => t ^ 4 / 24 - t ^ 2 / 2 + 1 - Real.cos t) (C := 1 / 720) (k := 6) (by simp)
    (fun t => by
      have hd := ((((hasDerivAt_pow 5 t).div_const 120).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)).fun_add (hasDerivAt_id t)).fun_sub
        (Real.hasDerivAt_sin t)
      exact hd.congr_deriv (by norm_num; ring))
    (((((continuous_pow 4).div_const 24).sub ((continuous_pow 2).div_const 2)).add continuous_const).sub
      Real.continuous_cos)
    (fun t ht => (abs_quart_add_cos_nonneg ht).trans_eq (by ring)) x hx
  calc |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)|
      = |-(x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x)| := by congr 1; ring
    _ = |x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x| := abs_neg _
    _ ≤ (1 / 720 : ℝ) * x ^ (6 + 1) / (↑6 + 1) := h
    _ = x ^ 7 / 5040 := by norm_num; ring

lemma abs_cos_sub_poly_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ x ^ 8 / 40320 := by
  have h := step_real_integral_bound
    (F := fun t => t ^ 6 / 720 - t ^ 4 / 24 + t ^ 2 / 2 - 1 + Real.cos t)
    (g := fun t => t ^ 5 / 120 - t ^ 3 / 6 + t - Real.sin t) (C := 1 / 5040) (k := 7) (by simp)
    (fun t => by
      have hd := (((((hasDerivAt_pow 6 t).div_const 720).fun_sub
        ((hasDerivAt_pow 4 t).div_const 24)).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        (hasDerivAt_const t (1 : ℝ))).fun_add (Real.hasDerivAt_cos t)
      exact hd.congr_deriv (by norm_num; ring))
    (((((continuous_pow 5).div_const 120).sub ((continuous_pow 3).div_const 6)).add continuous_id).sub
      Real.continuous_sin)
    (fun t ht => by
      have hs := abs_sin_sub_poly_nonneg ht
      calc |t ^ 5 / 120 - t ^ 3 / 6 + t - Real.sin t|
          = |-(Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120))| := by congr 1; ring
        _ = |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)| := abs_neg _
        _ ≤ t ^ 7 / 5040 := hs
        _ = (1 / 5040 : ℝ) * t ^ 7 := by ring) x hx
  calc |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)|
      = |x ^ 6 / 720 - x ^ 4 / 24 + x ^ 2 / 2 - 1 + Real.cos x| := by congr 1; ring
    _ ≤ (1 / 5040 : ℝ) * x ^ (7 + 1) / (↑7 + 1) := h
    _ = x ^ 8 / 40320 := by norm_num; ring

lemma abs_sin_sub_poly_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 5040 := by
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using abs_sin_sub_poly_nonneg hx
  · have h := abs_sin_sub_poly_nonneg (show 0 ≤ -x by linarith)
    rw [abs_of_neg (lt_of_not_ge hx)]
    calc |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)|
        = |-(Real.sin (-x) - ((-x) - (-x) ^ 3 / 6 + (-x) ^ 5 / 120))| := by
            congr 1; rw [Real.sin_neg]; ring
      _ = |Real.sin (-x) - ((-x) - (-x) ^ 3 / 6 + (-x) ^ 5 / 120)| := abs_neg _
      _ ≤ (-x) ^ 7 / 5040 := h

lemma abs_cos_sub_poly_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ |x| ^ 8 / 40320 := by
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using abs_cos_sub_poly_nonneg hx
  · have h := abs_cos_sub_poly_nonneg (show 0 ≤ -x by linarith)
    have heq : Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) =
        Real.cos (-x) - (1 - (-x) ^ 2 / 2 + (-x) ^ 4 / 24 - (-x) ^ 6 / 720) := by
      rw [Real.cos_neg]; ring
    rw [heq, abs_of_neg (lt_of_not_ge hx)]
    exact h

lemma abs_log_one_add_sub_poly_le {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)| ≤ |t| ^ 4 / 3 := by
  have hz : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 3 hz
  have h1t : 0 < 1 + t := by linarith [abs_le.mp ht]
  have hlog : Complex.log (1 + (t : ℂ)) = ((Real.log (1 + t) : ℝ) : ℂ) := by
    norm_cast
    exact (Complex.ofReal_log h1t.le).symm
  have htay : Complex.logTaylor 4 (t : ℂ) = (((t - t ^ 2 / 2 + t ^ 3 / 3 : ℝ) : ℂ)) := by
    rw [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [hlog, htay, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hinv : (1 - |t|)⁻¹ / (3 + 1 : ℝ) ≤ 1 / 3 := by
    have h1 : 3 / 4 ≤ 1 - |t| := by linarith
    have h2 : (1 - |t|)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    linarith
  have hpow : 0 ≤ |t| ^ 4 := pow_nonneg (abs_nonneg t) 4
  calc |Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)|
      ≤ |t| ^ 4 * (1 - |t|)⁻¹ / (3 + 1 : ℝ) := by simpa using h
    _ = |t| ^ 4 * ((1 - |t|)⁻¹ / (3 + 1 : ℝ)) := by ring
    _ ≤ |t| ^ 4 * (1 / 3) := mul_le_mul_of_nonneg_left hinv hpow
    _ = |t| ^ 4 / 3 := by ring

lemma abs_exp_sub_poly_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ 3 * |x| ^ 5 / 120 := by
  have h := Real.exp_bound hx (n := 5) (by omega)
  have hsum : (∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hcoeff : ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤ 3 / 120 := by
    norm_num [Nat.factorial]
  calc |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)|
      ≤ |x| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) := h
    _ ≤ |x| ^ 5 * (3 / 120) := mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (abs_nonneg x) 5)
    _ = 3 * |x| ^ 5 / 120 := by ring

lemma norm_mul_sub_le {a a0 b b0 : ℂ} {da db : ℝ}
    (ha : ‖a - a0‖ ≤ da) (hb : ‖b - b0‖ ≤ db) :
    ‖a * b - a0 * b0‖ ≤ ‖a0‖ * db + ‖b0‖ * da + da * db := by
  have h : a * b - a0 * b0 = (a - a0) * (b - b0) + a0 * (b - b0) + (a - a0) * b0 := by ring
  rw [h]
  calc ‖(a - a0) * (b - b0) + a0 * (b - b0) + (a - a0) * b0‖
      ≤ ‖(a - a0) * (b - b0)‖ + ‖a0 * (b - b0)‖ + ‖(a - a0) * b0‖ := norm_add₃_le
    _ = ‖a - a0‖ * ‖b - b0‖ + ‖a0‖ * ‖b - b0‖ + ‖a - a0‖ * ‖b0‖ := by
        simp only [norm_mul]
    _ ≤ da * db + ‖a0‖ * db + da * ‖b0‖ := by
        have ha0 : 0 ≤ ‖a - a0‖ := norm_nonneg _
        have hb0 : 0 ≤ ‖b - b0‖ := norm_nonneg _
        nlinarith [norm_nonneg a0, norm_nonneg b0]
    _ = ‖a0‖ * db + ‖b0‖ * da + da * db := by ring

lemma norm_inv_sub_le {a a0 : ℂ} {da r0 : ℝ}
    (ha : ‖a - a0‖ ≤ da) (hr : da < r0) (ha0 : r0 ≤ ‖a0‖) :
    ‖a⁻¹ - a0⁻¹‖ ≤ da / (r0 * (r0 - da)) := by
  have hda : 0 ≤ da := (norm_nonneg _).trans ha
  have hr0 : 0 < r0 := by linarith
  have ha0_ne : a0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have ha_lo : r0 - da ≤ ‖a‖ := by
    have := norm_sub_norm_le a0 a
    rw [norm_sub_rev] at ha
    linarith
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [inv_sub_inv ha_ne ha0_ne, norm_div, norm_mul, norm_sub_rev]
  calc ‖a - a0‖ / (‖a‖ * ‖a0‖) ≤ da / ((r0 - da) * r0) :=
        div_le_div₀ hda ha (mul_pos (by linarith) hr0)
          (mul_le_mul ha_lo ha0 hr0.le (norm_nonneg a))
    _ = da / (r0 * (r0 - da)) := by ring

lemma norm_cexp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hd1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => Complex.exp ((v : ℂ) * Complex.I))
      (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => (v : ℂ) * Complex.I) (1 * Complex.I) u :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [one_mul] using h1.cexp
  have hint1 : IntervalIntegrable (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I) * Complex.I)
      MeasureTheory.volume 0 t :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const).intervalIntegrable 0 t
  have hFTC1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd1 u) hint1
  rw [show Complex.exp ((0 : ℝ) * Complex.I) = 1 by simp] at hFTC1
  rw [← hFTC1]
  have hnorm1 : ∀ u ∈ Set.uIoc (0 : ℝ) t, ‖Complex.exp ((u : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
  simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm1

lemma norm_cexp_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ θ ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I)
      ((Complex.exp ((t : ℂ) * Complex.I) - 1) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) (1 * Complex.I) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      simpa [one_mul] using h1.cexp
    convert (hexp.fun_sub (hasDerivAt_const t (1 : ℂ))).fun_sub h1 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ => (Complex.exp ((t : ℂ) * Complex.I) - 1) * Complex.I)
      MeasureTheory.volume 0 θ :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).mul continuous_const |>.intervalIntegrable 0 θ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint
  rw [show Complex.exp ((0 : ℝ) * Complex.I) - 1 - (0 : ℝ) * Complex.I = 0 by simp, sub_zero] at hFTC
  rw [← hFTC]
  by_cases hθ : 0 ≤ θ
  · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun t : ℝ => (Complex.exp ((t : ℂ) * Complex.I) - 1) * Complex.I)
      (g := fun t : ℝ => t) hθ
      (Filter.Eventually.of_forall fun t ht => by
        rw [norm_mul, Complex.norm_I, mul_one]
        exact (norm_cexp_I_sub_one_le t).trans_eq (abs_of_nonneg ht.1.le))
      (continuous_id.intervalIntegrable 0 θ)
    have hid : ∫ t in (0 : ℝ)..θ, t = θ ^ 2 / 2 := by simp
    exact hle.trans_eq hid
  · have hθneg : θ ≤ 0 := le_of_not_ge hθ
    rw [intervalIntegral.integral_symm, norm_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun t : ℝ => (Complex.exp ((t : ℂ) * Complex.I) - 1) * Complex.I)
      (g := fun t : ℝ => -t) hθneg
      (Filter.Eventually.of_forall fun t ht => by
        rw [norm_mul, Complex.norm_I, mul_one]
        exact (norm_cexp_I_sub_one_le t).trans_eq (abs_of_nonpos ht.2))
      (continuous_id.neg.intervalIntegrable θ 0)
    have hid : ∫ t in θ..(0 : ℝ), (-t) = θ ^ 2 / 2 := by
      rw [intervalIntegral.integral_neg, integral_id]
      ring
    exact hle.trans_eq hid

end ElementaryBounds

section PeriodicAbel2

lemma finset_abel_by_parts {a b : ℕ} (hab : a ≤ b) (A B : ℕ → ℂ)
    (hAa : A a = 0) (hAb : A b = 0) :
    ∑ n ∈ Finset.Icc (a + 1) b, (A n - A (n - 1)) * B n =
      ∑ n ∈ Finset.Icc (a + 1) b, A n * (B n - B (n + 1)) := by
  have hgen : ∀ k : ℕ,
      ∑ n ∈ Finset.Icc (a + 1) (a + k), ((A n - A (n - 1)) * B n - A n * (B n - B (n + 1))) =
        A (a + k) * B (a + k + 1) - A a * B (a + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
      simp only [add_tsub_cancel_right]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsum := hgen k
  rw [hAa, hAb] at hsum
  simp only [zero_mul, sub_zero, Finset.sum_sub_distrib] at hsum
  exact sub_eq_zero.mp hsum

lemma hasDerivAt_ofReal_add_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ => ((x + v : ℝ) : ℂ) ^ s) (s * ((x + u : ℝ) : ℂ) ^ (s - 1)) u := by
  have hxu : x + u ≠ 0 := by linarith
  by_cases hs : s = 0
  · subst hs
    simpa using hasDerivAt_const u (1 : ℂ)
  · have hc : HasDerivAt (fun v : ℝ => x + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add x
    have hp := (hasDerivAt_ofReal_cpow_const hxu hs).scomp u hc
    simpa [Function.comp_def, smul_eq_mul, mul_one] using hp

lemma continuousOn_ofReal_add_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ContinuousOn (fun u : ℝ => ((x + u : ℝ) : ℂ) ^ s) (Set.Icc 0 1) := by
  intro u hu
  exact (hasDerivAt_ofReal_add_cpow hx s hu.1).continuousAt.continuousWithinAt

lemma cpow_neg_diff1 {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : w ≠ 0) :
    ((x : ℂ) ^ (-w)) - (((x + 1 : ℝ) : ℂ) ^ (-w)) =
      w * ∫ t in (0 : ℝ)..1, (((x + t : ℝ) : ℂ) ^ (-w - 1)) := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => -((((x + u : ℝ) : ℂ) ^ (-w)) / w)) (((x + t : ℝ) : ℂ) ^ (-w - 1)) t := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hp := hasDerivAt_ofReal_add_cpow hx (-w) ht0
    refine ((hp.div_const w).fun_neg).congr_deriv ?_
    field_simp [hw]
  have hcont : ContinuousOn (fun u : ℝ => ((x + u : ℝ) : ℂ) ^ (-w - 1)) (Set.Icc 0 1) :=
    continuousOn_ofReal_add_cpow hx (-w - 1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [hFTC]
  simp only [add_zero]
  field_simp [hw]
  ring

lemma cpow_neg_diff2_eq (n : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    ((n : ℂ) ^ (-z)) - 2 * (((n + 1 : ℕ) : ℂ) ^ (-z)) + (((n + 2 : ℕ) : ℂ) ^ (-z)) =
      z * (z + 1) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        ((( (n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2)) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hz1 : z + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := cpow_neg_diff1 hn0 hz0
  have h2 := cpow_neg_diff1 hn1 hz0
  simp only [Complex.ofReal_natCast] at h1 h2
  have hsub : ((n : ℂ) ^ (-z)) - 2 * (((n + 1 : ℕ) : ℂ) ^ (-z)) + (((n + 2 : ℕ) : ℂ) ^ (-z)) =
      (((n : ℂ) ^ (-z)) - (((n + 1 : ℕ) : ℂ) ^ (-z))) -
        ((((n + 1 : ℕ) : ℂ) ^ (-z)) - (((n + 2 : ℕ) : ℂ) ^ (-z))) := by ring
  rw [hsub]
  rw [show ((n : ℝ) + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h1
  rw [show (((n + 1 : ℕ) : ℝ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring] at h2
  simp only [Complex.ofReal_natCast] at h1 h2
  rw [h1, h2]
  have hint1 : IntervalIntegrable (fun u : ℝ => (((n : ℝ) + u : ℝ) : ℂ) ^ (-z - 1))
      MeasureTheory.volume 0 1 :=
    (continuousOn_ofReal_add_cpow hn0 (-z - 1)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun u : ℝ => ((((n + 1 : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-z - 1))
      MeasureTheory.volume 0 1 :=
    (continuousOn_ofReal_add_cpow hn1 (-z - 1)).intervalIntegrable_of_Icc zero_le_one
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((((n : ℝ) + u : ℝ) : ℂ) ^ (-z - 1) - ((((n + 1 : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-z - 1)) =
        (z + 1) * ∫ v in (0 : ℝ)..1, ((( (n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2)) := by
    intro u hu
    have hnu : 0 < (n : ℝ) + u := by linarith [hu.1]
    have hd := cpow_neg_diff1 hnu hz1
    have h1a : -z - 1 = -(z + 1) := by ring
    have h2a : -(z + 1) - 1 = -z - 2 := by ring
    have h3a : (n : ℝ) + u + 1 = ((n + 1 : ℕ) : ℝ) + u := by push_cast; ring
    rw [h1a, ← h3a, hd, h2a]
  have hcongr : ∫ u in (0 : ℝ)..1,
      ((((n : ℝ) + u : ℝ) : ℂ) ^ (-z - 1) - ((((n + 1 : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-z - 1)) =
      ∫ u in (0 : ℝ)..1, (z + 1) * ∫ v in (0 : ℝ)..1, ((( (n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2)) :=
    intervalIntegral.integral_congr (fun u hu => hinner u (by simpa [Set.uIcc_of_le zero_le_one] using hu))
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc]

lemma norm_cpow_neg_diff2_le_telescope (n : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    ‖((n : ℂ) ^ (-z)) - 2 * (((n + 1 : ℕ) : ℂ) ^ (-z)) + (((n + 2 : ℕ) : ℂ) ^ (-z))‖ ≤
      ‖z * (z + 1)‖ * (((n : ℝ) ^ (-z.re - 1) - ((n + 1 : ℕ) : ℝ) ^ (-z.re - 1)) / (z.re + 1)) := by
  rw [cpow_neg_diff2_eq n hn hz, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ v in (0 : ℝ)..1, ((((n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2))‖ ≤
        ((n : ℝ) + u) ^ (-z.re - 2) := by
    intro u hu
    have hnu : 0 < (n : ℝ) + u := by linarith [hu.1]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ((n : ℝ) + u) ^ (-z.re - 2))
      (f := fun v : ℝ => ((((n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2)))
      (fun v hv => by
        rw [Set.uIoc_of_le zero_le_one] at hv
        have hpos : 0 < (n : ℝ) + u + v := by linarith [hv.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
        exact Real.rpow_le_rpow_of_nonpos hnu (by linarith [hv.1]) (by linarith))
    simpa [sub_zero] using hb
  have hcont_r : ContinuousOn (fun u : ℝ => ((n : ℝ) + u) ^ (-z.re - 2)) (Set.Icc 0 1) := by
    intro u hu
    have hnu : (n : ℝ) + u ≠ 0 := by linarith [hu.1]
    exact (((hasDerivAt_const u (n : ℝ)).fun_add (hasDerivAt_id u)).rpow_const
      (Or.inl hnu)).continuousAt.continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) zero_le_one
    (Filter.Eventually.of_forall fun u hu => h1 u (Set.Ioc_subset_Icc_self hu))
    (hcont_r.intervalIntegrable_of_Icc zero_le_one)
  have hRHS : ∫ u in (0 : ℝ)..1, ((n : ℝ) + u) ^ (-z.re - 2) =
      (((n : ℝ) ^ (-z.re - 1) - ((n + 1 : ℕ) : ℝ) ^ (-z.re - 1)) / (z.re + 1)) := by
    have hD : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(((n : ℝ) + t) ^ (-z.re - 1) / (z.re + 1)))
          (((n : ℝ) + u) ^ (-z.re - 2)) u := by
      intro u hu
      have hnu : (n : ℝ) + u ≠ 0 := by
        rcases Set.mem_uIcc.mp hu with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> linarith
      have hp := ((hasDerivAt_id' u).const_add (n : ℝ)).rpow_const
        (Or.inl hnu) (p := -z.re - 1)
      have hdiv := (hp.div_const (z.re + 1)).fun_neg
      refine hdiv.congr_deriv ?_
      have hzre1 : z.re + 1 ≠ 0 := by linarith
      rw [show -z.re - 1 - 1 = -z.re - 2 by ring]
      field_simp [hzre1]
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (hcont_r.intervalIntegrable_of_Icc zero_le_one)
    rw [hFTC]
    have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [add_zero, hcast]
    ring
  exact hle.trans_eq hRHS

lemma norm_cpow_neg_diff2_le_rpow (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : δ ≤ z.re) :
    ‖((n : ℂ) ^ (-z)) - 2 * (((n + 1 : ℕ) : ℂ) ^ (-z)) + (((n + 2 : ℕ) : ℂ) ^ (-z))‖ ≤
      ‖z * (z + 1)‖ * (n : ℝ) ^ (-δ - 2) := by
  have hzpos : 0 < z.re := lt_of_lt_of_le hδ hz
  rw [cpow_neg_diff2_eq n hn hzpos, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ v in (0 : ℝ)..1, ((((n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2))‖ ≤ (n : ℝ) ^ (-δ - 2) := by
    intro u hu
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (n : ℝ) ^ (-δ - 2))
      (f := fun v : ℝ => ((((n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2)))
      (fun v hv => by
        rw [Set.uIoc_of_le zero_le_one] at hv
        have hpos : 0 < (n : ℝ) + u + v := by linarith [hu.1, hv.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
        calc ((n : ℝ) + u + v) ^ (-z.re - 2)
            ≤ (n : ℝ) ^ (-z.re - 2) := Real.rpow_le_rpow_of_nonpos hn0 (by linarith [hu.1, hv.1]) (by linarith)
          _ ≤ (n : ℝ) ^ (-δ - 2) := by
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
    simpa [sub_zero] using hb
  have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (n : ℝ) ^ (-δ - 2))
    (f := fun u : ℝ => ∫ v in (0 : ℝ)..1, ((((n : ℝ) + u + v : ℝ) : ℂ) ^ (-z - 2)))
    (fun u hu => h1 u (by rw [Set.uIoc_of_le zero_le_one] at hu; exact Set.Ioc_subset_Icc_self hu))
  simpa [sub_zero] using hb2

lemma sum_telescope_rpow_inv_le (M : ℕ) (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ((n + M : ℕ) : ℝ) ^ (-σ) - ((n + M + 1 : ℕ) : ℝ) ^ (-σ)) ∧
      ∑' n : ℕ, (((n + M : ℕ) : ℝ) ^ (-σ) - ((n + M + 1 : ℕ) : ℝ) ^ (-σ)) = (M : ℝ) ^ (-σ) := by
  let g : ℕ → ℝ := fun n => ((n + M : ℕ) : ℝ) ^ (-σ)
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun n : ℕ => ((n + M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat M)
    exact (tendsto_rpow_neg_atTop hσ).comp hshift
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (g n - g (n + 1)) = g 0 - g N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hhas : HasSum (fun n : ℕ => g n - g (n + 1)) (g 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [hpart]
      simpa using (tendsto_const_nhds (x := g 0)).sub htend
    · intro n
      refine sub_nonneg.mpr ?_
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith) (by linarith)
  have heq : (fun n : ℕ => ((n + M : ℕ) : ℝ) ^ (-σ) - ((n + M + 1 : ℕ) : ℝ) ^ (-σ)) =
      (fun n : ℕ => g n - g (n + 1)) := by
    funext n
    have hnat : n + M + 1 = n + 1 + M := by omega
    simp only [g, hnat]
  rw [heq]
  have hg0 : g 0 = (M : ℝ) ^ (-σ) := by simp [g]
  rw [← hg0]
  exact ⟨hhas.summable, hhas.tsum_eq⟩

lemma abel2_period_S {P : ℕ} (hP : 0 < P) (f : ℕ → ℂ)
    (hf_per : ∀ n : ℕ, 1 ≤ n → f (n + P) = f n)
    (hf_zero : ∑ r ∈ Finset.Icc 1 P, f r = 0) :
    let S := fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, f j
    let c_f := (∑ r ∈ Finset.range P, S r) / (P : ℂ)
    let T := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (S k - c_f)
    (∀ m : ℕ, S (P * m) = 0) ∧ (∀ m : ℕ, T (P * m) = 0) := by
  intro S c_f T
  have hS0 : S 0 = 0 := by simp [S]
  have hSP : S P = 0 := by simpa [S] using hf_zero
  have hS_per : ∀ n : ℕ, S (n + P) = S n := by
    intro n
    induction n with
    | zero => simpa [hS0] using hSP
    | succ n ih =>
      have hstep : ∀ m : ℕ, S (m + 1) = S m + f (m + 1) := fun m => by
        dsimp only [S]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [show n + 1 + P = (n + P) + 1 by ring, hstep, hstep, ih,
        show n + P + 1 = n + 1 + P by ring, hf_per (n + 1) (by omega)]
  have hS_mul : ∀ m : ℕ, S (P * m) = 0 := by
    intro m
    induction m with
    | zero => simpa using hS0
    | succ m ih => rw [Nat.mul_succ, hS_per, ih]
  have hT0 : T 0 = 0 := by simp [T]
  have hTP : T P = 0 := by
    have hsumS : ∑ k ∈ Finset.Icc 1 P, S k = ∑ r ∈ Finset.range P, S r := by
      have h1 : Finset.Icc 1 P = insert P (Finset.Ico 1 P) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : Finset.range P = insert 0 (Finset.Ico 1 P) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hSP, hS0]
    have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    simp only [T, Finset.sum_sub_distrib, hsumS, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    dsimp only [c_f]
    field_simp [hPne]
    ring
  have hT_per : ∀ n : ℕ, T (n + P) = T n := by
    intro n
    induction n with
    | zero => simpa [hT0] using hTP
    | succ n ih =>
      have hstep : ∀ m : ℕ, T (m + 1) = T m + (S (m + 1) - c_f) := fun m => by
        dsimp only [T]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [show n + 1 + P = (n + P) + 1 by ring, hstep, hstep, ih,
        show n + P + 1 = n + 1 + P by ring, hS_per (n + 1)]
  refine ⟨hS_mul, fun m => ?_⟩
  induction m with
  | zero => simpa using hT0
  | succ m ih => rw [Nat.mul_succ, hT_per, ih]

lemma abel2_F_diff (M₁ : ℕ) (hM₁ : 1 ≤ M₁) (f T : ℕ → ℂ) (c_f : ℂ)
    (M_T : ℝ) (hMT : 0 ≤ M_T) (hT : ∀ n : ℕ, ‖T n‖ ≤ M_T) :
    DifferentiableOn ℂ (fun z =>
      (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z +
        ∑' n : ℕ, T (n + M₁ + 1) *
          (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
            (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))) {z : ℂ | 0 < z.re} := by
  let Δ₂ : ℕ → ℂ → ℂ := fun n z =>
    ((n : ℂ) ^ (-z)) - 2 * (((n + 1 : ℕ) : ℂ) ^ (-z)) + (((n + 2 : ℕ) : ℂ) ^ (-z))
  intro w hw
  have hre : 0 < w.re := hw
  let δ : ℝ := w.re / 2
  have hδ : 0 < δ := half_pos hre
  let V : Set ℂ := Metric.ball w δ
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hwV : w ∈ V := Metric.mem_ball_self hδ
  have hV_sub : ∀ z ∈ V, δ ≤ z.re := fun z hz => by
    have hdist := Metric.mem_ball.mp hz
    have hre_dist : |z.re - w.re| ≤ ‖z - w‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
    rw [dist_eq_norm] at hdist
    have habs : |z.re - w.re| < δ := hre_dist.trans_lt hdist
    dsimp only [δ] at habs ⊢
    linarith [abs_le.mp habs.le]
  let B : ℝ := (‖w‖ + δ) * (‖w‖ + δ + 1)
  have hB : ∀ z ∈ V, ‖z * (z + 1)‖ ≤ B := fun z hz => by
    have hdist := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at hdist
    have hz_le : ‖z‖ ≤ ‖w‖ + δ := by
      calc ‖z‖ = ‖w + (z - w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + δ := by linarith
    rw [norm_mul]
    have hz1_le : ‖z + 1‖ ≤ ‖w‖ + δ + 1 :=
      (norm_add_le z 1).trans (by simpa using add_le_add_right hz_le 1)
    exact mul_le_mul hz_le hz1_le (norm_nonneg _) (by positivity)
  have hu_sum : Summable (fun n : ℕ => M_T * B * ((n + M₁ + 1 : ℕ) : ℝ) ^ (-δ - 2)) := by
    have hbase : Summable (fun n : ℕ => (((n : ℝ)) ^ (δ + 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun n : ℕ => ((n + M₁ + 1 : ℕ) : ℝ) ^ (-δ - 2)) := by
      have h1 := (summable_nat_add_iff (M₁ + 1)).mpr hbase
      have heq : (fun n : ℕ => (((n + (M₁ + 1) : ℕ) : ℝ) ^ (δ + 2))⁻¹) =
          (fun n : ℕ => ((n + M₁ + 1 : ℕ) : ℝ) ^ (-δ - 2)) := by
        funext n
        rw [← Real.rpow_neg (Nat.cast_nonneg _), show -(δ + 2) = -δ - 2 by ring, add_assoc]
      rwa [← heq]
    exact hshift.mul_left (M_T * B)
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun z => T (n + M₁ + 1) * Δ₂ (n + M₁ + 1) z) V := by
    intro n z _
    have hcpow : ∀ m : ℕ, 1 ≤ m → DifferentiableAt ℂ (fun s : ℂ => ((m : ℂ) ^ (-s))) z := fun m hm => by
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (hasDerivAt_id z).neg.const_cpow (Or.inl hm0) |>.differentiableAt
    have hΔ : DifferentiableAt ℂ (fun s => Δ₂ (n + M₁ + 1) s) z :=
      ((hcpow _ (by omega)).sub ((hcpow _ (by omega)).const_mul 2)).add (hcpow _ (by omega))
    exact (hΔ.const_mul _).differentiableWithinAt
  have hterm_bd : ∀ (n : ℕ) (z : ℂ), z ∈ V →
      ‖T (n + M₁ + 1) * Δ₂ (n + M₁ + 1) z‖ ≤ M_T * B * ((n + M₁ + 1 : ℕ) : ℝ) ^ (-δ - 2) := by
    intro n z hz
    rw [norm_mul]
    have h1 : ‖T (n + M₁ + 1)‖ ≤ M_T := hT (n + M₁ + 1)
    have h2 := norm_cpow_neg_diff2_le_rpow (n + M₁ + 1) (by omega) hδ (hV_sub z hz)
    have h3 := h2.trans (mul_le_mul_of_nonneg_right (hB z hz) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    calc ‖T (n + M₁ + 1)‖ * ‖Δ₂ (n + M₁ + 1) z‖
        ≤ M_T * (B * ((n + M₁ + 1 : ℕ) : ℝ) ^ (-δ - 2)) :=
          mul_le_mul h1 h3 (norm_nonneg _) hMT
      _ = M_T * B * ((n + M₁ + 1 : ℕ) : ℝ) ^ (-δ - 2) := by ring
  have htsum_diff : DifferentiableOn ℂ (fun z => ∑' n : ℕ, T (n + M₁ + 1) * Δ₂ (n + M₁ + 1) z) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff hV_open hterm_bd
  have hfinite_diff : DifferentiableAt ℂ
      (fun z => (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z) w := by
    have hcpow : ∀ m : ℕ, 1 ≤ m → DifferentiableAt ℂ (fun s : ℂ => ((m : ℂ) ^ s)⁻¹) w := fun m hm => by
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd : DifferentiableAt ℂ (fun s : ℂ => (m : ℂ) ^ s) w :=
        (hasDerivAt_id w).const_cpow (Or.inl hm0) |>.differentiableAt
      exact hd.inv (Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))
    refine (DifferentiableAt.fun_sum fun n hn => ?_).add ?_
    · simp only [div_eq_mul_inv]
      exact (hcpow n (Finset.mem_Icc.mp hn).1).const_mul (f n)
    · simp only [div_eq_mul_inv]
      exact (hcpow (M₁ + 1) (by omega)).const_mul c_f
  have hsum_diff : DifferentiableAt ℂ (fun z =>
      (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z +
        ∑' n : ℕ, T (n + M₁ + 1) * Δ₂ (n + M₁ + 1) z) w :=
    hfinite_diff.add ((htsum_diff w hwV).differentiableAt (hV_open.mem_nhds hwV))
  have heq : (fun z =>
      (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z +
        ∑' n : ℕ, T (n + M₁ + 1) *
          (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
            (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))) =
      (fun z =>
      (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z +
        ∑' n : ℕ, T (n + M₁ + 1) * Δ₂ (n + M₁ + 1) z) := rfl
  rw [heq]
  exact hsum_diff.differentiableWithinAt

lemma abel2_tail_bound
    (M₁ : ℕ) (hM₁ : 1 ≤ M₁) (T : ℕ → ℂ) (M_T : ℝ) (hMT : 0 ≤ M_T)
    (hT : ∀ n : ℕ, ‖T n‖ ≤ M_T) (z : ℂ) (hz : 0 < z.re) :
    Summable (fun n : ℕ => T (n + M₁ + 1) *
      (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
        (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))) ∧
      ‖∑' n : ℕ, T (n + M₁ + 1) *
        (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
          (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))‖ ≤
        M_T * ‖z * (z + 1)‖ / (z.re + 1) * ((M₁ + 1 : ℕ) : ℝ) ^ (-z.re - 1) := by
  have htel0 := sum_telescope_rpow_inv_le (M₁ + 1) (by omega) (σ := z.re + 1) (by linarith)
  have htel_sum : Summable (fun n : ℕ => ((n + (M₁ + 1) : ℕ) : ℝ) ^ (-z.re - 1) -
      ((n + (M₁ + 1) + 1 : ℕ) : ℝ) ^ (-z.re - 1)) := by
    have h1 := htel0.1
    rw [show -(z.re + 1) = -z.re - 1 by ring] at h1
    exact h1
  have htail_sum : Summable (fun n : ℕ => M_T * ‖z * (z + 1)‖ / (z.re + 1) *
      (((n + (M₁ + 1) : ℕ) : ℝ) ^ (-z.re - 1) - ((n + (M₁ + 1) + 1 : ℕ) : ℝ) ^ (-z.re - 1))) :=
    htel_sum.mul_left (M_T * ‖z * (z + 1)‖ / (z.re + 1))
  have htail_bd : ∀ n : ℕ, ‖T (n + M₁ + 1) *
      (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
        (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))‖ ≤
      M_T * ‖z * (z + 1)‖ / (z.re + 1) *
        (((n + (M₁ + 1) : ℕ) : ℝ) ^ (-z.re - 1) - ((n + (M₁ + 1) + 1 : ℕ) : ℝ) ^ (-z.re - 1)) := by
    intro n
    rw [norm_mul]
    have h1 := hT (n + M₁ + 1)
    have h2 := norm_cpow_neg_diff2_le_telescope (n + M₁ + 1) (by omega) hz
    rw [show n + M₁ + 1 + 1 = n + (M₁ + 1) + 1 by ring,
        show n + M₁ + 1 + 2 = n + M₁ + 3 by ring] at h2
    calc ‖T (n + M₁ + 1)‖ * _
        ≤ M_T * (‖z * (z + 1)‖ * ((((n + (M₁ + 1) : ℕ) : ℝ) ^ (-z.re - 1) -
            ((n + (M₁ + 1) + 1 : ℕ) : ℝ) ^ (-z.re - 1)) / (z.re + 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) hMT
      _ = M_T * ‖z * (z + 1)‖ / (z.re + 1) *
            (((n + (M₁ + 1) : ℕ) : ℝ) ^ (-z.re - 1) - ((n + (M₁ + 1) + 1 : ℕ) : ℝ) ^ (-z.re - 1)) := by
          ring
  have hsum_norm : Summable (fun n : ℕ => ‖T (n + M₁ + 1) *
      (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
        (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd htail_sum
  refine ⟨.of_norm hsum_norm, ?_⟩
  calc ‖∑' n : ℕ, T (n + M₁ + 1) *
        (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
          (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))‖
      ≤ ∑' n : ℕ, ‖T (n + M₁ + 1) *
          (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
            (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z)))‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (M_T * ‖z * (z + 1)‖ / (z.re + 1) *
          (((n + (M₁ + 1) : ℕ) : ℝ) ^ (-z.re - 1) - ((n + (M₁ + 1) + 1 : ℕ) : ℝ) ^ (-z.re - 1))) :=
        hsum_norm.tsum_le_tsum htail_bd htail_sum
    _ = M_T * ‖z * (z + 1)‖ / (z.re + 1) * ((M₁ + 1 : ℕ) : ℝ) ^ (-z.re - 1) := by
        rw [tsum_mul_left]
        have htel := (sum_telescope_rpow_inv_le (M₁ + 1) (by omega) (σ := z.re + 1) (by linarith)).2
        rw [show -(z.re + 1) = -z.re - 1 by ring] at htel
        rw [htel]

lemma abel2_part_id
    {P K N : ℕ} (hKN : K ≤ N) (f : ℕ → ℂ)
    (hS_mul : ∀ m : ℕ, (∑ j ∈ Finset.Icc 1 (P * m), f j) = 0)
    (hT_mul : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 (P * m),
      ((∑ j ∈ Finset.Icc 1 k, f j) -
        ((∑ r ∈ Finset.range P, ∑ j ∈ Finset.Icc 1 r, f j) / (P : ℂ)))) = 0)
    (z : ℂ) :
    let S := fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, f j
    let c_f := (∑ r ∈ Finset.range P, S r) / (P : ℂ)
    let T := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (S k - c_f)
    let M₁ := P * K
    (∑ n ∈ Finset.range (P * N + 1), if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z) =
      (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z -
        c_f * ((P * N + 1 : ℕ) : ℂ) ^ (-z) +
        ∑ n ∈ Finset.range (P * N - M₁), T (n + M₁ + 1) *
          (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
            (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z))) := by
  intro S c_f T M₁
  let g : ℕ → ℂ := fun n => ((n : ℂ) ^ (-z))
  have hMle : M₁ ≤ P * N := Nat.mul_le_mul_left P hKN
  have hsplit_zero : (∑ n ∈ Finset.range (P * N + 1), if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z) =
      ∑ n ∈ Finset.Icc 1 (P * N), f n * g n := by
    have hIcc : Finset.range (P * N + 1) = insert 0 (Finset.Icc 1 (P * N)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [hn0, g, div_eq_mul_inv, Complex.cpow_neg]
  rw [hsplit_zero]
  have hsplit_M : (∑ n ∈ Finset.Icc 1 (P * N), f n * g n) =
      (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) +
        ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), f n * g n := by
    have hUcc : Finset.Icc 1 (P * N) = Finset.Icc 1 M₁ ∪ Finset.Icc (M₁ + 1) (P * N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hUcc, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun x hx y hy => by
      simp only [Finset.mem_Icc] at hx hy; omega)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by simp [g, div_eq_mul_inv, Complex.cpow_neg]
  rw [hsplit_M]
  have hf_diffS : ∀ n : ℕ, 1 ≤ n → f n = S n - S (n - 1) := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    dsimp only [S]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp
  have h1 : ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), f n * g n =
      ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), S n * (g n - g (n + 1)) := by
    have hcongr : ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), f n * g n =
        ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), (S n - S (n - 1)) * g n :=
      Finset.sum_congr rfl fun n hn => by rw [hf_diffS n (by have := (Finset.mem_Icc.mp hn).1; omega)]
    rw [hcongr]
    exact finset_abel_by_parts hMle S g (hS_mul K) (hS_mul N)
  have hS_diffT : ∀ n : ℕ, 1 ≤ n → S n = c_f + (T n - T (n - 1)) := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep : T (m + 1) = T m + (S (m + 1) - c_f) := by
      dsimp only [T]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rw [Nat.add_sub_cancel, hstep]
    ring
  have h2 : ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), S n * (g n - g (n + 1)) =
      c_f * (g (M₁ + 1) - g (P * N + 1)) +
        ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), T n * ((g n - g (n + 1)) - (g (n + 1) - g (n + 2))) := by
    have hcongr : ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), S n * (g n - g (n + 1)) =
        (∑ n ∈ Finset.Icc (M₁ + 1) (P * N), c_f * (g n - g (n + 1))) +
          (∑ n ∈ Finset.Icc (M₁ + 1) (P * N), (T n - T (n - 1)) * (g n - g (n + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hS_diffT n (by have := (Finset.mem_Icc.mp hn).1; omega)]
      ring
    rw [hcongr]
    congr 1
    · rw [← Finset.mul_sum]
      congr 1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMle
      rw [hd]
      clear hd hcongr h1 hMle hKN
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
        ring
    · exact finset_abel_by_parts hMle T (fun n => g n - g (n + 1)) (hT_mul K) (hT_mul N)
  rw [h1, h2]
  have h3 : ∑ n ∈ Finset.Icc (M₁ + 1) (P * N), T n * ((g n - g (n + 1)) - (g (n + 1) - g (n + 2))) =
      ∑ n ∈ Finset.range (P * N - M₁), T (n + M₁ + 1) *
        (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
          (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z))) := by
    refine Finset.sum_bij (fun n _ => n - (M₁ + 1)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb; simp only [Finset.mem_range] at hb
      refine ⟨b + M₁ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hidx : n - (M₁ + 1) + M₁ + 1 = n := by omega
      rw [hidx]
      congr 1
      dsimp only [g]
      rw [show n - (M₁ + 1) + M₁ + 2 = n + 1 by omega,
          show n - (M₁ + 1) + M₁ + 3 = n + 2 by omega]
      ring
  rw [h3]
  dsimp only [g]
  rw [div_eq_mul_inv, Complex.cpow_neg]
  ring

lemma abel2_F_eq_tsum
    {P : ℕ} (hP : 0 < P) (f : ℕ → ℂ)
    (hf_per : ∀ n : ℕ, 1 ≤ n → f (n + P) = f n)
    (hf_zero : ∑ r ∈ Finset.Icc 1 P, f r = 0)
    (K : ℕ) (hK : 1 ≤ K) (M_T : ℝ)
    (hT_bound : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 k, f j -
      ((∑ r ∈ Finset.range P, ∑ j ∈ Finset.Icc 1 r, f j) / (P : ℂ)))‖ ≤ M_T)
    (z : ℂ) (hz : 0 < z.re)
    (Lval : ℂ) (hhasL : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z) Lval) :
    let S := fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, f j
    let c_f := (∑ r ∈ Finset.range P, S r) / (P : ℂ)
    let T := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (S k - c_f)
    (∑ n ∈ Finset.Icc 1 (P * K), f n / (n : ℂ) ^ z) + c_f / ((P * K + 1 : ℕ) : ℂ) ^ z +
      ∑' n : ℕ, T (n + P * K + 1) *
        (((n + P * K + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + P * K + 2 : ℕ) : ℂ) ^ (-z)) +
          (((n + P * K + 3 : ℕ) : ℂ) ^ (-z))) = Lval := by
  intro S c_f T
  obtain ⟨hS_mul, hT_mul⟩ := abel2_period_S hP f hf_per hf_zero
  let M₁ : ℕ := P * K
  have htend_dir : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (P * N + 1), if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z)
      Filter.atTop (nhds Lval) := by
    have hsub : Filter.Tendsto (fun N : ℕ => P * N + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by nlinarith⟩
    exact hhasL.tendsto_sum_nat.comp hsub
  have hMT : 0 ≤ M_T := (norm_nonneg _).trans (hT_bound 0)
  have hsum_tail := (abel2_tail_bound M₁ (Nat.mul_pos hP hK) T M_T hMT hT_bound z hz).1
  have htend_tail : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (P * N - M₁), T (n + M₁ + 1) *
        (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
          (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z))))
      Filter.atTop (nhds (∑' n : ℕ, T (n + M₁ + 1) *
        (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
          (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z))))) := by
    have hsub : Filter.Tendsto (fun N : ℕ => P * N - M₁) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + K, fun N hN => by
        have h1 : P * N ≥ P * (b + K) := Nat.mul_le_mul_left P hN
        rw [Nat.mul_add] at h1
        have h2 : P * b ≥ b := Nat.le_mul_of_pos_left b hP
        omega⟩
    exact hsum_tail.hasSum.tendsto_sum_nat.comp hsub
  have htend_g : Filter.Tendsto (fun N : ℕ => c_f * ((P * N + 1 : ℕ) : ℂ) ^ (-z)) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun N : ℕ => ((P * N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by nlinarith⟩)
    have hnorm : Filter.Tendsto (fun N : ℕ => ‖c_f * ((P * N + 1 : ℕ) : ℂ) ^ (-z)‖) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ‖c_f‖ * ((P * N + 1 : ℕ) : ℝ) ^ (-z.re)) Filter.atTop
          (nhds (‖c_f‖ * 0)) :=
        tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hz).comp hsub)
      have heq_norm : (fun N : ℕ => ‖c_f * ((P * N + 1 : ℕ) : ℂ) ^ (-z)‖) =
          (fun N : ℕ => ‖c_f‖ * ((P * N + 1 : ℕ) : ℝ) ^ (-z.re)) := by
        funext N
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos (P * N)), Complex.neg_re]
      rw [heq_norm]
      simpa using h0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have htend_F : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (P * N + 1), if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z)
      Filter.atTop (nhds ((∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z +
        ∑' n : ℕ, T (n + M₁ + 1) *
          (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
            (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z))))) := by
    have hev : ∀ᶠ N in Filter.atTop,
        (∑ n ∈ Finset.range (P * N + 1), if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z) =
          (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z -
            c_f * ((P * N + 1 : ℕ) : ℂ) ^ (-z) +
            ∑ n ∈ Finset.range (P * N - M₁), T (n + M₁ + 1) *
              (((n + M₁ + 1 : ℕ) : ℂ) ^ (-z) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-z)) +
                (((n + M₁ + 3 : ℕ) : ℂ) ^ (-z))) :=
      Filter.eventually_atTop.mpr ⟨K, fun N hKN => abel2_part_id hKN f hS_mul hT_mul z⟩
    rw [Filter.tendsto_congr' hev]
    have hlim := (((tendsto_const_nhds (x := (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ z) +
      c_f / ((M₁ + 1 : ℕ) : ℂ) ^ z)).sub htend_g).add htend_tail)
    simpa [sub_zero, add_assoc] using hlim
  exact tendsto_nhds_unique htend_F htend_dir

lemma periodic_abel2_bound
    {P : ℕ} (hP : 0 < P) (f : ℕ → ℂ)
    (hf_per : ∀ n : ℕ, 1 ≤ n → f (n + P) = f n)
    (hf_zero : ∑ r ∈ Finset.Icc 1 P, f r = 0)
    (L : ℂ → ℂ) {U : Set ℂ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_re : ∀ z ∈ U, 0 < z.re)
    (hL_diff : DifferentiableOn ℂ L U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hz₀_re : 1 < z₀.re)
    (hL_tsum : ∀ z ∈ U, 1 < z.re →
      HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else f n / (n : ℂ) ^ z) (L z))
    (K : ℕ) (hK : 1 ≤ K) (M_T : ℝ) (hMT : 0 ≤ M_T)
    (hT_bound : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 k, f j -
      ((∑ r ∈ Finset.range P, ∑ j ∈ Finset.Icc 1 r, f j) / (P : ℂ)))‖ ≤ M_T) :
    ∀ z ∈ U,
      ‖L z - ((∑ n ∈ Finset.Icc 1 (P * K), f n / (n : ℂ) ^ z) +
        ((∑ r ∈ Finset.range P, ∑ j ∈ Finset.Icc 1 r, f j) / (P : ℂ)) / ((P * K + 1 : ℕ) : ℂ) ^ z)‖ ≤
        M_T * ‖z * (z + 1)‖ / (z.re + 1) * ((P * K + 1 : ℕ) : ℝ) ^ (-z.re - 1) := by
  let S : ℕ → ℂ := fun n => ∑ j ∈ Finset.Icc 1 n, f j
  let c_f : ℂ := (∑ r ∈ Finset.range P, S r) / (P : ℂ)
  let T : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, (S k - c_f)
  let M₁ : ℕ := P * K
  have hM₁ : 1 ≤ M₁ := Nat.mul_pos hP hK
  let F : ℂ → ℂ := fun w =>
    (∑ n ∈ Finset.Icc 1 M₁, f n / (n : ℂ) ^ w) + c_f / ((M₁ + 1 : ℕ) : ℂ) ^ w +
      ∑' n : ℕ, T (n + M₁ + 1) *
        (((n + M₁ + 1 : ℕ) : ℂ) ^ (-w) - 2 * (((n + M₁ + 2 : ℕ) : ℂ) ^ (-w)) +
          (((n + M₁ + 3 : ℕ) : ℂ) ^ (-w)))
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} :=
    abel2_F_diff M₁ hM₁ f T c_f M_T hMT hT_bound
  have hF_analytic : AnalyticOnNhd ℂ F U :=
    (hF_diff.mono fun z hz => hU_re z hz).analyticOnNhd hU_open
  have hL_analytic : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hev_eq : F =ᶠ[nhds z₀] L := by
    let W : Set ℂ := U ∩ {z : ℂ | 1 < z.re}
    have hW_open : IsOpen W := hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact Filter.eventually_of_mem (hW_open.mem_nhds ⟨hz₀, hz₀_re⟩) fun z hz =>
      abel2_F_eq_tsum hP f hf_per hf_zero K hK M_T hT_bound z (hU_re z hz.1) (L z)
        (hL_tsum z hz.1 hz.2)
  have hEqOn : Set.EqOn F L U :=
    hF_analytic.eqOn_of_preconnected_of_eventuallyEq hL_analytic hU_conv.isPreconnected hz₀ hev_eq
  intro z hzU
  have hzpos : 0 < z.re := hU_re z hzU
  rw [← hEqOn hzU]
  dsimp only [F]
  rw [add_sub_cancel_left]
  exact (abel2_tail_bound M₁ hM₁ T M_T hMT hT_bound z hzpos).2

end PeriodicAbel2

section DirichletMod13

noncomputable def ω12 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I

lemma ω12_sq : ω12 ^ 2 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold ω12
  ring_nf
  rw [Complex.I_sq]
  push_cast
  linear_combination (1 / 4 : ℂ) * hsq3

lemma ω12_cube : ω12 ^ 3 = Complex.I := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : ω12 ^ 3 = ω12 ^ 2 * ω12 := by ring
  rw [h1, ω12_sq]
  unfold ω12
  ring_nf
  rw [Complex.I_sq]
  push_cast
  linear_combination (1 / 4 * Complex.I) * hsq3

lemma ω12_pow6 : ω12 ^ 6 = -1 := by
  calc ω12 ^ 6 = (ω12 ^ 3) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [ω12_cube]
    _ = -1 := Complex.I_sq

lemma ω12_pow12 : ω12 ^ 12 = 1 := by
  calc ω12 ^ 12 = (ω12 ^ 6) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [ω12_pow6]
    _ = 1 := by norm_num

lemma star_ω12 : star ω12 = ω12 ^ 11 := by
  have h1 : ω12 * ω12 ^ 11 = 1 := by rw [← pow_succ', ω12_pow12]
  have h2 : ω12 * star ω12 = 1 := by
    apply Complex.ext
    · simp [ω12, Complex.mul_re]
      rw [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3) ^ 2 / 4 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    · simp [ω12, Complex.mul_im]; ring
  exact mul_left_cancel₀ (show ω12 ≠ 0 by intro h; rw [h] at h1; simp at h1) (h2.trans h1.symm)

lemma prod_ω12_eq (z : ℂ) :
    (∏ k ∈ Finset.range 12, (z - ω12 ^ k)) = z ^ 12 - 1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hprod : (∏ k ∈ Finset.range 12, (z - ω12 ^ k)) =
      (z - 1) * (z - ω12) * (z - ω12 ^ 2) * (z - ω12 ^ 3) * (z - ω12 ^ 4) *
      (z - ω12 ^ 5) * (z - ω12 ^ 6) * (z - ω12 ^ 7) * (z - ω12 ^ 8) *
      (z - ω12 ^ 9) * (z - ω12 ^ 10) * (z - ω12 ^ 11) := by
    norm_num [Finset.prod_range_succ]
  have h2 : ω12 ^ 2 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := ω12_sq
  have h3 : ω12 ^ 3 = Complex.I := ω12_cube
  have h4 : ω12 ^ 4 = -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3]; unfold ω12; ring_nf; rw [Complex.I_sq]; ring
  have h5 : ω12 ^ 5 = -((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h3, h2]; ring_nf; rw [Complex.I_sq]; ring
  have h6 : ω12 ^ 6 = -1 := ω12_pow6
  have h7 : ω12 ^ 7 = -((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, pow_succ, h6]; unfold ω12; ring
  have h8 : ω12 ^ 8 = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, h6, h2]; ring
  have h9 : ω12 ^ 9 = -Complex.I := by rw [show (9 : ℕ) = 6 + 3 by rfl, pow_add, h6, h3]; ring
  have h10 : ω12 ^ 10 = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (10 : ℕ) = 6 + 4 by rfl, pow_add, h6, h4]; ring
  have h11 : ω12 ^ 11 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    rw [show (11 : ℕ) = 6 + 5 by rfl, pow_add, h6, h5]; ring
  rw [hprod, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hp1 : (z - ω12) * (z - (((Real.sqrt 3 / 2 : ℝ) : ℂ) - 1 / 2 * Complex.I)) =
      z ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) * z + 1 := by
    unfold ω12; ring_nf; rw [Complex.I_sq]; push_cast; linear_combination (1 / 4 : ℂ) * hsq3
  have hp5 : (z - (-((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 2 * Complex.I)) *
      (z - (-((Real.sqrt 3 / 2 : ℝ) : ℂ) - 1 / 2 * Complex.I)) =
      z ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) * z + 1 := by
    ring_nf; rw [Complex.I_sq]; push_cast; linear_combination (1 / 4 : ℂ) * hsq3
  have hp2 : (z - (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
      (z - (1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) = z ^ 2 - z + 1 := by
    ring_nf; rw [Complex.I_sq]; push_cast; linear_combination (1 / 4 : ℂ) * hsq3
  have hp4 : (z - (-(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
      (z - (-(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) = z ^ 2 + z + 1 := by
    ring_nf; rw [Complex.I_sq]; push_cast; linear_combination (1 / 4 : ℂ) * hsq3
  have hp3 : (z - Complex.I) * (z - -Complex.I) = z ^ 2 + 1 := by
    ring_nf; rw [Complex.I_sq]; ring
  have heq_rhs : (z - 1) * (z - ω12) * (z - (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
      (z - Complex.I) * (z - (-(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
      (z - (-((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 2 * Complex.I)) * (z - -1) *
      (z - (-((Real.sqrt 3 / 2 : ℝ) : ℂ) - 1 / 2 * Complex.I)) *
      (z - (-(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) * (z - -Complex.I) *
      (z - (1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
      (z - (((Real.sqrt 3 / 2 : ℝ) : ℂ) - 1 / 2 * Complex.I)) =
      ((z - 1) * (z + 1)) *
      ((z - Complex.I) * (z - -Complex.I)) *
      ((z - (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
        (z - (1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I))) *
      ((z - (-(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
        (z - (-(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I))) *
      ((z - ω12) * (z - (((Real.sqrt 3 / 2 : ℝ) : ℂ) - 1 / 2 * Complex.I))) *
      ((z - (-((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 2 * Complex.I)) *
        (z - (-((Real.sqrt 3 / 2 : ℝ) : ℂ) - 1 / 2 * Complex.I))) := by ring
  rw [heq_rhs, hp3, hp2, hp4, hp1, hp5]
  have hid : ((z - 1) * (z + 1)) * (z ^ 2 + 1) * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) *
      (z ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) * z + 1) * (z ^ 2 + ((Real.sqrt 3 : ℝ) : ℂ) * z + 1) =
      ((z - 1) * (z + 1)) * (z ^ 2 + 1) * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) *
      ((z ^ 2 + 1) ^ 2 - ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * z ^ 2) := by ring
  rw [hid, hsq3]
  ring

lemma mod13_units_gen :
    ∀ u : (ZMod 13)ˣ, ∃ j : Fin 12, u = (ZMod.unitOfCoprime 2 (by decide) : (ZMod 13)ˣ) ^ (j : ℕ) := by
  decide

lemma isPrimitive_mod13_iff (χ : DirichletCharacter ℂ 13) :
    χ.IsPrimitive ↔ χ ≠ 1 := by
  have hdvd : χ.conductor ∣ 13 := χ.conductor_dvd_level
  have h13 : Nat.Prime 13 := by norm_num
  constructor
  · intro hp h1
    subst h1
    have hc1 : (1 : DirichletCharacter ℂ 13).conductor = 1 :=
      (1 : DirichletCharacter ℂ 13).eq_one_iff_conductor_eq_one.mp rfl
    rw [DirichletCharacter.isPrimitive_def] at hp
    omega
  · intro hne
    rcases h13.eq_one_or_self_of_dvd _ hdvd with h1 | h13'
    · exact False.elim (hne (χ.eq_one_iff_conductor_eq_one.mpr h1))
    · rwa [DirichletCharacter.isPrimitive_def]

lemma mod13_eval2_pow12 (χ : DirichletCharacter ℂ 13) :
    (χ (2 : ZMod 13)) ^ 12 = 1 := by
  have h12 : (2 : ZMod 13) ^ 12 = 1 := by decide
  rw [← map_pow, h12, map_one]

lemma mod13_LFunction_abel2 (χ : DirichletCharacter ℂ 13) (hχ : χ ≠ 1) (M_T : ℝ) (hMT : 0 ≤ M_T)
    (hT_bound : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 k, χ (j : ZMod 13) -
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc 1 r, χ (j : ZMod 13)) / (13 : ℂ)))‖ ≤ M_T)
    (hχ_sum : ∑ r ∈ Finset.Icc (1 : ℕ) 13, χ (r : ZMod 13) = 0)
    (z : ℂ) (hz : 0 < z.re) :
    ‖χ.LFunction z - ((∑ n ∈ Finset.Icc (1 : ℕ) 13, χ (n : ZMod 13) / (n : ℂ) ^ z) +
      ((∑ r ∈ Finset.range 13, ∑ j ∈ Finset.Icc 1 r, χ (j : ZMod 13)) / (13 : ℂ)) / (14 : ℂ) ^ z)‖ ≤
      M_T * ‖z * (z + 1)‖ / (z.re + 1) * (14 : ℝ) ^ (-z.re - 1) := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have hL_diff : DifferentiableOn ℂ χ.LFunction {w : ℂ | 0 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hL_tsum : ∀ w ∈ {w : ℂ | 0 < w.re}, 1 < w.re →
      HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else χ (n : ZMod 13) / (n : ℂ) ^ w) (χ.LFunction w) := by
    intro w _ hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw]
    have hhas := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hw).LSeriesHasSum
    refine hhas.congr_fun fun n => ?_
    simp [LSeries.term]
  have h := periodic_abel2_bound (by norm_num : 0 < 13) (fun n => χ (n : ZMod 13))
    (fun n _ => by rw [Nat.cast_add, show ((13 : ℕ) : ZMod 13) = 0 by decide, add_zero]) hχ_sum χ.LFunction hU_open hU_conv
    (fun w hw => hw) hL_diff (show (2 : ℂ) ∈ {w : ℂ | 0 < w.re} by simp)
    (by simp) hL_tsum 1 le_rfl M_T hMT hT_bound z hz
  convert h using 2

lemma ω12_pow_mod (m : ℕ) : ω12 ^ m = ω12 ^ (m % 12) := by
  conv_lhs => rw [← Nat.div_add_mod m 12]
  rw [pow_add, pow_mul, ω12_pow12, one_pow, one_mul]

lemma ω12_pow_eq_one_iff {j : ℕ} (hj : j < 12) : ω12 ^ j = 1 ↔ j = 0 := by
  constructor
  · intro h
    have h2 : ω12 ^ 2 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := ω12_sq
    have h3 : ω12 ^ 3 = Complex.I := ω12_cube
    have h4 : ω12 ^ 4 = -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3]; unfold ω12; ring_nf; rw [Complex.I_sq]; ring
    have h5 : ω12 ^ 5 = -((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
      rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h3, h2]; ring_nf; rw [Complex.I_sq]; ring
    have h6 : ω12 ^ 6 = -1 := ω12_pow6
    have h7 : ω12 ^ 7 = -((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
      rw [show (7 : ℕ) = 6 + 1 by rfl, pow_succ, h6]; unfold ω12; ring
    have h8 : ω12 ^ 8 = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, h6, h2]; ring
    have h9 : ω12 ^ 9 = -Complex.I := by rw [show (9 : ℕ) = 6 + 3 by rfl, pow_add, h6, h3]; ring
    have h10 : ω12 ^ 10 = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [show (10 : ℕ) = 6 + 4 by rfl, pow_add, h6, h4]; ring
    have h11 : ω12 ^ 11 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
      rw [show (11 : ℕ) = 6 + 5 by rfl, pow_add, h6, h5]; ring
    have hsq3_pos : 0 < Real.sqrt 3 / 2 := by positivity
    interval_cases j
    · rfl
    · have him := congrArg Complex.im h; simp [ω12] at him
    · have him := congrArg Complex.im h; rw [h2] at him; simp at him
    · have him := congrArg Complex.im h; rw [h3] at him; simp at him
    · have him := congrArg Complex.im h; rw [h4] at him; simp at him
    · have him := congrArg Complex.im h; rw [h5] at him; simp at him
    · have hre := congrArg Complex.re h; rw [h6] at hre; norm_num at hre
    · have him := congrArg Complex.im h; rw [h7] at him; simp at him
    · have him := congrArg Complex.im h; rw [h8] at him; simp at him
    · have him := congrArg Complex.im h; rw [h9] at him; simp at him
    · have him := congrArg Complex.im h; rw [h10] at him; simp at him
    · have him := congrArg Complex.im h; rw [h11] at him; simp at him
  · intro h; subst h; simp

def dlog13 : ℕ → ℕ
  | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
  | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | 12 => 6 | _ => 0

lemma dlog13_pow2_fin :
    ∀ a : Fin 13, a.1 ≠ 0 → (2 ^ dlog13 a.1) % 13 = a.1 := by
  decide

lemma dlog13_pow2 (x : ZMod 13) (hx : x ≠ 0) :
    (2 : ZMod 13) ^ (dlog13 x.val) = x := by
  have hx0 : x.val ≠ 0 := fun h => hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
  have hlt : x.val < 13 := x.val_lt
  have h := dlog13_pow2_fin ⟨x.val, hlt⟩ hx0
  calc (2 : ZMod 13) ^ dlog13 x.val
      = (((2 ^ dlog13 x.val : ℕ) : ZMod 13)) := by norm_cast
    _ = (((2 ^ dlog13 x.val % 13 : ℕ) : ZMod 13)) := by rw [ZMod.natCast_mod]
    _ = (x.val : ZMod 13) := by rw [h]
    _ = x := ZMod.natCast_zmod_val x

lemma dlog13_mul_fin :
    ∀ a b : Fin 13, a.1 ≠ 0 → b.1 ≠ 0 →
      (dlog13 a.1 + dlog13 b.1) % 12 = dlog13 ((a.1 * b.1) % 13) := by
  decide

lemma dlog13_mul (x y : ZMod 13) (hx : x ≠ 0) (hy : y ≠ 0) :
    (dlog13 x.val + dlog13 y.val) % 12 = dlog13 (x * y).val := by
  have hx0 : x.val ≠ 0 := fun h => hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
  have hy0 : y.val ≠ 0 := fun h => hy (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero])
  have h := dlog13_mul_fin ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ hx0 hy0
  rw [ZMod.val_mul]
  exact h

noncomputable def χ13 (k : Fin 12) : DirichletCharacter ℂ 13 where
  toFun x := if x = 0 then 0 else ω12 ^ (k.1 * dlog13 x.val)
  map_one' := by
    have h10 : (1 : ZMod 13) ≠ 0 := by decide
    have hval : (1 : ZMod 13).val = 1 := by decide
    simp [h10, hval, dlog13]
  map_mul' x y := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceIte, ← pow_add, ← mul_add]
        rw [ω12_pow_mod (k.1 * (dlog13 x.val + dlog13 y.val)),
          ω12_pow_mod (k.1 * dlog13 (x * y).val)]
        have hdm := dlog13_mul x y hx hy
        rw [Nat.mul_mod k.1 (dlog13 x.val + dlog13 y.val) 12, hdm]
        congr 1
        exact (Nat.mod_mul_mod k.1 (dlog13 (x * y).val) 12).symm
  map_nonunit' x hx := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have hx0 : x = 0 := not_not.mp fun hne => hx (isUnit_iff_ne_zero.mpr hne)
    simp [hx0]

lemma χ13_apply_ne_zero (k : Fin 12) {x : ZMod 13} (hx : x ≠ 0) :
    χ13 k x = ω12 ^ (k.1 * dlog13 x.val) := by
  simp [χ13, hx]

lemma χ13_eval_two (k : Fin 12) : χ13 k (2 : ZMod 13) = ω12 ^ k.1 := by
  have h2 : (2 : ZMod 13) ≠ 0 := by decide
  rw [χ13_apply_ne_zero k h2]
  have hval : (2 : ZMod 13).val = 2 := by decide
  simp [hval, dlog13]

lemma χ13_zero_eq_one : χ13 0 = 1 := by
  ext x
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hx : (x : ZMod 13) ≠ 0 := x.isUnit.ne_zero
  simp [χ13, hx]

lemma χ13_inj : Function.Injective χ13 := by
  intro k₁ k₂ h
  have h2 : ω12 ^ k₁.1 = ω12 ^ k₂.1 := by
    rw [← χ13_eval_two k₁, ← χ13_eval_two k₂, h]
  have hne : ω12 ≠ 0 := fun h0 => by
    have h1 := ω12_pow12
    rw [h0, zero_pow (by norm_num)] at h1
    norm_num at h1
  rcases le_total k₁.1 k₂.1 with hle | hle
  · have hm : ω12 ^ (k₂.1 - k₁.1) * ω12 ^ k₁.1 = 1 * ω12 ^ k₁.1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, one_mul, h2]
    have h1 := mul_right_cancel₀ (pow_ne_zero k₁.1 hne) hm
    have h0 := (ω12_pow_eq_one_iff (by omega : k₂.1 - k₁.1 < 12)).mp h1
    ext; omega
  · have hm : ω12 ^ (k₁.1 - k₂.1) * ω12 ^ k₂.1 = 1 * ω12 ^ k₂.1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, one_mul, ← h2]
    have h1 := mul_right_cancel₀ (pow_ne_zero k₂.1 hne) hm
    have h0 := (ω12_pow_eq_one_iff (by omega : k₁.1 - k₂.1 < 12)).mp h1
    ext; omega

lemma χ13_surj : Function.Surjective χ13 := by
  intro χ
  have h12 : (χ (2 : ZMod 13)) ^ 12 - 1 = 0 := sub_eq_zero.mpr (mod13_eval2_pow12 χ)
  rw [← prod_ω12_eq, Finset.prod_eq_zero_iff] at h12
  rcases h12 with ⟨k, hk_mem, hk_eq⟩
  have hk_lt : k < 12 := Finset.mem_range.mp hk_mem
  have hk_eval : χ (2 : ZMod 13) = ω12 ^ k := sub_eq_zero.mp hk_eq
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  ext x
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hx : (x : ZMod 13) ≠ 0 := x.isUnit.ne_zero
  rw [χ13_apply_ne_zero ⟨k, hk_lt⟩ hx]
  have h2 : (2 : ZMod 13) ^ dlog13 (x : ZMod 13).val = (x : ZMod 13) := dlog13_pow2 (x : ZMod 13) hx
  calc ω12 ^ (k * dlog13 (x : ZMod 13).val)
      = (ω12 ^ k) ^ dlog13 (x : ZMod 13).val := by rw [pow_mul]
    _ = (χ (2 : ZMod 13)) ^ dlog13 (x : ZMod 13).val := by rw [hk_eval]
    _ = χ ((2 : ZMod 13) ^ dlog13 (x : ZMod 13).val) := (map_pow χ _ _).symm
    _ = χ (x : ZMod 13) := by rw [h2]

lemma χ13_isPrimitive_iff (k : Fin 12) : (χ13 k).IsPrimitive ↔ k ≠ 0 := by
  rw [isPrimitive_mod13_iff, ← χ13_zero_eq_one, χ13_inj.ne_iff]

lemma star_χ13 (k : Fin 12) :
    star (χ13 k) = χ13 ⟨(12 - k.1) % 12, Nat.mod_lt _ (by norm_num)⟩ := by
  ext x
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hx : (x : ZMod 13) ≠ 0 := x.isUnit.ne_zero
  have hs : (star (χ13 k)) (x : ZMod 13) = star (χ13 k (x : ZMod 13)) := rfl
  rw [hs, χ13_apply_ne_zero k hx, χ13_apply_ne_zero _ hx,
    star_pow, star_ω12, ← pow_mul, ω12_pow_mod, ω12_pow_mod ((12 - k.1) % 12 * dlog13 (x : ZMod 13).val)]
  have hmod : (11 * (k.1 * dlog13 (x : ZMod 13).val)) % 12 =
      ((12 - k.1) % 12 * dlog13 (x : ZMod 13).val) % 12 := by
    have hkmod : (11 * k.1) % 12 = (12 - k.1) % 12 := by
      have hfin : ∀ a : Fin 12, (11 * a.1) % 12 = (12 - a.1) % 12 := by decide
      exact hfin k
    calc (11 * (k.1 * dlog13 (x : ZMod 13).val)) % 12
        = ((11 * k.1) * dlog13 (x : ZMod 13).val) % 12 := by ring_nf
      _ = ((11 * k.1) % 12 * (dlog13 (x : ZMod 13).val % 12)) % 12 := Nat.mul_mod _ _ _
      _ = (((12 - k.1) % 12) % 12 * (dlog13 (x : ZMod 13).val % 12)) % 12 := by rw [hkmod, Nat.mod_mod]
      _ = ((12 - k.1) % 12 * dlog13 (x : ZMod 13).val) % 12 := (Nat.mul_mod _ _ _).symm
  rw [hmod]

lemma χ13_neg_one (k : Fin 12) : χ13 k (-1 : ZMod 13) = (-1 : ℂ) ^ k.1 := by
  have h1 : (-1 : ZMod 13) ≠ 0 := by decide
  rw [χ13_apply_ne_zero k h1]
  have hv : ((-1 : ZMod 13)).val = 12 := by decide
  rw [hv]
  simp only [dlog13]
  rw [mul_comm k.1 6, pow_mul, ω12_pow6]

lemma χ13_ortho_sum (k : Fin 12) (hk : k ≠ 0) :
    ∑ r ∈ Finset.Icc (1 : ℕ) 13, χ13 k (r : ZMod 13) = 0 := by
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 13)]
  have h13_zero : ((12 + 1 : ℕ) : ZMod 13) = 0 := by decide
  rw [h13_zero]
  have hzero : χ13 k 0 = 0 := by simp [χ13]
  rw [hzero, add_zero]
  let S : ℂ := ∑ r ∈ Finset.Icc (1 : ℕ) 12, χ13 k (r : ZMod 13)
  have hmul : χ13 k (2 : ZMod 13) * S = S := by
    rw [Finset.mul_sum]
    have hmem : ∀ r ∈ Finset.Icc 1 12, (2 * r) % 13 ∈ Finset.Icc 1 12 := by decide
    have hinj : ∀ r₁ ∈ Finset.Icc 1 12, ∀ r₂ ∈ Finset.Icc 1 12, (2 * r₁) % 13 = (2 * r₂) % 13 → r₁ = r₂ := by decide
    have hsurj : ∀ b ∈ Finset.Icc 1 12, ∃ a, ∃ (_ : a ∈ Finset.Icc 1 12), (2 * a) % 13 = b := by decide
    dsimp only [S]
    refine Finset.sum_bij (fun r _ => (2 * r) % 13) hmem hinj hsurj fun r _ => ?_
    rw [← map_mul, show ((2 : ZMod 13) * (r : ZMod 13)) = (((2 * r % 13 : ℕ) : ZMod 13)) by
      rw [← Nat.cast_two, ← Nat.cast_mul, ZMod.natCast_mod]]
  have hne1 : χ13 k (2 : ZMod 13) ≠ 1 := by
    rw [χ13_eval_two, ne_eq, ω12_pow_eq_one_iff k.2]
    exact Fin.val_ne_zero_iff.mpr hk
  have hz : (χ13 k (2 : ZMod 13) - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne1)

lemma prim13_card
    [DecidablePred (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)).card = 11 := by
  have h13 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)) =
      ((Finset.univ : Finset (Fin 12)).filter (fun k => k ≠ 0)).image χ13 := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hprim
      rcases χ13_surj χ with ⟨k, rfl⟩
      exact ⟨k, (χ13_isPrimitive_iff k).mp hprim, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact (χ13_isPrimitive_iff k).mpr hk
  rw [h13, Finset.card_image_of_injective _ χ13_inj]
  decide

lemma Me13_val (e : ℕ) (he : e = 0 ∨ e = 1)
    [DecidablePred (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)]
    [DecidablePred (fun χ : DirichletCharacter ℂ 13 => χ (-1 : ZMod 13) = (-1 : ℂ) ^ e)] :
    ((Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)).filter
      (fun χ => χ (-1 : ZMod 13) = (-1 : ℂ) ^ e)).card = if e = 0 then 5 else 6 := by
  have h13 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)).filter
      (fun χ => χ (-1 : ZMod 13) = (-1 : ℂ) ^ e) =
      ((Finset.univ : Finset (Fin 12)).filter (fun k => k ≠ 0 ∧ k.1 % 2 = e)).image χ13 := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hprim, hneg⟩
      rcases χ13_surj χ with ⟨k, rfl⟩
      refine ⟨k, ⟨(χ13_isPrimitive_iff k).mp hprim, ?_⟩, rfl⟩
      rw [χ13_neg_one] at hneg
      have hpow : (-1 : ℂ) ^ k.1 = (-1 : ℂ) ^ e := hneg
      have hparity : k.1 % 2 = e % 2 := by
        rcases Nat.mod_two_eq_zero_or_one k.1 with hk0 | hk1 <;>
          rcases Nat.mod_two_eq_zero_or_one e with he0 | he1
        · rw [hk0, he0]
        · exfalso
          rw [show k.1 = 2 * (k.1 / 2) by omega, show e = 2 * (e / 2) + 1 by omega,
            pow_mul, pow_add, pow_mul] at hpow
          norm_num at hpow
        · exfalso
          rw [show k.1 = 2 * (k.1 / 2) + 1 by omega, show e = 2 * (e / 2) by omega,
            pow_add, pow_mul, pow_mul] at hpow
          norm_num at hpow
        · rw [hk1, he1]
      rcases he with rfl | rfl <;> omega
    · rintro ⟨k, ⟨hk, hmod⟩, rfl⟩
      refine ⟨(χ13_isPrimitive_iff k).mpr hk, ?_⟩
      rw [χ13_neg_one, ← Nat.div_add_mod k.1 2, hmod, pow_add, pow_mul]
      rcases he with rfl | rfl <;> simp
  rw [h13, Finset.card_image_of_injective _ χ13_inj]
  rcases he with rfl | rfl
  · decide
  · decide

lemma sum_prim13_eq
    [DecidablePred (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)]
    (F : DirichletCharacter ℂ 13 → ℂ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive), F χ =
      ∑ k ∈ (Finset.univ : Finset (Fin 12)).filter (fun k => k ≠ 0), F (χ13 k) := by
  have h13 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ 13 => χ.IsPrimitive)) =
      ((Finset.univ : Finset (Fin 12)).filter (fun k => k ≠ 0)).image χ13 := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hprim
      rcases χ13_surj χ with ⟨k, rfl⟩
      exact ⟨k, (χ13_isPrimitive_iff k).mp hprim, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact (χ13_isPrimitive_iff k).mpr hk
  rw [h13, Finset.sum_image]
  intro a _ b _ hab
  exact χ13_inj hab

end DirichletMod13

end Conjectures.Goldbach.AlpogeQ13
