import Mathlib

theorem Conjectures.Goldbach.Ms01SatakeDivisorEnvelopeAndSatoTateCmMeans : (letI := Classical.propDecidable;
(∀ (lam alpha beta : ℕ → ℂ) (theta : ℝ),
  0 ≤ theta →
  lam 1 = 1 →
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → lam (m * n) = lam m * lam n) →
  (∀ p : ℕ, p.Prime → ‖alpha p‖ ≤ (p : ℝ) ^ theta ∧ ‖beta p‖ ≤ (p : ℝ) ^ theta) →
  (∀ p r : ℕ, p.Prime → 1 ≤ r →
    lam (p ^ r) = (Finset.Icc 0 r).sum (fun j => (alpha p) ^ j * (beta p) ^ (r - j))) →
  ∀ n : ℕ, 1 ≤ n → ‖lam n‖ ≤ ((Nat.divisors n).card : ℝ) * (n : ℝ) ^ theta) ∧
(intervalIntegral (fun u : ℝ => |2 * Real.cos u| * ((2 / Real.pi) * (Real.sin u) ^ 2))
    0 Real.pi MeasureTheory.volume = 8 / (3 * Real.pi)) ∧
((1 / 2 : ℝ) * ((1 / (2 * Real.pi)) *
    intervalIntegral (fun u : ℝ => ‖(1 : ℂ) + Complex.exp ((u : ℂ) * Complex.I)‖)
      (-Real.pi) Real.pi MeasureTheory.volume) = 2 / Real.pi)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam alpha beta theta hθ h1 hmul hab hpow n
    have hd : ∀ m : ℕ, ((Nat.divisors m).card : ℝ) = (ArithmeticFunction.sigma 0 m : ℝ) := by
      intro m; rw [ArithmeticFunction.sigma_zero_apply]
    induction n using Nat.recOnPrimeCoprime with
    | zero => intro h; omega
    | prime_pow p r hp =>
      intro _
      rw [hd, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr; simp [h1]
      · rw [hpow p r hp hr]
        obtain ⟨ha, hb⟩ := hab p hp
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have hq0 : (0 : ℝ) ≤ (p : ℝ) ^ theta := Real.rpow_nonneg hp0 _
        calc ‖(Finset.Icc 0 r).sum (fun j => (alpha p) ^ j * (beta p) ^ (r - j))‖
            ≤ (Finset.Icc 0 r).sum (fun j => ‖(alpha p) ^ j * (beta p) ^ (r - j)‖) := norm_sum_le _ _
          _ ≤ (Finset.Icc 0 r).sum (fun j => ((p : ℝ) ^ theta) ^ r) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖alpha p‖ ^ j * ‖beta p‖ ^ (r - j) ≤ ((p : ℝ) ^ theta) ^ j * ((p : ℝ) ^ theta) ^ (r - j) := by
                  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha j)
                    (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
              _ = ((p : ℝ) ^ theta) ^ r := by rw [← pow_add, Nat.add_sub_cancel' hjr]
          _ = ((r + 1 : ℕ) : ℝ) * ((p ^ r : ℕ) : ℝ) ^ theta := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_pow, Real.rpow_pow_comm hp0]
            simp
    | coprime a b ha hb hab' iha ihb =>
      intro _
      rw [hmul a b (by omega) (by omega) hab', norm_mul, hd,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab', Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have ia := iha (by omega)
      have ib := ihb (by omega)
      rw [hd] at ia ib
      calc ‖lam a‖ * ‖lam b‖ ≤ ((ArithmeticFunction.sigma 0 a : ℕ) * (a : ℝ) ^ theta) *
          ((ArithmeticFunction.sigma 0 b : ℕ) * (b : ℝ) ^ theta) :=
            mul_le_mul ia ib (norm_nonneg _) (le_trans (norm_nonneg _) ia)
        _ = _ := by ring
  · have hcont : Continuous (fun u : ℝ => |2 * Real.cos u| * ((2 / Real.pi) * (Real.sin u) ^ 2)) := by
      fun_prop
    have hF : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (4 / (3 * Real.pi)) * Real.sin u ^ 3)
        (2 * Real.cos u * ((2 / Real.pi) * (Real.sin u) ^ 2)) u := by
      intro u
      have := ((Real.hasDerivAt_sin u).pow 3).const_mul (4 / (3 * Real.pi))
      convert this using 1
      field_simp
      ring
    have hpi := Real.pi_pos
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have e1 : intervalIntegral (fun u : ℝ => |2 * Real.cos u| * ((2 / Real.pi) * (Real.sin u) ^ 2))
        0 (Real.pi / 2) MeasureTheory.volume =
        intervalIntegral (fun u : ℝ => 2 * Real.cos u * ((2 / Real.pi) * (Real.sin u) ^ 2))
        0 (Real.pi / 2) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      simp only
      rw [abs_of_nonneg]
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
      linarith
    have e2 : intervalIntegral (fun u : ℝ => |2 * Real.cos u| * ((2 / Real.pi) * (Real.sin u) ^ 2))
        (Real.pi / 2) Real.pi MeasureTheory.volume =
        intervalIntegral (fun u : ℝ => -(2 * Real.cos u * ((2 / Real.pi) * (Real.sin u) ^ 2)))
        (Real.pi / 2) Real.pi MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      simp only
      rw [abs_of_nonpos]
      · ring
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])
      linarith
    have hint : ∀ a b : ℝ, IntervalIntegrable
        (fun u : ℝ => 2 * Real.cos u * ((2 / Real.pi) * (Real.sin u) ^ 2)) MeasureTheory.volume a b := by
      intro a b; apply Continuous.intervalIntegrable; fun_prop
    rw [e1, e2, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u) (hint _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u) (hint _ _)]
    simp only [Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi]
    field_simp
    ring
  · have hpi := Real.pi_pos
    have e : intervalIntegral (fun u : ℝ => ‖(1 : ℂ) + Complex.exp ((u : ℂ) * Complex.I)‖)
        (-Real.pi) Real.pi MeasureTheory.volume =
        intervalIntegral (fun u : ℝ => 2 * Real.cos (u / 2))
        (-Real.pi) Real.pi MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      simp only
      have hc : 0 ≤ Real.cos (u / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hc2 : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; ring_nf
      have hs := Real.sin_sq_add_cos_sq u
      rw [show (1 + Real.cos u) ^ 2 + (0 + Real.sin u) ^ 2 = (2 * Real.cos (u / 2)) ^ 2 by
        linear_combination hs + 2 * hc2]
      exact Real.sqrt_sq (by linarith)
    have hG : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 4 * Real.sin (u / 2)) (2 * Real.cos (u / 2)) u := by
      intro u
      have := ((Real.hasDerivAt_sin (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 4
      exact this.congr_deriv (by ring)
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG u)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    field_simp
    ring
