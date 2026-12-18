import Conjectures.Oeis.A237720Conjecture1.FejerWindow
import Conjectures.Oeis.A237720Conjecture2.Spare
-- Apache-2.0. Adapted from @zhilizeng6648, A237720 conjecture 1,
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b780d194de040c48d0eb17d5c4599cc9d4f57716
-- Strengthened to avoid any one prescribed prime, for conjecture 2.

namespace Fish237
open Complex MeasureTheory ArithmeticFunction Real

private lemma psi_le_11_10 (hRH : RiemannHypothesis) {y : ℝ} (hy : 73.2 ≤ y) :
    Chebyshev.psi y ≤ (11 / 10 : ℝ) * y := by
  have hy0 : 0 < y := by linarith
  have hψ : Chebyshev.psi y ≤ y + Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
    by_cases hsm : y ≤ 30000
    · have h := (abs_lt.mp (SchoenfeldRH.schoenfeld_small y hy hsm)).2
      linarith
    · have h := (abs_lt.mp (SchoenfeldRH.schoenfeld_large_of_RH hRH y (le_of_not_ge hsm))).2
      linarith
  have hlog : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) / Real.exp 1 := by
    have h1 := SchoenfeldRH.Large.log_le_two_sqrt_div_e (Real.sqrt_pos.mpr hy0)
    rw [Real.log_sqrt hy0.le] at h1
    have h2 : 2 * (2 * Real.sqrt (Real.sqrt y) / Real.exp 1) =
        4 * Real.sqrt (Real.sqrt y) / Real.exp 1 := by ring
    linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_sq : Real.log y ^ 2 ≤ (16 / (271 / 100 : ℝ) ^ 2) * Real.sqrt y := by
    have h2 : Real.log y ≤ (4 / (271 / 100 : ℝ)) * Real.sqrt (Real.sqrt y) := by
      have : 4 * Real.sqrt (Real.sqrt y) / Real.exp 1 ≤
          4 * Real.sqrt (Real.sqrt y) / (271 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) he
      linarith
    calc Real.log y ^ 2
        ≤ ((4 / (271 / 100 : ℝ)) * Real.sqrt (Real.sqrt y)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn h2 2
      _ = (16 / (271 / 100 : ℝ) ^ 2) * (Real.sqrt (Real.sqrt y) ^ 2) := by ring
      _ = (16 / (271 / 100 : ℝ) ^ 2) * Real.sqrt y := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have herr : Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) ≤ (1 / 10 : ℝ) * y := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : Real.sqrt y * Real.log y ^ 2 ≤ (16 / (271 / 100 : ℝ) ^ 2) * y := by
      calc Real.sqrt y * Real.log y ^ 2
          ≤ Real.sqrt y * ((16 / (271 / 100 : ℝ) ^ 2) * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg y)
        _ = (16 / (271 / 100 : ℝ) ^ 2) * (Real.sqrt y ^ 2) := by ring
        _ = (16 / (271 / 100 : ℝ) ^ 2) * y := by rw [Real.sq_sqrt hy0.le]
    nlinarith
  linarith

private lemma psi_le_11_10_add_80 (hRH : RiemannHypothesis) {y : ℝ} (hy : 0 ≤ y) :
    Chebyshev.psi y ≤ (11 / 10 : ℝ) * y + 80 := by
  by_cases h73 : 73.2 ≤ y
  · linarith [psi_le_11_10 hRH h73]
  · have hmono : Chebyshev.psi y ≤ Chebyshev.psi 73.2 := Chebyshev.psi_mono (le_of_not_ge h73)
    have hsm := (abs_lt.mp (SchoenfeldRH.schoenfeld_small 73.2 (by norm_num) (by norm_num))).2
    have hlog73 : Real.log (73.2 : ℝ) ≤ 43 / 10 := by
      have h1 : (73.2 : ℝ) ≤ Real.exp (43 / 10 : ℝ) := by
        have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (73.2 : ℝ) ^ (10 : ℕ) ≤ (Real.exp (43 / 10 : ℝ)) ^ (10 : ℕ) := by
          rw [← Real.exp_nat_mul]
          have h43 : ((10 : ℕ) : ℝ) * (43 / 10 : ℝ) = ((43 : ℕ) : ℝ) * 1 := by norm_num
          rw [h43, Real.exp_nat_mul]
          have hp : (2718 / 1000 : ℝ) ^ (43 : ℕ) ≤ Real.exp 1 ^ (43 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) he 43
          have hnum : (73.2 : ℝ) ^ (10 : ℕ) ≤ (2718 / 1000 : ℝ) ^ (43 : ℕ) := by norm_num
          exact hnum.trans hp
        exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h10
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    have hsq73 : Real.sqrt (73.2 : ℝ) ≤ 86 / 10 := by rw [Real.sqrt_le_iff]; norm_num
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hlog0 : 0 ≤ Real.log (73.2 : ℝ) := Real.log_nonneg (by norm_num)
    have herr : Real.sqrt (73.2 : ℝ) * Real.log (73.2 : ℝ) ^ 2 / (8 * Real.pi) ≤ 68 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hl2 : Real.log (73.2 : ℝ) ^ 2 ≤ (43 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 hlog73 2
      nlinarith [Real.sqrt_nonneg (73.2 : ℝ)]
    linarith

private lemma psi_le_six_mul {y : ℝ} (hy : 0 ≤ y) : Chebyshev.psi y ≤ 6 * y := by
  have h1 := Chebyshev.psi_le_const_mul_self hy
  have h4 : Real.log 4 + 4 ≤ 6 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  exact h1.trans (mul_le_mul_of_nonneg_right h4 hy)

private lemma psi_sub_theta_le_13000 (hRH : RiemannHypothesis) {b : ℝ} (hb : 13000 ≤ b) :
    Chebyshev.psi b - Chebyshev.theta b ≤ (17 / 10 : ℝ) * Real.sqrt b + 80 := by
  have hb0 : 0 < b := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi b
  rw [show b ^ (2 : ℝ)⁻¹ = Real.sqrt b by rw [Real.sqrt_eq_rpow]; norm_num] at hcp
  have hsq_ge : (73.2 : ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h1 : Chebyshev.psi (Real.sqrt b) ≤ (11 / 10 : ℝ) * Real.sqrt b := psi_le_11_10 hRH hsq_ge
  have h2 : Chebyshev.psi (b ^ (3 : ℝ)⁻¹) ≤ (11 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ + 80 :=
    psi_le_11_10_add_80 hRH (by positivity)
  have h3 : Chebyshev.psi (b ^ (5 : ℝ)⁻¹) ≤ 6 * b ^ (5 : ℝ)⁻¹ := psi_le_six_mul (by positivity)
  have hb6 : (48 / 10 : ℝ) ≤ b ^ (6 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hb0.le (by norm_num : (0 : ℝ) < 6)]
    norm_num; linarith
  have h3_le : b ^ (3 : ℝ)⁻¹ ≤ (10 / 48 : ℝ) * Real.sqrt b := by
    have : (48 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (48 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹
          ≤ b ^ (6 : ℝ)⁻¹ * b ^ (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb6 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  have hb10 : (17 : ℝ) ≤ b ^ (3 / 10 : ℝ) := by
    have hp : (17 : ℝ) ^ (10 : ℕ) ≤ b ^ (3 : ℕ) := by
      have : (13000 : ℝ) ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hb 3
      norm_num at this ⊢; linarith
    have h10 : ((17 : ℝ) ^ (10 : ℝ)) ^ (10 : ℝ)⁻¹ ≤ (b ^ (3 : ℝ)) ^ (10 : ℝ)⁻¹ := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hp
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hb0.le] at h10
    norm_num at h10
    exact h10
  have h5_le : b ^ (5 : ℝ)⁻¹ ≤ (1 / 17 : ℝ) * Real.sqrt b := by
    have : (17 : ℝ) * b ^ (5 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (17 : ℝ) * b ^ (5 : ℝ)⁻¹
          ≤ b ^ (3 / 10 : ℝ) * b ^ (5 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb10 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  linarith [Real.sqrt_nonneg b]

private lemma psi_sub_theta_le_60000 (hRH : RiemannHypothesis) {b : ℝ} (hb : 60000 ≤ b) :
    Chebyshev.psi b - Chebyshev.theta b ≤ (3 / 2 : ℝ) * Real.sqrt b + 80 := by
  have hb0 : 0 < b := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi b
  rw [show b ^ (2 : ℝ)⁻¹ = Real.sqrt b by rw [Real.sqrt_eq_rpow]; norm_num] at hcp
  have hsq_ge : (73.2 : ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h1 : Chebyshev.psi (Real.sqrt b) ≤ (11 / 10 : ℝ) * Real.sqrt b := psi_le_11_10 hRH hsq_ge
  have h2 : Chebyshev.psi (b ^ (3 : ℝ)⁻¹) ≤ (11 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ + 80 :=
    psi_le_11_10_add_80 hRH (by positivity)
  have h3 : Chebyshev.psi (b ^ (5 : ℝ)⁻¹) ≤ 6 * b ^ (5 : ℝ)⁻¹ := psi_le_six_mul (by positivity)
  have hb6 : (62 / 10 : ℝ) ≤ b ^ (6 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hb0.le (by norm_num : (0 : ℝ) < 6)]
    norm_num; linarith
  have h3_le : b ^ (3 : ℝ)⁻¹ ≤ (10 / 62 : ℝ) * Real.sqrt b := by
    have : (62 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (62 / 10 : ℝ) * b ^ (3 : ℝ)⁻¹
          ≤ b ^ (6 : ℝ)⁻¹ * b ^ (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb6 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  have hb10 : (27 : ℝ) ≤ b ^ (3 / 10 : ℝ) := by
    have hp : (27 : ℝ) ^ (10 : ℕ) ≤ b ^ (3 : ℕ) := by
      have : (60000 : ℝ) ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hb 3
      norm_num at this ⊢; linarith
    have h10 : ((27 : ℝ) ^ (10 : ℝ)) ^ (10 : ℝ)⁻¹ ≤ (b ^ (3 : ℝ)) ^ (10 : ℝ)⁻¹ := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hp
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hb0.le] at h10
    norm_num at h10
    exact h10
  have h5_le : b ^ (5 : ℝ)⁻¹ ≤ (1 / 27 : ℝ) * Real.sqrt b := by
    have : (27 : ℝ) * b ^ (5 : ℝ)⁻¹ ≤ Real.sqrt b := by
      calc (27 : ℝ) * b ^ (5 : ℝ)⁻¹
          ≤ b ^ (3 / 10 : ℝ) * b ^ (5 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hb10 (by positivity)
        _ = Real.sqrt b := by rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith
  linarith [Real.sqrt_nonneg b]

theorem exists_prime_in_Ioo_of_fejer_60000 (z : ℕ) (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 1 ≤ h) (hx : 2 * h ≤ x) (hb60 : 60000 ≤ x + 2 * h)
    (hineq : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) +
      (3 / 2 : ℝ) * Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) + 81 < (h : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h ∧ p ≠ z := by
  by_contra hnone
  have hno : ∀ p : ℕ, x < p → p < x + 2 * h → p.Prime → p = z := fun p h1 h2 hp => by
    by_contra hz
    exact hnone ⟨p, hp, h1, h2, hz⟩
  have hlow := A237720C1.fejer_tent_prime_sum_lower hRH hh hx
  have hup1 := sparse_lambda (x := x) (h := h) (z := z) (by omega) (by omega) hno
  have hb60R : (60000 : ℝ) ≤ (x : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hb60
  have hup2 := psi_sub_theta_le_60000 hRH hb60R
  linarith

/-- Middle-ratio case: 2*h <= x < 20*h and 3301 <= h. -/
theorem exists_prime_in_Ioo_mid_x (z : ℕ) (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 3301 ≤ h) (hx1 : 2 * h ≤ x) (hx2 : x < 20 * h) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h ∧ p ≠ z := by
  by_contra hnone
  have hno : ∀ p : ℕ, x < p → p < x + 2 * h → p.Prime → p = z := fun p h1 h2 hp => by
    by_contra hz
    exact hnone ⟨p, hp, h1, h2, hz⟩
  have hlow := A237720C1.fejer_tent_prime_sum_lower hRH (by omega) hx1
  have hup1 := sparse_lambda (x := x) (h := h) (z := z) (by omega) (by omega) hno
  have hb13 : (13000 : ℝ) ≤ (x : ℝ) + 2 * (h : ℝ) := by
    have : 13000 ≤ x + 2 * h := by omega
    exact_mod_cast this
  have hup2 := psi_sub_theta_le_13000 hRH hb13
  have hhR : (3301 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hx1R : 2 * (h : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx2R : (x : ℝ) ≤ 20 * (h : ℝ) := by exact_mod_cast hx2.le
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hlog : Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) ≤ 2 := by
    have hle : ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) ≤ Real.exp 2 := by
      have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have h1 : ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) ≤ 22 / (314 / 100 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have he2 : (73 / 10 : ℝ) ≤ Real.exp 2 := by
        have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have := pow_le_pow_left₀ (by norm_num) he1 2
        norm_num at this; linarith
      linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hle
  have h73 : 7 * (h : ℝ) / (3 * (x : ℝ)) ≤ 7 / 6 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsq24 : Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) ≤ 5 * Real.sqrt (h : ℝ) := by
    rw [show 5 * Real.sqrt (h : ℝ) = Real.sqrt (25 * (h : ℝ)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq22 : Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤ 5 * Real.sqrt (h : ℝ) := by
    rw [show 5 * Real.sqrt (h : ℝ) = Real.sqrt (25 * (h : ℝ)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsh : (57 : ℝ) ≤ Real.sqrt (h : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsh2 : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt (by linarith)
  have h1 : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) ≤
      2 * (5 * Real.sqrt (h : ℝ)) * (2 + 7 / 6) := by
    apply mul_le_mul (by linarith) (by linarith) (by
      have hgt1 : 1 ≤ ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) := by
        rw [one_le_div (by positivity)]
        have := Real.pi_lt_four; nlinarith
      have := Real.log_nonneg hgt1; positivity) (by positivity)
  nlinarith

theorem exists_prime_in_Ioo_small_x (z : ℕ) (hRH : RiemannHypothesis) {x h : ℕ}
    (hh : 3301 ≤ h) (hx : x < 2 * h) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h ∧ p ≠ z := by
  by_cases a : x < 3000
  · by_cases h1 : z = 3001
    · exact ⟨3011, by norm_num, by omega, by omega, by omega⟩
    · exact ⟨3001, by norm_num, by omega, by omega, by omega⟩
  by_cases b : x < 6602
  · by_cases h1 : z = 7001
    · exact ⟨7013, by norm_num, by omega, by omega, by omega⟩
    · exact ⟨7001, by norm_num, by omega, by omega, by omega⟩
  obtain ⟨p,hp,hx',hy,hz⟩ := exists_prime_in_Ioo_mid_x z hRH (x := x) (h := x / 2)
    (by omega) (by omega) (by omega)
  exact ⟨p,hp,hx',by omega,hz⟩

/-- Bridge from pure-integer ladder condition to prime in (x, x + 2*h) for ANY x <= X! -/
theorem exists_prime_in_Ioo_of_int_step (z : ℕ) (hRH : RiemannHypothesis) {x h X m : ℕ}
    (hh : 3301 ≤ h) (hxX : x ≤ X)
    (hlog4 : ((X + 2 * h) * 100) ^ 4 ≤ (314 * h) ^ 4 * 2 ^ m)
    (hstep : (X + 4 * h) * (1041 * m + 5200) ^ 2 < (3000 * (h - 81)) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p < x + 2 * h ∧ p ≠ z := by
  by_cases hx1 : x < 2 * h
  · exact exists_prime_in_Ioo_small_x z hRH (by omega) hx1
  by_cases hx2 : x < 20 * h
  · exact exists_prime_in_Ioo_mid_x z hRH hh (by omega) hx2
  have hx20 : 20 * h ≤ x := by omega
  have hb60 : 60000 ≤ x + 2 * h := by omega
  apply exists_prime_in_Ioo_of_fejer_60000 z hRH (by omega) (by omega) hb60
  have hhR : (3301 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hx20R : 20 * (h : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
  have hxXR : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have h73 : 7 * (h : ℝ) / (3 * (x : ℝ)) ≤ 7 / 60 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlog : Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) ≤
      347 * (m : ℝ) / 2000 := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hrat : ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) ≤
        (((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul1 : ((x : ℝ) + 2 * (h : ℝ)) * (314 * (h : ℝ)) ≤
          ((X : ℝ) + 2 * (h : ℝ)) * (314 * (h : ℝ)) := by nlinarith
      have hmul2 : ((X : ℝ) + 2 * (h : ℝ)) * (314 * (h : ℝ)) ≤
          ((X : ℝ) + 2 * (h : ℝ)) * 100 * (Real.pi * (h : ℝ)) := by
        have : 314 * (h : ℝ) ≤ 100 * (Real.pi * (h : ℝ)) := by nlinarith
        nlinarith
      linarith
    have hlog4R : (((X : ℝ) + 2 * (h : ℝ)) * 100) ^ (4 : ℕ) ≤
        (314 * (h : ℝ)) ^ (4 : ℕ) * (2 : ℝ) ^ m := by exact_mod_cast hlog4
    have hpow4 : ((((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ))) ^ (4 : ℕ) ≤ (2 : ℝ) ^ m := by
      rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    have hlog_pow : 4 * Real.log ((((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ))) ≤
        (m : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hpow4
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
    have hlog2 : Real.log 2 ≤ 694 / 1000 := by linarith [Real.log_two_lt_d9]
    have hlog_le1 : Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) ≤
        Real.log ((((X : ℝ) + 2 * (h : ℝ)) * 100) / (314 * (h : ℝ))) :=
      Real.log_le_log (by positivity) hrat
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hsq_le : Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤ Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq4_le : Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) ≤ Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hstepR : ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200) ^ 2 <
      (3000 * ((h : ℝ) - 81)) ^ 2 := by
    have h81 : ((h - 81 : ℕ) : ℝ) = (h : ℝ) - 81 := by
      rw [Nat.cast_sub (by omega : 81 ≤ h)]; norm_num
    have hcast : (((X + 4 * h) * (1041 * m + 5200) ^ 2 : ℕ) : ℝ) <
        (((3000 * (h - 81)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hstep
    push_cast [h81] at hcast; exact hcast
  have hsqrt_strict : Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200) <
      3000 * ((h : ℝ) - 81) := by
    have hlhs_nn : 0 ≤ Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200) := by positivity
    have hrhs_nn : 0 ≤ 3000 * ((h : ℝ) - 81) := by linarith
    have hsq_lt : (Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * (1041 * (m : ℝ) + 5200)) ^ 2 <
        (3000 * ((h : ℝ) - 81)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (X : ℝ) + 4 * (h : ℝ))]; exact hstepR
    nlinarith
  have hcomb : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
      (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) +
      (3 / 2 : ℝ) * Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤
      Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) * ((1041 * (m : ℝ) + 5200) / 3000) := by
    have h1 : 2 * (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) +
        (3 / 2 : ℝ) ≤ (1041 * (m : ℝ) + 5200) / 3000 := by
      have : 2 * (347 * (m : ℝ) / 2000 + 7 / 60) + (3 / 2 : ℝ) =
          (1041 * (m : ℝ) + 5200) / 3000 := by ring
      linarith
    have h2 : 0 ≤ Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ)) := by
      have hgt1 : 1 ≤ ((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ)) := by
        rw [one_le_div (by positivity)]
        have := Real.pi_lt_four; nlinarith
      have := Real.log_nonneg hgt1; positivity
    have h3 : 2 * Real.sqrt ((x : ℝ) + 4 * (h : ℝ)) *
        (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) ≤
        2 * Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) *
        (Real.log (((x : ℝ) + 2 * (h : ℝ)) / (Real.pi * (h : ℝ))) + 7 * (h : ℝ) / (3 * (x : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (3 / 2 : ℝ) * Real.sqrt ((x : ℝ) + 2 * (h : ℝ)) ≤
        (3 / 2 : ℝ) * Real.sqrt ((X : ℝ) + 4 * (h : ℝ)) := by linarith
    nlinarith [Real.sqrt_nonneg ((X : ℝ) + 4 * (h : ℝ))]
  linarith

-- ============================================================================
-- Elementary log bounds & Asymptotic tail (r >= 4_000_000_000)
-- ============================================================================

private lemma log_ten_bounds :
    (230249 / 100000 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (23027 / 10000 : ℝ) := by
  have hlog2_lo : (6931471 / 10000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hrel : 3 * Real.log 10 = 10 * Real.log 2 - Real.log (128 / 125 : ℝ) := by
    have h1 : (10 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (10 : ℕ) / (128 / 125 : ℝ) := by norm_num
    have h2 := congrArg Real.log h1
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num), Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hhi : Real.log (128 / 125 : ℝ) ≤ 3 / 125 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
    linarith
  have hlo : 3 / 128 ≤ Real.log (128 / 125 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
    have hneg : Real.log (125 / 128 : ℝ) = -Real.log (128 / 125 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  constructor <;> linarith

private lemma log_4e9_bounds :
    (22108 / 1000 : ℝ) ≤ Real.log (4000000000 : ℝ) ∧
    Real.log (4000000000 : ℝ) ≤ (22111 / 1000 : ℝ) := by
  have hlog2_lo : (6931471 / 10000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨h10_lo, h10_hi⟩ := log_ten_bounds
  have heq : Real.log (4000000000 : ℝ) = 2 * Real.log 2 + 9 * Real.log 10 := by
    have h1 : (4000000000 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [heq]
  constructor <;> linarith

private lemma log_52_ge : (395 / 100 : ℝ) ≤ Real.log (521 / 10 : ℝ) := by
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨h10_lo, _⟩ := log_ten_bounds
  have heq : Real.log (521 / 10 : ℝ) = 2 * Real.log 10 - Real.log 2 + Real.log (521 / 500 : ℝ) := by
    have h1 : (521 / 10 : ℝ) = ((10 : ℝ) ^ (2 : ℕ) / 2) * (521 / 500 : ℝ) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
        Real.log_pow]
    push_cast; ring
  have hlo : 21 / 521 ≤ Real.log (521 / 500 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 500 / 521 by norm_num)
    have hneg : Real.log (500 / 521 : ℝ) = -Real.log (521 / 500 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  rw [heq]; linarith

private lemma log_2118_le : Real.log (2118 / 100 : ℝ) ≤ (306 / 100 : ℝ) := by
  have hlog2_hi : Real.log 2 ≤ (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨_, h10_hi⟩ := log_ten_bounds
  have heq : Real.log (2118 / 100 : ℝ) = Real.log 2 + Real.log 10 + Real.log (2118 / 2000 : ℝ) := by
    have h1 : (2118 / 100 : ℝ) = (2 * 10) * (2118 / 2000 : ℝ) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hhi : Real.log (2118 / 2000 : ℝ) ≤ 118 / 2000 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2118 / 2000 by norm_num)
    linarith
  rw [heq]; linarith

private noncomputable def tailT (r : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((r : ℝ) / 4000000000))))

private lemma tail_scale_bounds {r : ℕ} (hr : 4000000000 ≤ r) :
    1 ≤ tailT r ∧ (r : ℝ) = 4000000000 * tailT r ^ 16 ∧
    Real.sqrt (r : ℝ) = Real.sqrt 4000000000 * tailT r ^ 8 ∧
    (22108 / 1000 : ℝ) ≤ Real.log (r : ℝ) ∧
    Real.log (r : ℝ) ≤ (22111 / 1000 : ℝ) * tailT r ^ 2 ∧
    Real.log (r : ℝ) - 11 / 2 ≤ (16611 / 1000 : ℝ) * tailT r ^ 2 ∧
    Real.log (tailT r ^ 2) = (Real.log (r : ℝ) - Real.log 4000000000) / 8 := by
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set t1 := Real.sqrt ((r : ℝ) / 4000000000)
  set t2 := Real.sqrt t1
  set t3 := Real.sqrt t2
  have ht_def : tailT r = Real.sqrt t3 := rfl
  have ht1_ge : 1 ≤ t1 := Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div (by norm_num)]; exact hR_ge)
  have ht2_ge : 1 ≤ t2 := Real.le_sqrt_of_sq_le (by norm_num; exact ht1_ge)
  have ht3_ge : 1 ≤ t3 := Real.le_sqrt_of_sq_le (by norm_num; exact ht2_ge)
  have ht_ge : 1 ≤ tailT r := by rw [ht_def]; exact Real.le_sqrt_of_sq_le (by norm_num; exact ht3_ge)
  have ht2_eq : tailT r ^ 2 = t3 := by rw [ht_def, Real.sq_sqrt (by linarith)]
  have ht4_eq : tailT r ^ 4 = t2 := by
    rw [show tailT r ^ 4 = (tailT r ^ 2) ^ 2 by ring, ht2_eq, Real.sq_sqrt (by linarith)]
  have ht8_eq : tailT r ^ 8 = t1 := by
    rw [show tailT r ^ 8 = (tailT r ^ 4) ^ 2 by ring, ht4_eq, Real.sq_sqrt (by linarith)]
  have ht16_eq : tailT r ^ 16 = (r : ℝ) / 4000000000 := by
    rw [show tailT r ^ 16 = (tailT r ^ 8) ^ 2 by ring, ht8_eq, Real.sq_sqrt (by positivity)]
  have hR_eq : (r : ℝ) = 4000000000 * tailT r ^ 16 := by rw [ht16_eq]; ring
  have hsqR_eq : Real.sqrt (r : ℝ) = Real.sqrt 4000000000 * tailT r ^ 8 := by
    rw [hR_eq, Real.sqrt_mul (by norm_num), show tailT r ^ 16 = (tailT r ^ 8) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
  obtain ⟨hL0_lo, hL0_hi⟩ := log_4e9_bounds
  have hL_ge : (22108 / 1000 : ℝ) ≤ Real.log (r : ℝ) := hL0_lo.trans (Real.log_le_log (by norm_num) hR_ge)
  have hL_id : Real.log (r : ℝ) = Real.log 4000000000 + 8 * Real.log (tailT r ^ 2) := by
    conv_lhs => rw [hR_eq]
    rw [Real.log_mul (by norm_num) (by positivity),
        show tailT r ^ 16 = (tailT r ^ 2) ^ (8 : ℕ) by ring, Real.log_pow]
    push_cast; ring
  have hlog_t2_le : Real.log (tailT r ^ 2) ≤ tailT r ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have ht2_1 : 1 ≤ tailT r ^ 2 := by nlinarith
  refine ⟨ht_ge, hR_eq, hsqR_eq, hL_ge, ?_, ?_, ?_⟩
  · nlinarith only [hL_id, hL0_hi, hlog_t2_le, ht2_1]
  · nlinarith only [hL_id, hL0_hi, hlog_t2_le, ht2_1]
  · linarith only [hL_id]

private lemma tail_hq_bounds {r : ℕ} (hr : 4000000000 ≤ r) :
    let hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
    100000 ≤ hq ∧ 3800 * hq ≤ r ∧
    (hq : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) ∧
    Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) - 1 < (hq : ℝ) := by
  obtain ⟨ht_ge, hR_eq, hsqR_eq, hL_ge, _, hLm_le, _⟩ := tail_scale_bounds hr
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqR0_hi : Real.sqrt 4000000000 ≤ (63246 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have hsqR_ge : (63245 : ℝ) ≤ Real.sqrt (r : ℝ) := hsqR0_lo.trans (Real.sqrt_le_sqrt hR_ge)
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hprod_ge : (1000000 : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) := by
    nlinarith only [hsqR_ge, hL_ge]
  have hhq_le : (hq : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) :=
    Nat.floor_le (by linarith only [hprod_ge])
  have hhq_gt : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) - 1 < (hq : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2))
    linarith only [this]
  have hhq_ge1 : 100000 ≤ hq := by
    have : (100000 : ℝ) ≤ (hq : ℝ) := by linarith only [hprod_ge, hhq_gt]
    exact_mod_cast this
  have hhq_small : 3800 * (hq : ℝ) ≤ (r : ℝ) := by
    have h1 : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) ≤
        (63246 : ℝ) * (16611 / 1000 : ℝ) * tailT r ^ 10 := by
      have ht8 : 0 ≤ tailT r ^ 8 := by positivity
      have ha : Real.sqrt (r : ℝ) ≤ (63246 : ℝ) * tailT r ^ 8 := by
        rw [hsqR_eq]; exact mul_le_mul_of_nonneg_right hsqR0_hi ht8
      have hb : 0 ≤ Real.log (r : ℝ) - 11 / 2 := by linarith only [hL_ge]
      calc Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)
          ≤ ((63246 : ℝ) * tailT r ^ 8) * ((16611 / 1000 : ℝ) * tailT r ^ 2) :=
            mul_le_mul ha hLm_le hb (by positivity)
        _ = (63246 : ℝ) * (16611 / 1000 : ℝ) * tailT r ^ 10 := by ring
    have h2 : tailT r ^ 10 ≤ tailT r ^ 16 := pow_le_pow_right₀ ht_ge (by omega)
    have h3 : (3800 : ℝ) * ((63246 : ℝ) * (16611 / 1000 : ℝ)) ≤ 4000000000 := by norm_num
    have ht10_nn : 0 ≤ tailT r ^ 10 := by positivity
    calc 3800 * (hq : ℝ)
        ≤ 3800 * ((63246 : ℝ) * (16611 / 1000 : ℝ) * tailT r ^ 10) := by linarith only [hhq_le, h1]
      _ = (3800 * ((63246 : ℝ) * (16611 / 1000 : ℝ))) * tailT r ^ 10 := by ring
      _ ≤ 4000000000 * tailT r ^ 10 := mul_le_mul_of_nonneg_right h3 ht10_nn
      _ ≤ 4000000000 * tailT r ^ 16 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (r : ℝ) := hR_eq.symm
  have hhq_small_nat : 3800 * hq ≤ r := by
    have : ((3800 * hq : ℕ) : ℝ) ≤ (r : ℝ) := by push_cast; exact hhq_small
    exact_mod_cast this
  exact ⟨hhq_ge1, hhq_small_nat, hhq_le, hhq_gt⟩

/-- Tail Step 1 (Conjecture 1): find prime q in (r - 2*hq, r). -/
private lemma tail_find_q_c1 (hRH : RiemannHypothesis) {r : ℕ} (hr : 4000000000 ≤ r) :
    let hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
    ∃ q : ℕ, q.Prime ∧ r - 2 * hq < q ∧ q < r := by
  obtain ⟨ht_ge, _, hsqR_eq, hL_ge, hL_le, _, _⟩ := tail_scale_bounds hr
  obtain ⟨hhq_ge1, hhq_small_nat, hhq_le, hhq_gt⟩ := tail_hq_bounds hr
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hR_ge]
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqR_ge : (63245 : ℝ) ≤ Real.sqrt (r : ℝ) := hsqR0_lo.trans (Real.sqrt_le_sqrt hR_ge)
  have hhq_small : 3800 * (hq : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhq_small_nat
  have hhq_pos : (0 : ℝ) < (hq : ℝ) := by exact_mod_cast (show 0 < hq by omega)
  have hsub_eq : r - 2 * hq + 2 * hq = r := by omega
  have h1 := A237720C1.exists_prime_in_Ioo_of_fejer_60000 hRH (x := r - 2 * hq) (h := hq)
    (by omega) (by omega) (by omega) ?_
  · rw [hsub_eq] at h1; exact h1
  · have hcast_x : ((r - 2 * hq : ℕ) : ℝ) = (r : ℝ) - 2 * (hq : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * hq ≤ r), Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast_x]
    rw [show (r : ℝ) - 2 * (hq : ℝ) + 2 * (hq : ℝ) = (r : ℝ) by ring,
        show (r : ℝ) - 2 * (hq : ℝ) + 4 * (hq : ℝ) = (r : ℝ) + 2 * (hq : ℝ) by ring]
    have h73 : 7 * (hq : ℝ) / (3 * ((r : ℝ) - 2 * (hq : ℝ))) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by linarith only [hR_pos, hhq_small])]
      linarith only [hhq_small]
    have hlog_q : Real.log ((r : ℝ) / (Real.pi * (hq : ℝ))) ≤ Real.log (r : ℝ) / 2 - 395 / 100 := by
      have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hprod_ge : (1000000 : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) := by
        nlinarith only [hsqR_ge, hL_ge]
      have hhq_lo : (9999 / 10000 : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤ (hq : ℝ) := by
        linarith only [hhq_gt, hprod_ge]
      have hrat : (r : ℝ) / (Real.pi * (hq : ℝ)) ≤ Real.sqrt (r : ℝ) / (521 / 10 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hR_pos.le
        have hconst : (521 / 10 : ℝ) ≤ (31415 / 10000 : ℝ) * ((9999 / 10000 : ℝ) * (16608 / 1000 : ℝ)) := by
          norm_num
        have h1 : (521 / 10 : ℝ) * Real.sqrt (r : ℝ) ≤
            Real.pi * ((9999 / 10000 : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2))) := by
          have ha : (521 / 10 : ℝ) ≤ Real.pi * ((9999 / 10000 : ℝ) * (Real.log (r : ℝ) - 11 / 2)) := by
            have : (16608 / 1000 : ℝ) ≤ Real.log (r : ℝ) - 11 / 2 := by linarith only [hL_ge]
            nlinarith only [hconst, hpi, this]
          nlinarith only [ha, Real.sqrt_nonneg (r : ℝ)]
        have h2 : (521 / 10 : ℝ) * Real.sqrt (r : ℝ) ≤ Real.pi * (hq : ℝ) := by
          nlinarith only [h1, hhq_lo, Real.pi_pos]
        nlinarith only [h2, hsq, Real.sqrt_nonneg (r : ℝ)]
      calc Real.log ((r : ℝ) / (Real.pi * (hq : ℝ)))
          ≤ Real.log (Real.sqrt (r : ℝ) / (521 / 10 : ℝ)) := Real.log_le_log (by positivity) hrat
        _ = Real.log (Real.sqrt (r : ℝ)) - Real.log (521 / 10 : ℝ) :=
            Real.log_div (Real.sqrt_pos.mpr hR_pos).ne' (by norm_num)
        _ = Real.log (r : ℝ) / 2 - Real.log (521 / 10 : ℝ) := by rw [Real.log_sqrt hR_pos.le]
        _ ≤ Real.log (r : ℝ) / 2 - 395 / 100 := by linarith only [log_52_ge]
    have hsq_diff : Real.sqrt ((r : ℝ) + 2 * (hq : ℝ)) ≤ Real.sqrt (r : ℝ) + Real.log (r : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith only [hsqR_ge, hL_ge], ?_⟩
      have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hR_pos.le
      nlinarith only [hsq, hhq_le, hsqR_ge, hL_ge, sq_nonneg (Real.log (r : ℝ))]
    have hL2_small : Real.log (r : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * Real.sqrt (r : ℝ) := by
      have h1 : Real.log (r : ℝ) ^ 2 ≤ ((22111 / 1000 : ℝ) * tailT r ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hL_ge]) hL_le 2
      have ht48 : tailT r ^ 4 ≤ tailT r ^ 8 := pow_le_pow_right₀ ht_ge (by omega)
      have h2 : (22111 / 1000 : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * 63245 := by norm_num
      have ht4_nn : 0 ≤ tailT r ^ 4 := by positivity
      calc Real.log (r : ℝ) ^ 2
          ≤ (22111 / 1000 : ℝ) ^ 2 * tailT r ^ 4 := by linarith only [h1,
              show ((22111 / 1000 : ℝ) * tailT r ^ 2) ^ 2 = (22111 / 1000 : ℝ) ^ 2 * tailT r ^ 4 by ring]
        _ ≤ ((1 / 100 : ℝ) * 63245) * tailT r ^ 4 := mul_le_mul_of_nonneg_right h2 ht4_nn
        _ ≤ ((1 / 100 : ℝ) * Real.sqrt 4000000000) * tailT r ^ 8 := by
            have := mul_le_mul hsqR0_lo ht48 ht4_nn (by positivity)
            linarith only [this]
        _ = (1 / 100 : ℝ) * Real.sqrt (r : ℝ) := by rw [hsqR_eq]; ring
    have hbrack_nn : 0 ≤ Real.log ((r : ℝ) / (Real.pi * (hq : ℝ))) + 7 * (hq : ℝ) / (3 * ((r : ℝ) - 2 * (hq : ℝ))) := by
      have hgt1 : 1 ≤ (r : ℝ) / (Real.pi * (hq : ℝ)) := by
        rw [one_le_div (by positivity)]
        have := Real.pi_lt_four
        nlinarith only [this, hhq_small, hhq_pos]
      have := Real.log_nonneg hgt1
      have hdiv_nn : 0 ≤ 7 * (hq : ℝ) / (3 * ((r : ℝ) - 2 * (hq : ℝ))) :=
        div_nonneg (by linarith only [hhq_pos]) (by linarith only [hhq_small, hhq_pos])
      linarith only [this, hdiv_nn]
    have hmul1 : 2 * Real.sqrt ((r : ℝ) + 2 * (hq : ℝ)) *
        (Real.log ((r : ℝ) / (Real.pi * (hq : ℝ))) + 7 * (hq : ℝ) / (3 * ((r : ℝ) - 2 * (hq : ℝ)))) ≤
        2 * (Real.sqrt (r : ℝ) + Real.log (r : ℝ)) * (Real.log (r : ℝ) / 2 - 395 / 100 + 1 / 1000) := by
      apply mul_le_mul (by linarith only [hsq_diff]) (by linarith only [hlog_q, h73]) hbrack_nn
      linarith only [hsqR_ge, hL_ge]
    nlinarith only [hmul1, hL2_small, hsqR_ge, hL_ge, hhq_gt]

/-- Tail Step 2 helper: log and sqrt bounds for the p-window. -/
private lemma tail_p_log_sqrt {r q xp : ℕ} (hr : 4000000000 ≤ r)
    (hq_lo : r - 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ ≤ q)
    (hq_hi : q ≤ r + 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊)
    (hxp20 : 20 * q ≤ xp)
    (hxp_ub : (xp : ℝ) ≤ 4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) * ((r : ℝ) + 1) +
        4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) ^ 2 + 4 * (r : ℝ) + 4) :
    (9994 / 10000 : ℝ) * (r : ℝ) ≤ (q : ℝ) ∧
    Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) ≤ (5 / 8 : ℝ) * Real.log (r : ℝ) + 31 / 100 ∧
    Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) ≤
      (816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13 := by
  obtain ⟨ht_ge, hR_eq, hsqR_eq, hL_ge, _, hLm_le, hlog_t2⟩ := tail_scale_bounds hr
  obtain ⟨hhq_ge1, hhq_small_nat, hhq_le, _⟩ := tail_hq_bounds hr
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hR_ge]
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqR_ge : (63245 : ℝ) ≤ Real.sqrt (r : ℝ) := hsqR0_lo.trans (Real.sqrt_le_sqrt hR_ge)
  have hhq_small : 3800 * (hq : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhq_small_nat
  have hhq_nn : (0 : ℝ) ≤ (hq : ℝ) := Nat.cast_nonneg hq
  have hq_geR : (9994 / 10000 : ℝ) * (r : ℝ) ≤ (q : ℝ) := by
    have h1 : ((r - 2 * hq : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
    rw [Nat.cast_sub (by omega : 2 * hq ≤ r), Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith only [h1, hhq_small]
  have hq_leR : (q : ℝ) ≤ (10006 / 10000 : ℝ) * (r : ℝ) := by
    have h1 : (q : ℝ) ≤ ((r + 2 * hq : ℕ) : ℝ) := by exact_mod_cast hq_hi
    push_cast at h1; linarith only [h1, hhq_small]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_geR, hR_pos]
  have hxp_pos : (0 : ℝ) < (xp : ℝ) := by
    have : 20 * (q : ℝ) ≤ (xp : ℝ) := by exact_mod_cast hxp20
    linarith only [this, hq_pos]
  have hxp4_le : (xp : ℝ) + 4 * (q : ℝ) ≤
      (4003 / 1000 : ℝ) * ((r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2))) := by
    have hhq_sq : (hq : ℝ) ^ 2 ≤ (r : ℝ) * (hq : ℝ) / 3800 := by nlinarith only [hhq_small, hhq_nn]
    have hprod_ge : (1000000 : ℝ) ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2) := by
      nlinarith only [hsqR_ge, hL_ge]
    have hRprod : (r : ℝ) * (1000000 : ℝ) ≤ (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) :=
      mul_le_mul_of_nonneg_left hprod_ge hR_pos.le
    have hhq_r : (hq : ℝ) * (r : ℝ) ≤ (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) := by
      have := mul_le_mul_of_nonneg_left hhq_le hR_pos.le
      linarith only [this]
    nlinarith only [hxp_ub, hq_leR, hhq_sq, hhq_r, hRprod, hR_ge, hhq_small]
  refine ⟨hq_geR, ?_, ?_⟩
  · have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hrat : ((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ)) ≤
        (2118 / 100 : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (4003 / 1000 : ℝ) * (16611 / 1000 : ℝ) ≤
          (2118 / 100 : ℝ) * (31415 / 10000 : ℝ) * (9994 / 10000 : ℝ) := by norm_num
      have h2 : (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤
          (16611 / 1000 : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm_le (Real.sqrt_nonneg (r : ℝ))) hR_pos.le
        linarith only [this]
      have hpiq : (31415 / 10000 : ℝ) * ((9994 / 10000 : ℝ) * (r : ℝ)) ≤ Real.pi * (q : ℝ) :=
        mul_le_mul hpi.le hq_geR (by positivity) Real.pi_pos.le
      have h3 := mul_le_mul_of_nonneg_left hpiq
        (show 0 ≤ (2118 / 100 : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2 by positivity)
      have hnn : 0 ≤ (r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2 := by positivity
      have h4 : (4003 / 1000 : ℝ) * (16611 / 1000 : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) ≤
          (2118 / 100 : ℝ) * (31415 / 10000 : ℝ) * (9994 / 10000 : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hnn
      linarith only [hxp4_le, hq_pos, h2, h3, h4]
    obtain ⟨hL0_lo, _⟩ := log_4e9_bounds
    calc Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ)))
        ≤ Real.log ((2118 / 100 : ℝ) * Real.sqrt (r : ℝ) * tailT r ^ 2) :=
          Real.log_le_log (by positivity) hrat
      _ = Real.log (2118 / 100 : ℝ) + Real.log (Real.sqrt (r : ℝ)) + Real.log (tailT r ^ 2) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hR_pos).ne']
      _ = Real.log (2118 / 100 : ℝ) + Real.log (r : ℝ) / 2 + (Real.log (r : ℝ) - Real.log 4000000000) / 8 := by
          rw [Real.log_sqrt hR_pos.le, hlog_t2]
      _ ≤ (5 / 8 : ℝ) * Real.log (r : ℝ) + 31 / 100 := by linarith only [log_2118_le, hL0_lo]
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq_rhs : ((816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13) ^ 2 =
        (816 / 100 : ℝ) ^ 2 * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by
      have h1 : Real.sqrt 4000000000 ^ 2 = 4000000000 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt (Real.sqrt 4000000000) ^ 2 = Real.sqrt 4000000000 :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      calc ((816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13) ^ 2
          = (816 / 100 : ℝ) ^ 2 * (Real.sqrt 4000000000 ^ 2 * Real.sqrt (Real.sqrt 4000000000) ^ 2) *
              tailT r ^ 26 := by ring
        _ = (816 / 100 : ℝ) ^ 2 * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by rw [h1, h2]
    rw [hsq_rhs]
    have hmul : (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤
        (16611 / 1000 : ℝ) * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by
      have h1 : (r : ℝ) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)) ≤
          (4000000000 * tailT r ^ 16) * ((Real.sqrt 4000000000 * tailT r ^ 8) * ((16611 / 1000 : ℝ) * tailT r ^ 2)) := by
        rw [← hR_eq, ← hsqR_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm_le (Real.sqrt_nonneg (r : ℝ))) hR_pos.le
      linarith only [h1, show (4000000000 * tailT r ^ 16) *
          ((Real.sqrt 4000000000 * tailT r ^ 8) * ((16611 / 1000 : ℝ) * tailT r ^ 2)) =
          (16611 / 1000 : ℝ) * (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 by ring]
    have hnum : (4003 / 1000 : ℝ) * (16611 / 1000 : ℝ) ≤ (816 / 100 : ℝ) ^ 2 := by norm_num
    have hnn : 0 ≤ (4000000000 * Real.sqrt 4000000000) * tailT r ^ 26 := by positivity
    have h2 := mul_le_mul_of_nonneg_right hnum hnn
    linarith only [hxp4_le, hmul, h2]

/-- Tail Step 2 (shared geometry): find prime p in (xp, xp + 2*q). -/
private lemma tail_find_p_general (z : ℕ) (hRH : RiemannHypothesis) {r q xp : ℕ}
    (hr : 4000000000 ≤ r)
    (hq_lo : r - 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ ≤ q)
    (hq_hi : q ≤ r + 2 * ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊)
    (hxp_ub : (xp : ℝ) ≤ 4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) * ((r : ℝ) + 1) +
        4 * (⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊ : ℝ) ^ 2 + 4 * (r : ℝ) + 4) :
    ∃ p : ℕ, p.Prime ∧ xp < p ∧ p < xp + 2 * q ∧ p ≠ z := by
  obtain ⟨ht_ge, hR_eq, _, _, hL_le, _, _⟩ := tail_scale_bounds hr
  obtain ⟨_, hhq_small_nat, _, _⟩ := tail_hq_bounds hr
  have hq_ge3301 : 3301 ≤ q := by omega
  by_cases hxp1 : xp < 2 * q
  · exact exists_prime_in_Ioo_small_x z hRH (by omega) hxp1
  by_cases hxp2 : xp < 20 * q
  · exact exists_prime_in_Ioo_mid_x z hRH hq_ge3301 (by omega) hxp2
  apply exists_prime_in_Ioo_of_fejer_60000 z hRH (by omega) (by omega) (by omega)
  obtain ⟨hq_geR, hlog_p, hsq_xp4⟩ := tail_p_log_sqrt hr hq_lo hq_hi (by omega) hxp_ub
  have hR_ge : (4000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_geR, hR_ge]
  have hxp20R : 20 * (q : ℝ) ≤ (xp : ℝ) := by exact_mod_cast (show 20 * q ≤ xp by omega)
  have hxp_pos : (0 : ℝ) < (xp : ℝ) := by linarith only [hxp20R, hq_pos]
  have h73 : 7 * (q : ℝ) / (3 * (xp : ℝ)) ≤ 7 / 60 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hxp20R]
  have hsq_xp2 : Real.sqrt ((xp : ℝ) + 2 * (q : ℝ)) ≤
      (816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13 :=
    (Real.sqrt_le_sqrt (by linarith only [hq_pos])).trans hsq_xp4
  have hcoeff : 2 * (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) +
      (3 / 2 : ℝ) ≤ (3001 / 100 : ℝ) * tailT r ^ 2 := by
    have ht2_1 : 1 ≤ tailT r ^ 2 := by nlinarith only [ht_ge]
    linarith only [hlog_p, h73, hL_le, ht2_1]
  have hbrack_nn : 0 ≤ Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ)) := by
    have hgt1 : 1 ≤ ((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ)) := by
      rw [one_le_div (by positivity)]
      have := Real.pi_lt_four
      nlinarith only [this, hxp20R, hq_pos]
    have := Real.log_nonneg hgt1
    have hdiv_nn : 0 ≤ 7 * (q : ℝ) / (3 * (xp : ℝ)) := by positivity
    linarith only [this, hdiv_nn]
  have hprod_le : 2 * Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) *
      (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) +
      (3 / 2 : ℝ) * Real.sqrt ((xp : ℝ) + 2 * (q : ℝ)) ≤
      (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15 := by
    set S := (816 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 13
    have hS_nn : 0 ≤ S := by positivity
    have h1 : 2 * Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) *
        (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) +
        (3 / 2 : ℝ) * Real.sqrt ((xp : ℝ) + 2 * (q : ℝ)) ≤
        S * (2 * (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) + (3 / 2 : ℝ)) := by
      have ha : 2 * Real.sqrt ((xp : ℝ) + 4 * (q : ℝ)) *
          (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) ≤
          2 * S * (Real.log (((xp : ℝ) + 2 * (q : ℝ)) / (Real.pi * (q : ℝ))) + 7 * (q : ℝ) / (3 * (xp : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsq_xp4]) hbrack_nn
      linarith only [ha, hsq_xp2]
    have h2 := mul_le_mul_of_nonneg_left hcoeff hS_nn
    linarith only [h1, h2, show S * ((3001 / 100 : ℝ) * tailT r ^ 2) =
        (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15 by
      dsimp [S]; ring]
  have hsqR0_lo : (63245 : ℝ) ≤ Real.sqrt 4000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hR0_q_lo : (25148 / 100 : ℝ) ≤ Real.sqrt (Real.sqrt 4000000000) := by
    apply Real.le_sqrt_of_sq_le
    have hnum : (25148 / 100 : ℝ) ^ 2 ≤ (63245 : ℝ) := by norm_num
    linarith only [hnum, hsqR0_lo]
  have hfinal : (816 / 100 : ℝ) * (3001 / 100 : ℝ) *
      (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15 ≤
      (98 / 100 : ℝ) * (r : ℝ) := by
    have hR0_id : Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000) * Real.sqrt (Real.sqrt 4000000000) =
        4000000000 := by
      rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (by norm_num)]
    have hnum : (816 / 100 : ℝ) * (3001 / 100 : ℝ) ≤ (98 / 100 : ℝ) * (25148 / 100 : ℝ) := by norm_num
    have h1 : (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) ≤
        (98 / 100 : ℝ) * 4000000000 := by
      calc (816 / 100 : ℝ) * (3001 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000))
          ≤ ((98 / 100 : ℝ) * Real.sqrt (Real.sqrt 4000000000)) *
              (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hnum, hR0_q_lo]) (by positivity)
        _ = (98 / 100 : ℝ) * (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000) *
              Real.sqrt (Real.sqrt 4000000000)) := by ring
        _ = (98 / 100 : ℝ) * 4000000000 := by rw [hR0_id]
    have ht15 : tailT r ^ 15 ≤ tailT r ^ 16 := pow_le_pow_right₀ ht_ge (by omega)
    calc (816 / 100 : ℝ) * (3001 / 100 : ℝ) *
            (Real.sqrt 4000000000 * Real.sqrt (Real.sqrt 4000000000)) * tailT r ^ 15
        ≤ ((98 / 100 : ℝ) * 4000000000) * tailT r ^ 15 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((98 / 100 : ℝ) * 4000000000) * tailT r ^ 16 := mul_le_mul_of_nonneg_left ht15 (by positivity)
      _ = (98 / 100 : ℝ) * (r : ℝ) := by rw [hR_eq]; ring
  linarith only [hprod_le, hfinal, hq_geR, hR_ge]

/-- Tail theorem for Conjecture 1: every n with Nat.sqrt (n - 2) >= 4_000_000_000 has a witness (p, q). -/
theorem tail_conj2 (z : ℕ) (hRH : RiemannHypothesis) {n : ℕ} (hn : 4000000000 ≤ Nat.sqrt (n - 2)) :
    ∃ p q : ℕ, p ≠ z ∧ p.Prime ∧ q.Prime ∧ 2 * p ≤ n + 1 ∧ p + q * q ≤ n ∧ n < p + (q + 1) * (q + 1) := by
  set r := Nat.sqrt (n - 2)
  have hr_sq : r * r ≤ n - 2 := Nat.sqrt_le (n - 2)
  have hr_lt : n - 2 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (n - 2)
  obtain ⟨hhq_ge, hhq_small, _, _⟩ := tail_hq_bounds hn
  obtain ⟨q, hq_prime, hq_lo, hq_hi⟩ := tail_find_q_c1 hRH hn
  set hq := ⌊Real.sqrt (r : ℝ) * (Real.log (r : ℝ) - 11 / 2)⌋₊
  have hq1_le_r : q + 1 ≤ r := by omega
  have hq1_sq : (q + 1) * (q + 1) ≤ n - 2 := le_trans (Nat.mul_le_mul hq1_le_r hq1_le_r) hr_sq
  set xp : ℕ := n - (q + 1) * (q + 1)
  have hxp_ub : (xp : ℝ) ≤ 4 * (hq : ℝ) * ((r : ℝ) + 1) + 4 * (hq : ℝ) ^ 2 + 4 * (r : ℝ) + 4 := by
    have h1 : (xp : ℝ) + ((q + 1 : ℝ) ^ 2) ≤ (r + 1 : ℝ) ^ 2 + 1 := by
      have hcast : xp + (q + 1) * (q + 1) ≤ (r + 1) * (r + 1) + 1 := by omega
      have hcastR : ((xp + (q + 1) * (q + 1) : ℕ) : ℝ) ≤ (((r + 1) * (r + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcast
      push_cast at hcastR
      nlinarith only [hcastR]
    have h2 : (r : ℝ) - (q : ℝ) ≤ 2 * (hq : ℝ) := by
      have hcastR : (r : ℝ) ≤ ((q + 2 * hq : ℕ) : ℝ) := by exact_mod_cast (show r ≤ q + 2 * hq by omega)
      push_cast at hcastR; linarith only [hcastR]
    have h3 : (r + 1 : ℝ) ^ 2 - (q + 1 : ℝ) ^ 2 = ((r : ℝ) - (q : ℝ)) * ((r : ℝ) + (q : ℝ) + 2) := by ring
    have hq_leR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq_hi.le
    have hhq0 : (0 : ℝ) ≤ (hq : ℝ) := Nat.cast_nonneg hq
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith only [h1, h2, h3, hq_leR, hhq0, hr0]
  obtain ⟨p, hp_prime, hp_gt, hp_lt, hpz⟩ :=
    tail_find_p_general z hRH (r := r) (q := q) (xp := xp) hn (by omega) (by omega) hxp_ub
  refine ⟨p, q, hpz, hp_prime, hq_prime, ?_, ?_, ?_⟩
  · have hq_big : 5 * (r + 1) ≤ 6 * q := by omega
    have hq_sq_big : (r + 1) * (r + 1) + 1 ≤ 2 * (q * q) := by
      have hq25 : 25 * ((r + 1) * (r + 1)) ≤ 36 * (q * q) := by nlinarith only [hq_big]
      have hq_large : 1000 ≤ q := by omega
      nlinarith only [hq25, hq_large]
    have hp_le : p + q * q ≤ n := by
      have : xp + 2 * q + q * q = n - 1 := by
        dsimp [xp]
        have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
        omega
      omega
    omega
  · have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
    dsimp [xp] at hp_lt
    omega
  · dsimp [xp] at hp_gt
    omega

end Fish237
