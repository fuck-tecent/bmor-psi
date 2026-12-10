import Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize.Duality

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcPWPS

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem main_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∃ (r p q p' q' : ℕ), Nat.Prime r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime p' ∧ Nat.Prime q' ∧ (r : ℝ) ≤ (Real.log (M : ℝ)) ^ (5 + ε) ∧ p + q + 2 * r ^ 2 = M ∧ (p : ℝ) ≤ Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ (15 / 2 + ε) ∧ p' + q' = M + 2 * r ^ 2 ∧ (p' : ℝ) ≤ Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ (15 / 2 + ε)) := by
  classical
  dsimp only
  intro ε hε
  -- Reduce to δ = min ε 1 ∈ (0, 1]
  set δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  have hδ_le_1 : δ ≤ 1 := min_le_right ε 1
  obtain ⟨C_E, hCE_pos, hCE⟩ := KcPWPS.E1_local_le hGRH
  obtain ⟨C_g1, hCg1_pos, hW2_sum_ev⟩ := KcPWPS.W2_sum_vonMangoldt_le hGRH
  obtain ⟨C_g2, hCg2_pos, hW2_approx_ev⟩ := KcPWPS.W2_major_approx hGRH
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := exists_prime_power_sum_le
  obtain ⟨Y₀, hY₀4, hprs⟩ := KcPWPS.prsY_card_lower hGRH
  set C_g : ℝ := max C_g1 C_g2
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hCg1_pos (le_max_left _ _)
  -- Collect all asymptotic conditions on real m = (M : ℝ)
  set K1 : ℝ := 160 * Real.sqrt 12 * (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * 16 * 100
  set K2 : ℝ := 80000 * Real.sqrt 12 * (54 * 65 * 4 * 12 * 36) ^ (1 / 4 : ℝ)
  have hev : ∀ᶠ m : ℝ in atTop,
      Real.exp 10 ≤ m ∧
      (1 / 4 : ℝ) * (Real.log m) ^ (5 + δ) ≥ max Y₀ 400 ∧
      (Real.log m) ^ (15 / 2 + δ) ≤ m ^ (1 / 4 : ℝ) ∧
      (2000 : ℝ) * (65 * ((1 / 4 : ℝ) * (Real.log m) ^ (5 + δ)) ^ 2) + 1000 ≤
        (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) ∧
      (10000 : ℝ) * ((Real.log m) ^ 2) ^ 2 * (10 * ((1 / 4 : ℝ) * (Real.log m) ^ (5 + δ))) ≤
        (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) ∧
      2 * C_g * Real.sqrt (2 * m) * (Real.log (4 * m)) ^ 2 ≤
        (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) ∧
      ((Real.log m) ^ 2) ^ 2 * (350 * (1 + Real.log (5000 * (Real.log m) ^ 2)) *
        (C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2) +
        40 * (Real.log (2 * m)) ^ 2) ≤ (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) ∧
      2 * C_pp * Real.sqrt (2 * m) * Real.log (2 * m) ≤ (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) ∧
      K1 * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ) < (Real.log m) ^ (δ / 4) ∧
      K2 * (1 + Real.log (Real.log m)) ^ (2 : ℝ) < (Real.log m) ^ (1 / 2 : ℝ) := by
    have h_e10 : ∀ᶠ m : ℝ in atTop, Real.exp 10 ≤ m := eventually_ge_atTop (Real.exp 10)
    have h_Y0 : ∀ᶠ m : ℝ in atTop, (1 / 4 : ℝ) * (Real.log m) ^ (5 + δ) ≥ max Y₀ 400 :=
      (((tendsto_rpow_atTop (by linarith : 0 < 5 + δ)).comp Real.tendsto_log_atTop).const_mul_atTop (by norm_num)).eventually
        (eventually_ge_atTop (max Y₀ 400))
    have h_L14 : ∀ᶠ m : ℝ in atTop, (Real.log m) ^ (15 / 2 + δ) ≤ m ^ (1 / 4 : ℝ) := by
      filter_upwards [KcPWPS.eventually_log_rpow_le_rpow 1 (15 / 2 + δ) (1 / 4) (by norm_num)] with m hm
      simpa using hm
    have h_2000 : ∀ᶠ m : ℝ in atTop,
        (2000 : ℝ) * (65 * ((1 / 4 : ℝ) * (Real.log m) ^ (5 + δ)) ^ 2) + 1000 ≤
          (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
      filter_upwards [KcPWPS.eventually_log_rpow_le_rpow (4 * (2000 * 65 + 1000)) (2 * (5 + δ)) (1 / 2) (by norm_num),
        h_e10] with m hm he
      have hL1 : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 10])).mpr
        ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10)).trans he)
      have hsq : ((1 / 4 : ℝ) * (Real.log m) ^ (5 + δ)) ^ 2 ≤ (Real.log m) ^ (2 * (5 + δ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.log m) ^ (5 + δ)) 2, ← Real.rpow_mul (by linarith)]
        push_cast
        have hnn : 0 ≤ (Real.log m) ^ ((5 + δ) * 2) := by positivity
        rw [show (5 + δ) * 2 = 2 * (5 + δ) by ring] at hnn ⊢
        nlinarith
      have h1_le : (1 : ℝ) ≤ (Real.log m) ^ (2 * (5 + δ)) := Real.one_le_rpow hL1 (by linarith)
      have h15_ge1 : (1 : ℝ) ≤ (Real.log m) ^ (15 / 2 + δ) := Real.one_le_rpow hL1 (by linarith)
      rw [← Real.sqrt_eq_rpow] at hm
      nlinarith [Real.sqrt_nonneg m]
    have h_sep : ∀ᶠ m : ℝ in atTop,
        (10000 : ℝ) * ((Real.log m) ^ 2) ^ 2 * (10 * ((1 / 4 : ℝ) * (Real.log m) ^ (5 + δ))) ≤
          (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
      filter_upwards [KcPWPS.eventually_log_rpow_le_rpow 400000 (9 + δ) (1 / 2) (by norm_num), h_e10] with m hm he
      have hL1 : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 10])).mpr
        ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10)).trans he)
      have hpow : ((Real.log m) ^ 2) ^ 2 * (Real.log m) ^ (5 + δ) = (Real.log m) ^ (9 + δ) := by
        rw [← pow_mul, ← Real.rpow_natCast (Real.log m) 4, ← Real.rpow_add (by linarith)]; congr 1; norm_num; ring
      have h15_ge1 : (1 : ℝ) ≤ (Real.log m) ^ (15 / 2 + δ) := Real.one_le_rpow hL1 (by linarith)
      rw [← Real.sqrt_eq_rpow] at hm
      have hrew : (10000 : ℝ) * ((Real.log m) ^ 2) ^ 2 * (10 * ((1 / 4 : ℝ) * (Real.log m) ^ (5 + δ))) =
          25000 * (((Real.log m) ^ 2) ^ 2 * (Real.log m) ^ (5 + δ)) := by ring
      rw [hrew, hpow]; nlinarith [Real.sqrt_nonneg m]
    have h_W2s : ∀ᶠ m : ℝ in atTop,
        2 * C_g * Real.sqrt (2 * m) * (Real.log (4 * m)) ^ 2 ≤
          (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
      filter_upwards [(Real.tendsto_log_atTop).eventually (eventually_ge_atTop (max (64 * C_g) 10)), h_e10] with m hm he
      have hL10 : 10 ≤ Real.log m := (le_max_right _ _).trans hm
      have hL_cg : 64 * C_g ≤ Real.log m := (le_max_left _ _).trans hm
      have hmpos : 0 < m := lt_of_lt_of_le (Real.exp_pos 10) he
      have hlog4m : Real.log (4 * m) ≤ 2 * Real.log m := by
        rw [Real.log_mul (by norm_num) hmpos.ne']
        have : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        linarith
      have hsq2 : Real.sqrt (2 * m) ≤ 2 * Real.sqrt m := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg m)
      have hL3 : (Real.log m) ^ 3 ≤ (Real.log m) ^ (15 / 2 + δ) := by
        rw [← Real.rpow_natCast (Real.log m) 3]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hsq_l : (Real.log (4 * m)) ^ 2 ≤ 4 * (Real.log m) ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.exp_pos 10, Real.add_one_le_exp 10])) hlog4m 2
        linarith
      have h1 : 2 * C_g * Real.sqrt (2 * m) * (Real.log (4 * m)) ^ 2 ≤
          16 * C_g * Real.sqrt m * (Real.log m) ^ 2 := by
        have ha : 2 * C_g * Real.sqrt (2 * m) ≤ 4 * C_g * Real.sqrt m := by nlinarith [hCg_pos, hsq2]
        have hb := mul_le_mul ha hsq_l (sq_nonneg _) (by positivity)
        linarith
      have h2 : 16 * C_g * (Real.log m) ^ 2 ≤ (1 / 4 : ℝ) * (Real.log m) ^ 3 := by nlinarith [hL_cg, sq_nonneg (Real.log m)]
      calc _ ≤ 16 * C_g * Real.sqrt m * (Real.log m) ^ 2 := h1
        _ = Real.sqrt m * (16 * C_g * (Real.log m) ^ 2) := by ring
        _ ≤ Real.sqrt m * ((1 / 4 : ℝ) * (Real.log m) ^ 3) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg m)
        _ ≤ Real.sqrt m * ((1 / 4 : ℝ) * (Real.log m) ^ (15 / 2 + δ)) := by
            gcongr
        _ = (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by ring
    have h_core : ∀ᶠ m : ℝ in atTop,
        ((Real.log m) ^ 2) ^ 2 * (350 * (1 + Real.log (5000 * (Real.log m) ^ 2)) *
          (C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2) +
          40 * (Real.log (2 * m)) ^ 2) ≤ (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
      filter_upwards [KcPWPS.eventually_loglog_rpow_le_log_rpow (400 * (350 * 12 * 2 * C_g * 9 + 160)) 1 (3 / 2) (by norm_num),
        h_e10, h_L14] with m hm he h14
      have hmpos : 0 < m := lt_of_lt_of_le (Real.exp_pos 10) he
      have hm1 : 1 ≤ m := by linarith [Real.add_one_le_exp 10]
      have hL10 : 10 ≤ Real.log m := (Real.le_log_iff_exp_le hmpos).mpr he
      have hL2_le_m : 4 * (Real.log m) ^ 2 ≤ m := by
        have h1 : (Real.log m) ^ 2 ≤ (Real.log m) ^ (15 / 2 + δ) := by
          rw [← Real.rpow_natCast (Real.log m) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hm1' : 4 * m ^ (1 / 4 : ℝ) ≤ m := by
          have hm4 : (4 : ℝ) ≤ m ^ (3 / 4 : ℝ) := by
            have : (4 : ℝ) ^ 4 ≤ m ^ 3 := by
              have h100 : (100 : ℝ) ≤ m := by
                have := Real.exp_one_gt_d9
                have h2 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
                  rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
                  exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
                norm_num at h2; linarith
              calc (4 : ℝ) ^ 4 ≤ 100 ^ 3 := by norm_num
                _ ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) h100 3
            have hpow := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 4 by norm_num)
            rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast m 3, ← Real.rpow_mul hmpos.le] at hpow
            norm_num at hpow; exact hpow
          calc 4 * m ^ (1 / 4 : ℝ) ≤ m ^ (3 / 4 : ℝ) * m ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right hm4 (by positivity)
            _ = m := by rw [← Real.rpow_add hmpos]; norm_num
        linarith
      have hlog4L2m : Real.log (4 * (Real.log m) ^ 2 * m) ≤ 3 * Real.log m := by
        have hle : 4 * (Real.log m) ^ 2 * m ≤ m ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at h1; push_cast at h1; linarith
      have hlog2m : Real.log (2 * m) ≤ 2 * Real.log m := by
        rw [Real.log_mul (by norm_num) hmpos.ne']; linarith [Real.log_two_lt_d9]
      have hlog5000 : 1 + Real.log (5000 * (Real.log m) ^ 2) ≤ 12 * (1 + Real.log (Real.log m)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
        have h5000 : Real.log 5000 ≤ 10 := by
          have : (5000 : ℝ) ≤ Real.exp 10 := by
            have := Real.exp_one_gt_d9
            have h2 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
              rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
            norm_num at h2; linarith
          rw [← Real.log_exp 10]; exact Real.log_le_log (by norm_num) this
        have hLL_nn : 0 ≤ Real.log (Real.log m) := Real.log_nonneg (by linarith)
        linarith
      have hsq2 : Real.sqrt (2 * m) ≤ 2 * Real.sqrt m := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg m)
      have hsq1 : (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2 ≤ 9 * (Real.log m) ^ 2 := by
        have hnn : 0 ≤ Real.log (4 * (Real.log m) ^ 2 * m) := Real.log_nonneg (by nlinarith)
        have := pow_le_pow_left₀ hnn hlog4L2m 2; linarith
      have hsq2m : (Real.log (2 * m)) ^ 2 ≤ 4 * (Real.log m) ^ 2 := by
        have hnn : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
        have := pow_le_pow_left₀ hnn hlog2m 2; linarith
      have hsq_m_ge1 : 1 ≤ Real.sqrt m := by rw [Real.le_sqrt (by norm_num) hmpos.le]; linarith
      have h1LL_ge1 : 1 ≤ 1 + Real.log (Real.log m) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ Real.log m by linarith); linarith
      have hterm1 : 350 * (1 + Real.log (5000 * (Real.log m) ^ 2)) *
            (C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2) ≤
          (350 * 12 * 2 * C_g * 9) * (1 + Real.log (Real.log m)) * Real.sqrt m * (Real.log m) ^ 2 := by
        have ha : C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2 ≤
            C_g * (2 * Real.sqrt m) * (9 * (Real.log m) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq2 hCg_pos.le) hsq1 (sq_nonneg _) (by positivity)
        have hb := mul_le_mul (mul_le_mul_of_nonneg_left hlog5000 (by norm_num : (0 : ℝ) ≤ 350)) ha
          (by positivity) (by positivity)
        linarith
      have hterm2 : 40 * (Real.log (2 * m)) ^ 2 ≤ 160 * (1 + Real.log (Real.log m)) * Real.sqrt m * (Real.log m) ^ 2 := by
        have h1 : 40 * (Real.log (2 * m)) ^ 2 ≤ 160 * (Real.log m) ^ 2 := by linarith
        have h2 : (1 : ℝ) ≤ (1 + Real.log (Real.log m)) * Real.sqrt m := by nlinarith
        nlinarith [sq_nonneg (Real.log m)]
      have hsum_in : 350 * (1 + Real.log (5000 * (Real.log m) ^ 2)) *
            (C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2) +
          40 * (Real.log (2 * m)) ^ 2 ≤
          (350 * 12 * 2 * C_g * 9 + 160) * (1 + Real.log (Real.log m)) * Real.sqrt m * (Real.log m) ^ 2 := by linarith
      rw [Real.rpow_one] at hm
      have hL75 : (Real.log m) ^ (15 / 2 : ℝ) ≤ (Real.log m) ^ (15 / 2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hpow_comb : ((Real.log m) ^ 2) ^ 2 * (Real.log m) ^ 2 * (Real.log m) ^ (3 / 2 : ℝ) =
          (Real.log m) ^ (15 / 2 : ℝ) := by
        rw [show ((Real.log m) ^ 2) ^ 2 * (Real.log m) ^ 2 = (Real.log m) ^ 6 by ring,
          ← Real.rpow_natCast (Real.log m) 6, ← Real.rpow_add (by linarith)]
        norm_num
      calc ((Real.log m) ^ 2) ^ 2 * (350 * (1 + Real.log (5000 * (Real.log m) ^ 2)) *
              (C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2) +
            40 * (Real.log (2 * m)) ^ 2)
          ≤ ((Real.log m) ^ 2) ^ 2 * ((350 * 12 * 2 * C_g * 9 + 160) * (1 + Real.log (Real.log m)) *
              Real.sqrt m * (Real.log m) ^ 2) := mul_le_mul_of_nonneg_left hsum_in (by positivity)
        _ = (1 / 400 : ℝ) * Real.sqrt m * (((Real.log m) ^ 2) ^ 2 * (Real.log m) ^ 2) *
              (400 * (350 * 12 * 2 * C_g * 9 + 160) * (1 + Real.log (Real.log m))) := by ring
        _ ≤ (1 / 400 : ℝ) * Real.sqrt m * (((Real.log m) ^ 2) ^ 2 * (Real.log m) ^ 2) *
              (Real.log m) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 : ℝ) := by
              rw [← hpow_comb]; ring
        _ ≤ (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) :=
              mul_le_mul_of_nonneg_left hL75 (by positivity)
    have h_pp : ∀ᶠ m : ℝ in atTop,
        2 * C_pp * Real.sqrt (2 * m) * Real.log (2 * m) ≤
          (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
      filter_upwards [(Real.tendsto_log_atTop).eventually (eventually_ge_atTop (max (3200 * C_pp) 10)), h_e10] with m hm he
      have hmpos : 0 < m := lt_of_lt_of_le (Real.exp_pos 10) he
      have hm1 : 1 ≤ m := by linarith [Real.add_one_le_exp 10]
      have hL10 : 10 ≤ Real.log m := (le_max_right _ _).trans hm
      have hL_pp : 3200 * C_pp ≤ Real.log m := (le_max_left _ _).trans hm
      have hlog2m : Real.log (2 * m) ≤ 2 * Real.log m := by
        rw [Real.log_mul (by norm_num) hmpos.ne']; linarith [Real.log_two_lt_d9]
      have hsq2 : Real.sqrt (2 * m) ≤ 2 * Real.sqrt m := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg m)
      have hL2 : (Real.log m) ^ 2 ≤ (Real.log m) ^ (15 / 2 + δ) := by
        rw [← Real.rpow_natCast (Real.log m) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h1 : 2 * C_pp * Real.sqrt (2 * m) * Real.log (2 * m) ≤ 8 * C_pp * Real.sqrt m * Real.log m := by
        have ha : 2 * C_pp * Real.sqrt (2 * m) ≤ 4 * C_pp * Real.sqrt m := by nlinarith [hCpp_pos, hsq2]
        have hb := mul_le_mul ha hlog2m (Real.log_nonneg (by linarith)) (by positivity)
        linarith
      have h2 : 8 * C_pp * Real.log m ≤ (1 / 400 : ℝ) * (Real.log m) ^ 2 := by nlinarith [hL_pp, hL10]
      calc _ ≤ Real.sqrt m * (8 * C_pp * Real.log m) := by linarith
        _ ≤ Real.sqrt m * ((1 / 400 : ℝ) * (Real.log m) ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg m)
        _ ≤ Real.sqrt m * ((1 / 400 : ℝ) * (Real.log m) ^ (15 / 2 + δ)) := by gcongr
        _ = (1 / 400 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by ring
    have h_K1 : ∀ᶠ m : ℝ in atTop, K1 * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ) < (Real.log m) ^ (δ / 4) := by
      filter_upwards [KcPWPS.eventually_loglog_rpow_le_log_rpow (K1 + 1) (5 / 4) (δ / 4) (by positivity),
        h_e10] with m hm he
      have hL10 : 10 ≤ Real.log m := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 10) he)).mpr he
      have h1LL_pos : 0 < (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ Real.log m by linarith); positivity
      linarith
    have h_K2 : ∀ᶠ m : ℝ in atTop, K2 * (1 + Real.log (Real.log m)) ^ (2 : ℝ) < (Real.log m) ^ (1 / 2 : ℝ) := by
      filter_upwards [KcPWPS.eventually_loglog_rpow_le_log_rpow (K2 + 1) 2 (1 / 2) (by norm_num),
        h_e10] with m hm he
      have hL10 : 10 ≤ Real.log m := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 10) he)).mpr he
      have h1LL_pos : 0 < (1 + Real.log (Real.log m)) ^ (2 : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ Real.log m by linarith); positivity
      linarith
    filter_upwards [h_e10, h_Y0, h_L14, h_2000, h_sep, h_W2s, h_core, h_pp, h_K1, h_K2] with m
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max C₀ (Real.exp 10), le_trans (by linarith [Real.add_one_le_exp 10]) (le_max_right _ _), ?_⟩
  intro M hMeven hMC
  set m : ℝ := (M : ℝ)
  have hm_ge : C₀ ≤ m := (le_max_left _ _).trans hMC
  obtain ⟨h_e10, h_Y0, h_L14, h_2000, h_sep, h_W2s, h_core, h_pp, h_K1, h_K2⟩ := hC₀ m hm_ge
  have hmpos : 0 < m := lt_of_lt_of_le (Real.exp_pos 10) h_e10
  have hL10 : 10 ≤ Real.log m := (Real.le_log_iff_exp_le hmpos).mpr h_e10
  have hLpos : 0 < Real.log m := by linarith
  -- Define concrete parameters Y, X, H, Q_F, Q0
  set Y : ℝ := (1 / 4 : ℝ) * (Real.log m) ^ (5 + δ)
  have hY400 : 400 ≤ Y := (le_max_right Y₀ 400).trans h_Y0
  have hY_Y0 : Y₀ ≤ Y := (le_max_left Y₀ 400).trans h_Y0
  have hYpos : 0 < Y := by linarith
  set X_real : ℝ := (1 / 2 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ)
  set X : ℕ := ⌊X_real⌋₊
  have hX_le : (X : ℝ) ≤ X_real := Nat.floor_le (by positivity)
  have hX_ge : (1 / 4 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) ≤ (X : ℝ) := by
    have h1 := Nat.lt_floor_add_one X_real
    have hsq10 : 10 ≤ Real.sqrt m := by
      have h100 : (100 : ℝ) ≤ m := by
        have := Real.exp_one_gt_d9
        have h2 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
          rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        norm_num at h2; linarith
      rw [Real.le_sqrt (by norm_num) hmpos.le]; linarith
    have hL1 : 1 ≤ (Real.log m) ^ (15 / 2 + δ) := Real.one_le_rpow (by linarith) (by linarith)
    have hXr : 4 ≤ X_real := by dsimp only [X_real]; nlinarith
    dsimp only [X, X_real] at *; linarith
  set H : ℕ := 16 * (⌊2 * Y⌋₊) ^ 2 + 400
  have hH400 : 400 ≤ H := by dsimp only [H]; omega
  have hH_le : (H : ℝ) ≤ 65 * Y ^ 2 := by
    have hfl : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
    have hHcast : (H : ℝ) = 16 * (⌊2 * Y⌋₊ : ℝ) ^ 2 + 400 := by dsimp only [H]; push_cast; ring
    rw [hHcast]; nlinarith only [hsq, hY400]
  have hH_ge : ∀ r : ℕ, (r : ℝ) ≤ 2 * Y → 2 * r ^ 2 ≤ H / 2 := by
    intro r hr
    have hrfl : r ≤ ⌊2 * Y⌋₊ := Nat.le_floor hr
    have hsq : r ^ 2 ≤ (⌊2 * Y⌋₊) ^ 2 := Nat.pow_le_pow_left hrfl 2
    dsimp only [H]; omega
  set Q_F : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hQF_le : (Q_F : ℝ) ≤ 10 * Y := by
    have h1 : (Q_F : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
    have h2 : Real.sqrt (H : ℝ) ≤ 9 * Y := by
      have := Real.sqrt_le_sqrt hH_le
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hYpos.le] at this
      have h65 : Real.sqrt 65 ≤ 9 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith only [this, h65, hYpos]
    linarith
  have hQF_ge5 : 5 ≤ Q_F := by
    dsimp only [Q_F]; apply Nat.le_floor
    have h400 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
    have h20 : 20 ≤ Real.sqrt (H : ℝ) := by
      rw [show (20 : ℝ) = Real.sqrt 400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h400
    linarith
  set Q0 : ℕ := ⌊(Real.log m) ^ 2⌋₊
  have hQ0_le : (Q0 : ℝ) ≤ (Real.log m) ^ 2 := Nat.floor_le (by positivity)
  have hQ0_ge : (1 / 2 : ℝ) * (Real.log m) ^ 2 ≤ (Q0 : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((Real.log m) ^ 2)
    dsimp only [Q0]; nlinarith only [hfl, hL10]
  have hQ0_ge2 : 2 ≤ Q0 := Nat.le_floor (by push_cast; nlinarith only [hL10])
  have hQ0F : Q0 ≤ Q_F := by
    have hsqrtH_ge : 4 * (2 * Y - 1) ≤ Real.sqrt (H : ℝ) := by
      have hfl : 2 * Y - 1 ≤ (⌊2 * Y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (2 * Y)]
      have hH_lo : (4 * (2 * Y - 1)) ^ 2 ≤ (H : ℝ) := by
        have hHcast : (H : ℝ) = 16 * (⌊2 * Y⌋₊ : ℝ) ^ 2 + 400 := by dsimp only [H]; push_cast; ring
        have hsq := pow_le_pow_left₀ (by linarith) hfl 2
        rw [hHcast]; nlinarith only [hsq]
      rw [Real.le_sqrt (by linarith) (Nat.cast_nonneg H)]; exact hH_lo
    have hQ0_le_r : (Q0 : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := by
      have hY_ge_L2 : (Real.log m) ^ 2 + 1 ≤ 2 * Y := by
        have hL5 : (Real.log m) ^ 5 ≤ (Real.log m) ^ (5 + δ) := by
          rw [← Real.rpow_natCast (Real.log m) 5]; push_cast
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h25 : (Real.log m) ^ 2 ≤ (Real.log m) ^ 5 :=
          pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log m) (by norm_num : 2 ≤ 5)
        have hL2_ge : (100 : ℝ) ≤ (Real.log m) ^ 2 := by nlinarith only [hL10]
        have h25' : 3 * (Real.log m) ^ 2 ≤ (Real.log m) ^ 5 := by
          have : (Real.log m) ^ 5 = (Real.log m) ^ 2 * (Real.log m) ^ 3 := by ring
          have hL3 : (10 : ℝ) ≤ (Real.log m) ^ 3 := by
            calc (10 : ℝ) ≤ 10 ^ 3 := by norm_num
              _ ≤ (Real.log m) ^ 3 := pow_le_pow_left₀ (by norm_num) hL10 3
          nlinarith only [this, hL3, hL2_ge]
        dsimp only [Y]; linarith
      linarith
    exact Nat.le_floor hQ0_le_r
  have h2000 : 2000 * H ≤ X := by
    have h1 : (2000 * (H : ℝ)) ≤ (X : ℝ) := by linarith
    exact_mod_cast h1
  have hX100 : 100 ≤ X := by omega
  have hHX : H ≤ X := by omega
  have hQFX : Q_F ≤ X := by
    have hQFH : Q_F ≤ H := Nat.floor_le_of_le (by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
      have hsq : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hH1]
      linarith)
    exact hQFH.trans hHX
  have hXM : 2 * X + 10 ≤ M := by
    have h1 : 2 * (X : ℝ) + 10 ≤ m := by
      have hm14 : Real.sqrt m * m ^ (1 / 4 : ℝ) = m ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hmpos]; norm_num
      have hX_le_m34 : (X : ℝ) ≤ (1 / 2 : ℝ) * m ^ (3 / 4 : ℝ) := by
        calc (X : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := hX_le
          _ ≤ (1 / 2 : ℝ) * Real.sqrt m * m ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left h_L14 (by positivity)
          _ = (1 / 2 : ℝ) * m ^ (3 / 4 : ℝ) := by rw [mul_assoc, hm14]
      have hm34_le : m ^ (3 / 4 : ℝ) ≤ m / 2 := by
        have h2 : (2 : ℝ) ≤ m ^ (1 / 4 : ℝ) := by
          have h16 : (16 : ℝ) ≤ m := by
            have := Real.exp_one_gt_d9
            have h2' : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
              rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
            norm_num at h2'; linarith
          have hp := Real.rpow_le_rpow (by norm_num) h16 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          have h16_4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m ^ (3 / 4 : ℝ))
        rw [← Real.rpow_add hmpos] at hmul; norm_num at hmul; linarith
      have hm100 : (100 : ℝ) ≤ m := by
        have := Real.exp_one_gt_d9
        have h2 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
          rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        norm_num at h2; linarith
      linarith
    dsimp only [m] at h1
    exact_mod_cast h1
  have hU_le_2m : ((M + H : ℕ) : ℝ) ≤ 2 * m := by
    have hMH : M + H ≤ 2 * M := by omega
    have hR : ((M + H : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hMH
    have h2m : ((2 * M : ℕ) : ℝ) = 2 * m := by dsimp only [m]; push_cast; ring
    linarith
  have hQ0U : Q0 ≤ M + H := by omega
  have hsep : 10000 * (Q0 : ℝ) ^ 2 * (Q_F : ℝ) ≤ (X : ℝ) := by
    have h1 : 10000 * (Q0 : ℝ) ^ 2 * (Q_F : ℝ) ≤
        10000 * ((Real.log m) ^ 2) ^ 2 * (10 * Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q0) hQ0_le 2) (by norm_num))
        hQF_le (Nat.cast_nonneg Q_F) (by positivity)
    exact h1.trans (h_sep.trans hX_ge)
  have hW2_sum : ∑ k ∈ Finset.Icc (M - 2 * X) (M + H), ArithmeticFunction.vonMangoldt k ≤ 6 * (X : ℝ) := by
    have h1 := hW2_sum_ev (M - 2 * X) (M + H) (by omega) (by omega)
    have hcard : ((M + H - (M - 2 * X) + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
      have : M + H - (M - 2 * X) + 1 ≤ 4 * X := by omega
      exact_mod_cast this
    have hCg_le : C_g1 ≤ C_g := le_max_left _ _
    have hsq : Real.sqrt ((M + H : ℕ) : ℝ) ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt hU_le_2m
    have hlog : (Real.log (2 * ((M + H : ℕ) : ℝ))) ^ 2 ≤ (Real.log (4 * m)) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * ((M + H : ℕ) : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ ((M + H : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M + H by omega)
        linarith)
      exact pow_le_pow_left₀ hnn (Real.log_le_log (by positivity) (by linarith)) 2
    have herr : 2 * C_g1 * Real.sqrt ((M + H : ℕ) : ℝ) * (Real.log (2 * ((M + H : ℕ) : ℝ))) ^ 2 ≤ (X : ℝ) := by
      have ha : 2 * C_g1 * Real.sqrt ((M + H : ℕ) : ℝ) * (Real.log (2 * ((M + H : ℕ) : ℝ))) ^ 2 ≤
          2 * C_g * Real.sqrt (2 * m) * (Real.log (4 * m)) ^ 2 :=
        mul_le_mul (mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)) hlog (sq_nonneg _) (by positivity)
      exact ha.trans (h_W2s.trans hX_ge)
    linarith
  have hW2_approx : ∀ (L U r c : ℕ) (η : ℝ),
      100 ≤ U → 3 ≤ L → L ≤ U → 1 ≤ r → r ≤ U → Nat.Coprime c r →
      ‖KcPWPS.W2 L U ((c : ℝ) / (r : ℝ) + η) -
        (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * KcPWPS.V2 L U η‖ ≤
        (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2) +
          4 * (Real.log (U : ℝ)) ^ 2 := by
    intro L U r c η hU100 hL3 hLU hr1 hrU hcop
    have h1 := hW2_approx_ev L U r c η hU100 hL3 hLU hr1 hrU hcop
    have hCg_le : C_g2 ≤ C_g := le_max_right _ _
    have hmul : (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
        (C_g2 * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2) ≤
        (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
        (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2) := by
      gcongr
    linarith
  have hcore_err :
      (Q0 : ℝ) ^ 2 * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
        (C_g * Real.sqrt ((M + H : ℕ) : ℝ) * (Real.log (2 * (Q0 : ℝ) * ((M + H : ℕ) : ℝ))) ^ 2) +
        40 * (Real.log ((M + H : ℕ) : ℝ)) ^ 2) ≤ (1 / 100 : ℝ) * (X : ℝ) := by
    have h1 : (Q0 : ℝ) ^ 2 ≤ ((Real.log m) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q0) hQ0_le 2
    have h2 : Real.log (5000 * (Q0 : ℝ)) ≤ Real.log (5000 * (Real.log m) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith only [hQ0_le])
    have h3 : Real.sqrt ((M + H : ℕ) : ℝ) ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt hU_le_2m
    have h4 : (Real.log (2 * (Q0 : ℝ) * ((M + H : ℕ) : ℝ))) ^ 2 ≤ (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * (Q0 : ℝ) * ((M + H : ℕ) : ℝ)) := Real.log_nonneg (by
        have hq2 : (2 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_ge2
        have hu1 : (1 : ℝ) ≤ ((M + H : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M + H by omega)
        nlinarith only [hq2, hu1])
      exact pow_le_pow_left₀ hnn (Real.log_le_log (by positivity) (by
        have := mul_le_mul hQ0_le hU_le_2m (Nat.cast_nonneg _) (by positivity)
        linarith)) 2
    have h5 : (Real.log ((M + H : ℕ) : ℝ)) ^ 2 ≤ (Real.log (2 * m)) ^ 2 := by
      have hnn : 0 ≤ Real.log ((M + H : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + H by omega))
      exact pow_le_pow_left₀ hnn (Real.log_le_log (by positivity) hU_le_2m) 2
    have hinner : 350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt ((M + H : ℕ) : ℝ) * (Real.log (2 * (Q0 : ℝ) * ((M + H : ℕ) : ℝ))) ^ 2) +
        40 * (Real.log ((M + H : ℕ) : ℝ)) ^ 2 ≤
        350 * (1 + Real.log (5000 * (Real.log m) ^ 2)) *
          (C_g * Real.sqrt (2 * m) * (Real.log (4 * (Real.log m) ^ 2 * m)) ^ 2) +
        40 * (Real.log (2 * m)) ^ 2 := by
      have ha : 0 ≤ 1 + Real.log (5000 * (Q0 : ℝ)) := by
        have hq2 : (2 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_ge2
        have := Real.log_nonneg (show (1 : ℝ) ≤ 5000 * (Q0 : ℝ) by linarith)
        linarith
      exact add_le_add (mul_le_mul (by linarith)
        (mul_le_mul (mul_le_mul_of_nonneg_left h3 hCg_pos.le) h4 (sq_nonneg _) (by positivity))
        (by positivity) (by linarith)) (by linarith)
    have hinner_nn : 0 ≤ 350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt ((M + H : ℕ) : ℝ) * (Real.log (2 * (Q0 : ℝ) * ((M + H : ℕ) : ℝ))) ^ 2) +
        40 * (Real.log ((M + H : ℕ) : ℝ)) ^ 2 := by
      have hq2 : (2 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_ge2
      have ha : 0 ≤ 1 + Real.log (5000 * (Q0 : ℝ)) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 5000 * (Q0 : ℝ) by linarith)
        linarith
      exact add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    have hprod := mul_le_mul h1 hinner hinner_nn (by positivity)
    linarith [hprod, h_core, hX_ge]
  have hpp_small : 2 * C_pp * Real.sqrt ((M + H : ℕ) : ℝ) * Real.log ((M + H : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (X : ℝ) := by
    have h1 : Real.sqrt ((M + H : ℕ) : ℝ) ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt hU_le_2m
    have h2 : Real.log ((M + H : ℕ) : ℝ) ≤ Real.log (2 * m) :=
      Real.log_le_log (by exact_mod_cast (show 0 < M + H by omega)) hU_le_2m
    have h3 : 2 * C_pp * Real.sqrt ((M + H : ℕ) : ℝ) * Real.log ((M + H : ℕ) : ℝ) ≤
        2 * C_pp * Real.sqrt (2 * m) * Real.log (2 * m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + H by omega))) (by positivity)
    linarith [h3, h_pp, hX_ge]
  -- Verify hPiece1_small and hPiece2_small from h_K1 and h_K2
  have hlogU_le : Real.log ((M + H : ℕ) : ℝ) ≤ 2 * Real.log m := by
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < M + H by omega)) hU_le_2m
    rw [Real.log_mul (by norm_num) hmpos.ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log m := by
    have hXm : (X : ℝ) ≤ m := by
      have hXM' : X ≤ M := by omega
      dsimp only [m]; exact_mod_cast hXM'
    exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hXm
  have hlog2Y_le : 1 + Real.log (2 * Y) ≤ 10 * (1 + Real.log (Real.log m)) := by
    have h2Y : 2 * Y ≤ (Real.log m) ^ 6 := by
      have h1 : (Real.log m) ^ (5 + δ) ≤ (Real.log m) ^ 6 := by
        rw [← Real.rpow_natCast (Real.log m) 6]; push_cast
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hnn : 0 ≤ (Real.log m) ^ (5 + δ) := Real.rpow_nonneg hLpos.le _
      dsimp only [Y]; linarith
    have h1 := Real.log_le_log (by positivity) h2Y
    rw [Real.log_pow] at h1; push_cast at h1
    have hLL_nn : 0 ≤ Real.log (Real.log m) := Real.log_nonneg (by linarith)
    linarith
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have h1LL_ge1 : 1 ≤ 1 + Real.log (Real.log m) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Real.log m by linarith); linarith
  have hPiece1_small :
      20 * Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) *
        (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
        Y ^ (3 / 4 : ℝ) < Y / (8 * Real.log (2 * Y)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsqU : Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) ≤ Real.sqrt 12 * (Real.log m) ^ (1 / 2 : ℝ) := by
      have h1 : 6 * Real.log ((M + H : ℕ) : ℝ) ≤ 12 * Real.log m := by linarith
      calc _ ≤ Real.sqrt (12 * Real.log m) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 12 * (Real.log m) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.log m)]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have h4th : (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) ≤
        (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ) *
          (10 ^ (1 / 4 : ℝ) * (1 + Real.log (Real.log m)) ^ (1 / 4 : ℝ)) := by
      have h1 : 54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y)) ≤
          (54 * 65 * 5 * C_E * 36 * 36) * (Real.log m) ^ 3 * (10 * (1 + Real.log (Real.log m))) := by
        have hX3 : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log m) ^ 3 := pow_le_pow_left₀ hlogX_nn hlogX_le 3
        have ha : (54 * 65 * 5 * C_E * 36 * 36) * (Real.log (X : ℝ)) ^ 3 ≤
            (54 * 65 * 5 * C_E * 36 * 36) * (Real.log m) ^ 3 := mul_le_mul_of_nonneg_left hX3 (by positivity)
        have hb := mul_le_mul ha hlog2Y_le (by linarith) (by positivity)
        linarith
      calc _ ≤ ((54 * 65 * 5 * C_E * 36 * 36) * (Real.log m) ^ 3 * (10 * (1 + Real.log (Real.log m)))) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * ((Real.log m) ^ 3) ^ (1 / 4 : ℝ) *
              (10 ^ (1 / 4 : ℝ) * (1 + Real.log (Real.log m)) ^ (1 / 4 : ℝ)) := by
            have h1LL_nn : 0 ≤ 1 + Real.log (Real.log m) := by linarith
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) h1LL_nn]
        _ = _ := by rw [← Real.rpow_natCast (Real.log m) 3, ← Real.rpow_mul hLpos.le]; norm_num
    have hlog2Y_bd : Real.log (2 * Y) ≤ 10 * (1 + Real.log (Real.log m)) := by linarith
    have h10_14 : (10 : ℝ) ^ (1 / 4 : ℝ) * 10 ≤ 100 := by
      have : (10 : ℝ) ^ (1 / 4 : ℝ) ≤ 10 := by
        calc (10 : ℝ) ^ (1 / 4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 10 := Real.rpow_one _
      linarith
    have hY_split : Y = Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have hY14 : (1 / 16 : ℝ) * (Real.log m) ^ (5 / 4 + δ / 4) ≤ Y ^ (1 / 4 : ℝ) := by
      dsimp only [Y]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le]
      have h14 : (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (1 / 16 : ℝ) ^ (4 : ℕ) ≤ 1 / 4 := by norm_num
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rw [← Real.rpow_natCast (1 / 16 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h2
        norm_num at h2; exact h2
      rw [show (5 + δ) * (1 / 4 : ℝ) = 5 / 4 + δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right h14 (by positivity)
    have hL_pow : (Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ) * (Real.log m) ^ (δ / 4) =
        (Real.log m) ^ (5 / 4 + δ / 4) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    have hLL_pow : (1 + Real.log (Real.log m)) ^ (1 / 4 : ℝ) * (1 + Real.log (Real.log m)) =
        (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 + Real.log (Real.log m))]
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hLHS_le :
        20 * Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) *
          (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
          Y ^ (3 / 4 : ℝ) * (8 * Real.log (2 * Y)) ≤
        (1 / 16 : ℝ) * (K1 * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ)) *
          ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left hsqU (by norm_num : (0 : ℝ) ≤ 20)) h4th (by positivity) (by positivity)
      have hb := mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ Y ^ (3 / 4 : ℝ)))
        (mul_le_mul_of_nonneg_left hlog2Y_bd (by norm_num : (0 : ℝ) ≤ 8)) (by positivity) (by positivity)
      refine hb.trans ?_
      have hrew : 20 * (Real.sqrt 12 * (Real.log m) ^ (1 / 2 : ℝ)) *
            ((54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ) *
              (10 ^ (1 / 4 : ℝ) * (1 + Real.log (Real.log m)) ^ (1 / 4 : ℝ))) *
            Y ^ (3 / 4 : ℝ) * (8 * (10 * (1 + Real.log (Real.log m)))) =
          (1 / 16 : ℝ) * (160 * Real.sqrt 12 * (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * 16 *
            ((10 : ℝ) ^ (1 / 4 : ℝ) * 10)) *
            ((1 + Real.log (Real.log m)) ^ (1 / 4 : ℝ) * (1 + Real.log (Real.log m))) *
            ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by ring
      rw [hrew, hLL_pow]
      dsimp only [K1]
      have h1LL_nn : 0 ≤ 1 + Real.log (Real.log m) := by linarith
      have hK_step : (1 / 16 : ℝ) * (160 * Real.sqrt 12 * (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * 16 *
          ((10 : ℝ) ^ (1 / 4 : ℝ) * 10)) ≤
        (1 / 16 : ℝ) * (160 * Real.sqrt 12 * (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * 16 * 100) := by
        gcongr
      calc (1 / 16 : ℝ) * (160 * Real.sqrt 12 * (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * 16 *
              ((10 : ℝ) ^ (1 / 4 : ℝ) * 10)) * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ) *
              ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ)
          ≤ (1 / 16 : ℝ) * (160 * Real.sqrt 12 * (54 * 65 * 5 * C_E * 36 * 36) ^ (1 / 4 : ℝ) * 16 * 100) *
              (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ) *
              ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by gcongr
        _ = _ := by ring
    have hlt : (1 / 16 : ℝ) * (K1 * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ)) *
          ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) < Y := by
      conv_rhs => rw [hY_split]
      have hpos_r : 0 < ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by positivity
      calc (1 / 16 : ℝ) * (K1 * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ)) *
              ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ)
          = ((1 / 16 : ℝ) * (K1 * (1 + Real.log (Real.log m)) ^ (5 / 4 : ℝ))) *
              (((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ)) := by ring
        _ < ((1 / 16 : ℝ) * (Real.log m) ^ (δ / 4)) *
              (((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h_K1 (by norm_num)) hpos_r
        _ = Y ^ (3 / 4 : ℝ) * ((1 / 16 : ℝ) * ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (3 / 4 : ℝ) *
              (Real.log m) ^ (δ / 4))) := by ring
        _ = Y ^ (3 / 4 : ℝ) * ((1 / 16 : ℝ) * (Real.log m) ^ (5 / 4 + δ / 4)) := by rw [hL_pow]
        _ ≤ Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hY14 (by positivity)
    exact hLHS_le.trans_lt hlt
  have hPiece2_small :
      20 * Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) *
        (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
          36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
        Y / Real.sqrt (Q0 : ℝ) < Y / (8 * Real.log (2 * Y)) := by
    have hQ0_sqrt : (1 / 2 : ℝ) * Real.log m ≤ Real.sqrt (Q0 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hQ0_ge
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hLpos.le] at h1
      have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith only [h1, hhalf, hLpos]
    have hsqU : Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) ≤ Real.sqrt 12 * (Real.log m) ^ (1 / 2 : ℝ) := by
      have h1 : 6 * Real.log ((M + H : ℕ) : ℝ) ≤ 12 * Real.log m := by linarith
      calc _ ≤ Real.sqrt (12 * Real.log m) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 12 * (Real.log m) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.log m)]
    have hlogQF_le : Real.log (Q_F : ℝ) ≤ 10 * (1 + Real.log (Real.log m)) := by
      have h1 : Real.log (Q_F : ℝ) ≤ Real.log (10 * Y) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Q_F by omega)) hQF_le
      have h2 : Real.log (10 * Y) = Real.log 5 + Real.log (2 * Y) := by
        rw [show 10 * Y = 5 * (2 * Y) by ring, Real.log_mul (by norm_num) (by positivity)]
      have h5 : Real.log 5 ≤ 2 := by
        have : (5 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (5 : ℝ) ≤ (2.5 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) this
      have h3 : 2 + Real.log (2 * Y) ≤ 2 + 10 * (1 + Real.log (Real.log m)) := by linarith
      -- Actually 10*Y ≤ 5 * (log m)^6 ≤ (log m)^7 so log(10*Y) ≤ 7 * log(log m) ≤ 10*(1+log(log m))!
      have h10Y : 10 * Y ≤ (Real.log m) ^ 7 := by
        have hL6 : (Real.log m) ^ (5 + δ) ≤ (Real.log m) ^ 6 := by
          rw [← Real.rpow_natCast (Real.log m) 6]; push_cast
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h67 : 3 * (Real.log m) ^ 6 ≤ (Real.log m) ^ 7 := by
          rw [pow_succ]; nlinarith only [hL10, pow_nonneg hLpos.le 6]
        have hnn : 0 ≤ (Real.log m) ^ (5 + δ) := Real.rpow_nonneg hLpos.le _
        dsimp only [Y]; linarith
      have h4 := Real.log_le_log (by positivity) h10Y
      rw [Real.log_pow] at h4; push_cast at h4
      have hLL_nn : 0 ≤ Real.log (Real.log m) := Real.log_nonneg (by linarith)
      linarith
    have hlogQF_nn : 0 ≤ Real.log (Q_F : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q_F by omega))
    have h2log1 : 2 * Real.log (Q_F : ℝ) + 1 ≤ 21 * (1 + Real.log (Real.log m)) := by linarith
    have h4th : (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
          36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) ≤
        (54 * 65 * 4 * 12 * 36) ^ (1 / 4 : ℝ) * (25 * (1 + Real.log (Real.log m))) := by
      have h1 : 54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
            36 * (1 + Real.log (2 * Y)) ≤
          (54 * 65 * 4 * 12 * 36) * (25 * (1 + Real.log (Real.log m))) ^ 4 := by
        have hsq := pow_le_pow_left₀ (by linarith) h2log1 2
        have hprod1 : (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * Real.log (Q_F : ℝ) ≤
            (21 * (1 + Real.log (Real.log m))) ^ 2 * (10 * (1 + Real.log (Real.log m))) :=
          mul_le_mul hsq hlogQF_le hlogQF_nn (by positivity)
        have hprod2 := mul_le_mul hprod1 hlog2Y_le (by linarith) (by positivity)
        have hnum : (21 * (1 + Real.log (Real.log m))) ^ 2 * (10 * (1 + Real.log (Real.log m))) *
            (10 * (1 + Real.log (Real.log m))) ≤ (25 * (1 + Real.log (Real.log m))) ^ 4 := by
          have hnn : (0 : ℝ) ≤ (1 + Real.log (Real.log m)) ^ 4 := by positivity
          have heq1 : (21 * (1 + Real.log (Real.log m))) ^ 2 * (10 * (1 + Real.log (Real.log m))) *
              (10 * (1 + Real.log (Real.log m))) = 44100 * (1 + Real.log (Real.log m)) ^ 4 := by ring
          have heq2 : (25 * (1 + Real.log (Real.log m))) ^ 4 = 390625 * (1 + Real.log (Real.log m)) ^ 4 := by ring
          linarith only [hnn, heq1, heq2]
        have hcomb := hprod2.trans hnum
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 54 * 65 * 4 * 12 * 36)
        linarith
      calc _ ≤ ((54 * 65 * 4 * 12 * 36) * (25 * (1 + Real.log (Real.log m))) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (54 * 65 * 4 * 12 * 36) ^ (1 / 4 : ℝ) * ((25 * (1 + Real.log (Real.log m))) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = _ := by
            rw [← Real.rpow_natCast (25 * (1 + Real.log (Real.log m))) 4,
              ← Real.rpow_mul (by positivity)]; norm_num
    have hlog2Y_bd : Real.log (2 * Y) ≤ 10 * (1 + Real.log (Real.log m)) := by linarith
    have hQ0_sqrt_pos : 0 < Real.sqrt (Q0 : ℝ) := by linarith
    rw [div_lt_div_iff₀ hQ0_sqrt_pos (by positivity)]
    have hLL_sq : (1 + Real.log (Real.log m)) * (1 + Real.log (Real.log m)) =
        (1 + Real.log (Real.log m)) ^ (2 : ℝ) := by
      rw [← sq, ← Real.rpow_natCast]; norm_num
    have hL_sq : (Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (1 / 2 : ℝ) = Real.log m := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hLHS_le :
        20 * Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) *
          (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
            36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
          Y * (8 * Real.log (2 * Y)) ≤
        (1 / 2 : ℝ) * (K2 * (1 + Real.log (Real.log m)) ^ (2 : ℝ)) *
          (Real.log m) ^ (1 / 2 : ℝ) * Y := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left hsqU (by norm_num : (0 : ℝ) ≤ 20)) h4th (by positivity) (by positivity)
      have hb := mul_le_mul (mul_le_mul_of_nonneg_right ha hYpos.le)
        (mul_le_mul_of_nonneg_left hlog2Y_bd (by norm_num : (0 : ℝ) ≤ 8)) (by positivity) (by positivity)
      refine hb.trans_eq ?_
      dsimp only [K2]
      rw [← hLL_sq]; ring
    have hlt : (1 / 2 : ℝ) * (K2 * (1 + Real.log (Real.log m)) ^ (2 : ℝ)) *
          (Real.log m) ^ (1 / 2 : ℝ) * Y < Y * Real.sqrt (Q0 : ℝ) := by
      calc (1 / 2 : ℝ) * (K2 * (1 + Real.log (Real.log m)) ^ (2 : ℝ)) *
              (Real.log m) ^ (1 / 2 : ℝ) * Y
          < (1 / 2 : ℝ) * (Real.log m) ^ (1 / 2 : ℝ) *
              (Real.log m) ^ (1 / 2 : ℝ) * Y := by gcongr
        _ = Y * ((1 / 2 : ℝ) * ((Real.log m) ^ (1 / 2 : ℝ) * (Real.log m) ^ (1 / 2 : ℝ))) := by ring
        _ = Y * ((1 / 2 : ℝ) * Real.log m) := by rw [hL_sq]
        _ ≤ Y * Real.sqrt (Q0 : ℝ) := mul_le_mul_of_nonneg_left hQ0_sqrt hYpos.le
    exact hLHS_le.trans_lt hlt
  -- Apply bad_set_lt_half_prs to both signs and pick a common good prime r ∈ prsY Y!
  have hBm := KcPWPS.bad_set_lt_half_prs hCE_pos hCg_pos hCpp_pos hMeven hX100 hH400 h2000
    rfl hQ0_ge2 hQ0F hQFX (by linarith) hXM hHX hQ0U hH_ge hH_le hW2_sum hW2_approx
    (fun a b hab hlen => hCE X H a b hH400 h2000 hab hlen) hCpp hsep hcore_err hpp_small
    (hprs Y hY_Y0) hPiece1_small hPiece2_small false
  have hBp := KcPWPS.bad_set_lt_half_prs hCE_pos hCg_pos hCpp_pos hMeven hX100 hH400 h2000
    rfl hQ0_ge2 hQ0F hQFX (by linarith) hXM hHX hQ0U hH_ge hH_le hW2_sum hW2_approx
    (fun a b hab hlen => hCE X H a b hH400 h2000 hab hlen) hCpp hsep hcore_err hpp_small
    (hprs Y hY_Y0) hPiece1_small hPiece2_small true
  set Bm := (KcPWPS.prsY Y).filter fun r =>
    (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
      (if Nat.Prime p then Real.log (p : ℝ) else 0) *
      (if Nat.Prime (M - 2 * r ^ 2 - p) then Real.log ((M - 2 * r ^ 2 - p : ℕ) : ℝ) else 0)) = 0
  set Bp := (KcPWPS.prsY Y).filter fun r =>
    (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
      (if Nat.Prime p then Real.log (p : ℝ) else 0) *
      (if Nat.Prime (M + 2 * r ^ 2 - p) then Real.log ((M + 2 * r ^ 2 - p : ℕ) : ℝ) else 0)) = 0
  have hunion_lt : (Bm ∪ Bp).card < (KcPWPS.prsY Y).card := by
    have h1 : ((Bm ∪ Bp).card : ℝ) ≤ (Bm.card : ℝ) + (Bp.card : ℝ) := by exact_mod_cast Finset.card_union_le Bm Bp
    have h2 : ((Bm ∪ Bp).card : ℝ) < ((KcPWPS.prsY Y).card : ℝ) := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hBm
      simp only [↓reduceIte] at hBp
      linarith
    exact_mod_cast h2
  have hex_r : ((KcPWPS.prsY Y) \ (Bm ∪ Bp)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : KcPWPS.prsY Y ⊆ Bm ∪ Bp := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub; omega
  obtain ⟨r, hr⟩ := hex_r
  have hr_prs := (Finset.mem_sdiff.mp hr).1
  have hr_not := (Finset.mem_sdiff.mp hr).2
  have hr_not_m : r ∉ Bm := fun h => hr_not (Finset.mem_union_left _ h)
  have hr_not_p : r ∉ Bp := fun h => hr_not (Finset.mem_union_right _ h)
  have hr_prime : Nat.Prime r := (Finset.mem_filter.mp hr_prs).2.2.2
  have hr_le_2Y : (r : ℝ) ≤ 2 * Y := (Finset.mem_filter.mp hr_prs).2.2.1
  have h2r2_le : 2 * r ^ 2 ≤ H / 2 := hH_ge r hr_le_2Y
  -- Extract witness (p, q) for M - 2 r^2 and (p', q') for M + 2 r^2
  have hex_pair : ∀ n : ℕ, X ≤ n →
      (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
        (if Nat.Prime p then Real.log (p : ℝ) else 0) *
        (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0)) ≠ 0 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ≤ X := by
    intro n hnX hne
    obtain ⟨p, hp, hpt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hpX : p ≤ X := (Finset.mem_Icc.mp hp).2
    have hpp : Nat.Prime p := by by_contra hc; apply hpt; rw [if_neg hc]; ring
    have hpq : Nat.Prime (n - p) := by by_contra hc; apply hpt; rw [if_neg hc]; ring
    exact ⟨p, n - p, hpp, hpq, by omega, hpX⟩
  have hne_m : (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
      (if Nat.Prime p then Real.log (p : ℝ) else 0) *
      (if Nat.Prime (M - 2 * r ^ 2 - p) then Real.log ((M - 2 * r ^ 2 - p : ℕ) : ℝ) else 0)) ≠ 0 :=
    fun h => hr_not_m (Finset.mem_filter.mpr ⟨hr_prs, h⟩)
  have hne_p : (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
      (if Nat.Prime p then Real.log (p : ℝ) else 0) *
      (if Nat.Prime (M + 2 * r ^ 2 - p) then Real.log ((M + 2 * r ^ 2 - p : ℕ) : ℝ) else 0)) ≠ 0 :=
    fun h => hr_not_p (Finset.mem_filter.mpr ⟨hr_prs, h⟩)
  obtain ⟨p, q, hpp, hpq, hpqm, hpX⟩ := hex_pair (M - 2 * r ^ 2) (by omega) hne_m
  obtain ⟨p', q', hpp', hpq', hpqp, hp'X⟩ := hex_pair (M + 2 * r ^ 2) (by omega) hne_p
  refine ⟨r, p, q, p', q', hr_prime, hpp, hpq, hpp', hpq', ?_, by omega, ?_, hpqp, ?_⟩
  · calc (r : ℝ) ≤ 2 * Y := hr_le_2Y
      _ = (1 / 2 : ℝ) * (Real.log m) ^ (5 + δ) := by dsimp only [Y]; ring
      _ ≤ (Real.log m) ^ (5 + δ) := by linarith [Real.rpow_nonneg hLpos.le (5 + δ)]
      _ ≤ (Real.log m) ^ (5 + ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · calc (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hpX
      _ ≤ (1 / 2 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := hX_le
      _ ≤ Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
          have : 0 ≤ Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by positivity
          linarith
      _ ≤ Real.sqrt m * (Real.log m) ^ (15 / 2 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (Real.sqrt_nonneg m)
  · calc (p' : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp'X
      _ ≤ (1 / 2 : ℝ) * Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := hX_le
      _ ≤ Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by
          have : 0 ≤ Real.sqrt m * (Real.log m) ^ (15 / 2 + δ) := by positivity
          linarith
      _ ≤ Real.sqrt m * (Real.log m) ^ (15 / 2 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (Real.sqrt_nonneg m)


end KcPWPS

end
