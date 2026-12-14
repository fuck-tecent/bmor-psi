import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base

namespace Mr2016
noncomputable section
open Real Finset

private theorem blk2_log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

private theorem blk2_pow_le_rpow {x y : ℝ} {n : ℕ} {r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (n : ℝ) * Real.log x ≤ Real.log y * r) : x ^ n ≤ y ^ r := by
  rw [← Real.exp_log (pow_pos hx n), Real.log_pow, Real.rpow_def_of_pos hy]
  exact Real.exp_le_exp.mpr h

private theorem blk2_rpow_mul_pow_le {x y : ℝ} {n : ℕ} {r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log y * r + (n : ℝ) * Real.log x ≤ Real.log y) : y ^ r * x ^ n ≤ y := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log (pow_pos hx n), Real.log_pow, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

private theorem blk2_rpow_one_tenth_of_not_le {a b : ℝ} {m : ℕ} (ha1 : 1 ≤ a) (hb : 0 < b)
    (hm : 200 ≤ m) (h : ¬ b ^ 20 ≤ a ^ m) : a ≤ b ^ (1 / 10 : ℝ) := by
  have ha : 0 < a := by linarith only [ha1]
  have hlt : a ^ m < b ^ 20 := lt_of_not_ge h
  have hlog_lt := Real.log_lt_log (pow_pos ha m) hlt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hmR : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (200 : ℝ) * Real.log a ≤ (m : ℝ) * Real.log a :=
    mul_le_mul_of_nonneg_right hmR hloga
  have h2 : Real.log a ≤ Real.log b * (1 / 10 : ℝ) := by
    push_cast at hlog_lt
    linarith only [h1, hlog_lt]
  rw [← Real.exp_log ha, Real.rpow_def_of_pos hb]
  exact Real.exp_le_exp.mpr h2

private theorem blk2_gt_one_of_rpow_51_100 {X H : ℝ} (hH : 1 < H)
    (hHX : H ≤ X ^ (51 / 100 : ℝ)) : 1 < X := by
  have hX_pos : 0 < X := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hneg
    · rw [Real.zero_rpow (by norm_num)] at hHX
      linarith
    · rw [Real.rpow_def_of_neg hneg] at hHX
      have hcos : Real.cos ((51 / 100 : ℝ) * Real.pi) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hprod : Real.exp (Real.log X * (51 / 100 : ℝ)) *
          Real.cos ((51 / 100 : ℝ) * Real.pi) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) hcos
      linarith
  by_contra hle1
  push Not at hle1
  have hrpow : X ^ (51 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hX_pos.le hle1 (by norm_num)
  linarith

private theorem blk2_rpow_1_51_le_1_100 {X H : ℝ} (hH : 1 < H)
    (hHX : H ≤ X ^ (51 / 100 : ℝ)) : H ^ (1 / 51 : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
  have hX1 : 1 < X := blk2_gt_one_of_rpow_51_100 hH hHX
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := by linarith
  have hlog : Real.log H ≤ (51 / 100 : ℝ) * Real.log X := by
    have h1 := Real.log_le_log hHpos hHX
    rw [Real.log_rpow hXpos] at h1
    linarith
  rw [Real.rpow_def_of_pos hHpos, Real.rpow_def_of_pos hXpos]
  exact Real.exp_le_exp.mpr (by linarith)

theorem mrP_mrQ_one {P₁ Q₁ : ℝ} (hP : 0 < P₁) (hQ : 0 < Q₁) :
    mrP P₁ Q₁ 1 = P₁ ∧ mrQ P₁ Q₁ 1 = Q₁ := by
  unfold mrP mrQ
  simp [Real.exp_log hP, Real.exp_log hQ]

theorem mr_scale_order {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁) (j : ℕ) (hj : 1 ≤ j) :
    P₁ ≤ mrP P₁ Q₁ j ∧ mrP P₁ Q₁ j ≤ mrQ P₁ Q₁ j ∧ mrQ P₁ Q₁ j < mrP P₁ Q₁ (j + 1) ∧
      Real.log (mrP P₁ Q₁ j) / Real.log (mrQ P₁ Q₁ j) =
        Real.log P₁ / ((j : ℝ) ^ 2 * Real.log Q₁) := by
  have hPpos : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP
  have hQpos : 0 < Q₁ := lt_of_lt_of_le hPpos hPQ
  have hlogP_ge1 : 1 ≤ Real.log P₁ := (Real.le_log_iff_exp_le hPpos).mpr hP
  have hlogP_le_Q : Real.log P₁ ≤ Real.log Q₁ := Real.log_le_log hPpos hPQ
  have hlogQ_ge1 : 1 ≤ Real.log Q₁ := hlogP_ge1.trans hlogP_le_Q
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjpow_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ hj_ge1
  have hlogQpow_ge1 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ hlogQ_ge1
  have hlogQ_split : Real.log Q₁ ^ j = Real.log Q₁ ^ (j - 1) * Real.log Q₁ := by
    have hjeq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hjeq, pow_succ]
  have hjpow_split : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by
    rw [pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mrP
    conv_lhs => rw [← Real.exp_log hPpos]
    apply Real.exp_le_exp.mpr
    have h1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by
      nlinarith only [hjpow_ge1, hlogQpow_ge1]
    nlinarith only [h1, hlogP_ge1]
  · unfold mrP mrQ
    apply Real.exp_le_exp.mpr
    rw [hjpow_split, hlogQ_split]
    have hj2_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith only [hj_ge1]
    have h1 : (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ ≤
        (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log Q₁ :=
      mul_le_mul_of_nonneg_left hlogP_le_Q (by positivity)
    have h2 : (j : ℝ) ^ (4 * j) * (Real.log Q₁ ^ (j - 1) * Real.log Q₁) ≤
        (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 * (Real.log Q₁ ^ (j - 1) * Real.log Q₁) := by
      have hnn : 0 ≤ (j : ℝ) ^ (4 * j) * (Real.log Q₁ ^ (j - 1) * Real.log Q₁) := by positivity
      calc (j : ℝ) ^ (4 * j) * (Real.log Q₁ ^ (j - 1) * Real.log Q₁)
          = 1 * ((j : ℝ) ^ (4 * j) * (Real.log Q₁ ^ (j - 1) * Real.log Q₁)) := (one_mul _).symm
        _ ≤ (j : ℝ) ^ 2 * ((j : ℝ) ^ (4 * j) * (Real.log Q₁ ^ (j - 1) * Real.log Q₁)) :=
            mul_le_mul_of_nonneg_right hj2_ge1 hnn
        _ = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 * (Real.log Q₁ ^ (j - 1) * Real.log Q₁) := by ring
    linarith only [h1, h2]
  · unfold mrQ mrP
    apply Real.exp_lt_exp.mpr
    have hsub : j + 1 - 1 = j := by omega
    rw [hsub]
    have hpow_lt : (j : ℝ) ^ (4 * j + 2) < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) := by
      have hle1 : (j : ℝ) ^ (4 * j + 2) ≤ ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) :=
        pow_le_pow_left₀ hj_pos.le (by push_cast; linarith only [hj_ge1]) (4 * j + 2)
      have hbase_ge2 : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith only [hj_ge1]
      have hpow_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) := by positivity
      have hlt2 : ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) <
          ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) * ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have hsq_gt1 : (1 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hbase_ge2]
        nlinarith only [hpow_pos, hsq_gt1]
      have hexp : 4 * (j + 1) = (4 * j + 2) + 2 := by omega
      conv_rhs => rw [hexp, pow_add]
      exact lt_of_le_of_lt hle1 hlt2
    have hlogQj_pos : 0 < Real.log Q₁ ^ j := pow_pos (by linarith only [hlogQ_ge1]) j
    have h1 : (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j <
        ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log Q₁ ^ j :=
      mul_lt_mul_of_pos_right hpow_lt hlogQj_pos
    have h2 : ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log Q₁ ^ j ≤
        ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log Q₁ ^ j * Real.log P₁ := by
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log Q₁ ^ j := by positivity
      exact le_mul_of_one_le_right hnn hlogP_ge1
    exact lt_of_lt_of_le h1 h2
  · unfold mrP mrQ
    rw [Real.log_exp, Real.log_exp, hjpow_split, hlogQ_split]
    have hne1 : (j : ℝ) ^ (4 * j) ≠ 0 := by positivity
    have hne2 : Real.log Q₁ ^ (j - 1) ≠ 0 := by positivity
    have hne3 : (j : ℝ) ^ 2 ≠ 0 := by positivity
    have hne4 : Real.log Q₁ ≠ 0 := by linarith only [hlogQ_ge1]
    field_simp [hne1, hne2, hne3, hne4]

theorem mrJ_spec {P₁ Q₁ Y : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁) :
    1 ≤ mrJ P₁ Q₁ Y ∧ Real.log Y ^ 20 ≤ mrP P₁ Q₁ (mrJ P₁ Q₁ Y) ∧
      ∀ j : ℕ, 1 ≤ j → j < mrJ P₁ Q₁ Y → mrP P₁ Q₁ j < Real.log Y ^ 20 := by
  have hPpos : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP
  have hlogP_ge1 : 1 ≤ Real.log P₁ := (Real.le_log_iff_exp_le hPpos).mpr hP
  have hlogQ_ge1 : 1 ≤ Real.log Q₁ := hlogP_ge1.trans (Real.log_le_log hPpos hPQ)
  have hex : ∃ j : ℕ, 1 ≤ j ∧ Real.log Y ^ 20 ≤ mrP P₁ Q₁ j := by
    obtain ⟨j, hj_def⟩ : ∃ j : ℕ, j = ⌊max 1 (Real.log Y ^ 20)⌋₊ + 1 := ⟨_, rfl⟩
    have hj1 : 1 ≤ j := by omega
    refine ⟨j, hj1, ?_⟩
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hlt : max 1 (Real.log Y ^ 20) < (j : ℝ) := by
      rw [hj_def]
      push_cast
      exact Nat.lt_floor_add_one (max 1 (Real.log Y ^ 20))
    have hpow_ge : (j : ℝ) ≤ (j : ℝ) ^ (4 * j) := by
      calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ hj_ge1 (by omega)
    have hjpow_nn : (0 : ℝ) ≤ (j : ℝ) ^ (4 * j) := by positivity
    have hlogQpow : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ hlogQ_ge1
    have h1 : (j : ℝ) ^ (4 * j) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) :=
      le_mul_of_one_le_right hjpow_nn hlogQpow
    have h2 : (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) ≤
        (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ :=
      le_mul_of_one_le_right (mul_nonneg hjpow_nn (by linarith only [hlogQpow])) hlogP_ge1
    have hexp_arg : (j : ℝ) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ :=
      hpow_ge.trans (h1.trans h2)
    unfold mrP
    calc Real.log Y ^ 20
        ≤ max 1 (Real.log Y ^ 20) := le_max_right _ _
      _ ≤ (j : ℝ) := hlt.le
      _ ≤ (j : ℝ) + 1 := by linarith only
      _ ≤ Real.exp (j : ℝ) := Real.add_one_le_exp (j : ℝ)
      _ ≤ Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) :=
          Real.exp_le_exp.mpr hexp_arg
  have hJeq : mrJ P₁ Q₁ Y = Nat.find hex := by
    unfold mrJ
    simp only [hex, ↓reduceDIte]
  rw [hJeq]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, ?_⟩
  intro j hj1 hjlt
  have hnot := Nat.find_min hex hjlt
  push Not at hnot
  exact hnot hj1

theorem mrT0_bounds :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ P₁ Q₁ Y : ℝ, Y₀ ≤ Y → Real.exp 1 ≤ P₁ → P₁ ≤ Q₁ →
      ((Real.log Y ^ 20 ≤ P₁ ∧ Q₁ ≤ Y ^ (1 / 100 : ℝ)) ∨
        Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ)) →
      Real.log Y ^ 20 ≤ mrT0 P₁ Q₁ Y ∧ mrT0 P₁ Q₁ Y ≤ Y ^ (1 / 100 : ℝ) := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 8000 * Real.exp 2 := ⟨_, rfl⟩
  have hM_ge : 8000 ≤ M := by
    have he2 : (1 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    rw [hM_def]
    nlinarith only [he2]
  have hM_pos : 0 < M := by linarith only [hM_ge]
  obtain ⟨Y₀, hY₀_def⟩ : ∃ Y₀ : ℝ, Y₀ = Real.exp (M ^ 10) := ⟨_, rfl⟩
  have hY₀_ge1 : 1 ≤ Y₀ := by
    rw [hY₀_def]
    have hnn : 0 ≤ M ^ 10 := by positivity
    linarith only [hnn, Real.add_one_le_exp (M ^ 10)]
  refine ⟨Y₀, hY₀_ge1, ?_⟩
  intro P₁ Q₁ Y hY hP hPQ hcases
  have hPpos : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP
  have hQpos : 0 < Q₁ := lt_of_lt_of_le hPpos hPQ
  have hYpos : 0 < Y := by linarith only [hY₀_ge1, hY]
  have hJspec := mrJ_spec (Y := Y) hP hPQ
  have hJ1 : 1 ≤ mrJ P₁ Q₁ Y := hJspec.1
  have hord := mr_scale_order hP hPQ (mrJ P₁ Q₁ Y) hJ1
  refine ⟨hJspec.2.1.trans hord.2.1, ?_⟩
  rcases hcases with ⟨hlogY_le_P₁, hQ₁_le⟩ | hlogQ₁_le
  · have hJ_eq1 : mrJ P₁ Q₁ Y = 1 := by
      by_contra hne
      have hlt : 1 < mrJ P₁ Q₁ Y := by omega
      have hbad := hJspec.2.2 1 (le_refl 1) hlt
      rw [(mrP_mrQ_one hPpos hQpos).1] at hbad
      linarith only [hbad, hlogY_le_P₁]
    unfold mrT0
    rw [hJ_eq1, (mrP_mrQ_one hPpos hQpos).2]
    exact hQ₁_le
  · have hL_ge : M ^ 10 ≤ Real.log Y := by
      rw [Real.le_log_iff_exp_le hYpos, ← hY₀_def]
      exact hY
    have hL_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hL_ge
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.log Y ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
    have ht_pos : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hL_pos _
    have ht10 : t ^ 10 = Real.log Y := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      norm_num
    have ht_ge_M : M ≤ t := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) ht_pos.le
      rw [ht10]
      exact hL_ge
    have ht_ge_8000 : 8000 ≤ t := hM_ge.trans ht_ge_M
    have hlogP_ge1 : 1 ≤ Real.log P₁ := (Real.le_log_iff_exp_le hPpos).mpr hP
    have hlogQ_ge1 : 1 ≤ Real.log Q₁ := hlogP_ge1.trans (Real.log_le_log hPpos hPQ)
    have hA_le_t : Real.log Q₁ ≤ t := by rw [ht]; exact hlogQ₁_le
    unfold mrT0 mrQ
    rw [Real.rpow_def_of_pos hYpos]
    apply Real.exp_le_exp.mpr
    rcases eq_or_lt_of_le hJ1 with hJeq | hJgt
    · rw [← hJeq]
      simp only [Nat.cast_one, one_pow, one_mul, pow_one]
      have ht9 : (100 : ℝ) ≤ t ^ 9 := by
        have ht1 : (1 : ℝ) ≤ t := by linarith only [ht_ge_8000]
        calc (100 : ℝ) ≤ t := by linarith only [ht_ge_8000]
          _ = t ^ 1 := (pow_one t).symm
          _ ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
      calc Real.log Q₁
          ≤ t := hA_le_t
        _ ≤ (1 / 100 : ℝ) * t ^ 10 := by
            have hmul : 100 * t ≤ t ^ 9 * t := mul_le_mul_of_nonneg_right ht9 ht_pos.le
            have hp : t ^ 9 * t = t ^ 10 := by ring
            linarith only [hmul, hp]
        _ = Real.log Y * (1 / 100 : ℝ) := by rw [ht10]; ring
    · obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = mrJ P₁ Q₁ Y - 1 := ⟨_, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hJeq : mrJ P₁ Q₁ Y = k + 1 := by omega
      have hk_lt : k < mrJ P₁ Q₁ Y := by omega
      have hP_lt : mrP P₁ Q₁ k < Real.log Y ^ 20 := hJspec.2.2 k hk1 hk_lt
      have hlog_lt : (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁ <
          20 * Real.log (Real.log Y) := by
        have hpos1 : 0 < mrP P₁ Q₁ k := Real.exp_pos _
        have h1 := Real.log_lt_log hpos1 hP_lt
        unfold mrP at h1
        rw [Real.log_exp, Real.log_pow] at h1
        exact_mod_cast h1
      have hcore : (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) ≤ 20 * Real.log (Real.log Y) := by
        have hnn : 0 ≤ (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) := by positivity
        have h1 : (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) ≤
            (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁ :=
          le_mul_of_one_le_right hnn hlogP_ge1
        linarith only [h1, hlog_lt]
      have hlogL_ge1 : 1 ≤ Real.log (Real.log Y) := by
        rw [Real.le_log_iff_exp_le hL_pos]
        have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have hM10 : (3 : ℝ) ≤ M ^ 10 := by
          have h3M : (3 : ℝ) ≤ M := by linarith only [hM_ge]
          calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
            _ ≤ 3 ^ 10 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ M ^ 10 := pow_le_pow_left₀ (by norm_num) h3M 10
        linarith only [he1, hM10, hL_ge]
      have hk1_pow6 : ((k + 1 : ℕ) : ℝ) ^ 6 ≤ 64 * (20 * Real.log (Real.log Y)) := by
        rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_ge2
        · rw [← hk_eq1]
          norm_num
          linarith only [hlogL_ge1]
        · have hk_ge1_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk6_le : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ (4 * k) :=
            pow_le_pow_right₀ hk_ge1_R (by omega)
          have hlogQpow : (1 : ℝ) ≤ Real.log Q₁ ^ (k - 1) := one_le_pow₀ hlogQ_ge1
          have hk6_bd : (k : ℝ) ^ 6 ≤ 20 * Real.log (Real.log Y) := by
            have h1 : (k : ℝ) ^ (4 * k) ≤ (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) :=
              le_mul_of_one_le_right (by positivity) hlogQpow
            linarith only [hk6_le, h1, hcore]
          have hk_le2k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith only [hk_ge1_R]
          calc ((k + 1 : ℕ) : ℝ) ^ 6
              ≤ (2 * (k : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le2k 6
            _ = 64 * (k : ℝ) ^ 6 := by ring
            _ ≤ 64 * (20 * Real.log (Real.log Y)) := by linarith only [hk6_bd]
      have hratio : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (4 * k) ≤ Real.exp 4 := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 := by
            push_cast
            field_simp [hk_pos.ne']
            ring
          rw [heq]
          exact Real.add_one_le_exp (1 / (k : ℝ))
        calc (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (4 * k)
            ≤ (Real.exp (1 / (k : ℝ))) ^ (4 * k) :=
              pow_le_pow_left₀ (by positivity) hstep (4 * k)
          _ = Real.exp ((4 * k : ℕ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp 4 := by
              congr 1
              push_cast
              field_simp [hk_pos.ne']
      have hlogL_le : Real.log (Real.log Y) ≤ 5 * t ^ 2 := by
        have h1 := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 5)
        have h2 : Real.log Y ^ (1 / 5 : ℝ) = t ^ 2 := by
          rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
          norm_num
        rw [h2] at h1
        linarith only [h1]
      have hM2_le_t4 : 64000000 * Real.exp 4 ≤ t ^ 4 := by
        have hM2 : M ^ 2 = 64000000 * Real.exp 4 := by
          rw [hM_def, mul_pow, ← Real.exp_nat_mul]
          norm_num
        have ht1 : (1 : ℝ) ≤ t := by linarith only [ht_ge_8000]
        have ht2_le_t4 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
        have hM2_le_t2 : M ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hM_pos.le ht_ge_M 2
        linarith only [hM2, ht2_le_t4, hM2_le_t2]
      rw [hJeq]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfactor :
          ((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1) + 2) * Real.log Q₁ ^ (k + 1) =
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (4 * k) * ((k + 1 : ℕ) : ℝ) ^ 6 *
              Real.log Q₁ ^ 2 * ((k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1)) := by
        have hA_split : Real.log Q₁ ^ (k + 1) = Real.log Q₁ ^ 2 * Real.log Q₁ ^ (k - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hk_split : ((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1) + 2) =
            ((k + 1 : ℕ) : ℝ) ^ (4 * k) * ((k + 1 : ℕ) : ℝ) ^ 6 := by
          have hexp : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
          rw [hexp, pow_add]
        rw [hA_split, hk_split, div_pow]
        field_simp [hk_pos.ne']
      rw [hfactor]
      have hA2_le : Real.log Q₁ ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hlogQ_ge1]) hA_le_t 2
      have hlogL2 : Real.log (Real.log Y) ^ 2 ≤ 25 * t ^ 4 := by
        have hsq := pow_le_pow_left₀ (by linarith only [hlogL_ge1]) hlogL_le 2
        linarith only [hsq]
      have hprod1 :
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (4 * k) * ((k + 1 : ℕ) : ℝ) ^ 6 ≤
            Real.exp 4 * (64 * (20 * Real.log (Real.log Y))) :=
        mul_le_mul hratio hk1_pow6 (by positivity) (Real.exp_pos 4).le
      have hprod2 :
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (4 * k) * ((k + 1 : ℕ) : ℝ) ^ 6 * Real.log Q₁ ^ 2 ≤
            Real.exp 4 * (64 * (20 * Real.log (Real.log Y))) * t ^ 2 :=
        mul_le_mul hprod1 hA2_le (by positivity) (by positivity)
      have hprod3 :
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (4 * k) * ((k + 1 : ℕ) : ℝ) ^ 6 * Real.log Q₁ ^ 2 *
            ((k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1)) ≤
            Real.exp 4 * (64 * (20 * Real.log (Real.log Y))) * t ^ 2 *
              (20 * Real.log (Real.log Y)) :=
        mul_le_mul hprod2 hcore (by positivity) (by positivity)
      have hprod4 :
          Real.exp 4 * (64 * (20 * Real.log (Real.log Y))) * t ^ 2 *
              (20 * Real.log (Real.log Y)) ≤
            640000 * Real.exp 4 * t ^ 6 := by
        have heq : Real.exp 4 * (64 * (20 * Real.log (Real.log Y))) * t ^ 2 *
            (20 * Real.log (Real.log Y)) =
            25600 * Real.exp 4 * t ^ 2 * Real.log (Real.log Y) ^ 2 := by ring
        rw [heq]
        have hmul : 25600 * Real.exp 4 * t ^ 2 * Real.log (Real.log Y) ^ 2 ≤
            25600 * Real.exp 4 * t ^ 2 * (25 * t ^ 4) :=
          mul_le_mul_of_nonneg_left hlogL2 (by positivity)
        linarith only [hmul]
      have hprod5 : 640000 * Real.exp 4 * t ^ 6 ≤ Real.log Y * (1 / 100 : ℝ) := by
        rw [← ht10]
        have hmul : (64000000 * Real.exp 4) * t ^ 6 ≤ t ^ 4 * t ^ 6 :=
          mul_le_mul_of_nonneg_right hM2_le_t4 (by positivity)
        have hp : t ^ 4 * t ^ 6 = t ^ 10 := by ring
        linarith only [hmul, hp]
      exact hprod3.trans (hprod4.trans hprod5)

theorem s1_params (P₀ ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ X₀ : ℝ, 4 ≤ H₀ ∧ 1 ≤ X₀ ∧ ∀ X h : ℝ, X₀ ≤ X → H₀ ≤ h → h ≤ X ^ (51 / 100 : ℝ) →
      P₀ ≤ s1P h ∧ 10 ≤ s1P h ∧ s1P h ≤ s1Q h X ∧ Real.log (s1Q h X) ^ 800 ≤ s1P h ∧
      ((Real.log X ^ 20 ≤ s1P h ∧ s1Q h X ≤ X ^ (1 / 100 : ℝ)) ∨
        Real.log (s1Q h X) ≤ Real.log X ^ (1 / 10 : ℝ)) ∧
      s1Q h X ≤ (⌊h⌋₊ : ℝ) ∧ s1P h ^ (-(1 / 50 : ℝ)) ≤ ε ∧
      Real.log (s1P h) / Real.log (s1Q h X) ≤ ε := by
  obtain ⟨L₀, hL₀_def⟩ :
      ∃ L₀ : ℝ, L₀ = max 10 (max P₀ (max ((816000 : ℝ) ^ 2) (max ε⁻¹ ((816000 / ε) ^ 2)))) :=
    ⟨_, rfl⟩
  have hL₀_ge10 : 10 ≤ L₀ := by rw [hL₀_def]; exact le_max_left _ _
  have hL₀_geP₀ : P₀ ≤ L₀ := by
    rw [hL₀_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₀_ge816 : (816000 : ℝ) ^ 2 ≤ L₀ := by
    rw [hL₀_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hL₀_geinv : ε⁻¹ ≤ L₀ := by
    rw [hL₀_def]
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hL₀_geeps : (816000 / ε) ^ 2 ≤ L₀ := by
    rw [hL₀_def]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨H₀, hH₀_def⟩ : ∃ H₀ : ℝ, H₀ = Real.exp L₀ := ⟨_, rfl⟩
  have hH₀_ge4 : 4 ≤ H₀ := by
    rw [hH₀_def]
    linarith only [hL₀_ge10, Real.add_one_le_exp L₀]
  refine ⟨H₀, 1, hH₀_ge4, le_refl 1, ?_⟩
  intro X h hX hh hhX
  have hh_ge4 : 4 ≤ h := hH₀_ge4.trans hh
  have hh_pos : 0 < h := by linarith only [hh_ge4]
  have hX1 : 1 < X := blk2_gt_one_of_rpow_51_100 (by linarith only [hh_ge4]) hhX
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hL_ge : L₀ ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le hh_pos, ← hH₀_def]
    exact hh
  have hL_ge10 : 10 ≤ Real.log h := hL₀_ge10.trans hL_ge
  have hL_ge1 : 1 ≤ Real.log h := by linarith only [hL_ge10]
  have hL_pos : 0 < Real.log h := by linarith only [hL_ge10]
  have hQ_lo : h ^ (1 / 51 : ℝ) ≤ s1Q h X := by
    unfold s1Q
    refine le_min ?_ (blk2_rpow_1_51_le_1_100 (by linarith only [hh_ge4]) hhX)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hh_ge4]) (by norm_num)
  have hQ_pos : 0 < s1Q h X := lt_of_lt_of_le (Real.rpow_pos_of_pos hh_pos _) hQ_lo
  have hQ_le_sqrt : s1Q h X ≤ Real.sqrt h := min_le_left _ _
  have hQ_le_X : s1Q h X ≤ X ^ (1 / 100 : ℝ) := min_le_right _ _
  have hQ_le_h : s1Q h X ≤ h := by
    have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh_pos.le
    have hnn : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have h1 : Real.sqrt h ≤ h := by nlinarith only [hsq, hnn, hh_ge4]
    exact hQ_le_sqrt.trans h1
  have hlogQ_lo : (1 / 51 : ℝ) * Real.log h ≤ Real.log (s1Q h X) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hh_pos _) hQ_lo
    rw [Real.log_rpow hh_pos] at h1
    linarith only [h1]
  have hlogQ_pos : 0 < Real.log (s1Q h X) := by linarith only [hlogQ_lo, hL_pos]
  have hlogQ_hi : Real.log (s1Q h X) ≤ Real.log h := Real.log_le_log hQ_pos hQ_le_h
  have hL_le_s1P : Real.log h ≤ s1P h := by
    unfold s1P
    calc Real.log h = Real.log h ^ 1 := (pow_one _).symm
      _ ≤ Real.log h ^ 8000 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have hP_le_Q : s1P h ≤ s1Q h X := by
    have hsqrtL_ge : (816000 : ℝ) ≤ Real.sqrt (Real.log h) :=
      Real.le_sqrt_of_sq_le (hL₀_ge816.trans hL_ge)
    have hlogL : Real.log (Real.log h) ≤ 2 * Real.sqrt (Real.log h) :=
      blk2_log_le_two_sqrt hL_pos.le
    have hsq : Real.sqrt (Real.log h) * Real.sqrt (Real.log h) = Real.log h :=
      Real.mul_self_sqrt hL_pos.le
    have h8000 : ((8000 : ℕ) : ℝ) * Real.log (Real.log h) ≤ Real.log h * (1 / 51 : ℝ) := by
      have hnn : 0 ≤ Real.sqrt (Real.log h) := Real.sqrt_nonneg _
      push_cast
      nlinarith only [hsqrtL_ge, hlogL, hsq, hnn]
    have hP_le_rpow : s1P h ≤ h ^ (1 / 51 : ℝ) := by
      unfold s1P
      exact blk2_pow_le_rpow hL_pos hh_pos h8000
    exact hP_le_rpow.trans hQ_lo
  have hlogQ800 : Real.log (s1Q h X) ^ 800 ≤ s1P h := by
    unfold s1P
    calc Real.log (s1Q h X) ^ 800
        ≤ Real.log h ^ 800 := pow_le_pow_left₀ hlogQ_pos.le hlogQ_hi 800
      _ ≤ Real.log h ^ 8000 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have htwo_case :
      (Real.log X ^ 20 ≤ s1P h ∧ s1Q h X ≤ X ^ (1 / 100 : ℝ)) ∨
        Real.log (s1Q h X) ≤ Real.log X ^ (1 / 10 : ℝ) := by
    by_cases hcase : Real.log X ^ 20 ≤ s1P h
    · exact Or.inl ⟨hcase, hQ_le_X⟩
    · right
      exact hlogQ_hi.trans
        (blk2_rpow_one_tenth_of_not_le (m := 8000) hL_ge1 hlogX_pos (by norm_num) hcase)
  have hQ_le_floor : s1Q h X ≤ (⌊h⌋₊ : ℝ) := by
    have hfl : h - 1 < (⌊h⌋₊ : ℝ) := Nat.sub_one_lt_floor h
    have hsqrt_le : Real.sqrt h ≤ h - 1 := by
      have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh_pos.le
      have hge2 : 2 ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by linarith only [hh_ge4])
      nlinarith only [hsq, hge2]
    exact hQ_le_sqrt.trans (hsqrt_le.trans hfl.le)
  have hrpow_eps : s1P h ^ (-(1 / 50 : ℝ)) ≤ ε := by
    unfold s1P
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    have hexp : ((8000 : ℕ) : ℝ) * -(1 / 50 : ℝ) = -((160 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    have hL160 : Real.log h ≤ Real.log h ^ 160 := by
      calc Real.log h = Real.log h ^ 1 := (pow_one _).symm
        _ ≤ Real.log h ^ 160 := pow_le_pow_right₀ hL_ge1 (by norm_num)
    have hinv1 : (Real.log h ^ 160)⁻¹ ≤ (Real.log h)⁻¹ := inv_anti₀ hL_pos hL160
    have hinv2 : (Real.log h)⁻¹ ≤ ε := by
      rw [inv_le_comm₀ hL_pos hε]
      exact hL₀_geinv.trans hL_ge
    exact hinv1.trans hinv2
  have hratio_eps : Real.log (s1P h) / Real.log (s1Q h X) ≤ ε := by
    have hlogP : Real.log (s1P h) = 8000 * Real.log (Real.log h) := by
      unfold s1P
      rw [Real.log_pow]
      norm_num
    rw [hlogP]
    have hlogL : Real.log (Real.log h) ≤ 2 * Real.sqrt (Real.log h) :=
      blk2_log_le_two_sqrt hL_pos.le
    have hsqrt_ge : 816000 / ε ≤ Real.sqrt (Real.log h) :=
      Real.le_sqrt_of_sq_le (hL₀_geeps.trans hL_ge)
    have hsq : Real.sqrt (Real.log h) * Real.sqrt (Real.log h) = Real.log h :=
      Real.mul_self_sqrt hL_pos.le
    rw [div_le_iff₀ hlogQ_pos]
    have h1 : 8000 * Real.log (Real.log h) ≤ 16000 * Real.sqrt (Real.log h) := by
      linarith only [hlogL]
    have h2 : 816000 ≤ Real.sqrt (Real.log h) * ε := (div_le_iff₀ hε).mp hsqrt_ge
    have h3 : 16000 * Real.sqrt (Real.log h) ≤ ε * ((1 / 51 : ℝ) * Real.log h) := by
      have hnn : 0 ≤ Real.sqrt (Real.log h) := Real.sqrt_nonneg _
      have hmul : 816000 * Real.sqrt (Real.log h) ≤ Real.sqrt (Real.log h) * ε * Real.sqrt (Real.log h) :=
        mul_le_mul_of_nonneg_right h2 hnn
      have heq : Real.sqrt (Real.log h) * ε * Real.sqrt (Real.log h) = ε * Real.log h := by
        rw [mul_right_comm, hsq, mul_comm]
      linarith only [hmul, heq]
    have h4 : ε * ((1 / 51 : ℝ) * Real.log h) ≤ ε * Real.log (s1Q h X) :=
      mul_le_mul_of_nonneg_left hlogQ_lo hε.le
    linarith only [h1, h3, h4]
  exact ⟨hL₀_geP₀.trans (hL_ge.trans hL_le_s1P), hL_ge10.trans hL_le_s1P,
    hP_le_Q, hlogQ800, htwo_case, hQ_le_floor, hrpow_eps, hratio_eps⟩

theorem s2_params (P₀ : ℝ) :
    ∃ H₁ C : ℝ, 16 ≤ H₁ ∧ 0 < C ∧ ∀ X H : ℝ, H₁ ≤ H → H ≤ X ^ (51 / 100 : ℝ) →
      P₀ ≤ s2P H ∧ 10 ≤ s2P H ∧ wPar H ≤ s2P H ∧ s2P H ≤ s2Q H X ∧
      Real.log (s2Q H X) ^ 800 ≤ s2P H ∧
      ((Real.log X ^ 20 ≤ s2P H ∧ s2Q H X ≤ X ^ (1 / 100 : ℝ)) ∨
        Real.log (s2Q H X) ≤ Real.log X ^ (1 / 10 : ℝ)) ∧
      s2Q H X ≤ H / wPar H ^ 3 ∧ 1 ≤ wPar H ∧ wPar H ≤ H ∧
      Real.log (s2P H) / Real.log (s2Q H X) ≤ C * dlt H := by
  obtain ⟨L₁, hL₁_def⟩ : ∃ L₁ : ℝ, L₁ = max 16 (max P₀ ((612000 : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hL₁_ge16 : 16 ≤ L₁ := by rw [hL₁_def]; exact le_max_left _ _
  have hL₁_geP₀ : P₀ ≤ L₁ := by
    rw [hL₁_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₁_ge612 : (612000 : ℝ) ^ 2 ≤ L₁ := by
    rw [hL₁_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨H₁, hH₁_def⟩ : ∃ H₁ : ℝ, H₁ = Real.exp L₁ := ⟨_, rfl⟩
  have hH₁_ge16 : 16 ≤ H₁ := by
    rw [hH₁_def]
    linarith only [hL₁_ge16, Real.add_one_le_exp L₁]
  refine ⟨H₁, 306000, hH₁_ge16, by norm_num, ?_⟩
  intro X H hH hHX
  have hH_ge16 : 16 ≤ H := hH₁_ge16.trans hH
  have hH_pos : 0 < H := by linarith only [hH_ge16]
  have hX1 : 1 < X := blk2_gt_one_of_rpow_51_100 (by linarith only [hH_ge16]) hHX
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hL_ge : L₁ ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hH_pos, ← hH₁_def]
    exact hH
  have hL_ge16 : 16 ≤ Real.log H := hL₁_ge16.trans hL_ge
  have hL_ge1 : 1 ≤ Real.log H := by linarith only [hL_ge16]
  have hL_pos : 0 < Real.log H := by linarith only [hL_ge16]
  have hsqrtL_ge : (612000 : ℝ) ≤ Real.sqrt (Real.log H) :=
    Real.le_sqrt_of_sq_le (hL₁_ge612.trans hL_ge)
  have hlogL_le : Real.log (Real.log H) ≤ 2 * Real.sqrt (Real.log H) :=
    blk2_log_le_two_sqrt hL_pos.le
  have hsq : Real.sqrt (Real.log H) * Real.sqrt (Real.log H) = Real.log H :=
    Real.mul_self_sqrt hL_pos.le
  have hw_ge1 : 1 ≤ wPar H := by
    unfold wPar
    exact one_le_pow₀ hL_ge1
  have hw_pos : 0 < wPar H := by linarith only [hw_ge1]
  have hQ_lo : H ^ (1 / 51 : ℝ) ≤ s2Q H X := by
    unfold s2Q
    refine le_min ?_ (blk2_rpow_1_51_le_1_100 (by linarith only [hH_ge16]) hHX)
    have h60 : Real.log H * (1 / 51 : ℝ) + ((60 : ℕ) : ℝ) * Real.log (Real.log H) ≤ Real.log H := by
      have hnn : 0 ≤ Real.sqrt (Real.log H) := Real.sqrt_nonneg _
      push_cast
      nlinarith only [hsqrtL_ge, hlogL_le, hsq, hnn]
    rw [le_div_iff₀ (pow_pos hw_pos 3)]
    have hw3 : wPar H ^ 3 = Real.log H ^ 60 := by
      unfold wPar
      rw [← pow_mul]
    rw [hw3]
    exact blk2_rpow_mul_pow_le hL_pos hH_pos h60
  have hQ_pos : 0 < s2Q H X := lt_of_lt_of_le (Real.rpow_pos_of_pos hH_pos _) hQ_lo
  have hQ_le_div : s2Q H X ≤ H / wPar H ^ 3 := min_le_left _ _
  have hQ_le_X : s2Q H X ≤ X ^ (1 / 100 : ℝ) := min_le_right _ _
  have hQ_le_H : s2Q H X ≤ H :=
    hQ_le_div.trans (div_le_self hH_pos.le (one_le_pow₀ hw_ge1))
  have hlogQ_lo : (1 / 51 : ℝ) * Real.log H ≤ Real.log (s2Q H X) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hH_pos _) hQ_lo
    rw [Real.log_rpow hH_pos] at h1
    linarith only [h1]
  have hlogQ_pos : 0 < Real.log (s2Q H X) := by linarith only [hlogQ_lo, hL_pos]
  have hlogQ_hi : Real.log (s2Q H X) ≤ Real.log H := Real.log_le_log hQ_pos hQ_le_H
  have hL_le_s2P : Real.log H ≤ s2P H := by
    unfold s2P
    calc Real.log H = Real.log H ^ 1 := (pow_one _).symm
      _ ≤ Real.log H ^ 6000 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have hw_le_s2P : wPar H ≤ s2P H := by
    unfold wPar s2P
    exact pow_le_pow_right₀ hL_ge1 (by norm_num)
  have hP_le_Q : s2P H ≤ s2Q H X := by
    have h6000 : ((6000 : ℕ) : ℝ) * Real.log (Real.log H) ≤ Real.log H * (1 / 51 : ℝ) := by
      have hnn : 0 ≤ Real.sqrt (Real.log H) := Real.sqrt_nonneg _
      push_cast
      nlinarith only [hsqrtL_ge, hlogL_le, hsq, hnn]
    have hP_le_rpow : s2P H ≤ H ^ (1 / 51 : ℝ) := by
      unfold s2P
      exact blk2_pow_le_rpow hL_pos hH_pos h6000
    exact hP_le_rpow.trans hQ_lo
  have hlogQ800 : Real.log (s2Q H X) ^ 800 ≤ s2P H := by
    unfold s2P
    calc Real.log (s2Q H X) ^ 800
        ≤ Real.log H ^ 800 := pow_le_pow_left₀ hlogQ_pos.le hlogQ_hi 800
      _ ≤ Real.log H ^ 6000 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have htwo_case :
      (Real.log X ^ 20 ≤ s2P H ∧ s2Q H X ≤ X ^ (1 / 100 : ℝ)) ∨
        Real.log (s2Q H X) ≤ Real.log X ^ (1 / 10 : ℝ) := by
    by_cases hcase : Real.log X ^ 20 ≤ s2P H
    · exact Or.inl ⟨hcase, hQ_le_X⟩
    · right
      exact hlogQ_hi.trans
        (blk2_rpow_one_tenth_of_not_le (m := 6000) hL_ge1 hlogX_pos (by norm_num) hcase)
  have hw_le_H : wPar H ≤ H := hw_le_s2P.trans (hP_le_Q.trans hQ_le_H)
  have hratio : Real.log (s2P H) / Real.log (s2Q H X) ≤ 306000 * dlt H := by
    have hlogP : Real.log (s2P H) = 6000 * Real.log (Real.log H) := by
      unfold s2P
      rw [Real.log_pow]
      norm_num
    have hlogL_nn : 0 ≤ Real.log (Real.log H) := Real.log_nonneg hL_ge1
    unfold dlt
    rw [hlogP]
    calc 6000 * Real.log (Real.log H) / Real.log (s2Q H X)
        ≤ 6000 * Real.log (Real.log H) / ((1 / 51 : ℝ) * Real.log H) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogQ_lo
      _ = 306000 * (Real.log (Real.log H) / Real.log H) := by ring
  exact ⟨hL₁_geP₀.trans (hL_ge.trans hL_le_s2P),
    (by linarith only [hL_ge16] : (10 : ℝ) ≤ Real.log H).trans hL_le_s2P,
    hw_le_s2P, hP_le_Q, hlogQ800, htwo_case, hQ_le_div, hw_ge1, hw_le_H, hratio⟩

end
end Mr2016
