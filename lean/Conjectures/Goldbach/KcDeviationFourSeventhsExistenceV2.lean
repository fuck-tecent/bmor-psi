import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.ManyPairsCore

open Real Filter

theorem Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2 : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∃ (r p q p' q' : ℕ), Nat.Prime r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime p' ∧ Nat.Prime q' ∧ (r : ℝ) ^ d ≤ (M : ℝ) ^ ((4 : ℝ) / 7) ∧ p + q + 2 * r ^ d = M ∧ |(p : ℝ) - q| ≤ (M : ℝ) ^ ((4 : ℝ) / 7) ∧ p' + q' = M + 2 * r ^ d ∧ |(p' : ℝ) - q'| ≤ (M : ℝ) ^ ((4 : ℝ) / 7)) := by
  classical
  dsimp only
  intro d hd
  set β : ℝ := 14 / 25
  obtain ⟨κ, hκ, M₀, hM₀32, hcore⟩ := KcWPM.window_power_many_pairs_core d hd β (by norm_num) (by norm_num) 5 le_rfl
  obtain ⟨Y₀, hY₀4, hprs⟩ := KcWPM.prs_card_lower_bound
  have hgap : (0 : ℝ) < 4 / 7 - β := by norm_num [β]
  have ev_M : ∀ᶠ m : ℝ in atTop,
      M₀ ≤ m ∧
      (32 : ℝ) ≤ m ∧
      Y₀ ^ d * (2 : ℝ) ^ (d + 5) ≤ m ^ β ∧
      (4 : ℝ) * (Real.log (3 * m) + 1) ≤ m ^ κ ∧
      (2 : ℝ) ≤ m ^ (4 / 7 - β) := by
    have hlog3 : ∀ᶠ m : ℝ in atTop, (4 : ℝ) * (Real.log (3 * m) + 1) ≤ m ^ κ := by
      filter_upwards [KcWPM.eventually_log_pow_le_rpow 8 1 hκ, eventually_ge_atTop (3 : ℝ)] with m hm hm3
      have h3m : Real.log (3 * m) + 1 ≤ 2 * (Real.log m + 1) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have h3 : Real.log 3 ≤ Real.log m := Real.log_le_log (by norm_num) hm3
        linarith
      have hm' : 8 * (Real.log m + 1) ≤ m ^ κ := by simpa only [pow_one] using hm
      linarith
    filter_upwards
      [eventually_ge_atTop M₀,
       eventually_ge_atTop (32 : ℝ),
       KcWPM.eventually_const_le_rpow (Y₀ ^ d * (2 : ℝ) ^ (d + 5)) (by norm_num [β] : (0 : ℝ) < β),
       hlog3,
       KcWPM.eventually_const_le_rpow 2 hgap]
      with m h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨C0, hC0⟩ := Filter.eventually_atTop.mp ev_M
  refine ⟨max C0 32, by linarith [le_max_right C0 32], fun M hMeven hM => ?_⟩
  set m : ℝ := (M : ℝ)
  obtain ⟨hmM0, hm32, hmY0, hmlog, hm2⟩ := hC0 m (le_trans (le_max_left _ _) hM)
  have hm0 : 0 < m := by linarith
  set ℓ : ℝ := Real.log (3 * m)
  set W : ℝ := m ^ β
  set Y : ℝ := ((2 : ℝ) ^ (-(d : ℝ) - 5) * W) ^ (1 / (d : ℝ))
  have hcoreM := hcore M hMeven hmM0
  dsimp only at hcoreM
  have h2W_le : 2 * W ≤ m ^ ((4 : ℝ) / 7) := by
    calc 2 * W = 2 * m ^ β := rfl
      _ ≤ m ^ (4 / 7 - β) * m ^ β := mul_le_mul_of_nonneg_right hm2 (Real.rpow_nonneg hm0.le _)
      _ = m ^ ((4 / 7 - β) + β) := (Real.rpow_add hm0 _ _).symm
      _ = m ^ ((4 : ℝ) / 7) := by ring_nf
  have hYd : Y ^ d * (2 : ℝ) ^ (d + 5) = W := by
    have hc : (2 : ℝ) ^ (-(d : ℝ) - (5 : ℝ)) * (2 : ℝ) ^ (d + 5) = 1 := by
      have : -(d : ℝ) - (5 : ℝ) = -((d + 5 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_mul_cancel₀ (by positivity)
    dsimp only [Y]
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    calc (2 : ℝ) ^ (-(d : ℝ) - 5) * W * (2 : ℝ) ^ (d + 5)
        = ((2 : ℝ) ^ (-(d : ℝ) - 5) * (2 : ℝ) ^ (d + 5)) * W := by ring
      _ = W := by rw [hc, one_mul]
  have hY_ge_Y0 : Y₀ ≤ Y := by
    have hpow : Y₀ ^ d ≤ Y ^ d := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 5) := by positivity
      have hmul : Y₀ ^ d * (2 : ℝ) ^ (d + 5) ≤ Y ^ d * (2 : ℝ) ^ (d + 5) := by
        rw [hYd]; exact hmY0
      exact le_of_mul_le_mul_right hmul h2pos
    exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg (by positivity) _) hpow
  have hprs_low := hprs Y hY_ge_Y0
  have hYpos : 0 < Y := by linarith
  have hW_le_m : W ≤ m :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [β])).trans_eq (Real.rpow_one m)
  have h2Y_le_3m : 2 * Y ≤ 3 * m := by
    have hY1 : 1 ≤ Y := by linarith
    have h1 : Y ≤ Y ^ d := le_self_pow₀ hY1 (by omega)
    have h2 : 2 * Y ^ d ≤ W := by
      rw [← hYd]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 5) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (d + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [pow_nonneg hYpos.le d]
    linarith
  have hlog2Y_le : Real.log (2 * Y) ≤ ℓ := Real.log_le_log (by positivity) h2Y_le_3m
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hℓpos : 0 < ℓ := lt_of_lt_of_le hlog2Y_pos hlog2Y_le
  have hprs_ℓ : Y / (2 * ℓ) ≤ ((KcNPS.prs Y).card : ℝ) := by
    refine le_trans ?_ hprs_low
    exact div_le_div_of_nonneg_left hYpos.le (by positivity) (by linarith)
  have hmk : m ^ (-κ) < 1 / (2 * ℓ) := by
    rw [Real.rpow_neg hm0.le, inv_eq_one_div]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    linarith
  have hbad_lt : ((KcNPS.prs Y).filter (fun r : ℕ => ¬ ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
      W / ℓ ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (n - p) ∧
        |((n - p : ℕ) : ℝ) - m / 2| ≤ W)).card : ℝ))).card < (KcNPS.prs Y).card := by
    have hR : (((KcNPS.prs Y).filter (fun r : ℕ => ¬ ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
        W / ℓ ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (n - p) ∧
          |((n - p : ℕ) : ℝ) - m / 2| ≤ W)).card : ℝ))).card : ℝ) < ((KcNPS.prs Y).card : ℝ) := by
      calc _ ≤ Y * m ^ (-κ) := hcoreM
        _ < Y * (1 / (2 * ℓ)) := mul_lt_mul_of_pos_left hmk hYpos
        _ = Y / (2 * ℓ) := by ring
        _ ≤ ((KcNPS.prs Y).card : ℝ) := hprs_ℓ
    exact_mod_cast hR
  have hex_r : ∃ r ∈ KcNPS.prs Y, ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
      W / ℓ ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (n - p) ∧
        |((n - p : ℕ) : ℝ) - m / 2| ≤ W)).card : ℝ) := by
    by_contra hall
    have heq : (KcNPS.prs Y).filter (fun r : ℕ => ¬ ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
        W / ℓ ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (n - p) ∧
          |((n - p : ℕ) : ℝ) - m / 2| ≤ W)).card : ℝ)) = KcNPS.prs Y := by
      rw [Finset.filter_eq_self]
      intro r hr hgood
      exact hall ⟨r, hr, hgood⟩
    rw [heq] at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨r, hr_mem, hgood⟩ := hex_r
  have hr_prop := (Finset.mem_filter.mp hr_mem).2
  have hr_prime : Nat.Prime r := hr_prop.2.2
  have hr_le_2Y : (r : ℝ) ≤ 2 * Y := hr_prop.2.1
  have hrd_le : (r : ℝ) ^ d ≤ W / 32 := by
    calc (r : ℝ) ^ d ≤ (2 * Y) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le_2Y d
      _ = Y ^ d * (2 : ℝ) ^ (d + 5) / 32 := by rw [mul_pow, pow_add]; norm_num; ring
      _ = W / 32 := by rw [hYd]
  have h2rd_le_M : 2 * r ^ d ≤ M := by
    have hR : ((2 * r ^ d : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      linarith [hrd_le, hW_le_m]
    exact_mod_cast hR
  have hWℓ_pos : (0 : ℝ) < W / ℓ ^ 2 := by positivity
  have hminus_pos : 0 < ((Finset.range (M - 2 * r ^ d + 1)).filter (fun p : ℕ =>
      Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (M - 2 * r ^ d - p) ∧
      |((M - 2 * r ^ d - p : ℕ) : ℝ) - m / 2| ≤ W)).card := by
    have hgt := hWℓ_pos.trans (hgood (M - 2 * r ^ d) (Or.inl rfl))
    exact_mod_cast hgt
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hminus_pos
  have hp_f := Finset.mem_filter.mp hp_mem
  have hp_le : p ≤ M - 2 * r ^ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_f.1)
  have ⟨hp_pr, hp_win, hq_pr, hq_win⟩ := hp_f.2
  have hplus_pos : 0 < ((Finset.range (M + 2 * r ^ d + 1)).filter (fun p : ℕ =>
      Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (M + 2 * r ^ d - p) ∧
      |((M + 2 * r ^ d - p : ℕ) : ℝ) - m / 2| ≤ W)).card := by
    have hgt := hWℓ_pos.trans (hgood (M + 2 * r ^ d) (Or.inr rfl))
    exact_mod_cast hgt
  obtain ⟨p', hp'_mem⟩ := Finset.card_pos.mp hplus_pos
  have hp'_f := Finset.mem_filter.mp hp'_mem
  have hp'_le : p' ≤ M + 2 * r ^ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'_f.1)
  have ⟨hp'_pr, hp'_win, hq'_pr, hq'_win⟩ := hp'_f.2
  refine ⟨r, p, M - 2 * r ^ d - p, p', M + 2 * r ^ d - p',
    hr_prime, hp_pr, hq_pr, hp'_pr, hq'_pr, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hrd_le, h2W_le, Real.rpow_nonneg hm0.le β]
  · omega
  · calc |(p : ℝ) - ((M - 2 * r ^ d - p : ℕ) : ℝ)|
        = |((p : ℝ) - m / 2) - (((M - 2 * r ^ d - p : ℕ) : ℝ) - m / 2)| := by ring_nf
      _ ≤ |(p : ℝ) - m / 2| + |((M - 2 * r ^ d - p : ℕ) : ℝ) - m / 2| := abs_sub _ _
      _ ≤ W + W := add_le_add hp_win hq_win
      _ = 2 * W := by ring
      _ ≤ m ^ ((4 : ℝ) / 7) := h2W_le
  · omega
  · calc |(p' : ℝ) - ((M + 2 * r ^ d - p' : ℕ) : ℝ)|
        = |((p' : ℝ) - m / 2) - (((M + 2 * r ^ d - p' : ℕ) : ℝ) - m / 2)| := by ring_nf
      _ ≤ |(p' : ℝ) - m / 2| + |((M + 2 * r ^ d - p' : ℕ) : ℝ) - m / 2| := abs_sub _ _
      _ ≤ W + W := add_le_add hp'_win hq'_win
      _ = 2 * W := by ring
      _ ≤ m ^ ((4 : ℝ) / 7) := h2W_le
