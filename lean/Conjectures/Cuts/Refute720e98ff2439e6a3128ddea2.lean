import Mathlib

theorem Conjectures.Cuts.Refute720e98ff2439e6a3128ddea2 : ¬ (letI := Classical.propDecidable;
∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
  ∀ (X Y : ℕ), 3 ≤ X → 2 ≤ Y → Y ≤ X →
    let u : ℝ := Real.log (X : ℝ) / Real.log (Y : ℝ);
    (((Finset.Icc 1 X).filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ Y)).card : ℝ) ≤
      C * (X : ℝ) * Real.exp (-c * u * Real.log (u + 1))) := by
  classical
  rintro ⟨C, c, hC, hc, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (max C (Real.exp (2 * Real.log 2 / c))))
  have hk2 : (2 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hCk : C < k := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hexp : Real.exp (2 * Real.log 2 / c) < k := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hlog : 2 * Real.log 2 ≤ Real.log ((k : ℝ) + 1) * c := by
    apply (div_le_iff₀ hc).mp
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith
  have hkp : k < 2 ^ k := Nat.lt_two_pow_self
  have hX : 3 ≤ 2 ^ k := by
    have : 2 < k := by exact_mod_cast hk2
    omega
  have hCpow : C < (2 : ℝ) ^ k := lt_trans hCk (by exact_mod_cast hkp)
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hu : Real.log (((2 : ℕ) ^ k : ℕ) : ℝ) / Real.log (2 : ℝ) = k := by
    push_cast
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hcount := hbound (2 ^ k) 2 hX (by decide) (by omega)
  dsimp only at hcount
  norm_cast at hu
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hu] at hcount
  have hm : 1 ∈ (Finset.Icc 1 (2 ^ k)).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 2) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, ?_⟩
    intro p _ hd
    simp only [Nat.dvd_one] at hd
    omega
  have hone : (1 : ℝ) ≤ (((Finset.Icc 1 (2 ^ k)).filter
      (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 2)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, hm⟩
  have hdecay : Real.exp (-c * (k : ℝ) * Real.log ((k : ℝ) + 1)) ≤
      (((2 : ℝ) ^ k) ^ 2)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    calc
      _ ≤ Real.exp (-(2 * ((k : ℝ) * Real.log 2))) := by
        apply Real.exp_le_exp.mpr
        linarith only [h]
      _ = _ := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_two]
  push_cast at hcount
  have hupper := (hone.trans hcount).trans
    (mul_le_mul_of_nonneg_left hdecay (mul_nonneg hC.le hpow.le))
  rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpow), one_mul, pow_two] at hupper
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hCpow hpow)) hupper
