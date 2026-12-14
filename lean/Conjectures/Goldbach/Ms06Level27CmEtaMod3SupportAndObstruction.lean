import Mathlib

theorem Conjectures.Goldbach.Ms06Level27CmEtaMod3SupportAndObstruction : (letI := Classical.propDecidable;
let P_eta : ℕ → Polynomial ℤ := fun N =>
  Polynomial.X *
    ((Finset.Icc 1 N).prod (fun m =>
      ((1 - Polynomial.X ^ (3 * m)) ^ 2) * ((1 - Polynomial.X ^ (9 * m)) ^ 2)))
let a_cm : ℕ → ℤ := fun n => (P_eta n).coeff n
let F_cm : ℕ → ℝ := fun n => ((a_cm n : ℝ) ^ 2)
let chi3 : ℕ → ℝ := fun n =>
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
a_cm 1 = 1 ∧
(∀ n : ℕ, n % 3 ≠ 1 → a_cm n = 0) ∧
(∀ X : ℕ, (Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => F_cm n * chi3 (n + 3)) =
  (Finset.Icc (1 : ℕ) X).sum F_cm) ∧
(∀ (d X : ℕ), 1 ≤ d → 1 ≤ X →
  |((Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => if d ∣ n then chi3 (n + 3) else 0))| ≤ 1)) := by
  intro P_eta a_cm F_cm chi3
  have hexp : ∀ N : ℕ, (Finset.Icc 1 N).prod (fun m =>
      ((1 - Polynomial.X ^ (3 * m)) ^ 2) * ((1 - Polynomial.X ^ (9 * m)) ^ 2) : ℕ → Polynomial ℤ) =
      Polynomial.expand ℤ 3 ((Finset.Icc 1 N).prod (fun m =>
      ((1 - Polynomial.X ^ m) ^ 2) * ((1 - Polynomial.X ^ (3 * m)) ^ 2))) := by
    intro N
    rw [map_prod]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.expand_X, ← pow_mul]
    ring_nf
  have hzero : ∀ n : ℕ, (n = 0 ∨ ¬ (3 ∣ (n - 1))) → a_cm n = 0 := by
    intro n hn
    simp only [a_cm, P_eta]
    rw [hexp n]
    cases n with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_expand (by norm_num)]
      have : ¬ (3 ∣ k) := by omega
      simp [this]
  have hchi : ∀ a b : ℕ, chi3 (a * b + 3) = chi3 (a + 3) * chi3 (b + 3) := by
    intro a b
    simp only [chi3]
    rw [Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod_right, Nat.mul_mod]
    have h1 : HMod.hMod a 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h2 : HMod.hMod b 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize HMod.hMod a 3 = x at *
    generalize HMod.hMod b 3 = y at *
    interval_cases x <;> interval_cases y <;> norm_num
  have hval : ∀ n : ℕ, chi3 n = 1 ∨ chi3 n = -1 ∨ chi3 n = 0 := by
    intro n
    simp only [chi3]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [a_cm, P_eta]
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp
  · intro n hn
    exact hzero n (by omega)
  · intro X
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : 3 ∣ (n + 2)
    · have : chi3 (n + 3) = 1 := by
        simp only [chi3]
        rw [if_pos (by omega)]
      rw [this, mul_one]
    · have : a_cm n = 0 := hzero n (by omega)
      simp only [F_cm, this]
      simp
  · intro d X hd hX
    have key : ∀ Y : ℕ, (Finset.Icc 1 Y).sum (fun n => if d ∣ n then chi3 (n + 3) else 0) =
        if 3 ∣ (Y / d + 2) then chi3 (d + 3) else 0 := by
      intro Y
      induction Y with
      | zero => norm_num
      | succ Y ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.succ_div]
        by_cases hdv : d ∣ Y + 1
        · obtain ⟨k, hk⟩ := hdv
          have hk2 : k = Y / d + 1 := by
            have : (Y + 1) / d = k := by
              rw [hk]
              exact Nat.mul_div_cancel_left k (by omega)
            rw [Nat.succ_div] at this
            simp [hk] at this
            omega
          have hdv' : d ∣ Y + 1 := ⟨k, hk⟩
          simp only [hdv', if_true]
          rw [hk, hchi, hk2]
          generalize Y / d = j
          by_cases hj0 : 3 ∣ j
          · have hc : chi3 (j + 1 + 3) = 1 := by
              simp only [chi3]
              rw [if_pos (by omega)]
            rw [hc]
            simp only [show ¬ 3 ∣ j + 2 by omega, show 3 ∣ j + 1 + 2 by omega, if_true, if_false]
            ring
          · by_cases hj1 : 3 ∣ (j + 2)
            · have hc : chi3 (j + 1 + 3) = -1 := by
                simp only [chi3]
                rw [if_neg (by omega), if_pos (by omega)]
              rw [hc]
              simp only [hj1, show ¬ 3 ∣ j + 1 + 2 by omega, if_true, if_false]
              ring
            · have hc : chi3 (j + 1 + 3) = 0 := by
                simp only [chi3]
                rw [if_neg (by omega), if_neg (by omega)]
              rw [hc]
              simp only [hj1, show ¬ 3 ∣ j + 1 + 2 by omega, if_true, if_false]
              ring
        · simp [hdv]
    have e : |(Finset.Icc 1 X).sum (fun n => if d ∣ n then chi3 (n + 3) else 0)| ≤ 1 := by
      rw [key X]
      split_ifs
      · rcases hval (d + 3) with h | h | h <;> rw [h] <;> norm_num
      · norm_num
    convert e
