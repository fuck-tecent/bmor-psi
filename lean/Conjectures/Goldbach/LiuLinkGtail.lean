import Mathlib

open Real Chebyshev
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log)

private lemma massBound (x : ℝ) (hx : 1 ≤ x) :
    psi x - theta x ≤ 18 * √x := by
  have h (n : ℕ) (hn : 2 ≤ n) : psi (x ^ (1 / (n : ℝ))) ≤ (log 4 + 4) * x.sqrt := by
    grw [psi_le_const_mul_self (by positivity), sqrt_eq_rpow x]; gcongr; norm_cast
  have hl : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [psi_sub_theta_le_psi_add_psi_add_psi x, h 2 (le_refl _), h 3 (by simp),
    h 5 (by simp), mul_le_mul_of_nonneg_right hl (sqrt_nonneg x)]

private lemma logBound (x : ℝ) (hx : 100000000 ≤ x) :
    36 * √x * log x ≤ x / 10 := by
  have hx0 : 0 < x := by linarith
  have hs : 10000 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  have ht := log_le_sub_one_of_pos (show 0 < √x / 2 ^ 13 by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hx0.le, log_pow] at ht
  norm_num at ht
  have hl : log x ≤ √x / 360 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg x), sq_sqrt hx0.le]

theorem Conjectures.Goldbach.LiuLinkGtail : (by
  classical
  exact
    let cutoff : ℕ := 100000000
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let P := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), if m.Prime ∧ (n-m).Prime then
      (V m:ℂ)*V (n-m)*W (m/(n:ℝ))*star (W ((n-m:ℕ)/(n:ℝ))) else 0
    let Tail := ∀ (n : ℕ) [NeZero n], cutoff ≤ n → Even n →
      ‖R W n n-P n‖ ≤ (n:ℝ)/10
    Tail) := by
  intro cutoff w W V R P Tail
  intro n _ hn _
  have hn' : 100000000 ≤ (n : ℝ) := by exact_mod_cast (show 100000000 ≤ n from hn)
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hl := log_nonneg hn1
  have hw (u : ℝ) : ‖W u‖ ≤ 1 := by
    dsimp [W, w]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
    exact (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)
  let b := fun m : ℕ => if ¬ m.Prime then V m else 0
  have hv (m : ℕ) : 0 ≤ V m := vonMangoldt_nonneg
  have hb (m : ℕ) : 0 ≤ b m := by unfold b; split <;> simp [hv]
  have hu (m : ℕ) (hm : 1 ≤ m) (hle : m ≤ n) : V m ≤ log n :=
    vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (show 0 < m from hm)) (by exact_mod_cast hle))
  let s := Finset.Icc 1 (n-1)
  have hs : ∑ m ∈ s, b m ≤ 18 * √(n:ℝ) := by
    apply le_trans _ (massBound n hn1)
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (s := s) (t := Finset.Ioc 0 n) (f := b)
      (by intro m hm; rw [Finset.mem_Ioc]; rw [Finset.mem_Icc] at hm; omega) (fun m _ _ => hb m)
  have he : ∑ m ∈ s, b (n-m) = ∑ m ∈ s, b m := by
    apply Finset.sum_bij' (fun m _ => n-m) (fun m _ => n-m)
    all_goals intros; simp only [s, Finset.mem_Icc] at * <;> first | rfl | omega
  dsimp only [R, P]
  rw [← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ m ∈ s, (b m + b (n-m)) * log n := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      by_cases hp : m.Prime ∧ (n-m).Prime
      · rw [ite_eq_left hp, sub_self, norm_zero]
        exact mul_nonneg (add_nonneg (hb _) (hb _)) hl
      rw [ite_eq_right hp, sub_zero, norm_mul, norm_mul, norm_mul, norm_star,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hv _), abs_of_nonneg (hv _)]
      apply le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hv _) (hv _))
        (norm_nonneg _)) (hw _))
      apply le_trans (mul_le_of_le_one_right (mul_nonneg (hv _) (hv _)) (hw _))
      rcases not_and_or.mp hp with h | h
      · apply le_trans (mul_le_mul_of_nonneg_left (hu (n-m) (by omega) (by omega)) (hv m))
        apply mul_le_mul_of_nonneg_right _ hl
        apply le_add_of_le_of_nonneg _ (hb _); simp [b,h]
      · rw [mul_comm]
        apply le_trans (mul_le_mul_of_nonneg_left (hu m hm1 (by omega)) (hv _))
        apply mul_le_mul_of_nonneg_right _ hl
        rw [add_comm]
        apply le_add_of_le_of_nonneg _ (hb _); simp [b,h]
    _ ≤ 36 * √(n:ℝ) * log n := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, he]
      exact mul_le_mul_of_nonneg_right (by linarith) hl
    _ ≤ _ := logBound n hn'
