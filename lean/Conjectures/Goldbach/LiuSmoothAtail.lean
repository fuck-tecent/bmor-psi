import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAtail : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let P := fun (W : ℝ → ℂ) (N : ℕ) => ∑ m ∈ Finset.Icc 1 (N-1), if m.Prime ∧ (N-m).Prime then (V m:ℂ)*V (N-m)*W (m/(N:ℝ))*star (W ((N-m:ℕ)/(N:ℝ))) else 0
    ∀ W, Small W → ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n →
     ‖R W n n-P W n‖ ≤ C*Real.sqrt n*(Real.log n)^3) := by
  classical
  intro Good Small D J V R P W hW
  obtain ⟨B,hB⟩ := hW.1.2.1.exists_bound_of_continuous hW.1.1.continuous
  let K := |B| + 1
  have hK : 0 < K := by unfold K; positivity
  have hw (x : ℝ) : ‖W x‖ ≤ K := (hB x).trans ((le_abs_self B).trans (by unfold K; linarith))
  refine ⟨4*K^2 / Real.log 2, by positivity, ?_⟩
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hn'
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln := h2.trans_le hl
  let S := Finset.Icc 1 (n-1)
  let F (i : ℕ) := if ¬ i.Prime then V i else 0
  have hf (i : ℕ) : 0 ≤ F i := by unfold F; split <;> positivity
  have hs : ∑ i ∈ S, F i ≤ 2*Real.sqrt n*Real.log n := by
    apply le_trans _ (Chebyshev.psi_sub_theta_le (x := n) (by linarith))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := F) (by intro i hi; simp [S] at hi; simp; omega) (fun i _ _ => hf i)
  have hr : ∑ i ∈ S, F (n-i) = ∑ i ∈ S, F i := by
    apply Finset.sum_bij' (fun i _ => n-i) (fun i _ => n-i) <;> simp [S] <;> intros <;> try omega
  have hv (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) : V i ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hi'))
  unfold R P
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, (F i + F (n-i)) * Real.log n * K * K := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h1,h2i⟩ := Finset.mem_Icc.mp hi
      have a : 0 ≤ F i := hf i
      have b : 0 ≤ F (n-i) := hf _
      split_ifs with hp
      · rw [sub_self, norm_zero]; positivity
      rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ V i by positivity), Real.norm_of_nonneg (show 0 ≤ V (n-i) by positivity)]
      have hab : V i * V (n-i) ≤ (F i + F (n-i)) * Real.log n := by
        by_cases h : i.Prime
        · have e : F (n-i) = V (n-i) := if_pos (fun h' => hp ⟨h,h'⟩)
          rw [mul_comm (V i)]
          exact mul_le_mul (e.symm.le.trans (le_add_of_nonneg_left a) : V (n-i) ≤ F i + F (n-i)) (hv i h1 (by omega)) (by positivity) (by positivity)
        · have e : F i = V i := if_pos h
          exact mul_le_mul (e.symm.le.trans (le_add_of_nonneg_right b)) (hv (n-i) (by omega) (by omega)) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul hab (hw _) (by positivity) (by positivity)) (hw _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, hr]
      calc
        _ ≤ (2*Real.sqrt n*Real.log n + 2*Real.sqrt n*Real.log n)*Real.log n*K*K := by gcongr
        _ = 4*K^2 / Real.log 2 * Real.sqrt n * (Real.log n)^2 * Real.log 2 := by field_simp; ring
        _ ≤ 4*K^2 / Real.log 2 * Real.sqrt n * (Real.log n)^2 * Real.log n := by gcongr
        _ = _ := by ring
