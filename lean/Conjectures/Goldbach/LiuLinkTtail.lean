import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.LiuLinkTtail : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    let T := fun n : ℕ => ∑ m ∈ Finset.range n, (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ)))
    let Q := fun n : ℕ => ∑ m ∈ Finset.range n, if m.Prime ∧ (m+2).Prime then
      (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ))) else 0
    ∃ M : ℕ, ∀ n : ℕ, M≤n → ‖T n-Q n‖ ≤ (n:ℝ)/8) := by
  classical
  intro V R w W T Q
  have hw (u : ℝ) : ‖W u‖ ≤ 1 := by
    have hn : 0 ≤ w u := mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)
    unfold W
    rw [Complex.norm_real, Real.norm_of_nonneg hn]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  let F (i : ℕ) := if ¬ i.Prime then V i else 0
  have hf (i : ℕ) : 0 ≤ F i := by unfold F; split <;> positivity
  have ha := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : 0 < (1:ℝ)/2)).bound (by norm_num : (0:ℝ) < 1/64)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually ha)
  refine ⟨max M 2, ?_⟩
  intro n hn
  let N := n + 2
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl := Real.log_nonneg hN
  have hlog := hM N (by omega)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hs (a : ℕ) (ha : a ≤ 2) :
      ∑ i ∈ Finset.range n, F (i+a) ≤ 2 * Real.sqrt N * Real.log N := by
    apply le_trans _ (Chebyshev.psi_sub_theta_le hN)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    change _ ≤ ∑ i ∈ Finset.Ioc 0 N, F i
    have hzero : F 0 = 0 := by simp [F, V]
    have he : ∑ i ∈ insert 0 (Finset.Ioc 0 N), F i = ∑ i ∈ Finset.Ioc 0 N, F i := by
      rw [Finset.sum_insert (by simp), hzero, zero_add]
    rw [← he]
    calc
      _ = ∑ i ∈ (Finset.range n).image (fun i => i+a), F i := by
        rw [Finset.sum_image]
        exact fun i _ j _ hij => Nat.add_right_cancel hij
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        simp only [Finset.mem_insert, Finset.mem_Ioc]
        have := Finset.mem_range.mp hj
        omega
  have hs0 : ∑ i ∈ Finset.range n, F i ≤ 2 * Real.sqrt N * Real.log N := by
    simpa using hs 0 (by omega)
  have hs2 := hs 2 le_rfl
  have hv (i : ℕ) (hi : i ≤ N) : V i ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa [V] using hl
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hi))
  unfold T Q
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, (F i + F (i+2)) * Real.log N := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have a := hf i
      have b := hf (i+2)
      split_ifs with hp
      · rw [sub_self, norm_zero]; positivity
      rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ V (i+2) by positivity),
        Real.norm_of_nonneg (show 0 ≤ V i by positivity)]
      have hab : V (i+2) * V i ≤ (F i + F (i+2)) * Real.log N := by
        by_cases h : i.Prime
        · have e : F (i+2) = V (i+2) := if_pos (fun h' => hp ⟨h,h'⟩)
          exact mul_le_mul (e.symm.le.trans (le_add_of_nonneg_left a))
            (hv i (by omega)) (by positivity) (by positivity)
        · have e : F i = V i := if_pos h
          rw [mul_comm (V (i+2))]
          exact mul_le_mul (e.symm.le.trans (le_add_of_nonneg_right b))
            (hv (i+2) (by omega)) (by positivity) (by positivity)
      exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
        ((mul_le_of_le_one_right (by positivity) (hw _)).trans hab)
    _ ≤ (2 * Real.sqrt N * Real.log N + 2 * Real.sqrt N * Real.log N) * Real.log N := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add hs0 hs2) hl
    _ = 4 * Real.sqrt N * (Real.log N)^2 := by ring
    _ ≤ 4 * Real.sqrt N * (1/64 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (N:ℝ)/16 := by
      rw [show 4 * Real.sqrt N * (1/64 * Real.sqrt N) = (Real.sqrt N)^2 / 16 by ring,
        Real.sq_sqrt (by positivity)]
    _ ≤ (n:ℝ)/8 := by
      have hle : (N:ℝ) ≤ 2 * n := by exact_mod_cast (show N ≤ 2*n by omega)
      linarith
