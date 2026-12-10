import Mathlib

theorem Conjectures.Goldbach.AlpogeWangRamanujanProfileAbelPrefix : (by
  classical
  exact
    ∀ (N : ℕ) (a : ℕ → ℂ) (ρ : ℕ → ℝ) (M : ℝ),
      0 ≤ M → (∀ j : ℕ, j ≤ N → ‖∑ n ∈ Finset.Icc 1 j, a n‖ ≤ M) →
      ‖∑ n ∈ Finset.Icc 1 N, (ρ n : ℂ)*a n‖ ≤
        M*(|ρ N| + ∑ n ∈ Finset.Ico 1 N, |ρ (n+1)-ρ n|)) := by
  classical
  intro N a ρ M hM hbound
  cases N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, norm_zero,
      Finset.Ico_eq_empty_of_le (by decide : 0 ≤ 1), add_zero]
    exact mul_nonneg hM (abs_nonneg _)
  | succ K =>
    let S : ℕ → ℂ := fun j => ∑ n ∈ Finset.Icc 1 j, a n
    have habel : ∀ m : ℕ,
        (∑ n ∈ Finset.Icc 1 (m + 1), (ρ n : ℂ) * a n) =
          (ρ (m + 1) : ℂ) * S (m + 1) -
            ∑ n ∈ Finset.Ico 1 (m + 1), ((ρ (n + 1) - ρ n : ℝ) : ℂ) * S n := by
      intro m
      induction m with
      | zero =>
        simp [S]
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_Icc : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
        have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot_Ico : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
        have hS : S (m + 2) = S (m + 1) + a (m + 2) := by
          dsimp only [S]
          rw [hIcc, Finset.sum_insert hnot_Icc, add_comm]
        rw [hIcc, Finset.sum_insert hnot_Icc, ih, hIco, Finset.sum_insert hnot_Ico, hS]
        push_cast
        ring
    rw [habel K]
    calc
      ‖(ρ (K + 1) : ℂ) * S (K + 1) -
          ∑ n ∈ Finset.Ico 1 (K + 1), ((ρ (n + 1) - ρ n : ℝ) : ℂ) * S n‖
          ≤ ‖(ρ (K + 1) : ℂ) * S (K + 1)‖ +
              ‖∑ n ∈ Finset.Ico 1 (K + 1), ((ρ (n + 1) - ρ n : ℝ) : ℂ) * S n‖ :=
            norm_sub_le _ _
      _ ≤ ‖(ρ (K + 1) : ℂ) * S (K + 1)‖ +
            ∑ n ∈ Finset.Ico 1 (K + 1), ‖((ρ (n + 1) - ρ n : ℝ) : ℂ) * S n‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = |ρ (K + 1)| * ‖S (K + 1)‖ +
            ∑ n ∈ Finset.Ico 1 (K + 1), |ρ (n + 1) - ρ n| * ‖S n‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |ρ (K + 1)| * M + ∑ n ∈ Finset.Ico 1 (K + 1), |ρ (n + 1) - ρ n| * M := by
            have h1 : |ρ (K + 1)| * ‖S (K + 1)‖ ≤ |ρ (K + 1)| * M :=
              mul_le_mul_of_nonneg_left (hbound (K + 1) le_rfl) (abs_nonneg _)
            have h2 : (∑ n ∈ Finset.Ico 1 (K + 1), |ρ (n + 1) - ρ n| * ‖S n‖) ≤
                ∑ n ∈ Finset.Ico 1 (K + 1), |ρ (n + 1) - ρ n| * M := by
              refine Finset.sum_le_sum ?_
              intro n hn
              exact mul_le_mul_of_nonneg_left
                (hbound n (le_of_lt (Finset.mem_Ico.mp hn).2)) (abs_nonneg _)
            linarith
      _ = M * (|ρ (K + 1)| + ∑ n ∈ Finset.Ico 1 (K + 1), |ρ (n + 1) - ρ n|) := by
            rw [← Finset.sum_mul]
            ring
