import Mathlib

-- Based on Zhe Wei (nabla), Higgsinos/goldbach at 8e970333, SpectralChen/SingularSeries.lean
theorem Conjectures.Goldbach.ZwsEuler : (by
  classical
  exact
    let F := fun n : ℕ => ∏ i ∈ Finset.range n, if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)
    Antitone F ∧ ∀ n : ℕ, 1/2 ≤ F n) := by
  intro F
  have step (n : ℕ) : F (n+1) = F n *
      (if (n+3).Prime then 1 - 1 / ((n:ℝ)+2)^2 else 1) :=
    Finset.prod_range_succ _ n
  have low (n : ℕ) : ((n:ℝ)+2) / (2*(n+1)) ≤ F n := by
    induction n with
    | zero => norm_num [F]
    | succ n ih =>
      rw [step, Nat.cast_succ]
      have h : 0 ≤ 1 - 1 / ((n:ℝ)+2)^2 := by
        rw [sub_nonneg, div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ = ((n:ℝ)+2) / (2*(n+1)) * (1 - 1 / ((n:ℝ)+2)^2) := by
          field_simp
          <;> ring
        _ ≤ _ := by
          apply mul_le_mul ih _ h (le_trans (by positivity) ih)
          split
          · exact le_rfl
          · exact sub_le_self _ (by positivity)
  constructor
  · apply antitone_nat_of_succ_le
    intro n
    rw [step]
    apply mul_le_of_le_one_right (le_trans (by positivity) (low n))
    split
    · exact sub_le_self _ (by positivity)
    · exact le_rfl
  · intro n
    apply le_trans _ (low n)
    rw [le_div_iff₀ (by positivity)]
    linarith
