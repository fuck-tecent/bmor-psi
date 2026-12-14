import Mathlib

-- Zhe Wei (nabla), Higgsinos/goldbach 8e970333, SpectralChen/SingularSeries.lean

theorem Conjectures.Goldbach.ZwsLimit : (by
  classical
  exact
    let F := fun n : ℕ => ∏ i ∈ Finset.range n, if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)
    Filter.Tendsto F Filter.atTop (nhds (⨅ n : ℕ, F n))) := by
  classical
  let a := fun i : ℕ => if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else (1:ℝ)
  have ha (i : ℕ) : 0 ≤ a i ∧ a i ≤ 1 := by
    dsimp [a]
    split
    · have h : 1 ≤ ((i:ℝ)+2)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
      exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h |>.trans (by simp)),
        sub_le_self _ (by positivity)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hp (n : ℕ) : 0 ≤ ∏ i ∈ Finset.range n, a i :=
    Finset.prod_nonneg fun i _ => (ha i).1
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    change (∏ i ∈ Finset.range (n+1), a i) ≤ ∏ i ∈ Finset.range n, a i
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (hp n) (ha n).2
  · exact ⟨0, by rintro _ ⟨n, rfl⟩; exact hp n⟩
