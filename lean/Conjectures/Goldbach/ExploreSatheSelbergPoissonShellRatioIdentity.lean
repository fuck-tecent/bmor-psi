import Mathlib

theorem Conjectures.Goldbach.ExploreSatheSelbergPoissonShellRatioIdentity : (letI := Classical.propDecidable;
∀ (L : ℝ) (k : ℕ), 0 < L → 1 ≤ k → let w := fun j : ℕ => L ^ (j - 1) / (Nat.factorial (j - 1) : ℝ); w (k + 1) = (L / (k : ℝ)) * w k ∧ (w k ≤ w (k + 1) ↔ (k : ℝ) ≤ L) ∧ (∀ m : ℕ, Finset.sum (Finset.Icc 1 m) w ≤ Real.exp L)) := by
  intro L k hL hk w
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hw : ∀ i : ℕ, w (i + 1) = L ^ i / (Nat.factorial i : ℝ) := by
    intro i
    show L ^ (i + 1 - 1) / (Nat.factorial (i + 1 - 1) : ℝ) = _
    rw [Nat.add_sub_cancel]
  have hfpos : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hrec : w (j + 1 + 1) = (L / ((j + 1 : ℕ) : ℝ)) * w (j + 1) := by
    rw [hw, hw, Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm, pow_succ']
  have hpos : 0 < w (j + 1) := by
    rw [hw]
    exact div_pos (pow_pos hL _) hfpos
  refine ⟨hrec, ?_, ?_⟩
  · rw [hrec, le_mul_iff_one_le_left hpos, one_le_div hjpos]
  · intro m
    have hs : Finset.sum (Finset.Icc 1 m) w = ∑ i ∈ Finset.range m, L ^ i / (Nat.factorial i : ℝ) := by
      induction m with
      | zero => rfl
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
        first | rw [hw] | rw [Nat.add_sub_cancel] | simp only [Nat.add_sub_cancel]
    rw [hs]
    exact Real.sum_le_exp_of_nonneg hL.le m
