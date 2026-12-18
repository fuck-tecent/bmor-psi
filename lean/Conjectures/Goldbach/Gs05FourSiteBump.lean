import Mathlib

theorem Conjectures.Goldbach.Gs05FourSiteBump : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i < n, h i ∈ Set.Icc (0:ℝ) 2) → (∃ j : ℕ, 30 ≤ j ∧ j+60 < n ∧ h j = 2 ∧ h (j+30) = 2) → ∃ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i < n, 0 ≤ D (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n))) ∧ ∃ i < n, 1/4 ≤ u i) := by
  dsimp only
  intro n h hh hex
  obtain ⟨j, hj, hn, ha, hb⟩ := hex
  let u : ℕ → ℝ := fun i =>
    if i = j ∨ i = j+30 then 1/4 else
    if i = j-30 ∨ i = j+60 then 1/16 else 0
  have box (i : ℕ) : u i ∈ Set.Icc (0:ℝ) 1 := by
    unfold u
    split_ifs <;> norm_num [Set.mem_Icc]
  have a : u j = 1/4 := by simp [u]
  have b : u (j+30) = 1/4 := by simp [u]
  have c : u (j-30) = 1/16 := by unfold u; split_ifs <;> first | rfl | omega
  have d : u (j+60) = 1/16 := by unfold u; split_ifs <;> first | rfl | omega
  have back (i : ℕ) (hi : 30 ≤ i) (hi' : i < n) :
      (i+n-30) % n = i-30 := by
    rw [show i+n-30 = i-30+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨u, fun i _ => box i, ?_, j, by omega, le_of_eq a.symm⟩
  intro i hi
  by_cases e : i = j
  · subst i
    rw [back j hj hi, Nat.mod_eq_of_lt (show j+30 < n by omega), a, b, c, ha]
    norm_num
  by_cases f : i = j+30
  · subst i
    rw [back _ (by omega) hi, Nat.mod_eq_of_lt (show j+30+30 < n by omega),
      show j+30+30 = j+60 by omega, Nat.add_sub_cancel, a, b, d, hb]
    norm_num
  by_cases g : i = j-30
  · subst i
    rw [show j-30+30 = j by omega, Nat.mod_eq_of_lt (show j < n by omega), a, c]
    linarith only [(hh _ hi).1, (box ((j-30+n-30) % n)).1]
  by_cases k : i = j+60
  · subst i
    rw [back _ (by omega) hi, show j+60-30 = j+30 by omega, b, d]
    linarith only [(hh _ hi).1, (box ((j+60+30) % n)).1]
  have zero : u i = 0 := by simp [u, e, f, g, k]
  rw [zero]
  simpa using add_nonneg (box ((i+30) % n)).1 (box ((i+n-30) % n)).1
