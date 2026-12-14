import Mathlib

theorem Conjectures.Goldbach.FcxWitness : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    ∀ t ∈ table, ∃ x a y b z c : ℕ, sol x a y b z c ∧ (x^a,y^b,z^c) = t) := by
  intro sol table t ht
  simp only [table, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, 7, 2, 3, 3, 2, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨2, 5, 7, 2, 3, 4, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨13, 2, 7, 3, 2, 9, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨2, 7, 17, 3, 71, 2, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨3, 5, 11, 4, 122, 2, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨17, 7, 76271, 3, 21063928, 2, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨1414, 3, 2213459, 2, 65, 7, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨9262, 3, 15312283, 2, 113, 7, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨43, 8, 96222, 3, 30042907, 2, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
  · refine ⟨33, 8, 1549034, 2, 15613, 3, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide) | rfl
