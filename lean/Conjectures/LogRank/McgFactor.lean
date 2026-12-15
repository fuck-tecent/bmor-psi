import Mathlib

theorem Conjectures.LogRank.McgFactor : (by
  classical
  exact
    ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    let M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.of (fun X Y => f (X ∩ Y))
    let Z : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.of (fun X S => if S ⊆ X then 1 else 0)
    M = Z * Matrix.diagonal a * Z.transpose) := by
  classical
  intro n a f M Z
  ext X Y
  simp only [M, f, Z, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hinner : ∀ k : Finset (Fin n),
      (∑ S : Finset (Fin n), (if S ⊆ X then (1 : ℝ) else 0) * (if S = k then a S else 0)) =
        if k ⊆ X then a k else 0 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro S _ hSk
      simp [hSk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  simp_rw [hinner]
  have hterm : ∀ k : Finset (Fin n),
      (if k ⊆ X then a k else 0) * (if k ⊆ Y then (1 : ℝ) else 0) =
        if k ⊆ X ∩ Y then a k else 0 := by
    intro k
    by_cases hX : k ⊆ X <;> by_cases hY : k ⊆ Y <;> simp [hX, hY, Finset.subset_inter_iff]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp [Finset.mem_powerset]
