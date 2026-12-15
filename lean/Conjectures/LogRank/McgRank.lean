import Mathlib

theorem Conjectures.LogRank.McgRank : (by
  classical
  exact
    ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    let M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.of (fun X Y => f (X ∩ Y))
    M.rank = (Finset.univ.filter (fun S => a S ≠ 0)).card) := by
  classical
  intro n a f M
  let Z : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
    Matrix.of (fun X S => if S ⊆ X then 1 else 0)
  let Zinv : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
    Matrix.of (fun S X => if X ⊆ S then (-1 : ℝ) ^ (S.card - X.card) else 0)
  have hM : M = Z * Matrix.diagonal a * Z.transpose := by
    ext X Y
    simp only [M, f, Z, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply]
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
  have hZinvZ : Zinv * Z = 1 := by
    ext T S
    simp only [Zinv, Z, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hST : S ⊆ T
    · by_cases hEq : S = T
      · subst hEq
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single S]
        · simp
        · intro X _ hXS
          by_cases hXT : X ⊆ S <;> by_cases hSX : S ⊆ X
          · exact False.elim (hXS (Finset.Subset.antisymm hXT hSX))
          · simp [hSX]
          · simp [hXT]
          · simp [hXT]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ S))
      · have hne : (T \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hEq
          exact Finset.Subset.antisymm hST (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        obtain ⟨x, hx⟩ := hne
        obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hx
        simp only [Ne.symm hEq, ↓reduceIte]
        let A := T.powerset.filter (fun X => S ⊆ X)
        have hfilter : (∑ X : Finset (Fin n),
              (if X ⊆ T then (-1 : ℝ) ^ (T.card - X.card) else 0) *
                (if S ⊆ X then (1 : ℝ) else 0)) =
            ∑ X ∈ A, (-1 : ℝ) ^ (T.card - X.card) := by
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          · refine Finset.sum_congr rfl fun X hX => ?_
            simp only [A, Finset.mem_filter, Finset.mem_powerset] at hX
            simp [hX.1, hX.2]
          · intro X _ hXA
            simp only [A, Finset.mem_filter, Finset.mem_powerset, not_and] at hXA
            by_cases hXT : X ⊆ T
            · simp [hXT, hXA hXT]
            · simp [hXT]
        rw [hfilter, ← Finset.sum_filter_add_sum_filter_not A (fun X => x ∈ X)]
        have hbij : ∑ X ∈ A.filter (fun X => x ∈ X), (-1 : ℝ) ^ (T.card - X.card) =
            ∑ X ∈ A.filter (fun X => x ∉ X), (-1 : ℝ) ^ (T.card - (insert x X).card) := by
          refine (Finset.sum_bij (fun X _ => insert x X) ?_ ?_ ?_ ?_).symm
          · intro X hX
            simp only [A, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
            exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hxT, hX.1.1⟩,
              Finset.Subset.trans hX.1.2 (Finset.subset_insert x X)⟩, Finset.mem_insert_self x X⟩
          · intro X1 hX1 X2 hX2 heq
            simp only [Finset.mem_filter] at hX1 hX2
            have h1 := congrArg (fun Z => Finset.erase Z x) heq
            simpa [Finset.erase_insert hX1.2, Finset.erase_insert hX2.2] using h1
          · intro Y hY
            simp only [A, Finset.mem_filter, Finset.mem_powerset] at hY
            refine ⟨Y.erase x, ?_, Finset.insert_erase hY.2⟩
            simp only [A, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨⟨Finset.Subset.trans (Finset.erase_subset x Y) hY.1.1, ?_⟩,
              Finset.notMem_erase x Y⟩
            intro z hz
            exact Finset.mem_erase.mpr ⟨fun hzx => hxS (hzx ▸ hz), hY.1.2 hz⟩
          · intro _ _; rfl
        rw [hbij, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun X hX => ?_
        simp only [A, Finset.mem_filter, Finset.mem_powerset] at hX
        have hsub_ins : insert x X ⊆ T := Finset.insert_subset_iff.mpr ⟨hxT, hX.1.1⟩
        have hcard_le : (insert x X).card ≤ T.card := Finset.card_le_card hsub_ins
        have hcard_ins : (insert x X).card = X.card + 1 := Finset.card_insert_of_notMem hX.2
        have hdiff : T.card - X.card = (T.card - (insert x X).card) + 1 := by omega
        rw [hdiff, pow_succ]
        ring
    · have hTS : T ≠ S := fun h => hST (h ▸ Finset.Subset.refl S)
      simp only [hTS, ↓reduceIte]
      refine Finset.sum_eq_zero fun X _ => ?_
      by_cases hXT : X ⊆ T
      · have hSX : ¬ S ⊆ X := fun h => hST (Finset.Subset.trans h hXT)
        simp [hXT, hSX]
      · simp [hXT]
  have hZdet : IsUnit Z.det := by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have hmul : Zinv.det * Z.det = 1 := by
      rw [← Matrix.det_mul, hZinvZ, Matrix.det_one]
    simp [h] at hmul
  have hZtdet : IsUnit Z.transpose.det := by
    rw [Matrix.det_transpose]
    exact hZdet
  rw [hM, Matrix.rank_mul_eq_left_of_isUnit_det Z.transpose _ hZtdet,
    Matrix.rank_mul_eq_right_of_isUnit_det Z _ hZdet, Matrix.rank_diagonal]
  convert Fintype.card_subtype (fun S : Finset (Fin n) => a S ≠ 0)
