import Mathlib

theorem Conjectures.LogRank.McgLower : (by
  classical
  exact
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), ∀ (k : ℕ) (a : Finset (Fin k) → ℝ) (X : Fin m → Finset (Fin k)) (Y : Fin n → Finset (Fin k)),
    let f := fun X : Finset (Fin k) => ∑ S ∈ X.powerset, a S
    let s := (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0)).card
    (∀ i j, M i j = f (X i ∩ Y j)) →
    M.rank ≤ s+1) := by
  classical
  intro m n M k a X Y f s hMij
  let A : Matrix (Finset (Fin k)) (Finset (Fin k)) ℝ :=
    Matrix.of (fun U V => f (U ∩ V))
  have hsub : M = A.submatrix X Y := by
    ext i j
    exact hMij i j
  have hle_A : M.rank ≤ A.rank := by
    rw [hsub]
    exact Matrix.rank_submatrix_le A X Y
  let Z : Matrix (Finset (Fin k)) (Finset (Fin k)) ℝ :=
    Matrix.of (fun U S => if S ⊆ U then 1 else 0)
  let Zinv : Matrix (Finset (Fin k)) (Finset (Fin k)) ℝ :=
    Matrix.of (fun S U => if U ⊆ S then (-1 : ℝ) ^ (S.card - U.card) else 0)
  have hA : A = Z * Matrix.diagonal a * Z.transpose := by
    ext U V
    simp only [A, f, Z, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    have hinner : ∀ S₀ : Finset (Fin k),
        (∑ S : Finset (Fin k), (if S ⊆ U then (1 : ℝ) else 0) * (if S = S₀ then a S else 0)) =
          if S₀ ⊆ U then a S₀ else 0 := by
      intro S₀
      rw [Finset.sum_eq_single S₀]
      · simp
      · intro S _ hSk
        simp [hSk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ S₀))
    simp_rw [hinner]
    have hterm : ∀ S₀ : Finset (Fin k),
        (if S₀ ⊆ U then a S₀ else 0) * (if S₀ ⊆ V then (1 : ℝ) else 0) =
          if S₀ ⊆ U ∩ V then a S₀ else 0 := by
      intro S₀
      by_cases hU : S₀ ⊆ U <;> by_cases hV : S₀ ⊆ V <;> simp [hU, hV, Finset.subset_inter_iff]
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
        · intro U _ hUS
          by_cases hUT : U ⊆ S <;> by_cases hSU : S ⊆ U
          · exact False.elim (hUS (Finset.Subset.antisymm hUT hSU))
          · simp [hSU]
          · simp [hUT]
          · simp [hUT]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ S))
      · simp only [Ne.symm hEq, ↓reduceIte]
        have hne : (T \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hEq
          exact Finset.Subset.antisymm hST (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        obtain ⟨x, hx⟩ := hne
        obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hx
        let B := T.powerset.filter (fun U => S ⊆ U)
        have hfilter : (∑ U : Finset (Fin k),
              (if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) else 0) *
                (if S ⊆ U then (1 : ℝ) else 0)) =
            ∑ U ∈ B, (-1 : ℝ) ^ (T.card - U.card) := by
          rw [← Finset.sum_subset (Finset.subset_univ B)]
          · refine Finset.sum_congr rfl fun U hU => ?_
            simp only [B, Finset.mem_filter, Finset.mem_powerset] at hU
            simp [hU.1, hU.2]
          · intro U _ hUB
            simp only [B, Finset.mem_filter, Finset.mem_powerset, not_and] at hUB
            by_cases hUT : U ⊆ T
            · simp [hUT, hUB hUT]
            · simp [hUT]
        rw [hfilter, ← Finset.sum_filter_add_sum_filter_not B (fun U => x ∈ U)]
        have hbij : ∑ U ∈ B.filter (fun U => x ∈ U), (-1 : ℝ) ^ (T.card - U.card) =
            ∑ U ∈ B.filter (fun U => x ∉ U), (-1 : ℝ) ^ (T.card - (insert x U).card) := by
          refine (Finset.sum_bij (fun U _ => insert x U) ?_ ?_ ?_ ?_).symm
          · intro U hU
            simp only [B, Finset.mem_filter, Finset.mem_powerset] at hU ⊢
            exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hxT, hU.1.1⟩,
              Finset.Subset.trans hU.1.2 (Finset.subset_insert x U)⟩, Finset.mem_insert_self x U⟩
          · intro U1 hU1 U2 hU2 heq
            simp only [Finset.mem_filter] at hU1 hU2
            have h1 := congrArg (fun W => Finset.erase W x) heq
            simpa [Finset.erase_insert hU1.2, Finset.erase_insert hU2.2] using h1
          · intro W hW
            simp only [B, Finset.mem_filter, Finset.mem_powerset] at hW
            refine ⟨W.erase x, ?_, Finset.insert_erase hW.2⟩
            simp only [B, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨⟨Finset.Subset.trans (Finset.erase_subset x W) hW.1.1, ?_⟩,
              Finset.notMem_erase x W⟩
            intro z hz
            exact Finset.mem_erase.mpr ⟨fun hzx => hxS (hzx ▸ hz), hW.1.2 hz⟩
          · intro _ _; rfl
        rw [hbij, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun U hU => ?_
        simp only [B, Finset.mem_filter, Finset.mem_powerset] at hU
        have hsub_ins : insert x U ⊆ T := Finset.insert_subset_iff.mpr ⟨hxT, hU.1.1⟩
        have hcard_le : (insert x U).card ≤ T.card := Finset.card_le_card hsub_ins
        have hcard_ins : (insert x U).card = U.card + 1 := Finset.card_insert_of_notMem hU.2
        have hdiff : T.card - U.card = (T.card - (insert x U).card) + 1 := by omega
        rw [hdiff, pow_succ]
        ring
    · have hTS : T ≠ S := fun h => hST (h ▸ Finset.Subset.refl S)
      simp only [hTS, ↓reduceIte]
      refine Finset.sum_eq_zero fun U _ => ?_
      by_cases hUT : U ⊆ T
      · have hSU : ¬ S ⊆ U := fun h => hST (Finset.Subset.trans h hUT)
        simp [hUT, hSU]
      · simp [hUT]
  have hZdet : IsUnit Z.det := by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have hmul : Zinv.det * Z.det = 1 := by
      rw [← Matrix.det_mul, hZinvZ, Matrix.det_one]
    simp [h] at hmul
  have hZtdet : IsUnit Z.transpose.det := by
    rw [Matrix.det_transpose]
    exact hZdet
  have hArank : A.rank = (Finset.univ.filter (fun S => a S ≠ 0)).card := by
    rw [hA, Matrix.rank_mul_eq_left_of_isUnit_det Z.transpose _ hZtdet,
      Matrix.rank_mul_eq_right_of_isUnit_det Z _ hZdet, Matrix.rank_diagonal]
    convert Fintype.card_subtype (fun S : Finset (Fin k) => a S ≠ 0)
  have hsub_filter : Finset.univ.filter (fun S : Finset (Fin k) => a S ≠ 0) ⊆
      insert ∅ (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0)) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_cases h0 : S = ∅
    · subst h0; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h0, hS⟩)
  have hcard_le : (Finset.univ.filter (fun S : Finset (Fin k) => a S ≠ 0)).card ≤ s + 1 := by
    calc (Finset.univ.filter (fun S : Finset (Fin k) => a S ≠ 0)).card
        ≤ (insert ∅ (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0))).card :=
          Finset.card_le_card hsub_filter
      _ ≤ (Finset.univ.filter (fun S : Finset (Fin k) => S ≠ ∅ ∧ a S ≠ 0)).card + 1 :=
          Finset.card_insert_le _ _
      _ = s + 1 := rfl
  omega
