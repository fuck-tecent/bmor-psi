import Mathlib

theorem Conjectures.LogRank.McgInverse : (by
  classical
  exact
    ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    ∀ T : Finset (Fin n), a T = ∑ X ∈ T.powerset, (-1 : ℝ)^(T.card-X.card)*f X) := by
  classical
  intro n a f T
  have hexp : ∑ X ∈ T.powerset, (-1 : ℝ) ^ (T.card - X.card) * f X =
      ∑ X ∈ T.powerset, ∑ S ∈ T.powerset,
        (if S ⊆ X then (-1 : ℝ) ^ (T.card - X.card) * a S else 0) := by
    refine Finset.sum_congr rfl fun X hX => ?_
    have hXT : X ⊆ T := Finset.mem_powerset.mp hX
    dsimp [f]
    rw [Finset.mul_sum]
    have hsub : X.powerset ⊆ T.powerset := Finset.powerset_mono.mpr hXT
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun S hS => ?_
      simp [Finset.mem_powerset.mp hS]
    · intro S hST hSX
      have hnot : ¬ S ⊆ X := fun h => hSX (Finset.mem_powerset.mpr h)
      simp [hnot]
  rw [hexp, Finset.sum_comm]
  have hinner : ∀ S ∈ T.powerset,
      (∑ X ∈ T.powerset, if S ⊆ X then (-1 : ℝ) ^ (T.card - X.card) * a S else 0) =
        if S = T then a T else 0 := by
    intro S hST
    have hS_sub : S ⊆ T := Finset.mem_powerset.mp hST
    by_cases hEq : S = T
    · subst hEq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single S]
      · simp
      · intro X hXT hXS
        have hnot : ¬ S ⊆ X := by
          intro hSX
          exact hXS (Finset.Subset.antisymm (Finset.mem_powerset.mp hXT) hSX)
        simp [hnot]
      · intro hnot
        exact False.elim (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl S)))
    · simp only [hEq, ↓reduceIte]
      have hne : (T \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hEq
        exact Finset.Subset.antisymm hS_sub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hx
      let A := T.powerset.filter (fun X => S ⊆ X)
      have hfilter : (∑ X ∈ T.powerset, if S ⊆ X then (-1 : ℝ) ^ (T.card - X.card) * a S else 0) =
          (∑ X ∈ A, (-1 : ℝ) ^ (T.card - X.card)) * a S := by
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [hfilter]
      have hzero : ∑ X ∈ A, (-1 : ℝ) ^ (T.card - X.card) = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not A (fun X => x ∈ X)]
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
        have hx_not : x ∉ X := hX.2
        have hsub_ins : insert x X ⊆ T := Finset.insert_subset_iff.mpr ⟨hxT, hX.1.1⟩
        have hcard_le : (insert x X).card ≤ T.card := Finset.card_le_card hsub_ins
        have hcard_ins : (insert x X).card = X.card + 1 := Finset.card_insert_of_notMem hx_not
        have hdiff : T.card - X.card = (T.card - (insert x X).card) + 1 := by omega
        rw [hdiff, pow_succ]
        ring
      rw [hzero, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  simp
