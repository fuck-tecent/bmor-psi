import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerInclusion : (by
  classical
  exact
    ∀ N : ℕ,
    let T := (Finset.Icc 1 (N-1)).filter fun x => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ x = p^k
    let U := (Finset.Icc 1 (N-1)).filter fun x => x ∈ T ∨ N-x ∈ T
    U.card + (T.filter fun x => N-x ∈ T).card = 2*T.card) := by

  classical
  intro N T U
  let T' : Finset ℕ := T.image fun x => N - x
  have hT_sub : ∀ x ∈ T, 1 ≤ x ∧ x ≤ N - 1 := fun x hx =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have hT'_card : T'.card = T.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx1 := hT_sub x hx
    have hy1 := hT_sub y hy
    omega
  have hU_eq : U = T ∪ T' := by
    ext x
    simp only [U, T', Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨N - x, h, by omega⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨hT_sub x hx, Or.inl hx⟩
      · have hy1 := hT_sub y hy
        refine ⟨⟨by omega, by omega⟩, Or.inr ?_⟩
        have hsub : N - (N - y) = y := by omega
        rw [hsub]
        exact hy
  have hI_eq : (T.filter fun x => N - x ∈ T) = T ∩ T' := by
    ext x
    simp only [T', Finset.mem_filter, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hNx⟩
      have hx1 := hT_sub x hx
      exact ⟨hx, N - x, hNx, by omega⟩
    · rintro ⟨hx, y, hy, hxy⟩
      have hy1 := hT_sub y hy
      refine ⟨hx, ?_⟩
      have hsub : N - x = y := by omega
      rw [hsub]
      exact hy
  rw [hU_eq, hI_eq, Finset.card_union_add_card_inter, hT'_card, two_mul]
