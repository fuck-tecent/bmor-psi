import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerSparseExtractor : (by
  classical
  exact
    ∀ N : ℕ,
    let T := (Finset.Icc 1 (N-1)).filter fun x => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ x = p^k
    let S := (Finset.Icc 1 (N-1)).filter fun x =>
      (x.Prime ∨ x ∈ T) ∧ ((N-x).Prime ∨ N-x ∈ T)
    ∀ m : ℕ, 2*T.card + 2*m < S.card →
      m < ((Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime).card) := by
  classical
  intro N T S m hm
  let G := (Finset.Icc 1 (N - 1)).filter fun x => x.Prime ∧ (N - x).Prime
  let U := (Finset.Icc 1 (N - 1)).filter fun x => x ∈ T ∨ N - x ∈ T
  let H := (Finset.range (N + 1)).filter fun x => 2 * x ≤ N ∧ x.Prime ∧ (N - x).Prime
  have hS_sub : S ⊆ G ∪ U := by
    intro x hx
    simp only [S, G, U, Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxI, hx1 | hx1, hx2 | hx2⟩
    · exact Or.inl ⟨hxI, hx1, hx2⟩
    · exact Or.inr ⟨hxI, Or.inr hx2⟩
    · exact Or.inr ⟨hxI, Or.inl hx1⟩
    · exact Or.inr ⟨hxI, Or.inl hx1⟩
  have hU_sub : U ⊆ T ∪ T.image (fun y => N - y) := by
    intro x hx
    simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hx ⊢
    rcases hx with ⟨hxI, hxT | hNxT⟩
    · exact Or.inl hxT
    · refine Or.inr ⟨N - x, hNxT, ?_⟩
      simp only [Finset.mem_Icc] at hxI
      omega
  have hU_card : U.card ≤ 2 * T.card := by
    calc U.card ≤ (T ∪ T.image (fun y => N - y)).card := Finset.card_le_card hU_sub
      _ ≤ T.card + (T.image (fun y => N - y)).card := Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * T.card := by omega
  have hS_card : S.card ≤ G.card + U.card :=
    (Finset.card_le_card hS_sub).trans (Finset.card_union_le G U)
  have hG_sub : G ⊆ H ∪ H.image (fun y => N - y) := by
    intro x hx
    simp only [G, H, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Finset.mem_image] at hx ⊢
    rcases hx with ⟨⟨hx1, hxN⟩, hxp, hNxp⟩
    by_cases hle : 2 * x ≤ N
    · exact Or.inl ⟨by omega, hle, hxp, hNxp⟩
    · refine Or.inr ⟨N - x, ⟨by omega, by omega, hNxp, ?_⟩, by omega⟩
      have hsub : N - (N - x) = x := by omega
      rwa [hsub]
  have hG_card : G.card ≤ 2 * H.card := by
    calc G.card ≤ (H ∪ H.image (fun y => N - y)).card := Finset.card_le_card hG_sub
      _ ≤ H.card + (H.image (fun y => N - y)).card := Finset.card_union_le _ _
      _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * H.card := by omega
  change m < H.card
  omega
