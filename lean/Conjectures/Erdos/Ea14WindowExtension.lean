import Mathlib

theorem Conjectures.Erdos.Ea14WindowExtension : (by
  classical
  exact
    ∀ (G : Type) [CommGroup G] [Finite G],
    ∀ T : ℝ, 1 ≤ T →
    ∀ H : Subgroup G, T < (Nat.card H : ℝ) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card H → (p : ℝ) ≤ T) →
    ∀ B : Subgroup G, B ≤ H → (Nat.card B : ℝ) ≤ T →
    ∃ A : Subgroup G, B ≤ A ∧ A ≤ H ∧ T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2) := by
  classical
  intro G _ _ T hT H hH hsm B hBH hB
  let S := {A : Subgroup G | B ≤ A ∧ A ≤ H ∧ T < (Nat.card A : ℝ)}
  obtain ⟨A,hA,hm⟩ := Set.exists_min_image S (fun A => Nat.card A)
    (Set.toFinite _) ⟨H,hBH,le_rfl,hH⟩
  refine ⟨A,hA.1,hA.2.1,hA.2.2,?_⟩
  have hne : B.subgroupOf A ≠ ⊤ := by
    intro h
    have h' : A = B := le_antisymm (Subgroup.subgroupOf_eq_top.mp h) hA.1
    exact (not_lt_of_ge hB) (h' ▸ hA.2.2)
  obtain ⟨U,hU,hBU⟩ := (eq_top_or_exists_le_coatom (B.subgroupOf A)).resolve_left hne
  have hp : U.index.Prime := (Subgroup.isCoatom_iff_index_prime U).mp hU
  have hx : (U.index : ℝ) ≤ T := hsm _ hp (U.index_dvd_card.trans
    (Subgroup.card_dvd_of_le hA.2.1))
  have hl : (Nat.card U : ℝ) ≤ T := by
    by_contra! hgt
    have hs : U.map A.subtype ∈ S := by
      refine ⟨?_, (Subgroup.map_subtype_le U).trans hA.2.1, ?_⟩
      · exact (Subgroup.map_subgroupOf_eq_of_le hA.1).symm.le.trans (Subgroup.map_mono hBU)
      · simpa only [Subgroup.card_map_of_injective A.subtype_injective] using hgt
    have hle := hm _ hs
    rw [Subgroup.card_map_of_injective A.subtype_injective, ← U.card_mul_index] at hle
    exact (not_lt_of_ge hle) (lt_mul_of_one_lt_right Nat.card_pos hp.one_lt)
  rw [← U.card_mul_index, Nat.cast_mul, sq]
  exact mul_le_mul hl hx (by positivity) (by linarith)
