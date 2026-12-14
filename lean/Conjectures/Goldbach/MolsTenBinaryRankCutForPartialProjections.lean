import Mathlib

theorem Conjectures.Goldbach.MolsTenBinaryRankCutForPartialProjections : (by
  classical
  exact
    let vec := fun (u : Fin 4 → Fin 10) (z : Fin 4 × Fin 10) =>
      if u z.1 = z.2 then (1 : ZMod 2) else 0
    let rank := fun S : Set (Fin 4 × Fin 10 → ZMod 2) =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S)
    ∀ (C : Fin 100 → Finset (Fin 4 → Fin 10)) (X : Fin 100 → Fin 4 → Fin 10),
    (∀ t, X t ∈ C t) → 37 ≤ rank (Set.range (fun t => vec (X t))) →
    ∀ T : Finset (Fin 100),
      37 ≤ (100 - T.card) + rank {v | ∃ t ∈ T, ∃ u ∈ C t, v = vec u}) := by
  classical
  intro vec rank C X hX hr T
  let f := fun t : ↥(Tᶜ) => vec (X t)
  let U := Submodule.span (ZMod 2) (Set.range f)
  let W := Submodule.span (ZMod 2) {v | ∃ t ∈ T, ∃ u ∈ C t, v = vec u}
  have h : Submodule.span (ZMod 2) (Set.range (fun t => vec (X t))) ≤ U ⊔ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ T
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, X t, hX t, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨⟨t, Finset.mem_compl.mpr ht⟩, rfl⟩)
  have hu : Module.finrank (ZMod 2) U ≤ 100 - T.card := by
    simpa only [Set.finrank, U, Fintype.card_coe, Finset.card_compl, Fintype.card_fin] using
      (finrank_range_le_card (R := ZMod 2) f)
  exact hr.trans ((Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank U W).trans (Nat.add_le_add_right hu _)))
