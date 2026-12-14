import Mathlib

theorem Conjectures.CaccettaHaggkvist.SupportConnectivity : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Table : Type := V → V → ℚ
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let SupportPath : Table → Prop := fun C => ∀ i j, Relation.ReflTransGen (fun a b => 0 < C a b) i j
    (∀ C, Spread C → SupportPath C)) := by
  classical
  intro k V _ _ Table Pred Spread SupportPath C hC i j
  by_contra hij
  let U := Finset.univ.filter (fun v : V =>
    ¬ Relation.ReflTransGen (fun a b => 0 < C a b) i v)
  have hU : U.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have sub : Pred C U ⊆ U := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hia =>
      (Finset.mem_filter.mp hb).2 (hia.tail hab)⟩
  have hcard := hC U hU
  rw [Finset.sdiff_eq_empty_iff_subset.mpr sub, Finset.card_empty, mul_zero, add_zero] at hcard
  have allP := Finset.eq_univ_of_card (Pred C U)
    (le_antisymm (Finset.card_le_univ _) hcard)
  have hi : i ∈ U := sub (allP.symm ▸ Finset.mem_univ i)
  exact (Finset.mem_filter.mp hi).2 .refl
