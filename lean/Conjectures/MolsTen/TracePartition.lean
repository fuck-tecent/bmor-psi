import Mathlib

theorem Conjectures.MolsTen.TracePartition : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  exact (∀ (E : Pool) (U : Line), Pair E → (∑ T ∈ E, (T ∩ U).card) + (Rest E ∩ U).card = U.card)) := by
  classical
  dsimp only
  intro E U h
  have used : (E.biUnion id ∩ U).card = ∑ T ∈ E, (T ∩ U).card := by
    rw [Finset.biUnion_inter]
    apply Finset.card_biUnion
    intro T ht V hv hn
    exact (h T ht V hv hn).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← used, Finset.sdiff_inter_right_comm, Finset.univ_inter, Finset.inter_comm,
    Finset.card_inter_add_card_sdiff]
