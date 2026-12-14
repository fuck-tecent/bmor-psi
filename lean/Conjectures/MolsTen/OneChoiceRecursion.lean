import Mathlib

theorem Conjectures.MolsTen.OneChoiceRecursion : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Candidates : Base → Line → Pool := fun F R => Finset.univ.filter (fun T => T ⊆ R ∧ Trans F T)
  let Extend : Base → Pool → Prop := fun F E => ∃ C, Cover F C ∧ E ⊆ C
  exact (∀ F E, Four F → Packing F E → ∀ x ∈ Rest E, (Extend F E ↔ ∃ T ∈ Candidates F (Rest E), x ∈ T ∧ Extend F (insert T E)))) := by
  classical
  dsimp only
  intro F E _ _ x hx
  constructor
  · rintro ⟨C, ⟨⟨hd, ht⟩, hc⟩, sub⟩
    have cov : C.biUnion id = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion (t := id) (fun U hu V hv hn => hd U hu V hv hn)]
      calc
        _ = ∑ _ ∈ C, 10 := Finset.sum_congr rfl fun U hu => (ht U hu 0).1
        _ = _ := by simp [hc, Fintype.card_prod]
    have hxc : x ∈ C.biUnion id := cov.symm ▸ Finset.mem_univ _
    obtain ⟨T,hT,hxT⟩ := Finset.mem_biUnion.mp hxc
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ht _ hT⟩, hxT,
      C, ⟨⟨hd,ht⟩,hc⟩, Finset.insert_subset_iff.mpr ⟨hT,sub⟩⟩
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hyE
    obtain ⟨U,hU,hyU⟩ := Finset.mem_biUnion.mp hyE
    have hne : T ≠ U := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨_,hU,hxT⟩)
    exact Finset.disjoint_left.mp (hd T hT U (sub hU) hne) hy hyU
  · rintro ⟨T,_,_,C,hC,hsub⟩
    exact ⟨C,hC,(Finset.insert_subset_iff.mp hsub).2⟩
