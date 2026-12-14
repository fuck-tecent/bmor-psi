import Mathlib

theorem Conjectures.MolsTen.ColourCompletion : (by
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
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  exact (∀ F E W, Four F → Packing F E → E.card = 8 → (Cols F (Rest E) W ↔ W ⊆ Rest E ∧ Trans F W ∧ Trans F (Rest E \ W)))) := by
  classical
  dsimp only
  intro F E W _ hp hc
  let R := Finset.univ \ E.biUnion id
  have size : R.card = 20 := by
    have used : (E.biUnion id).card = 80 := by
      rw [Finset.card_biUnion (t := id) (fun U hu V hv hn => hp.1 U hu V hv hn)]
      calc
        _ = ∑ _ ∈ E, 10 := Finset.sum_congr rfl fun U hu => (hp.2 U hu 0).1
        _ = 80 := by simp [hc]
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), used]
    simp
  constructor
  · rintro ⟨hs,h⟩
    have injW (i : Fin 4) : Set.InjOn (F i) ↑W := by
      intro x hx y hy eq
      by_contra ne
      exact (h x (hs hx) y (hs hy) ne ⟨i,eq⟩).mp hx hy
    have injB (i : Fin 4) : Set.InjOn (F i) ↑(R \ W) := by
      intro x hx y hy eq
      obtain ⟨hxR,hxW⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyR,hyW⟩ := Finset.mem_sdiff.mp hy
      by_contra ne
      exact hxW ((h x hxR y hyR ne ⟨i,eq⟩).mpr hyW)
    have wle : W.card ≤ 10 := by
      rw [← Finset.card_image_of_injOn (injW 0)]
      simpa using Finset.card_le_univ (W.image (F 0))
    have ble : (R \ W).card ≤ 10 := by
      rw [← Finset.card_image_of_injOn (injB 0)]
      simpa using Finset.card_le_univ ((R \ W).image (F 0))
    have hsum : (R \ W).card + W.card = 20 :=
      (Finset.card_sdiff_add_card_eq_card hs).trans size
    have hw : W.card = 10 := by omega
    have hb : (R \ W).card = 10 := by omega
    exact ⟨hs,fun i => ⟨hw,(Finset.card_image_of_injOn (injW i)).trans hw⟩,
      fun i => ⟨hb,(Finset.card_image_of_injOn (injB i)).trans hb⟩⟩
  · rintro ⟨hs,hw,hb⟩
    refine ⟨hs, ?_⟩
    rintro x hx y hy ne ⟨i,eq⟩
    constructor
    · intro hxW hyW
      exact ne (Finset.card_image_iff.mp ((hw i).2.trans (hw i).1.symm) hxW hyW eq)
    · intro hyW
      by_contra hxW
      exact ne (Finset.card_image_iff.mp ((hb i).2.trans (hb i).1.symm)
        (Finset.mem_sdiff.mpr ⟨hx,hxW⟩) (Finset.mem_sdiff.mpr ⟨hy,hyW⟩) eq)
