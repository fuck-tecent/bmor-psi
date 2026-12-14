import Mathlib

theorem Conjectures.MolsTen.TransversalCompatibility : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Neighbour : Base → Grid → Grid → Prop := fun F x y => x ≠ y ∧ ∃ i, F i x = F i y
  exact (∀ F T, Four F → T.card = 10 → (Trans F T ↔ ∀ x ∈ T, ∀ y ∈ T, ¬ Neighbour F x y))) := by
  classical
  dsimp only
  intro F T _ hT
  constructor
  · rintro h x hx y hy ⟨hne,i,he⟩
    have inj : Set.InjOn (F i) ↑T := Finset.card_image_iff.mp ((h i).2.trans hT.symm)
    exact hne (inj hx hy he)
  · intro h i
    refine ⟨hT,(Finset.card_image_of_injOn ?_).trans hT⟩
    intro x hx y hy he
    by_contra ne
    exact h x hx y hy ⟨ne,i,he⟩
