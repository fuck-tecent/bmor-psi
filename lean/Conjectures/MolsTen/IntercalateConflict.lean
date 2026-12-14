import Mathlib

theorem Conjectures.MolsTen.IntercalateConflict : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  exact (∀ F U, Four F → Points F U 2 → ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ i : Fin 3, F i.castSucc x = F i.castSucc y)) := by
  classical
  dsimp only
  intro F U hf hu x hx y hy hxy
  by_contra! hd
  have hc : ({x,y} : Finset _).card < U.card := by
    rw [Finset.card_pair hxy, hu.1]
    decide
  obtain ⟨z,hz,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
  have sides (i : Fin 3) :
      F i.castSucc z = F i.castSucc x ∨ F i.castSucc z = F i.castSucc y := by
    have he : ({F i.castSucc x, F i.castSucc y} : Finset _) = U.image (F i.castSucc) := by
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩
      · rw [Finset.card_pair (hd i), hu.2 i]
    have hz' := Finset.mem_image_of_mem (F i.castSucc) hz
    rwa [← he, Finset.mem_insert, Finset.mem_singleton] at hz'
  have diff (i j : Fin 3) (hij : i ≠ j) (w) (hw : z ≠ w) :
      ¬ (F i.castSucc z = F i.castSucc w ∧ F j.castSucc z = F j.castSucc w) :=
    fun h => hw ((hf _ _ (fun he => hij (Fin.castSucc_injective _ he))).1 (Prod.ext h.1 h.2))
  have ax := diff 0 1 (by decide) x hout.1
  have ay := diff 0 1 (by decide) y hout.2
  have bx := diff 0 2 (by decide) x hout.1
  have by' := diff 0 2 (by decide) y hout.2
  have cx := diff 1 2 (by decide) x hout.1
  have cy := diff 1 2 (by decide) y hout.2
  exact by
    have e0 := sides 0
    have e1 := sides 1
    have := sides 2
    tauto
