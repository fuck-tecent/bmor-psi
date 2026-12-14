import Mathlib

theorem Conjectures.MolsTen.BlockSaturation : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  exact (∀ F U s, Four F → Points F U s → ∀ x : Grid, ∀ i j : Fin 3, i ≠ j → InBox F U i x → InBox F U j x → x ∈ U)) := by
  classical
  dsimp only
  intro F U s hf hu x i j hne xi xj
  let g := fun y => (F i.castSucc y, F j.castSucc y)
  have inj : Function.Injective g := (hf _ _ ((Fin.castSucc_injective 3).ne hne)).1
  have eq : U.image g = U.image (F i.castSucc) ×ˢ U.image (F j.castSucc) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro y hy
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hy,Finset.mem_image_of_mem _ hy⟩
    · rw [Finset.card_product,Finset.card_image_of_injective _ inj,hu.1,hu.2,hu.2]
  have hx : g x ∈ U.image g := eq.symm ▸ Finset.mem_product.mpr ⟨xi,xj⟩
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
  exact inj he ▸ hz
