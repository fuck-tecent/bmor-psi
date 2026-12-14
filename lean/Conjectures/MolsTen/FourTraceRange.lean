import Mathlib
import Conjectures.MolsTen.TraceBalance

theorem Conjectures.MolsTen.FourTraceRange : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  exact (∀ F U T, Four F → Points F U 4 → (∀ i : Fin 3, Hit (F i.castSucc) T) → 1 ≤ (T ∩ U).card ∧ (T ∩ U).card ≤ 4 ∧ (T ∩ Far F U).card = 2*((T ∩ U).card - 1))) := by
  classical
  dsimp only
  intro F U T hf hu ht
  have bal := Conjectures.MolsTen.TraceBalance F U 4 T hf hu ht
  let f := F (0 : Fin 3).castSucc
  have inj : Set.InjOn f ↑T := Finset.card_image_iff.mp ((ht 0).2.trans (ht 0).1.symm)
  have inj' : Set.InjOn f ↑(T ∩ U) := inj.mono (by
    intro x hx
    exact (Finset.mem_inter.mp hx).1)
  have upper : (T ∩ U).card ≤ 4 := by
    rw [← Finset.card_image_of_injOn inj']
    exact (Finset.card_le_card (Finset.image_mono f (show T ∩ U ⊆ U from
      Finset.inter_subset_right))).trans_eq (hu.2 0)
  dsimp only at bal
  omega
