import Mathlib

noncomputable section
namespace T318
open Finset


lemma bound : (
by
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
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  exact (∀ F E U, Four F → Packing F E → Points F U 3 → (∀ T ∈ E, Disjoint T U) → ∃ w : ↥E → Grid, Function.Injective w ∧ ∀ T, w T ∈ T.val ∩ Far F U)
) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Points InBox Far
  intro F E U _ hE hU _
  have one (T : ↥E) : ∃ x, x ∈ T.val ∩ Far F U := by
    have tr := hE.2 T.val T.property
    let bad := fun i : Fin 3 => T.val.filter (InBox F U i)
    have hb (i : Fin 3) : (bad i).card ≤ 3 := by
      let f := F i.castSucc
      have hi : Set.InjOn f T.val := card_image_iff.mp
        ((tr i.castSucc).2.trans (tr i.castSucc).1.symm)
      have hbi : Set.InjOn f (bad i) := by
        intro a ha b hb he
        exact hi (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
      have hsub : (bad i).image f ⊆ U.image f := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      exact (card_image_iff.mpr hbi).symm.le.trans
        ((card_le_card hsub).trans (hU.2 i).le)
    have small : (univ.biUnion bad).card < T.val.card := by
      calc
        _ ≤ ∑ i : Fin 3, (bad i).card := card_biUnion_le
        _ ≤ ∑ _i : Fin 3, 3 := sum_le_sum fun i _ => hb i
        _ < T.val.card := by rw [(tr 0).1]; simp
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    intro i hi
    exact hn (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩)
  choose w hw using one
  refine ⟨w, ?_, hw⟩
  intro T V he
  apply Subtype.ext
  by_contra hn
  have hd := hE.1 T.val T.property V.val V.property hn
  have ht := (mem_inter.mp (hw T)).1
  rw [he] at ht
  exact disjoint_left.mp hd ht (mem_inter.mp (hw V)).1

end T318
end

theorem Conjectures.MolsTen.ExternalRepresentatives : (
by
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
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  exact (∀ F E U, Four F → Packing F E → Points F U 3 → (∀ T ∈ E, Disjoint T U) → ∃ w : ↥E → Grid, Function.Injective w ∧ ∀ T, w T ∈ T.val ∩ Far F U)
) := by
  classical
  exact T318.bound
