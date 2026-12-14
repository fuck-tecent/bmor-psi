import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.ResidualMultiplicity : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  exact (∀ F E, Four F → Packing F E → ∀ i a, (Rest E ∩ Fib (F i) a).card + E.card = 10)) := by
  dsimp only
  intro F E hf0 hpack i a
  have partition (U : Finset (Fin 10 × Fin 10)) :
      (∑ T ∈ E, (T ∩ U).card) + ((Finset.univ \ E.biUnion id) ∩ U).card = U.card := by
    have hp := hpack.1
    have hd : ∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint (T ∩ U) (V ∩ U) :=
      fun T hT V hV hne => (hp T hT V hV hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hu : (E.biUnion fun T => T ∩ U) = E.biUnion id ∩ U := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
      constructor
      · rintro ⟨a, ha, hx, hu⟩
        exact ⟨⟨a, ha, hx⟩, hu⟩
      · rintro ⟨⟨a, ha, hx⟩, hu⟩
        exact ⟨a, ha, hx, hu⟩
    have hr : (Finset.univ \ E.biUnion id) ∩ U = U \ E.biUnion id := by
      ext x
      simp [and_comm]
    rw [← Finset.card_biUnion (s := E) (t := fun T => T ∩ U) (fun T hT V hV => hd T hT V hV), hu, hr, Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff U (E.biUnion id)
  have fibre (j : Fin 4) (a : Fin 10) :
      (Finset.univ.filter (fun x => F j x = a)).card = 10 := by
    obtain ⟨i, hij⟩ := exists_ne j
    let T := Finset.univ.filter (fun x => F j x = a)
    have hb := hf0 i j hij
    have hf : T.image (F i) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro b
      obtain ⟨x, hx⟩ := hb.2 (b, a)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hx⟩,
        congrArg Prod.fst hx⟩
    have hi : Set.InjOn (F i) (↑T) := by
      intro x hx y hy h
      exact hb.1 (Prod.ext h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    have h10 : (T.image (F i)).card = 10 := by rw [hf, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_iff.mpr hi).symm.trans h10
  let A := Finset.univ.filter (fun x => F i x = a)
  have hT (T) (ht : T ∈ E) : (T ∩ A).card = 1 := by
    have hi := hpack.2 T ht i
    have hg := Finset.card_image_iff.mp (hi.2.trans hi.1.symm)
    have hall : T.image (F i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin, hi.2])
    have ha : a ∈ T.image (F i) := by rw [hall]; exact Finset.mem_univ _
    obtain ⟨x, hx, hix⟩ := Finset.mem_image.mp ha
    apply Finset.card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨hty,hay⟩ := Finset.mem_inter.mp hy
      exact hg hty hx ((Finset.mem_filter.mp hay).2.trans hix.symm)
    · rintro rfl
      exact Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hix⟩⟩
  have hx := partition A
  rw [Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_comm] at hx
  exact hx.trans (fibre i a)
