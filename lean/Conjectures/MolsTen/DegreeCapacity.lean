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
theorem Conjectures.MolsTen.DegreeCapacity : (by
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
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  exact (∀ F C, Four F → Cover F C → ∀ (U : Line) (J : Finset Letter), (U.filter (fun x => F 3 x ∈ J)).card ≤ ∑ T ∈ C, min J.card (T ∩ U).card)) := by
  dsimp only
  intro F C _ hc U J
  have hdis : (↑C : Set _).PairwiseDisjoint id :=
    fun T hT V hV hne => hc.1.1 T hT V hV hne
  have hall : C.biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion hdis, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    have hs : (∑ T ∈ C, T.card) = ∑ _T ∈ C, (10 : ℕ) :=
      Finset.sum_congr rfl (fun T ht => (hc.1.2 T ht 0).1)
    change 10 * 10 ≤ ∑ T ∈ C, T.card
    rw [hs, Finset.sum_const, smul_eq_mul, hc.2]
  let S := U.filter (fun x => F 3 x ∈ J)
  have hd : (↑C : Set _).PairwiseDisjoint (fun T => T ∩ S) :=
    fun T ht V hv hn => (hc.1.1 T ht V hv hn).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : C.biUnion (fun T => T ∩ S) = S := by
    ext x
    constructor
    · intro h
      obtain ⟨T, _, hx⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp hx).2
    · intro hx
      have hk : x ∈ C.biUnion id := hall.symm ▸ Finset.mem_univ x
      obtain ⟨T, ht, h⟩ := Finset.mem_biUnion.mp hk
      exact Finset.mem_biUnion.mpr ⟨T, ht, Finset.mem_inter.mpr ⟨h,hx⟩⟩
  have hsum := Finset.card_biUnion hd
  rw [he] at hsum
  apply le_trans hsum.le
  apply Finset.sum_le_sum
  intro T ht
  apply le_min
  · have h := hc.1.2 T ht 3
    have hi := Finset.card_image_iff.mp (h.2.trans h.1.symm)
    have hs : (T ∩ S).image (F 3) ⊆ J := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    have hi' : Set.InjOn (F 3) (↑(T ∩ S) : Set (Fin 10 × Fin 10)) := by
      intro x hx y hy hxy
      exact hi (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy
    exact (Finset.card_image_iff.mpr hi').symm.le.trans (Finset.card_le_card hs)
  · exact Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.filter_subset _ _))
