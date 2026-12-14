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
theorem Conjectures.MolsTen.ShadowNeighbours : (by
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
  exact (∀ F T, Four F → Trans F T → ∀ x, x ∉ T → (T.filter (fun y => Neighbour F x y)).card = 4)) := by
  dsimp only
  intro F T hf ht x hx
  have hex (i : Fin 4) : ∃ y ∈ T, F i y = F i x := by
    have hi : T.image (F i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin, (ht i).2])
    exact Finset.mem_image.mp (show F i x ∈ T.image (F i) by rw [hi]; exact Finset.mem_univ _)
  let g := fun i => (hex i).choose
  have hg (i) : g i ∈ T ∧ F i (g i) = F i x := (hex i).choose_spec
  have hn (i) : x ≠ g i := fun h => hx (h.symm ▸ (hg i).1)
  have hin : Function.Injective g := by
    intro i j he
    by_contra h
    apply hn i
    apply (hf i j h).1
    exact Prod.ext (hg i).2.symm (by change F j x = F j (g i); rw [he, (hg j).2])
  have he : T.filter (fun y => x ≠ y ∧ ∃ i, F i x = F i y) = Finset.univ.image g := by
    ext y
    constructor
    · intro h
      obtain ⟨hy, _, i, hi⟩ := Finset.mem_filter.mp h
      have hh := Finset.card_image_iff.mp ((ht i).2.trans (ht i).1.symm)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh (hg i).1 hy ((hg i).2.trans hi)⟩
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(hg i).1, hn i, i, (hg i).2.symm⟩
  rw [he, Finset.card_image_of_injective _ hin, Finset.card_univ, Fintype.card_fin]
