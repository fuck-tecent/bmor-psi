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

set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.FibresTransverse : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  exact (∀ P, Five P → ∀ i j, i ≠ j → ∀ a, Hit (P i) (Fib (P j) a))) := by
  dsimp only
  intro P hp i j hij a
  let T := Finset.univ.filter (fun x => P j x = a)
  have hb := hp i j hij
  have hf : T.image (P i) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro b
    obtain ⟨x, hx⟩ := hb.2 (b, a)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hx⟩,
      congrArg Prod.fst hx⟩
  have hi : Set.InjOn (P i) (↑T) := by
    intro x hx y hy h
    exact hb.1 (Prod.ext h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  have h10 : (T.image (P i)).card = 10 := by rw [hf, Finset.card_univ, Fintype.card_fin]
  exact ⟨(Finset.card_image_iff.mpr hi).symm.trans h10, h10⟩
