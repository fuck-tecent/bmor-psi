import Mathlib

noncomputable section
namespace T319
open Finset
lemma covered {X : Type} [Fintype X] [DecidableEq X] (E : Finset (Finset X))
    (h : ∀ x : X, ∃ A ∈ E, x ∈ A) : univ \ E.biUnion id = ∅ := by
  have hu : E.biUnion id = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr (h x)
  rw [hu, sdiff_self]
  rfl

lemma fibre {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f g : X → Y) (h : Function.Bijective (fun x => (f x, g x))) (a : Y)
    (W : Finset X) (hw : ∀ x, x ∈ W ↔ g x = a) :
    W.card = Fintype.card Y ∧ (W.image f).card = Fintype.card Y := by
  have hs : W.image f = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨x,hx⟩ := h.2 (b,a)
    exact mem_image.mpr ⟨x, (hw x).mpr (congrArg Prod.snd hx), congrArg Prod.fst hx⟩
  have hj : Set.InjOn f W := by
    intro x hx y hy he
    exact h.1 (Prod.ext he (((hw x).mp hx).trans ((hw y).mp hy).symm))
  have hk : (W.image f).card = Fintype.card Y := by rw [hs, card_univ]
  exact ⟨(card_image_iff.mpr hj).symm.trans hk, hk⟩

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
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  exact (∀ F, Four F → let E := Finset.univ.image (Fib (F 3))
        Pair E ∧ E.card = 10 ∧ Rest E = ∅ ∧ ∀ T ∈ E, ∀ i : Fin 3, Hit (F i.castSucc) T)
) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Fib Hit Pair Rest F h E
  have mem (x : Grid) (a : Letter) : x ∈ Fib (F 3) a ↔ F 3 x = a := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have inj : Function.Injective (Fib (F 3)) := by
    intro a b hab
    obtain ⟨x,hx⟩ := (h 3 0 (by decide)).2 (a,0)
    have ha : F 3 x = a := congrArg Prod.fst hx
    have hh := (mem x a).mpr ha
    rw [hab] at hh
    exact ha.symm.trans ((mem x b).mp hh)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T ht U hu hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro x ha hb
    exact hn (congrArg (Fib (F 3)) (((mem x a).mp ha).symm.trans ((mem x b).mp hb)))
  · unfold E
    rw [card_image_of_injective _ inj, card_univ]
    exact Fintype.card_fin 10
  · have hcov (x : Grid) : ∃ T ∈ E, x ∈ T := by
      refine ⟨Fib (F 3) (F 3 x), mem_image_of_mem _ (mem_univ _), (mem x _).mpr rfl⟩
    exact covered E hcov
  · intro T ht i
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    have hi := h i.castSucc 3 (by fin_cases i <;> decide)
    have result := fibre (F i.castSucc) (F 3) hi a (Fib (F 3) a) (fun x => mem x a)
    have cy : Fintype.card Letter = 10 := Fintype.card_fin 10
    exact ⟨result.1.trans cy, result.2.trans cy⟩

end T319
end

theorem Conjectures.MolsTen.FourthPartition : (
by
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
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  exact (∀ F, Four F → let E := Finset.univ.image (Fib (F 3))
        Pair E ∧ E.card = 10 ∧ Rest E = ∅ ∧ ∀ T ∈ E, ∀ i : Fin 3, Hit (F i.castSucc) T)
) := by
  classical
  exact T319.bound
