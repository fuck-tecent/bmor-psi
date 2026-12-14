import Mathlib

noncomputable section
namespace T325
open Finset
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

lemma active {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (B : Y → Finset X) (mem : ∀ x a, x ∈ B a ↔ f x = a)
    (inj : Function.Injective B) (U : Finset X) :
    ((univ.image B).filter (fun T => ¬ Disjoint T U)).card = (U.image f).card := by
  classical
  have he : (univ.image B).filter (fun T => ¬ Disjoint T U) = (U.image f).image B := by
    ext T
    constructor
    · intro ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨x,hx,hU⟩ := not_disjoint_iff.mp hb
      exact mem_image_of_mem B (mem_image.mpr ⟨x,hU,(mem x a).mp hx⟩)
    · intro ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        not_disjoint_iff.mpr ⟨x,(mem x _).mpr rfl,hx⟩⟩
  rw [he, card_image_of_injective _ inj]

lemma three (i j : Fin 4) (h : i ≠ j) : Function.Injective ![i.castSucc, j.castSucc, (4 : Fin 5)] := by
  have hi : i.castSucc ≠ (4 : Fin 5) := by fin_cases i <;> decide
  have hj : j.castSucc ≠ (4 : Fin 5) := by fin_cases j <;> decide
  have hij := (Fin.castSucc_injective 4).ne h
  intro a b he
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hij he).elim
  · exact (hi he).elim
  · exact (hij he.symm).elim
  · rfl
  · exact (hj he).elim
  · exact (hi he.symm).elim
  · exact (hj he.symm).elim
  · rfl

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let First : Net → Base := fun P i => P i.castSucc
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  exact (∀ P s, Five P → Maximal P s → let E := Finset.univ.image (Fib (P 4))
        Four (First P) ∧ Cover (First P) E ∧ Clean (First P) s ∧ Tight (First P) E s)
) := by
  classical
  intro Grid Line Pool Letter Net Base Joint Five Four First Fib Hit Trans Pair Packing Cover
    Mark Maximal Clean Tight P s h hm E
  have mem (x : Grid) (a : Letter) : x ∈ Fib (P 4) a ↔ P 4 x = a :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have inj : Function.Injective (Fib (P 4)) := by
    intro a b hab
    obtain ⟨x,hx⟩ := (h 4 0 (by decide)).2 (a,0)
    have ha : P 4 x = a := congrArg Prod.fst hx
    have hh := (mem x a).mpr ha
    rw [hab] at hh
    exact ha.symm.trans ((mem x b).mp hh)
  have maximal := hm.2.2.2
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact h _ _ ((Fin.castSucc_injective 4).ne hij)
  · intro T ht U hu hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro x ha hb
    exact hn (congrArg (Fib (P 4)) (((mem x a).mp ha).symm.trans ((mem x b).mp hb)))
  · intro T ht i
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    have hi := h i.castSucc 4 (by fin_cases i <;> decide)
    have result := fibre (P i.castSucc) (P 4) hi a (Fib (P 4) a) (fun x => mem x a)
    have cy : Fintype.card Letter = 10 := Fintype.card_fin 10
    exact ⟨result.1.trans cy, result.2.trans cy⟩
  · unfold E
    rw [card_image_of_injective _ inj, card_univ]
    exact Fintype.card_fin 10
  · intro e U t hst ht hc hi
    exact (not_le.mpr hst) (maximal (e.trans Fin.castSuccEmb) U t
      (hm.1.trans hst.le) ht ⟨hc,hi⟩)
  · intro i j hij U t hst ht hc hi hj he
    have he4 : (U.image (P 4)).card = t :=
      (active (P 4) (Fib (P 4)) mem inj U).symm.trans he
    let e : Fin 3 ↪ Fin 5 := ⟨_, three i j hij⟩
    apply not_le.mpr hst
    apply maximal e U t (hm.1.trans hst.le) ht
    refine ⟨hc, ?_⟩
    intro k
    fin_cases k
    · exact hi
    · exact hj
    · exact he4

end T325
end

theorem Conjectures.MolsTen.MateToResolution : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let First : Net → Base := fun P i => P i.castSucc
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  exact (∀ P s, Five P → Maximal P s → let E := Finset.univ.image (Fib (P 4))
        Four (First P) ∧ Cover (First P) E ∧ Clean (First P) s ∧ Tight (First P) E s)
) := by
  classical
  exact T325.bound
