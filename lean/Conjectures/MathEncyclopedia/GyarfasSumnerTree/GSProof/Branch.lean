import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Arrows

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

 


theorem branch {V : Type} {G : SimpleGraph V} {b d h : ℕ} (size : d < b)
    (p : Addr b (h+1) → V) (inj : Function.Injective p) (t : Bool)
    (adj : ∀ x y, G.Adj (p x) (p y) ↔
      (∃ i, y.val = i :: x.val) ∨ (∃ i, x.val = i :: y.val) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ x.val = i :: s ∧ y.val = k :: j :: s) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ y.val = i :: s ∧ x.val = k :: j :: s)) :
    Full d h ⊴ G := by
  let z : Fin b := ⟨0,by omega⟩
  let g : Fin d → Fin b := fun i => ⟨i.val+1,by omega⟩
  have gpos (i) : z < g i := Nat.succ_pos _
  have gi : Function.Injective g := fun _ _ e =>
    Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  have mi := List.map_injective_iff.mpr gi
  let q := fun (t : Bool) (u : List (Fin d)) => if t then z :: u.map g else u.map g
  have qi : Function.Injective (q t) := by
    intro x y eq
    apply mi
    cases t <;> simpa [q] using eq
  have qc (u : List (Fin d)) (hu : u.length ≤ h) : (q t u).length ≤ h+1 := by
    cases t <;> simp [q] <;> omega
  have recover (x y : List (Fin d)) (j : Fin b) (he : y.map g = j :: x.map g) :
      ∃ i, y = i :: x := by
    obtain ⟨i,u,hy,_,hu⟩ := List.map_eq_cons_iff.mp he
    exact ⟨i,by rw [hy,mi hu]⟩
  have step (x y : List (Fin d)) :
      (∃ j, q t y = j :: q t x) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ q t x = i :: s ∧ q t y = k :: j :: s) ↔
      ∃ i, y = i :: x := by
    cases t with
    | false =>
      refine ⟨?_,?_⟩
      · rintro (⟨j,e⟩|⟨e,_⟩)
        · exact recover x y j e
        · contradiction
      · rintro ⟨i,rfl⟩
        exact Or.inl ⟨g i,rfl⟩
    | true =>
      refine ⟨?_,?_⟩
      · rintro (⟨j,e⟩|⟨_,i,j,k,s,_,ex,ey⟩)
        · have bad : y.map g = z :: x.map g := (List.cons.inj e).2
          obtain ⟨i,_,_,hz,_⟩ := List.map_eq_cons_iff.mp bad
          exact False.elim ((gpos i).ne' hz)
        · have hx : x.map g = s := (List.cons.inj ex).2
          have hy : y.map g = j :: s := (List.cons.inj ey).2
          exact recover x y j (hx.symm ▸ hy)
      · rintro ⟨i,rfl⟩
        exact Or.inr ⟨rfl,z,g i,z,x.map g,gpos i,rfl,rfl⟩
  let r : Addr d h → Addr b (h+1) := fun x => ⟨q t x.val,qc _ x.property⟩
  refine ⟨⟨⟨p ∘ r,fun _ _ e => Subtype.ext (qi (congrArg Subtype.val (inj e)))⟩,?_⟩⟩
  intro x y
  change G.Adj (p (r x)) (p (r y)) ↔ _
  rw [adj]
  refine Iff.trans ?_ (or_congr (step y.val x.val) (step x.val y.val))
  constructor
  · rintro (a | b | c | d)
    · exact Or.inr (Or.inl a)
    · exact Or.inl (Or.inl b)
    · exact Or.inr (Or.inr c)
    · exact Or.inl (Or.inr d)
  · rintro ((b|d)|(a|c))
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inr d))
    · exact Or.inl a
    · exact Or.inr (Or.inr (Or.inl c))
end GS
