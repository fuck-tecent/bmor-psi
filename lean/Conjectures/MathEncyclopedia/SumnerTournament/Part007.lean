import Conjectures.MathEncyclopedia.SumnerTournament.Part006

section
open Finset SimpleGraph
open scoped Classical

namespace SumnerCut

variable {W V : Type}
variable {D : W → W → Prop} {R : V → V → Prop}
variable {S : Finset W} {top : W} {U : Finset V}
variable {T : SimpleGraph W} {B : W → W → Finset W}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def outLeaves (D : W → W → Prop) (S : Finset W) :=
  S.filter fun x => ¬ ∃ y ∈ S, D x y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Outward (D : W → W → Prop) (S : Finset W) (top : W) : Prop where
  root : top ∈ S
  incoming : ∀ y ∈ S, y ≠ top → ∃ x ∈ S, D x y

variable [Fintype W] (tree : T.IsTree)
  (orient : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x)
  (out : Outward D S top)

include tree orient out

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Outward.root_side (cut : Branches T B)
    {x y : W} (hx : x ∈ S) (d : D x y) : top ∈ B y x := by
  have go : ∀ n : ℕ, ∀ x y, x ∈ S → D x y → (B y x).card ≤ n → top ∈ B y x := by
    intro n
    induction n with
    | zero =>
      intro x y _ xy h
      have pos := card_pos.mpr (show (B y x).Nonempty from
        ⟨x,(cut (orient xy).1.symm).inside⟩)
      omega
    | succ n ih =>
      intro x y xs xy h
      by_cases e : x = top
      · rw [←e]
        exact (cut (orient xy).1.symm).inside
      obtain ⟨z,zs,zx⟩ := out.incoming x xs e
      have ne : z ≠ y := by rintro rfl; exact (orient xy).2 zx
      have sub := child_smaller tree cut (orient xy).1.symm (orient zx).1.symm ne
      have lt := card_lt_card sub
      exact sub.1 (ih z x zs zx (by omega))
  exact go _ x y hx d le_rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Outward.parent :
    ∃ (parent : W → W) (rank : W → ℕ),
      Arborescence.Rooted S top parent rank ∧
      ∀ x ∈ S, ∀ y ∈ S, D x y ↔ y ≠ top ∧ parent y = x := by
  obtain ⟨B,cut⟩ := exists_branches tree
  have choose : ∀ y : W, ∃ x : W, y ∈ S → y ≠ top → x ∈ S ∧ D x y := by
    intro y
    by_cases h : y ∈ S ∧ y ≠ top
    · obtain ⟨x,xs,d⟩ := out.incoming y h.1 h.2
      exact ⟨x,fun _ _ => ⟨xs,d⟩⟩
    · exact ⟨top,fun ys ne => (h ⟨ys,ne⟩).elim⟩
  let parent := fun y => Classical.choose (choose y)
  have par : ∀ y ∈ S, y ≠ top → parent y ∈ S ∧ D (parent y) y :=
    fun y => Classical.choose_spec (choose y)
  let rank := fun y => if y = top then 0 else (B y (parent y)).card
  refine ⟨parent,rank,⟨out.root,fun y ys ne => (par y ys ne).1,?_⟩,?_⟩
  · intro y ys ne
    obtain ⟨ps,py⟩ := par y ys ne
    by_cases e : parent y = top
    · have pos := card_pos.mpr (show (B y (parent y)).Nonempty from
        ⟨_,(cut (orient py).1.symm).inside⟩)
      simp only [rank,if_neg ne,if_pos e]
      exact pos
    obtain ⟨_,qp⟩ := par _ ps e
    have qne : parent (parent y) ≠ y := by
      intro he
      rw [he] at qp
      exact (orient py).2 qp
    have sub := child_smaller tree cut (orient py).1.symm (orient qp).1.symm qne
    simp only [rank,if_neg ne,if_neg e]
    exact card_lt_card sub
  · intro x xs y ys
    constructor
    · intro d
      have root := Outward.root_side tree orient out cut xs d
      have ne : y ≠ top := fun e => (cut (orient d).1.symm).outside (e.symm ▸ root)
      obtain ⟨ps,py⟩ := par y ys ne
      have root' := Outward.root_side tree orient out cut ps py
      refine ⟨ne,?_⟩
      by_contra h
      exact disjoint_left.mp (separate tree cut (orient py).1.symm (orient d).1.symm h)
        root' root
    · rintro ⟨ne,rfl⟩
      exact (par y ys ne).2

variable [DecidableEq V] [DecidableRel R] (tour : Tournament R U)
include tour

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Outward.plant (p : W) (hp : p ∈ S) (hne : U.Nonempty)
    (size : S.card + (outLeaves D S).card ≤ U.card+1) :
    ∃ f : W → V, CopyOn D R S f ∧ S.image f ⊆ U ∧
      (D top p → U.card-2 ≤ 2*(wins R U (f p)).card) := by
  obtain ⟨parent,rank,rooted,edge⟩ := Outward.parent tree orient out
  have leaves : outLeaves D S = S.filter (Arborescence.Terminal S top parent) := by
    ext x
    simp only [outLeaves,mem_filter,Arborescence.Terminal]
    by_cases hx : x ∈ S
    · simp only [hx,true_and]
      exact not_congr (exists_congr fun y =>
        and_congr_right fun hy => edge x hx y hy)
    · simp [hx]
  rw [leaves] at size
  have tot : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R x y ∨ R y x := by
    intro x hx y hy ne
    exact or_iff_not_imp_left.mpr ((tour.arc hy hx ne.symm).mpr)
  obtain ⟨f,im,inj,adj,second⟩ := Arborescence.plant rooted R U p hp tot hne size
  refine ⟨f,⟨inj,?_⟩,im,?_⟩
  · intro x y hx hy d
    obtain ⟨ne,rfl⟩ := (edge x hx y hy).mp d
    exact adj y hy ne
  · intro d
    obtain ⟨ne,eq⟩ := (edge top out.root p hp).mp d
    exact second ne eq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Outward.dross_havet (hne : U.Nonempty)
    (size : S.card + (outLeaves D S).card ≤ U.card+1) :
    Fits D R S U := by
  obtain ⟨f,c,im,_⟩ := Outward.plant tree orient out tour top out.root hne size
  exact ⟨f,c,im⟩

omit out in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dross_havet_inward (h : Outward (flip D) S top) (hne : U.Nonempty)
    (size : S.card + (outLeaves (flip D) S).card ≤ U.card+1) :
    Fits D R S U := by
  have orient' : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ d => ⟨(orient d).1.symm,(orient d).2⟩
  obtain ⟨f,c,im⟩ := Outward.dross_havet tree orient' h tour.reverse hne size
  exact ⟨f,c.reverse,im⟩

end SumnerCut
end
