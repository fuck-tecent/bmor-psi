import Conjectures.MathEncyclopedia.SumnerTournament.Part003

section
open Finset SimpleGraph
namespace SumnerCut

variable {W : Type} {T : SimpleGraph W} {B : W → W → Finset W}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Cut (T : SimpleGraph W) (o x : W) (S : Finset W) : Prop where
  outside : o ∉ S
  inside : x ∈ S
  cross : ∀ ⦃u v⦄, u ∈ S → v ∉ S → T.Adj u v → u = x ∧ v = o

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Branches (T : SimpleGraph W) (B : W → W → Finset W) : Prop :=
  ∀ ⦃o x⦄, T.Adj o x → Cut T o x (B o x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exists_branches [Fintype W] (tree : T.IsTree) : ∃ B, Branches T B := by
  classical
  refine ⟨fun o x => univ.filter fun v =>
    (T.deleteEdges {s(o,x)}).Reachable x v, ?_⟩
  intro o x adj
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj
  refine ⟨?_,mem_filter.mpr ⟨mem_univ _,Reachable.rfl⟩,?_⟩
  · intro h
    exact isBridge_iff.mp bridge (mem_filter.mp h).2.symm
  · intro u v hu hv ha
    have a := (mem_filter.mp hu).2
    have e : s(u,v) = s(o,x) := by
      by_contra h
      have ab : (T.deleteEdges {s(o,x)}).Adj u v :=
        deleteEdges_adj.mpr ⟨ha, by simpa using h⟩
      exact hv (mem_filter.mpr ⟨mem_univ _,a.trans ab.reachable⟩)
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | h
    · exact (isBridge_iff.mp bridge a.symm).elim
    · exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem propagate (tree : T.IsTree) {P : W → Prop} {a : W} (base : P a)
    (step : ∀ u v, P u → T.Adj u v → P v) (b : W) : P b := by
  have along : ∀ u v, T.Walk u v → P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun h' => ih (step _ _ h' h)
  obtain ⟨w⟩ := tree.connected.preconnected a b
  exact along _ _ w base

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cut_unique (tree : T.IsTree) {o x : W} {S R : Finset W}
    (c : Cut T o x S) (d : Cut T o x R) : S = R := by
  have base : o ∈ S ↔ o ∈ R := iff_of_false c.outside d.outside
  have h := propagate tree (P:=fun u => u ∈ S ↔ u ∈ R) base
  ext b
  apply h _ b
  intro u v hu a
  constructor
  · intro hv
    by_contra e
    by_cases h : u ∈ S
    · exact c.outside ((d.cross (hu.mp h) e a).2 ▸ hv)
    · exact e ((c.cross hv h a.symm).1.symm ▸ d.inside)
  · intro hv
    by_contra e
    by_cases h : u ∈ R
    · exact d.outside ((c.cross (hu.mpr h) e a).2 ▸ hv)
    · exact e ((d.cross hv h a.symm).1.symm ▸ c.inside)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem opposite [Fintype W] [DecidableEq W] (tree : T.IsTree)
    (cut : Branches T B) {o x : W} (e : T.Adj o x) : B x o = univ \ B o x := by
  have c := cut e
  refine cut_unique tree (cut e.symm) ⟨?_,mem_sdiff.mpr ⟨mem_univ _,c.outside⟩,?_⟩
  · intro h
    exact (mem_sdiff.mp h).2 c.inside
  · intro u v hu hv a
    have h : v ∈ B o x := by
      by_contra h
      exact hv (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact (c.cross h (mem_sdiff.mp hu).2 a.symm).symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem opposite_card [Fintype W] (tree : T.IsTree)
    (cut : Branches T B) {o x : W} (e : T.Adj o x) :
    (B o x).card + (B x o).card = Fintype.card W := by
  classical
  rw [opposite tree cut e, card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_le_univ (B o x)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem separate (tree : T.IsTree) (cut : Branches T B)
    {o x y : W} (a : T.Adj o x) (b : T.Adj o y) (ne : x ≠ y) :
    Disjoint (B o x) (B o y) := by
  have c := cut a
  have d := cut b
  have base : ¬(o ∈ B o x ∧ o ∈ B o y) := fun h => c.outside h.1
  rw [Finset.disjoint_left]
  intro z hx hy
  suffices h : ¬ (z ∈ B o x ∧ z ∈ B o y) from h ⟨hx,hy⟩
  apply propagate tree (P:=fun u => ¬(u ∈ B o x ∧ u ∈ B o y)) base _ z
  intro u v hu e hv
  by_cases ux : u ∈ B o x
  · have uy : u ∉ B o y := fun h => hu ⟨ux,h⟩
    exact c.outside ((d.cross hv.2 uy e.symm).2 ▸ ux)
  · obtain ⟨vx,uo⟩ := c.cross hv.1 ux e.symm
    have uy : u ∉ B o y := uo.symm ▸ d.outside
    exact ne (vx.symm.trans (d.cross hv.2 uy e.symm).1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover (tree : T.IsTree) (cut : Branches T B) (o z : W) :
    z = o ∨ ∃ x, T.Adj o x ∧ z ∈ B o x := by
  apply propagate tree (P:=fun z => z = o ∨ ∃ x, T.Adj o x ∧ z ∈ B o x)
    (a:=o) (.inl rfl) _ z
  rintro u v (rfl|⟨x,a,h⟩) e
  · exact Or.inr ⟨v,e,(cut e).inside⟩
  · by_cases hv : v ∈ B o x
    · exact Or.inr ⟨x,a,hv⟩
    · exact Or.inl ((cut a).cross h hv e).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem child_smaller [Fintype W] (tree : T.IsTree) (cut : Branches T B)
    {o x y : W} (a : T.Adj o x) (b : T.Adj x y) (ne : y ≠ o) :
    B x y ⊂ B o x := by
  classical
  have h := Finset.disjoint_left.mp (separate tree cut b a.symm ne)
  refine ⟨?_, fun hs => (cut b).outside (hs (cut a).inside)⟩
  intro u hu
  by_contra hn
  exact h hu (by rw [opposite tree cut a]; exact mem_sdiff.mpr ⟨mem_univ _,hn⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Centroid [Fintype W] (T : SimpleGraph W) (B : W → W → Finset W) (o : W) :=
  ∀ ⦃x⦄, T.Adj o x → 2*(B o x).card ≤ Fintype.card W

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem centroid [Fintype W] (tree : T.IsTree) (cut : Branches T B) :
    ∃ o, Centroid T B o := by
  classical
  obtain ⟨w⟩ := tree.connected.nonempty
  by_cases h : Centroid T B w
  · exact ⟨w,h⟩
  unfold Centroid at h
  push Not at h
  obtain ⟨v,a,large⟩ := h
  let S := (univ : Finset (W × W)).filter fun p =>
    T.Adj p.1 p.2 ∧ Fintype.card W < 2*(B p.1 p.2).card
  have hs : (w,v) ∈ S := mem_filter.mpr ⟨mem_univ _,a,large⟩
  obtain ⟨⟨o,x⟩,mem,mini⟩ := exists_min_image S (fun p => (B p.1 p.2).card) ⟨_,hs⟩
  have a' : T.Adj o x := (mem_filter.mp mem).2.1
  have big : Fintype.card W < 2*(B o x).card := (mem_filter.mp mem).2.2
  refine ⟨x,?_⟩
  intro y b
  by_cases ne : y = o
  · subst y
    have := opposite_card tree cut a'
    omega
  · by_contra! gt
    have val : (B o x).card ≤ (B x y).card :=
      mini (x,y) (mem_filter.mpr ⟨mem_univ _,b,gt⟩)
    exact (not_lt_of_ge val) (card_lt_card (child_smaller tree cut a' b ne))

end SumnerCut
end
