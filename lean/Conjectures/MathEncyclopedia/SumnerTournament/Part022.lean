import Conjectures.MathEncyclopedia.SumnerTournament.Part021

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Bad (T : SimpleGraph W) (B : W → W → Finset W)
    (D : W → W → Prop) (R : V → V → Prop) (U : Finset V) (N : ℕ) : Prop where
  tree : T.IsTree
  cut : Branches T B
  ori : Arcs T D
  tour : Tournament R U
  order : Fintype.card W = N+1
  host : U.card = 2*N
  positive : 0 < N
  ih : Smaller (N+1) D R
  miss : ¬ Fits D R univ U

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Bad.rev (h : Bad T B D R U N) : Bad T B (flip D) (flip R) U N := by
  refine ⟨h.tree,h.cut,h.ori.reverse,h.tour.reverse,h.order,h.host,h.positive,h.ih.reverse,?_⟩
  rintro ⟨g,c,l⟩
  exact h.miss ⟨g,c.reverse,l⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def kids (D : W → W → Prop) (o : W) := univ.filter (D o)
omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem kid : u ∈ kids D o ↔ D o u := by simp [kids]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def side (D : W → W → Prop) (B : W → W → Finset W) (o : W) := group B o (kids D o)
variable (h : Bad T B D R U N)
include h

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj (x) (hx : x ∈ kids D o) : T.Adj o x := h.ori.edge (kid.mp hx)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem apart (o : W) : Disjoint (side D B o) (side (flip D) B o) := by
  apply group_disjoint h.tree h.cut (adj h) (adj h.rev)
  exact Finset.disjoint_left.mpr fun _ i j => h.ori.no (kid.mp i) ((kid (D:=flip D)).mp j)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem out (o : W) : o ∉ side D B o := group_away h.cut (adj h)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem whole (o : W) : insert o (side D B o ∪ side (flip D) B o) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases cover h.tree h.cut o z with e|⟨x,a,m⟩
  · exact mem_insert.mpr (Or.inl e)
  apply mem_insert_of_mem
  by_cases b : D x o
  · exact mem_union_right _ (mem_group.mpr ⟨x,kid.mpr b,m⟩)
  exact mem_union_left _ (mem_group.mpr ⟨x,kid.mpr ((h.ori.dir a).mpr b),m⟩)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sizes (o : W) : (side D B o).card + (side (flip D) B o).card = N := by
  have e := congrArg card (whole h o)
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim (out h o) (out h.rev o)),
    card_union_of_disjoint (apart h o),card_univ,h.order] at e
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem basic (inc : E ⊆ kids D o) (cap : ∀ x ∈ E, (B o x).card ≤ P+2) :
    Quota (N+1) D R (group B o E) E P := by
  intro M L t sub big many
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < U.card by rw [h.host];exact Nat.mul_pos (by decide) h.positive)
  let _ : Nonempty V := ⟨v⟩
  apply group_basic h.tree h.cut (fun x m => adj h x (inc m)) h.ori h.ih _ cap M L t sub big many
  intro x m
  rw [←h.order,←card_univ]
  exact card_lt_card ⟨subset_univ _,fun k => (h.cut (adj h x (inc m))).outside (k (mem_univ _))⟩
omit h [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem subset_branch (m : u ∈ E) : B o u ⊆ group B o E :=
  fun _ i => mem_group.mpr ⟨u,m,i⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tailQ (inc : E ⊆ kids D o) :
    Quota (N+1) D R (group B o E) E ((group B o E).card-2) :=
  basic h inc (fun _ m => by have := card_le_card (subset_branch (B:=B) (o:=o) m);omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem appendQ (e : D o u) (first : Quota (N+1) D R (B o u) {u} P)
    (tail : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) A) :
    Quota (N+1) D R (side D B o) (kids D o)
      (max (P-(group B o ((kids D o).erase u)).card) A) := by
  let L := (kids D o).erase u
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge e
  have more : ∀ x ∈ L, T.Adj o x := fun x m => adj h x (mem_erase.mp m).2
  have sep : Disjoint ({u} : Finset W) L := by simp [L]
  have a := group_disjoint h.tree h.cut one more sep
  have b := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at a b
  have q := first.append tail (singleton_subset_iff.mpr (h.cut (h.ori.edge e)).inside)
    (group_roots h.cut more) a b
  rw [singleton_union,←group_insert,insert_erase (kid.mpr e)] at q
  exact q

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem splitBranch (e : D o u) :
    side D B o = B o u ∪ group B o ((kids D o).erase u) ∧
    Disjoint (B o u) (group B o ((kids D o).erase u)) := by
  constructor
  · rw [←group_insert,insert_erase (kid.mpr e)];rfl
  · apply Finset.disjoint_left.mpr
    intro z hz m
    obtain ⟨x,hx,i⟩ := mem_group.mp m
    exact disjoint_left.mp (separate h.tree h.cut (adj h x (mem_erase.mp hx).2)
      (h.ori.edge e) (mem_erase.mp hx).1) i hz

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sizeBranch (e : D o u) : (side D B o).card =
    (B o u).card + (group B o ((kids D o).erase u)).card := by
  rw [(splitBranch h e).1,card_union_of_disjoint (splitBranch h e).2]
end SumnerCut.Mixed
end
