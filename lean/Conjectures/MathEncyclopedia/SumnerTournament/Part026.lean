import Conjectures.MathEncyclopedia.SumnerTournament.Part025

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def eligible (D : W → W → Prop) (B : W → W → Finset W) (R : V → V → Prop)
    [DecidableRel R] (U : Finset V) (o : W) (A : ℕ) :=
  2*(side D B o).card ≤ (low R U ((side (flip D) B o).card+A)).card

variable (h : Bad T B D R U N)
include h
omit h [DecidableEq V] [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem largest (pos : 0 < (side D B o).card) :
    ∃ u, D o u ∧ ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨x,hx,_⟩ := mem_group.mp hz
  obtain ⟨u,m,a⟩ := exists_max_image (kids D o) (fun t => (B o t).card) ⟨x,hx⟩
  exact ⟨u,kid.mp m,a⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem eitherSide (o : W) (ai : A ≤ (side (flip D) B o).card) (po : P ≤ (side D B o).card) :
    eligible D B R U o A ∨ eligible (flip D) B (flip R) U o P := by
  let L := low R U ((side (flip D) B o).card+A)
  let H := low (flip R) U ((side D B o).card+P)
  have size := sizes h o
  have sub : U ⊆ L ∪ H := by
    intro z hz
    have s := h.tour.degrees hz
    rw [h.host] at s
    by_cases m : (side (flip D) B o).card+A ≤ (wins (flip R) U z).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,m⟩)
    have b : (side D B o).card+P ≤ (wins R U z).card := by omega
    exact mem_union_right _ (mem_filter.mpr ⟨hz,b⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  rw [h.host] at l
  change 2*(side D B o).card ≤ L.card ∨ 2*(side (flip D) B o).card ≤ H.card
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem twoLists {b : ℕ}
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ai : A < (side (flip D) B o).card) (po : P < (side D B o).card)
    (maxi : ∀ x, T.Adj o x → (B o x).card ≤ b) :
    N+2 ≤ b+A+P := by
  rcases eitherSide h o ai.le po.le with el|el
  · obtain ⟨u,e,m⟩ := largest (D:=D) (B:=B) (o:=o) (by omega)
    have l := jump h e m qi ai qo el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
    rw [card_empty] at l
    have le := maxi _ (h.ori.edge e)
    omega
  · obtain ⟨u,e,m⟩ := largest (D:=flip D) (B:=B) (o:=o) (by omega)
    have l := jump h.rev e m qo.reverse po qi.reverse el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
    rw [card_empty] at l
    have le := maxi _ (h.ori.reverse.edge e)
    omega

omit [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem trimNeg (e : D o u) :
    Trim D (B o u) (negativeLeaves D (B o u) u) := by
  have c := h.cut (h.ori.edge e)
  refine ⟨(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro x hx
  obtain ⟨xs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hx).1
  have near (y) (a : T.Adj x y) : y ∈ B o u := by
    by_contra out
    exact ne (c.cross xs out a).1
  refine ⟨fun ⟨z,d⟩ => no ⟨z,near _ (h.ori.edge d).symm,d⟩,
    fun a b da db => uniq a (near _ (h.ori.edge da)) b (near _ (h.ori.edge db)) da db,?_⟩
  intro y d
  exact mem_sdiff.mpr ⟨near _ (h.ori.edge d),fun m =>
    (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨x,xs,d⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forceChild (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (half : 2*(B o u).card ≤ N+1)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (ai : A < (side (flip D) B o).card) (el : eligible D B R U o A) :
    (∃ y, D u y) ∧ ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*(B o u).card := by
  let X := B o u
  let s := (group B o ((kids D o).erase u)).card
  let p := reachQuota D X u
  let r := max (p-s) (s-2)
  have ux : u ∈ X := (h.cut (h.ori.edge e)).inside
  obtain ⟨q,bound⟩ := reach_lemma h.tree h.ori h.ih ux half
  have qo : Quota (N+1) D R (side D B o) (kids D o) r :=
    appendQ h e q (tailQ h (erase_subset _ _))
  have first := jump h e mx qi ai qo el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
  rw [card_empty] at first
  have split : (side D B o).card = X.card+s := sizeBranch h e
  have sz := sizes h o
  change N+0+2 ≤ X.card+A+r at first
  have large : r = p-s ∧ s+2 ≤ p := by unfold r at *;omega
  have le : p ≤ X.card-2 := bound.trans (Nat.sub_le _ _)
  have cap : ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*X.card := by
    intro z hz
    obtain ⟨zu,c⟩ := mem_filter.mp hz
    have g := gap h zu qi qo c
    omega
  refine ⟨?_,cap⟩
  by_contra! sink
  have mark := (marked_sink h.tree h.ori h.ih ux half (fun x _ => sink x)).2
  have pj : p ≤ (negativeLeaves D X u).card := mark.trans (min_le_right _ _)
  have next := jump h e mx qi ai qo el (trimNeg h e) (by
    intro _ z hz
    have c := cap z hz
    have d := h.tour.degrees (mem_filter.mp hz).1
    rw [h.host] at d
    change 2*X.card ≤ _ at half
    omega)
  change N + (negativeLeaves D X u).card + 2 ≤ X.card+A+r at next
  omega
end SumnerCut.Mixed
end
