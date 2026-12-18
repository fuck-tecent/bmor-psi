import Conjectures.MathEncyclopedia.SumnerTournament.Part026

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

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R U N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem inheritChild (e : D o u) (half : 2*(B o u).card ≤ N+1)
    (child : ∃ y, D u y) (el : eligible D B R U o A)
    (cap : ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*(B o u).card) :
    (side D B u).card < (side D B o).card ∧ 0 < (side D B u).card ∧
    (∀ x ∈ kids D u, 2*(B u x).card ≤ N+1) ∧
    ∃ a, a < (side (flip D) B u).card ∧
      Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a ∧ eligible D B R U u a := by
  obtain ⟨y,d⟩ := child
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  have old := sizeBranch h e
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have small (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  have one := h.ih.reverse.elementary (show (B u o).card < N+1 by omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge e).symm).inside)
  let a := max ((B u o).card-2-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e one (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have exactA : (side (flip D) B u).card+a+2 = 2*(B u o).card := by unfold a at *;omega
  have sub : low R U ((side (flip D) B o).card+A) ⊆ low R U ((side (flip D) B u).card+a) := by
    intro z hz
    have c := cap z hz
    have zu := (mem_filter.mp hz).1
    have total := h.tour.degrees zu
    rw [h.host] at total
    exact mem_filter.mpr ⟨zu,by omega⟩
  refine ⟨by omega,pos,small,a,ai,qi,?_⟩
  exact le_trans (show 2*(side D B u).card ≤ 2*(side D B o).card by omega)
    (le_trans el (card_le_card sub))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem descent (pos : 0 < (side D B o).card)
    (half : ∀ x ∈ kids D o, 2*(B o x).card ≤ N+1)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (ai : A < (side (flip D) B o).card) :
    (low R U ((side (flip D) B o).card+A)).card < 2*(side D B o).card := by
  suffices go : ∀ k : ℕ, ∀ t : W, (side D B t).card = k → 0 < k →
      (∀ x ∈ kids D t, 2*(B t x).card ≤ N+1) →
      ∀ a, Quota (N+1) D R (side (flip D) B t) (kids (flip D) t) a →
      a < (side (flip D) B t).card → ¬eligible D B R U t a from
    lt_of_not_ge (go _ o rfl pos half A qi ai)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t eq p bound a q l el
    obtain ⟨r,e,m⟩ := largest (D:=D) (B:=B) (o:=t) (by omega)
    have sm := bound r (kid.mpr e)
    obtain ⟨child,cap⟩ := forceChild h e m sm q l el
    obtain ⟨lt,p',half',a',l',q',el'⟩ := inheritChild h e sm child el cap
    exact ih _ (lt.trans_eq eq) r rfl p' half' a' q' l' el'

omit [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pure_centroid (c : Centroid T B o) :
    (∀ x, ¬D x o) ∨ (∀ x, ¬D o x) := by
  classical
  by_contra! mix
  obtain ⟨⟨x,xi⟩,⟨y,yo⟩⟩ := mix
  have i := card_pos.mpr (show (side (flip D) B o).Nonempty from
    ⟨x,group_roots h.cut (adj h.rev) (kid.mpr xi)⟩)
  have d := card_pos.mpr (show (side D B o).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr yo)⟩)
  have a : (side (flip D) B o).card-2 < (side (flip D) B o).card := by omega
  have p : (side D B o).card-2 < (side D B o).card := by omega
  rcases eitherSide h o a.le p.le with el|el
  · have q := (tailQ h.rev (o:=o) (Subset.refl _)).reverse
    exact (not_lt_of_ge el) (descent h d (fun z m => (c (adj h z m)).trans_eq h.order) q a)
  · have q := (tailQ h (o:=o) (Subset.refl _)).reverse
    exact (not_lt_of_ge el) (descent h.rev i (fun z m => (c (adj h.rev z m)).trans_eq h.order) q p)
end SumnerCut.Mixed
end
