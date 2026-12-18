import Conjectures.MathEncyclopedia.SumnerTournament.Part055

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
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceScore (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) (sc : N ≤ (wins R H x).card) :
    (wins R H x).card+2 < N+max ((B o u).card-(group B o (rest D o v u)).card)
      (group B o (rest D o v u)).card := by
  let s := (group B o (rest D o v u)).card
  have sz : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have E := tailQ h (o:=o) (E:=rest D o v u) ((erase_subset _ _).trans (erase_subset _ _))
  have one : ∀ w ∈ ({u} : Finset W), T.Adj o w := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun w m => adj h w (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := h.ih.elementary (S:=B o u) (by omega) (singleton_subset_iff.mpr base)
  have q1 := l.append E (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1
  have b := (h.cut (h.ori.edge av)).inside
  have j := appendQ h av (h.ih.elementary (by omega) (singleton_subset_iff.mpr b)) q1
  have d := allOut h src j x xh
  have ec := congrArg card (split_rest h a ne).1
  rw [card_union_of_disjoint ds] at ec
  unfold s rest at *
  omega

end SumnerCut.Mixed
end
