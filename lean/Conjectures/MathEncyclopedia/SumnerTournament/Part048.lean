import Conjectures.MathEncyclopedia.SumnerTournament.Part047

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem allOut [DecidableRel R] (src : ∀ z, ¬D z o)
    (qo : Quota (N+1) D R (side D B o) (kids D o) q) :
    ∀ x ∈ H, (wins R H x).card < N+q := by
  intro x hx
  have z : side (flip D) B o = ∅ := sinkSide (D:=flip D) (fun z => src z)
  have l := sizes h o
  rw [z,card_empty] at l
  have qi := (tailQ h.rev (o:=o) (E:=kids (flip D) o) Subset.rfl).reverse
  have e := gap h hx qi qo (by change (side (flip D) B o).card+((side (flip D) B o).card-2) ≤ _;rw [z,card_empty];omega)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lastQuota (a : D o u) (first : Quota (N+1) D R (B o u) {u} p)
    (mx : ∀ w ∈ (kids D o).erase u, (B o w).card ≤ (B o u).card+2) :
    Quota (N+1) D R (side D B o) (kids D o) p := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ (kids D o).erase u) => adj h x (mem_erase.mp m).2
  have sep : Disjoint ((kids D o).erase u) ({u} : Finset W) := by simp
  have ds := group_disjoint h.tree h.cut more one sep
  have link := group_unlinked h.tree h.cut more h.ori one sep
  rw [group_single] at ds link
  have q1 := (basic h (erase_subset _ _) mx).append first (group_roots h.cut more)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge a)).inside) ds link
  rw [union_comm,union_comm _ ({u} : Finset W),singleton_union,←group_insert,
      insert_erase (kid.mpr a),Nat.sub_self,max_eq_right (Nat.zero_le _)] at q1
  exact q1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quotaPos (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1)
    (mx : ∀ w ∈ (kids D o).erase u, (B o w).card ≤ (B o u).card+2) :
    0 < reachQuota D (B o u) u := by
  classical
  have l := lastQuota h a (marked_root_quota h.tree h.ori h.ih (h.cut (h.ori.edge a)).inside half) mx
  obtain ⟨x,i,d⟩ := largeScore h
  have := allOut h src l x i
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mixedOfZero (a : D o u) (half : 2*(B o u).card ≤ N+1)
    (q : Quota (N+1) D R (B u o) {o} 0) : ∃ y, D u y := by
  classical
  by_contra! sink
  have l := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at l
  have mx (w) (m : w ∈ (kids (flip D) u).erase o) : (B u w).card ≤ (B u o).card+2 := by
    have c := card_lt_card (child_smaller h.tree h.cut (h.ori.edge a)
      (adj h.rev _ (mem_erase.mp m).2) (mem_erase.mp m).1)
    omega
  obtain ⟨x,i,d⟩ := largeScore h.rev
  have := allOut h.rev (o:=u) (fun z => sink z)
    (lastQuota h.rev (o:=u) (u:=o) a q.reverse mx) _ i
  omega
end SumnerCut.Mixed
end
