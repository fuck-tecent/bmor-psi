import Conjectures.MathEncyclopedia.SumnerTournament.Part087

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset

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
omit [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem leading (a : D o u) (inside : u ∈ E) (sub : E ⊆ kids D o)
    (half : 2*(B o u).card ≤ N+1)
    (qr : Quota (N+1) D R (group B o (E.erase u)) (E.erase u) q)
    (less : reachQuota D (B o u) u ≤ (group B o (E.erase u)).card+q) :
    Quota (N+1) D R (group B o E) E q := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ E.erase u) => adj h x (sub (mem_erase.mp m).2)
  have sep : Disjoint ({u} : Finset W) (E.erase u) := by simp
  have link := group_unlinked h.tree h.cut one h.ori more sep
  have ds := group_disjoint h.tree h.cut one more sep
  rw [group_single] at ds link
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have q1 := l.append qr (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  rw [singleton_union,←group_insert,insert_erase inside,max_eq_right
    (Nat.sub_le_iff_le_add.mpr (by omega))] at q1
  exact q1

omit [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem trimSize (a : D o u) (inside : u ∈ E) (sub : E ⊆ kids D o) :
    (group B o E).card=(B o u).card+(group B o (E.erase u)).card := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ E.erase u) => adj h x (sub (mem_erase.mp m).2)
  have sep : Disjoint ({u} : Finset W) (E.erase u) := by simp
  have ds := group_disjoint h.tree h.cut one more sep
  rw [group_single] at ds
  conv_lhs => rw [←insert_erase inside,group_insert,card_union_of_disjoint ds]

set_option maxHeartbeats 4000000 in
theorem pressure (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v) (zw : w ∈ rest D o v u)
    (mv : ∀ y ∈ kids D o, (B o y).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u)
    (next : ∀ y ∈ rest D o v u, reachQuota D (B o y) y ≤ reachQuota D (B o w) w)
    (pos : 0 < reachQuota D (B o w) w) :
    (group B o ((rest D o v u).erase w)).card + reachQuota D (B o w) w < reachQuota D (B o v) v := by
  by_contra! cheap
  let q := reachQuota D (B o w) w
  let E := rest D o u w
  obtain ⟨wu,wm⟩ := mem_erase.mp zw
  obtain ⟨wv,wk⟩ := mem_erase.mp wm
  have aw := kid.mp wk
  have sub : E ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have ve : v ∈ E := mem_erase.mpr ⟨wv.symm,mem_erase.mpr ⟨ne.symm,kid.mpr av⟩⟩
  have eq : E.erase v = (rest D o v u).erase w := by
    unfold E rest
    ext z; simp only [mem_erase]; tauto
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qt : Quota (N+1) D R (group B o (E.erase v)) (E.erase v) q := by
    rw [eq]
    exact quotaGroup h cent ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
      (fun y j => next y (mem_erase.mp j).2)
  have qi := leading h av ve sub half qt (by rw [eq];exact cheap)
  have n := one_drop h src a aw wu
  have sz := trimSize h av ve sub
  have vu := mv u (kid.mpr a)
  have vw := mv w wk
  have cu := great w wm
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have bw := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge aw)).inside).trans (Nat.sub_le _ _)
  have ub : (B o u).card ≤ 2*(group B o (rest D o v u)).card := by
    by_contra! no
    exact excludeConcentrated h src av a ne (by omega) vu half no
  have wb : (B o w).card ≤ 2*(group B o (rest D o v w)).card := by
    by_contra! no
    exact excludeConcentrated h src av aw wv (by omega) vw half no
  have n1 := one_drop h src av a ne
  have n2 := one_drop h src av aw wv
  unfold E at sz qi
  unfold q at qi
  exact excludeTwins h src a aw wu pos cu le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) qi (by omega) (by omega)
end SumnerCut.Mixed
end
