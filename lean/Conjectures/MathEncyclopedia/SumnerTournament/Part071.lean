import Conjectures.MathEncyclopedia.SumnerTournament.Part070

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quotaGroup (cent : Centroid T B o) (sub : E ⊆ kids D o)
    (cost : ∀ y ∈ E, reachQuota D (B o y) y ≤ p) :
    Quota (N+1) D R (group B o E) E p := by
  obtain ⟨x,_,_⟩ := largeScore h
  let _ : Nonempty V := ⟨x⟩
  apply group_quota h.tree h.cut (fun z m => adj h z (sub m)) h.ori
  intro z j U A t sub' big marks
  have e := adj h z (sub j)
  have half := cent e
  rw [h.order] at half
  have l := cost z j
  exact marked_root_quota h.tree h.ori h.ih (h.cut e).inside half U A t sub' big (by omega)

omit [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem singleFirst (a : D o u) (ne : u ≠ v) (half : 2*(B o u).card ≤ N+1)
    (qr : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q) :
    Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v)
      (max (reachQuota D (B o u) u - (group B o (rest D o v u)).card) q) := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun x m => adj h x (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have q1 := l.append qr (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1
  exact q1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem maxSinkGap (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card)
    (major : (B o u).card ≤ (B o v).card)
    (mid : (B o u).card ≤ (group B o (rest D o v u)).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u)
    (sink : ∀ z, ¬D u z) :
    (group B o (rest D o v u)).card+reachQuota D (B o u) u < reachQuota D (B o v) v ∧
    ∃ z, D v z := by
  let s := (group B o (rest D o v u)).card
  let X := reachQuota D (B o v) v
  let Y := reachQuota D (B o u) u
  let M := (B o v).card
  let K := (B o u).card
  have half := cent (h.ori.edge av)
  have half' := cent (h.ori.edge a)
  rw [h.order] at half half'
  have n : N=M+K+s := one_drop h src av a ne
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have qi := quotaGroup h cent (erase_subset _ _) great
  have qr : Quota (N+1) D R (group B o (rest D o u v)) (rest D o u v) Y := by
    rw [eqr]
    exact quotaGroup h cent ((erase_subset _ _).trans (erase_subset _ _))
      (fun y j => great y (mem_erase.mp j).2)
  have bi := singleFirst h av ne.symm half qr
  rw [eqr] at bi
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lq : r < Y := quotaFloor h src av half xh dx qi
  have ly := sinkLimit h src a sink half' xh dx du bi (by change 0 < Y;omega)
  have cy : Y ≤ K-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change max (X-s) Y > Y+r+1 ∨ N+2*Y+1 < 2*K+r+2*max (X-s) Y at ly
  change K ≤ M at major
  change K ≤ s at mid
  change 3 ≤ K at lo
  change 2*M ≤ _ at half
  have l : s+Y < X := by omega
  refine ⟨l,?_⟩
  by_contra! sv
  have lx := sinkLimit h src av sv half xh dx du qi (by change 0 < X;omega)
  change Y > X+r+1 ∨ N+2*X+1 < 2*M+r+2*Y at lx
  omega
end SumnerCut.Mixed
end
