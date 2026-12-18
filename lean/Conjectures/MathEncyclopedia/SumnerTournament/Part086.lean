import Conjectures.MathEncyclopedia.SumnerTournament.Part085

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem orderedTwin (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (cost : p ≤ reachQuota D (B o v) v) (pos : 0 < p)
    (ks : p+2 ≤ (B o u).card) (halfOther : 2*(B o u).card ≤ N+1)
    (st : p+2 ≤ (group B o (rest D o v u)).card)
    (large : 5*(B o v).card ≤ 2*N)
    (room : 2*(B o v).card+p+2 ≤ N)
    (order : fanMax D B o u ≤ fanMax D B o v)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (last : reachQuota D (B o u) u ≤ (group B o (rest D o v u)).card + p) : False := by
  have n := one_drop h src av a ne
  have bound := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have bs : p+2 ≤ (B o v).card := by omega
  have q := singleFirst h a ne halfOther qi
  rw [max_eq_right (Nat.sub_le_iff_le_add.mpr (by omega))] at q
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lp := quotaFloor h src av (by omega) xh dx q
  let t := min (p-r) (fanMax D B o v)
  have c : 0 < fanMax D B o v := by have := dims h av;unfold fanMax;omega
  have paid : t ≤ fanMax D B o v := min_le_right _ _
  obtain ⟨f,cf,fu,rf,pay⟩ := smallPayment h av xh dx du (t:=t) rfl
    (by unfold t;omega) (by unfold t;omega) paid large (by unfold t;omega)
  by_cases ok : p ≤ r+t
  · exact paidFinish h src av q xh cf fu rf (by omega)
  exact secondPay h src av a ne xh dx du qi lp bs ks st
    (by unfold t at ok;omega) cf fu rf (by omega) (Or.inl ⟨by unfold t at *;omega,order⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem excludeTwins (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (pos : 0 < p)
    (cv : p ≤ reachQuota D (B o v) v) (cu : p ≤ reachQuota D (B o u) u)
    (st : p+2 ≤ (group B o (rest D o v u)).card)
    (lv : 5*(B o v).card ≤ 2*N) (lu : 5*(B o u).card ≤ 2*N)
    (rv : 2*(B o v).card+p+2 ≤ N) (ru : 2*(B o u).card+p+2 ≤ N)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (lastV : reachQuota D (B o v) v ≤ (group B o (rest D o v u)).card + p)
    (lastU : reachQuota D (B o u) u ≤ (group B o (rest D o v u)).card + p) : False := by
  have bv := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  rcases le_total (fanMax D B o u) (fanMax D B o v) with d|d
  · exact orderedTwin h src av a ne cv pos (by omega) (by omega) st lv rv d qi lastU
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  exact orderedTwin h src a av ne.symm cu pos (by omega) (by omega) (by rw [eqr];exact st) lu ru d
    (by rw [eqr];exact qi) (by rw [eqr];exact lastV)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem thirdQuota (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (mv : ∀ y ∈ kids D o, reachQuota D (B o y) y ≤ reachQuota D (B o v) v)
    (mu : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u) :
    N < 3*(B o v).card ∨ N < 3*(B o u).card := by
  by_contra! bound
  obtain ⟨x,j,l⟩ := largeScore h
  obtain ⟨y,m,i⟩ := another h src cent av j (p:=(wins R H x).card-N) (by omega)
  have p := (i.trans_le (mu y m))
  have d := mv u (kid.mpr a)
  have bv := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have n := one_drop h src av a ne
  have qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u)
      (reachQuota D (B o u) u) :=
    quotaGroup h cent ((erase_subset _ _).trans (erase_subset _ _))
      (fun z j => mu z (mem_erase.mp j).2)
  exact excludeTwins h src av a ne (by omega) d le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) qi (by omega) (by omega)
end SumnerCut.Mixed
end
