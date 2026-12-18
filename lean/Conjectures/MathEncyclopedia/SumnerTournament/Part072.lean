import Conjectures.MathEncyclopedia.SumnerTournament.Part071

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
theorem priorityQuota (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u) :
    ∃ p, 0 < p ∧ p ≤ reachQuota D (B o u) u ∧
      p+2 ≤ (group B o (rest D o v u)).card ∧
      Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) p ∧
      Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u)
        (reachQuota D (B o u) u) := by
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
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have cy : Y ≤ K-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have lq : r < Y := quotaFloor h src av half xh dx qi
  have lo : 3 ≤ K := by omega
  have upper : K ≤ 2*s := by
    by_contra! large
    exact excludeConcentrated h src av a ne lo major half large
  obtain ⟨p,cp,le,lt⟩ : ∃ p, Quota (N+1) D R (group B o ((kids D o).erase v))
      ((kids D o).erase v) p ∧ p ≤ Y ∧ p+2 ≤ s := by
    by_cases b : K ≤ s
    · exact ⟨Y,qi,le_rfl,by omega⟩
    obtain ⟨p,qp,le,lt⟩ := listOrder h a ne half' (le_of_not_ge b)
    change p ≤ Y at le
    change p ≤ max (Y-s) (s-2) at lt
    exact ⟨p,qp,le,by omega⟩
  have lp := quotaFloor h src av half xh dx cp
  have qr : Quota (N+1) D R (group B o (rest D o u v)) (rest D o u v) Y := by
    rw [eqr]
    exact quotaGroup h cent ((erase_subset _ _).trans (erase_subset _ _))
      (fun y j => great y (mem_erase.mp j).2)
  have bi := singleFirst h av ne.symm half qr
  rw [eqr] at bi
  have limit : 2*X+1 < M+2*p := branchLimit h src av half cp
  have xl : X-s ≤ Y := by
    by_contra! huge
    have sm : s ≤ K := by change 2*M ≤ _ at half;omega
    have sv : ∀ z, ¬D v z := fun z d =>
      mixedSourceWide h src av a ne lo major half (by change 2*s ≤ M;omega) sm ⟨z,d⟩
    have bad := sinkLimit h src av sv half xh dx du cp (by change 0 < X;omega)
    change p > X+r+1 ∨ N+2*X+1 < 2*M+r+2*p at bad
    change 2*M ≤ _ at half
    omega
  change Quota _ _ _ _ _ (max (X-s) Y) at bi
  rw [max_eq_right xl] at bi
  exact ⟨p,by omega,le,lt,cp,bi⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem maxMixed (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u) :
    ∃ z, D u z := by
  obtain ⟨p,pos,le,lt,cp,bi⟩ := priorityQuota h src cent av a ne major great
  by_contra! sink
  have half := cent (h.ori.edge av)
  have half' := cent (h.ori.edge a)
  rw [h.order] at half half'
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lp := quotaFloor h src av half xh dx cp
  have n := one_drop h src av a ne
  have bad := sinkLimit h src a sink half' xh dx du bi (by omega)
  omega
end SumnerCut.Mixed
end
