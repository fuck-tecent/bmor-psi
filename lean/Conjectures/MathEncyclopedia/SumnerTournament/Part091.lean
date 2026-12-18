import Conjectures.MathEncyclopedia.SumnerTournament.Part090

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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Narrow (B : W → W → Finset W) (D : W → W → Prop)
    (R : V → V → Prop) [DecidableRel R] (H : Finset V) (N : ℕ)
    (o v k u w : W) (x : V) (r : ℕ) : Prop where
  av : D o v
  ak : D o k
  nk : k ≠ v
  mv : ∀ y ∈ kids D o, (B o y).card ≤ (B o v).card
  runner : ∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o k).card
  mix : ∃ z, D v z
  fifth : 2*N < 5*(B o v).card
  half : 2*(B o v).card ≤ N
  tight : (B o v).card < 2*(group B o (rest D o v k)).card
  lower : 2*r+5 ≤ (B o k).card
  au : D o u
  ne : u ≠ v
  zw : w ∈ rest D o v u
  great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u
  nextq : ∀ y ∈ rest D o v u, reachQuota D (B o y) y ≤ reachQuota D (B o w) w
  xh : x ∈ H
  dx : (wins R H x).card = N+r
  du : ∀ y ∈ H, (wins R H y).card ≤ N+r
  bal : fanMax D B o u+r < reachQuota D (B o w) w
  press : (group B o ((rest D o v u).erase w)).card + reachQuota D (B o w) w < reachQuota D (B o v) v
  upper : 2*reachQuota D (B o v) v+1 < (B o v).card+2*reachQuota D (B o w) w
  miss : ∀ f, CopyOn D R (B o v) f → (B o v).image f ⊆ H.erase x → R x (f v) →
    ((B o v).image f ∩ wins (flip R) H x).card < reachQuota D (B o w) w-r-r/2

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
theorem hardSource (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v k u w x r, Narrow B D R H N o v k u w x r := by
  obtain ⟨v,k,av,ak,nk,mv,mk,lo,_,_⟩ := sourceResidual h src cent
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  let P := fun j => reachQuota D (B o j) j
  obtain ⟨u,um,great⟩ := exists_max_image ((kids D o).erase v) P ⟨k,mem_erase.mpr ⟨nk,kid.mpr ak⟩⟩
  obtain ⟨ne,j⟩:=mem_erase.mp um
  have a := kid.mp j
  have major:=mv u j
  obtain ⟨y,ym,yy⟩:=forcedThird h src cent av a ne major great xh dx du
  obtain ⟨w,zw,gn⟩:=exists_max_image (rest D o v u) P ⟨y,ym⟩
  let q := reachQuota D (B o w) w
  have bal : fanMax D B o u+r < q := yy.trans_le (gn y ym)
  have pos : 0 < q := by omega
  have cy : q ≤ reachQuota D (B o u) u := great w (mem_erase.mp zw).2
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q := quotaGroup h cent sub gn
  have bw : q ≤ (B o w).card-2 := (quota_bound h.tree h.ori h.cut (h.cut (adj h w (sub zw))).inside).trans (Nat.sub_le _ _)
  have st : q+2 ≤ (group B o (rest D o v u)).card := by
    have g : (B o w).card ≤ (group B o (rest D o v u)).card := card_le_card (subset_branch zw)
    omega
  have low := pressure h src cent av a ne zw mv great gn pos
  have cx : q < reachQuota D (B o v) v := (Nat.le_add_left q _).trans_lt low
  have fifth := twoFifths h src av a ne major half xh dx du qi st cx cy bal
  have mix := heavyMixed h src av a ne major half xh dx du qi st cx cy bal
  have hM : 2*(B o v).card ≤ N := by
    by_contra! hi
    obtain ⟨z,d⟩:=mix
    exact balancedSink h src av (by omega) z d
  have sz := one_drop h src av ak nk
  have ms : (B o v).card < 2*(group B o (rest D o v k)).card := by
    by_contra! hi
    exact mixedSourceWide h src av ak nk lo (mv k (kid.mpr ak)) half hi (by omega) mix
  have hh:=cent (h.ori.edge a)
  rw [h.order] at hh
  have qx:=singleFirst h a ne hh qi
  have db:=dims h a
  have cap : reachQuota D (B o u) u ≤ (B o u).card-2 :=
    (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have l : reachQuota D (B o u) u - (group B o (rest D o v u)).card ≤ q := by
    unfold fanMax at bal
    omega
  rw [max_eq_right l] at qx
  have up:=branchLimit h src av half qx
  have lower : 2*r+5 ≤ (B o k).card := by
    have tmp := mk u um
    unfold fanMax at bal
    omega
  exact ⟨v,k,u,w,x,r,av,ak,nk,mv,mk,mix,fifth,hM,ms,lower,a,ne,zw,great,gn,xh,dx,du,bal,low,up,
    reducedTarget h src av a ne major half xh dx du qi st cy bal⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceWindow (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v k, D o v ∧ D o k ∧ k ≠ v ∧
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) ∧
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o k).card) ∧
      2*N < 5*(B o v).card ∧ 2*(B o v).card ≤ N ∧
      5 ≤ (B o k).card ∧ (B o k).card ≤ (B o v).card ∧
      (B o v).card < 2*(N-(B o v).card-(B o k).card) := by
  obtain ⟨v,k,u,w,x,r,L⟩ := hardSource h src cent
  have sz := one_drop h src L.av L.ak L.nk
  have tl := L.tight
  have lb := L.lower
  exact ⟨v,k,L.av,L.ak,L.nk,L.mv,L.runner,L.fifth,L.half,by omega,L.mv k (kid.mpr L.ak),by omega⟩

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem payment_suffices
    (solve : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D : W → W → Prop)
      (R : V → V → Prop) [DecidableRel R] (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ y, ¬D y o) →
      ∀ v k u w x r, Narrow B D R univ N o v k u w x r →
      ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ univ.erase x ∧ R x (f v) ∧
        reachQuota D (B o w) w-r-r/2 ≤ ((B o v).image f ∩ wins (flip R) univ x).card) :
    SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  obtain ⟨v,k,u,w,x,r,L⟩ := hardSource h src cent
  obtain ⟨f,cf,fu,rf,ok⟩ := solve T B D R N h o cent src v k u w x r L
  exact (L.miss f cf fu rf).not_ge ok
end SumnerCut.Mixed
end
