import Conjectures.MathEncyclopedia.SumnerTournament.Part081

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
theorem payAt (a : D o u) {x : V} (xh : x ∈ H) {r t : ℕ}
    (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (tt : t+r=p) (pos : 0 < t)
    (target : p ≤ reachQuota D (B o u) u)
    (en : t ≤ max (side D B u).card (group B u (ins D o u)).card)
    (large : 5*(B o u).card ≤ 2*N)
    (available : 2*(B o u).card+p+2 ≤ N ∨
      (2*(B o u).card+r+1 ≤ N ∧ 2*p+r+1 ≤ 2*reachQuota D (B o u) u)) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      t ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let b := (B o u).card
  let J := reachQuota D (B o u) u
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  let L := wins (flip R) H x
  have dim : b=F+I+1 := dims h a
  have bound : J ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change t ≤ max F I at en
  change p ≤ J at target
  change 5*b ≤ _ at large
  change 2*b+p+2 ≤ N ∨ (2*b+r+1 ≤ N ∧ 2*p+r+1 ≤ 2*J) at available
  have sm : (B o u).card < N+1 := by change b < _;omega
  have hsize := h.host
  obtain ⟨au,lu,sl,deg⟩ := sites h xh r dx du
  have sep := (h.tour.split_wins xh).1
  have card : 2*((B o u).card-1) ≤ L.card := by change 2*(b-1) ≤ _;unfold L;omega
  have e := h.ori.edge a
  have t0 := h.tour.restrict (erase_subset x H)
  by_cases maj : t ≤ F
  · by_cases direct : ∃ y ∈ wins R H x, 2*F ≤ (wins R H y).card ∧ F+t ≤ (wins R L y).card
    · obtain ⟨y,i,l,m⟩ := direct
      have d := deg y i
      obtain ⟨f,cf,fu,fy,pay⟩ := directPay h a t0 (au i) lu
        (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
        (e:=t) (by change t ≤ F;omega) m
      exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp i).2,pay⟩
    push Not at direct
    let G := good R H x b t
    have ga : G ⊆ wins R H x := filter_subset _ _
    have count : 2*(b-p) ≤ G.card := by
      by_contra! low
      have bot := h.tour.crossMin xh (N:=N) (u:=r) (by omega) (by omega)
        (by intro y i;have := du y i;omega)
      have top := h.tour.count_upper xh (z:=(N:ℤ)+r) (b:=b) (t:=t) (f:=F) (g:=2*((b:ℤ)-p))
        (by omega) (by omega) (by omega) (by
          intro y i l
          have d := direct y i (by omega)
          unfold L at d
          omega) (by change (G.card:ℤ) ≤ _;omega)
      have gap := thirdGap N b p r (by omega) (by omega) (by omega) (by omega)
      rw [show (p:ℤ)-r=t by omega] at gap
      linarith only [top,bot,gap]
    obtain ⟨g,cg,gu,gr,paid⟩ := launch h e (C:=kids D u) Subset.rfl (E:=ins D o u)
      (erase_subset _ _) (fun z j d => mem_erase.mpr
        ⟨by rintro rfl;exact (h.cut e).outside j,(kid (D:=flip D)).mpr d⟩)
      (branch_split h a) (dims h a) sm t0 lu (ga.trans au) (sep.mono_left ga) card
      (e:=t) (by change t ≤ J;omega) (by change t ≤ F;omega)
      (by change 2*(b-J) ≤ _;omega) (by
        intro z i
        obtain ⟨_,wide,bal⟩ := mem_filter.mp i
        have d := deg z (ga i)
        change b ≤ _+1 ∧ _ ∧ 2*I ≤ _
        omega)
    exact ⟨g,cg,gu,(mem_filter.mp (ga gr)).2,paid⟩
  obtain ⟨G,ga,num,valid⟩ := predSites h xh dx du (b:=b) (f:=F) (t:=t) (j:=J)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq : B o u = insert u (group B u (ins D o u) ∪ group B u (kids D u)) := by
    rw [branch_split h a,union_comm];rfl
  have size : (B o u).card=(group B u (ins D o u)).card+(group B u (kids D u)).card+1 := by
    change b=I+F+1;omega
  obtain ⟨g,cg,gu,gr,paid⟩ := launch h.rev e (C:=ins D o u) (erase_subset _ _)
    (E:=kids D u) Subset.rfl (fun _ _ d => kid.mpr d)
    eq size sm t0.reverse lu (ga.trans au) (sep.mono_left ga) card (e:=t)
    (by rw [reachQuota_reverse];change t ≤ J;omega) (by change t ≤ I;omega)
    (by rw [reachQuota_reverse];change 2*(b-J) ≤ _;omega)
    (by
      intro z i
      have d := deg z (ga i)
      have l := valid z i
      exact ⟨by change b ≤ _+1;omega,l.2,by change 2*F ≤ (wins R (H.erase x) z).card;omega⟩)
  exact ⟨g,cg.reverse,gu,(mem_filter.mp (ga gr)).2,paid⟩
set_option maxHeartbeats 4000000 in
theorem smallPayment (a : D o u) {x : V} (xh : x ∈ H) {r t : ℕ}
    (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (tt : t+r=p) (pos : 0 < t)
    (target : p ≤ reachQuota D (B o u) u)
    (en : t ≤ max (side D B u).card (group B u (ins D o u)).card)
    (large : 5*(B o u).card ≤ 2*N)
    (available : 2*(B o u).card+p+2 ≤ N) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      t ≤ ((B o u).image f ∩ wins (flip R) H x).card :=
  payAt h a xh dx du tt pos target en large (Or.inl available)
end SumnerCut.Mixed
end
