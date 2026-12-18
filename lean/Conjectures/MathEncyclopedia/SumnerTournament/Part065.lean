import Conjectures.MathEncyclopedia.SumnerTournament.Part064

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
theorem outwardLimit (src : ∀ z, ¬D z o) (a : D o u)
    {x : V} (xh : x ∈ H) {r t : ℕ}
    (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) p)
    (tt : t+r=p) (sm : (B o u).card < N+1)
    (cost : t ≤ (negativeLeaves (flip D) (B o u) u).card)
    (wide : t ≤ (side D B u).card)
    (back : 2*(group B u (ins D o u)).card+r+2 ≤ N) :
    let b : ℤ := (B o u).card
    let j : ℤ := (negativeLeaves (flip D) (B o u) u).card
    let F : ℤ := (side D B u).card
    ((N:ℤ)-1-r)*(N-r:ℤ) ≤ 2*((N:ℤ)+r)*t+4*(b-j)*F+(b-t)^2 := by
  let b := (B o u).card
  let J := (negativeLeaves (flip D) (B o u) u).card
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  have sh := h.host
  have dim : b=F+I+1 := dims h a
  change t ≤ F at wide
  change 2*I+r+2 ≤ N at back
  change t ≤ J at cost
  have direct : ∀ y ∈ wins R H x, 2*(F:ℤ) ≤ ((wins R H y).card:ℤ) →
      ((wins R (wins (flip R) H x) y).card:ℤ) < (F:ℤ)+t := by
    intro y hy wide
    by_contra! enough
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have deg := h.tour.degrees yh
    have d := du y yh
    have ne' : y ≠ x := by rintro rfl;exact h.tour.irrefl xh xy
    have sub : wins (flip R) H x ⊆ H.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,(mem_filter.mp hz).1⟩
      rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hz).2
    have inc (D : V → V → Prop) [DecidableRel D] :
        (wins D H y).card ≤ (wins D (H.erase x) y).card+1 := by
      have l : (wins D H y).erase x ⊆ wins D (H.erase x) y := by
        intro z hz
        obtain ⟨n,j⟩ := mem_erase.mp hz
        obtain ⟨i,r⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,i⟩,r⟩
      have k := card_le_card l
      rw [card_erase_eq_ite] at k
      split at k <;> omega
    have f : (wins R H y).card ≤ (wins R (H.erase x) y).card := by
      apply card_le_card
      intro z hz
      obtain ⟨h0,dy⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl;exact (h.tour.arc xh yh ne'.symm).mp xy dy,h0⟩,dy⟩
    have g := inc (flip R)
    obtain ⟨l,cl,lu,ly,pay⟩ := directPay h a (h.tour.restrict (erase_subset x H))
      (mem_erase.mpr ⟨ne',yh⟩) sub (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
      (e:=t) (by change t ≤ F;omega) (by change F+t ≤ _;omega)
    exact paidFinish h src a qi xh cl lu (by rw [ly];exact xy)
      (by omega)
  let G := good R H x b t
  have num : (G.card:ℤ) ≤ 2*((b:ℤ)-J) := by
    by_contra! many
    obtain ⟨l,cl,lu,ly,pay⟩ := goodPay h a sm xh (e:=t)
      cost (by change 2*(b-J) ≤ G.card;omega)
    exact paidFinish h src a qi xh cl lu ly (by omega)
  have lower := h.tour.crossMin xh (N:=N) (u:=r) (by omega) (by omega)
    (by intro y i;have := du y i;omega)
  have upper := h.tour.countByFan xh (z:=(N:ℤ)+r) (b:=b) (t:=t) (f:=F)
    (by omega) (by omega) (by omega) direct num
  change ((N:ℤ)-1-r)*(N-r:ℤ) ≤ 2*((N:ℤ)+r)*t+4*((b:ℤ)-J)*F+((b:ℤ)-t)^2
  linarith only [lower,upper]

set_option maxHeartbeats 4000000 in
theorem branchLimit (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) p) :
    2*reachQuota D (B o u) u+1 < (B o u).card+2*p := by
  by_contra! big
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lt := quotaFloor h src a half xh dx qi
  let t := p-r
  have tt : t+r=p := by unfold t;omega
  let b := (B o u).card
  let S := N-b
  let P := reachQuota D (B o u) u
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  let J := (negativeLeaves (flip D) (B o u) u).card
  let L := (negativeLeaves D (B o u) u).card
  have bound : P ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have size : 0 < b := card_pos.mpr ⟨_,(h.cut (h.ori.edge a)).inside⟩
  have dim : b=F+I+1 := dims h a
  have pay : P ≤ L+F ∧ P ≤ J+I := splitCharge h a
  have jl : J ≤ b := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have ll : L ≤ b := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  change b+2*p ≤ 2*P+1 at big
  change 2*b ≤ _ at half
  have sum : N=b+S := by unfold S;omega
  by_cases cheap : 2*F+r+2 ≤ S ∧ t ≤ L
  · obtain ⟨f,cf,fu,root,pay'⟩ := negPay h a (by change b < _;omega) xh dx du
      (by change b+_+_ ≤ _;omega) (e:=t) (by change t ≤ L;omega)
      (by change 2*(b-L)+_+_+_ ≤ _;omega)
    exact paidFinish h src a qi xh cf fu root (by omega)
  have out := outwardLimit h src a xh dx du qi tt (by change b < _;omega)
    (by change t ≤ J;omega) (by change t ≤ F;omega) (by change 2*I+_+_ ≤ _;omega)
  change ((N:ℤ)-1-r)*(N-r:ℤ) ≤ 2*((N:ℤ)+r)*t+4*((b:ℤ)-J)*F+((b:ℤ)-t)^2 at out
  have sz : (N:ℤ) = (b:ℤ)+S := by omega
  have tc : (t:ℤ) = (p:ℤ)-r := by omega
  rw [sz,tc] at out
  exact fanGap S b p r J F (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) out
end SumnerCut.Mixed
end
