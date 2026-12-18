import Conjectures.MathEncyclopedia.SumnerTournament.Part098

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
theorem makeOut (av : D o v)
    {x : V} (hx : x ∈ H) {M S r t : ℕ} (n : N=M+S)
    (size : M=(B o v).card)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S)
    (heavy : M+2*r ≤ 2*reachQuota D (B o v) v)
    (cost : t ≤ reachQuota D (B o v) v)
    (room : t ≤ (side D B v).card)
    (thin : (group B v (ins D o v)).card < t)
    (small : 2*(group B v (ins D o v)).card < M) :
    ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ H.erase x ∧ R x (f v) ∧
      t ≤ ((B o v).image f ∩ wins (flip R) H x).card := by
  let L := wins (flip R) H x
  let G := good R H x M t
  let P := L.filter (fun y => M ≤ (wins R H y).card)
  let I := group B v (ins D o v)
  have sub : ins D o v ⊆ kids (flip D) v := erase_subset _ _
  have e := h.ori.edge av
  have incl (z) (j : z ∈ B o v) (d : D z v) : z ∈ ins D o v :=
    mem_erase.mpr ⟨by rintro rfl;exact (h.cut e).outside j,(kid (D:=flip D)).mpr d⟩
  have inside : I ⊆ B o v := by rw [branch_split h av];exact subset_union_right.trans (subset_insert _ _)
  obtain ⟨au,lu,lc,deg⟩ := sites h hx r top mx
  have tour := h.tour.restrict (erase_subset x H)
  have dim := dims h av
  have sm : (B o v).card < N+1 := by omega
  have ga : G ⊆ wins R H x := filter_subset _ _
  have dis := (h.tour.split_wins hx).1
  have d (y) (i : y ∈ G) : (B o v).card ≤ (wins R (H.erase x) y).card+1 ∧ t ≤ (wins R L y).card := by
    obtain ⟨j,l,k⟩ := mem_filter.mp i
    have f := deg y j
    unfold L
    omega
  let j := max (2*t) (M-2*r)
  have bound : j ≤ S-2*r := by unfold j;omega
  by_cases deep : ∃ y ∈ G, j ≤ (wins R P y).card
  · obtain ⟨y,i,k⟩ := deep
    have a := ga i
    have back := (deg y a).2
    obtain ⟨f,cf,fu,fy,pay⟩ := deepPay h e sub incl inside sm tour lu (au a) (d y i).1
      (by omega) (e:=t) (by omega) (A:=wins R P y) (by omega) (by omega)
      (filter_subset_filter _ (filter_subset _ _)) (by
        intro z zj
        have zz := (mem_filter.mp (mem_filter.mp zj).1).2
        have eq : wins R (H.erase x) z = (wins R H z).erase x := by
          ext w;simp only [wins,mem_filter,mem_erase,and_assoc]
        have l := pred_card_le_card_erase (s:=wins R H z) (a:=x)
        rw [eq]
        omega)
    exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp a).2,pay⟩
  have num : M-2*r ≤ G.card := (h.tour.largeOut hx (M:=M) (S:=S) (r:=r) (e:=t)
    (by have := h.host;omega) (by omega) (by intro y i;have := mx y i;omega) ms lim lo cap).resolve_right (fun ⟨y,i,k⟩ => deep ⟨y,i,bound.trans k⟩)
  by_cases direct : ∃ y ∈ G, 2*(side D B v).card ≤ (wins R H y).card ∧
      (side D B v).card+t ≤ (wins R L y).card
  · obtain ⟨y,i,f1,f2⟩ := direct
    have a := ga i
    have b := deg y a
    obtain ⟨f,cf,fu,fy,pay⟩ := directPay h av tour (au a) lu (by omega) (by omega) room f2
    exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp a).2,pay⟩
  push Not at direct
  have rev (y) (i : y ∈ G) : 2*I.card ≤ (wins (flip R) L y).card := by
    have a := ga i
    have c : (wins R P y).card < j := lt_of_not_ge (fun g => deep ⟨y,i,g⟩)
    by_cases good : 2*I.card ≤ (wins (flip R) L y).card
    · exact good
    have cov : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z j
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis a j
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨j,(h.tour.arc (mem_filter.mp j).1 (mem_filter.mp a).1 ne.symm).mpr b⟩)
    have l := (card_le_card cov).trans (card_union_le _ _)
    change L.card+r+1=N at lc
    change 2*I.card < M at small
    change I.card < t at thin
    have subl : wins R L y ⊆ wins R P y ∪ (H.filter (fun z => (wins R H z).card < M)) := by
      intro z m
      obtain ⟨j,d⟩ := mem_filter.mp m
      by_cases h : M ≤ (wins R H z).card
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨j,h⟩,d⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp j).1,lt_of_not_ge h⟩)
    have cc := (card_le_card subl).trans (card_union_le _ _)
    have low := lowCount h mx (d:=M) (by omega)
    have more := card_le_card (show wins R L y ⊆ wins R H y from filter_subset_filter _ (filter_subset _ _))
    have enough := direct y i
    change (B o v).card=(side D B v).card+I.card+1 at dim
    unfold j at c
    omega
  obtain ⟨f,cf,fu,fy,pay⟩ := fund h e sub incl inside sm tour lu (ga.trans au)
    (dis.mono_left ga) cost (by omega) d rev
  exact ⟨f,cf,fu,(mem_filter.mp (ga fy)).2,pay⟩
end SumnerCut.Mixed
end
