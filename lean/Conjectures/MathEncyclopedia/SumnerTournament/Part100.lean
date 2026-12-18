import Conjectures.MathEncyclopedia.SumnerTournament.Part099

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
theorem makeIn (av : D o v)
    {x : V} (hx : x ∈ H) {M S r t : ℕ} (n : N=M+S)
    (size : M=(B o v).card)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S)
    (heavy : M+2*r ≤ 2*reachQuota D (B o v) v)
    (cost : t ≤ reachQuota D (B o v) v)
    (room : t ≤ (group B v (ins D o v)).card)
    (thin : (side D B v).card < t)
    (small : 2*(side D B v).card < M) :
    ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ H.erase x ∧ R x (f v) ∧
      t ≤ ((B o v).image f ∩ wins (flip R) H x).card := by
  let L := wins (flip R) H x
  let A := wins R H x
  let F := (side D B v).card
  let G := A.filter (fun y => 2*F ≤ (wins R H y).card ∧ t ≤ (wins (flip R) L y).card)
  have sub : kids D v ⊆ kids (flip (flip D)) v := Subset.rfl
  have e := h.ori.edge av
  have incl (z) (_ : z ∈ B o v) (d : flip D z v) : z ∈ kids D v := kid.mpr d
  have inside : group B v (kids D v) ⊆ B o v := by
    rw [branch_split h av];exact subset_union_left.trans (subset_insert _ _)
  obtain ⟨au,lu,lc,deg⟩ := sites h hx r top mx
  have tour := h.tour.restrict (erase_subset x H)
  have dim := dims h av
  have sm : (B o v).card < N+1 := by omega
  have ga : G ⊆ A := filter_subset _ _
  have dis := (h.tour.split_wins hx).1
  have high (z) (j : z ∈ H.erase x) : (B o v).card ≤ (wins (flip R) (H.erase x) z).card+1 := by
    have l := tour.degrees j
    rw [card_erase_of_mem hx,h.host] at l
    have m := mx z (mem_erase.mp j).2
    have d : (wins R (H.erase x) z).card ≤ (wins R H z).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  have d (y) (i : y ∈ G) : (B o v).card ≤ (wins (flip R) (H.erase x) y).card+1 ∧
      t ≤ (wins (flip R) L y).card :=
    ⟨high y (au (ga i)),(mem_filter.mp i).2.2⟩
  have price : t ≤ reachQuota (flip D) (B o v) v := by rw [reachQuota_reverse];exact cost
  have base : 2*((B o v).card-reachQuota (flip D) (B o v) v) ≤ M-2*r := by
    rw [reachQuota_reverse];omega
  have test : M-2*r ≤ G.card ∨ ∃ y ∈ A, 2*F ≤ (wins R H y).card ∧ S-2*r ≤ (wins (flip R) L y).card :=
    largeIn h hx n top mx ms lim lo cap thin small
  by_cases deep : ∃ y ∈ A, 2*F ≤ (wins R H y).card ∧ S-2*r ≤ (wins (flip R) L y).card
  · obtain ⟨y,i,l,k⟩ := deep
    have b := (deg y i).1
    obtain ⟨f,cf,fu,fy,pay⟩ := deepPay h.rev e sub incl inside sm tour.reverse lu (au i) (high y (au i))
      (by change 2*F ≤ (wins R (H.erase x) y).card;omega)
      (e:=t) (by change _+(side D B v).card+_ ≤ _;omega)
      (A:=wins (flip R) L y) (by omega) (by omega) Subset.rfl (by
        intro z zj;exact high z (lu (mem_filter.mp zj).1))
    exact ⟨f,cf.reverse,fu,by rw [fy];exact (mem_filter.mp i).2,pay⟩
  have num := test.resolve_right deep
  have rev (y) (i : y ∈ G) : 2*(group B v (kids D v)).card ≤ (wins (flip (flip R)) L y).card := by
    have a := ga i
    have c : (wins (flip R) L y).card < S-2*r :=
      lt_of_not_ge (fun k => deep ⟨y,a,(mem_filter.mp i).2.1,k⟩)
    have cov : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z j
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis a j
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨j,(h.tour.arc (mem_filter.mp j).1 (mem_filter.mp a).1 ne.symm).mpr b⟩)
    have l := (card_le_card cov).trans (card_union_le _ _)
    change L.card+r+1=N at lc
    change 2*(side D B v).card ≤ (wins R L y).card
    omega
  obtain ⟨f,cf,fu,fy,pay⟩ := fund h.rev e sub incl inside sm tour.reverse lu (ga.trans au)
    (dis.mono_left ga) price (base.trans num) d rev
  exact ⟨f,cf.reverse,fu,(mem_filter.mp (ga fy)).2,pay⟩
end SumnerCut.Mixed
end
