import Conjectures.MathEncyclopedia.SumnerTournament.Part084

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def fanMax (D : W → W → Prop) (B : W → W → Finset W) (o u : W) : ℕ :=
  max (side D B u).card (group B u (ins D o u)).card

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
theorem secondPay (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (pr : r < p)
    (bs : p+2 ≤ (B o v).card) (ks : p+2 ≤ (B o u).card)
    (st : p+2 ≤ (group B o (rest D o v u)).card)
    (bal : fanMax D B o u + r < p)
    (cf : CopyOn D R (B o v) f) (fu : (B o v).image f ⊆ H.erase x) (rf : R x (f v))
    (half : 2*(B o v).card ≤ N+1)
    (paid : (fanMax D B o v ≤ ((B o v).image f ∩ wins (flip R) H x).card ∧
      fanMax D B o u ≤ fanMax D B o v) ∨
      2*p ≤ 2*((B o v).image f ∩ wins (flip R) H x).card+3*r) : False := by
  let b := (B o v).card
  let k := (B o u).card
  let s := (group B o (rest D o v u)).card
  let L := wins (flip R) H x
  let Z := (B o v).image f
  let w := (Z ∩ L).card
  let A := wins R H x \ Z
  let U := H.erase x \ Z
  have n : N=b+k+s := one_drop h src av a ne
  change p+2 ≤ b at bs
  change p+2 ≤ k at ks
  change p+2 ≤ s at st
  change 2*b ≤ _ at half
  change (fanMax D B o v ≤ w ∧ fanMax D B o u ≤ fanMax D B o v) ∨ 2*p ≤ 2*w+3*r at paid
  have zv : Z.card=b := cf.size
  have wc : w ≤ b := (card_le_card (show Z ∩ L ⊆ Z from inter_subset_left)).trans zv.le
  have dim := dims h av
  have dim' := dims h a
  change b=_ at dim
  change k=_ at dim'
  unfold fanMax at paid bal
  have sh : U.card+b+1=2*N := by
    have l : U.card=(H.erase x).card-Z.card := card_sdiff_of_subset fu
    have d := card_le_card fu
    rw [card_erase_of_mem xh,h.host] at l d
    unfold Z at zv
    unfold Z at l
    omega
  have hh : N+r+w ≤ A.card+b := by
    have co := card_le_card (show (Z ∩ wins R H x) ∪ (Z ∩ L) ⊆ Z from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint ((h.tour.split_wins xh).1.mono inter_subset_right inter_subset_right)] at co
    have j : A.card + (Z ∩ wins R H x).card = (wins R H x).card := by
      rw [inter_comm];exact card_sdiff_add_card_inter _ _
    unfold w L
    omega
  obtain ⟨wu,lu,lc,_⟩ := sites h xh r dx du
  change L ⊆ H.erase x at lu
  have sub : U ⊆ H := sdiff_subset.trans (erase_subset _ _)
  have au : A ⊆ U := sdiff_subset_sdiff wu Subset.rfl
  have top (y) (j : y ∈ U) : (wins R U y).card ≤ N+r := by
    apply le_trans _ (du y (sub j))
    exact card_le_card (filter_subset_filter _ sub)
  have t := h.tour.restrict sub
  obtain ⟨y,ya,wide,back⟩ := freeSite t au (by omega) (by omega) top (by omega)
  have ly : y ∉ L \ Z := fun j => disjoint_left.mp (h.tour.split_wins xh).1
    (mem_sdiff.mp ya).1 (mem_sdiff.mp j).1
  have count : (L \ Z).card + w + r+1=N := by
    unfold w
    rw [inter_comm,card_sdiff_add_card_inter]
    exact lc
  obtain ⟨g,cg,gu,gy,pay⟩ := followPay h a t (sdiff_subset_sdiff lu Subset.rfl) (au ya) ly
    (e:=p-r-w) (by change k-1+_ ≤ _;omega) (by omega) (by omega) (by omega) (by omega)
  apply pairFinish h src av a ne qi xh cf fu rf cg gu (by rw [gy];exact (mem_filter.mp (mem_sdiff.mp ya).1).2)
  change N+p ≤ _+w+((B o u).image g ∩ (L \ Z)).card
  omega
end SumnerCut.Mixed
end
