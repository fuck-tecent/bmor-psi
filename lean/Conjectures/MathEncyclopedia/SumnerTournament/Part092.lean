import Conjectures.MathEncyclopedia.SumnerTournament.Part091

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
theorem extraPair (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (cost : q ≤ reachQuota D (B o v) v)
    (bs : q+2 ≤ (B o v).card) (ks : q+2 ≤ (B o u).card)
    (st : (B o u).card ≤ (group B o (rest D o v u)).card)
    (large : 5*(B o v).card ≤ 2*N)
    (room : 2*(B o v).card+q+2 ≤ N)
    (bal : fanMax D B o u + r < q)
    (cap : 2*p+1 ≤ (B o v).card+(B o u).card+2*r)
    (gain : p+1+fanMax D B o u ≤ min (fanMax D B o v) (q-r)+(B o u).card+r) : False := by
  let t₀ := min (fanMax D B o v) (q-r)
  have head := dims h av
  have tj : 0 < t₀ := by unfold t₀ fanMax;omega
  obtain ⟨f,cf,fu,rf,paid⟩ := smallPayment h av xh dx du (t:=t₀) rfl tj
    (by unfold t₀;omega) (min_le_left _ _) large (by unfold t₀;omega)
  let b := (B o v).card
  let k := (B o u).card
  let s := (group B o (rest D o v u)).card
  let L := wins (flip R) H x
  let Z := (B o v).image f
  let w := (Z ∩ L).card
  let A := wins R H x \ Z
  let U := H.erase x \ Z
  have n : N=b+k+s := one_drop h src av a ne
  change q+2 ≤ b at bs
  change q+2 ≤ k at ks
  change k ≤ s at st
  change 2*b+q+2 ≤ N at room
  change 2*p+1 ≤ b+k+2*r at cap
  change t₀ ≤ w at paid
  change p+1+fanMax D B o u ≤ t₀+k+r at gain
  have dim := dims h av
  have dim' := dims h a
  change b=_ at dim
  change k=_ at dim'
  have gw : p+1+fanMax D B o u ≤ w+k+r := by omega
  have wc0 : b ≤ 2*w+1 ∨ q ≤ w+r := by unfold t₀ fanMax at paid;omega
  unfold fanMax at gw bal
  have wr : r ≤ w := by omega
  clear gain paid tj head dim
  have zv : Z.card=b := cf.size
  have wc : w ≤ b := (card_le_card (show Z ∩ L ⊆ Z from inter_subset_left)).trans zv.le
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
