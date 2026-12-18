import Conjectures.MathEncyclopedia.SumnerTournament.Part100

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
theorem payLargest (av : D o v)
    {x : V} (hx : x ∈ H) {M S r t : ℕ} (n : N=M+S)
    (size : M=(B o v).card)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S) (bot : r ≤ 2*t)
    (heavy : M+2*r ≤ 2*reachQuota D (B o v) v)
    (cost : t ≤ reachQuota D (B o v) v)
    (room : t ≤ fanMax D B o v) :
    ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ H.erase x ∧ R x (f v) ∧
      t ≤ ((B o v).image f ∩ wins (flip R) H x).card := by
  unfold fanMax at room
  have dim := dims h av
  by_cases thin : (side D B v).card < t
  · exact makeIn h av hx n size top mx ms lim lo cap heavy cost (by omega) thin (by omega)
  by_cases slim : (group B v (ins D o v)).card < t
  · exact makeOut h av hx n size top mx ms lim lo cap heavy cost (by omega) slim (by omega)
  obtain ⟨au,lu,lc,deg⟩ := sites h hx r top mx
  have host := h.host
  have ah : wins R H x ⊆ H := filter_subset _ _
  obtain ⟨y,ya,wide,_⟩ := freeSite h.tour ah (by omega) (by omega) mx (by omega)
  have d := deg y ya
  have ly : y ∉ wins (flip R) H x := disjoint_left.mp (h.tour.split_wins hx).1 ya
  obtain ⟨f,cf,fu,fy,pay⟩ := followPay h av (h.tour.restrict (erase_subset x H)) lu
    (au ya) ly (e:=t) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp ya).2,pay⟩

set_option maxHeartbeats 4000000 in
theorem noNarrow (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    {k : W} {x : V} {r : ℕ} (L : Narrow B D R H N o v k u w x r) : False := by
  let M := (B o v).card
  let b := (B o u).card
  let s := (group B o (rest D o v u)).card
  let S := b+s
  let q := reachQuota D (B o w) w
  let DX := fanMax D B o v
  let DY := fanMax D B o u
  have n : N=M+S := (one_drop h src L.av L.au L.ne).trans (Nat.add_assoc _ _ _)
  have nb : N=M+b+s := one_drop h src L.av L.au L.ne
  have d : M ≤ 2*DX+1 := by have c : M=_ := dims h L.av;unfold DX fanMax;omega
  have e : b ≤ 2*DY+1 := by have c : b=_ := dims h L.au;unfold DY fanMax;omega
  have half : 2*M ≤ N := L.half
  have bound : reachQuota D (B o u) u ≤ b-2 :=
    (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge L.au)).inside).trans (Nat.sub_le _ _)
  have cost : q ≤ reachQuota D (B o u) u := L.great w (mem_erase.mp L.zw).2
  have pos : DY+r < q := L.bal
  have ks : q+2 ≤ b := by omega
  have great : b ≤ M := L.mv u (kid.mpr L.au)
  have bs : q+2 ≤ M := by omega
  have fifth : 2*N < 5*M := L.fifth
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q :=
    quotaGroup h cent sub L.nextq
  have st : q+2 ≤ s := by
    have l : q ≤ (B o w).card-2 :=
      (quota_bound h.tree h.ori h.cut (h.cut (adj h w (sub L.zw))).inside).trans (Nat.sub_le _ _)
    have c : (B o w).card ≤ s := card_le_card (subset_branch L.zw)
    omega
  have p : q < reachQuota D (B o v) v := (Nat.le_add_left q _).trans_lt L.press
  have hv : 2*(B o v).card ≤ N+1 := by change 2*M ≤ N+1;omega
  by_cases order : DY ≤ DX
  · let t := min DX (q-r-r/2)
    have high : t ≤ fanMax D B o v := min_le_left _ _
    obtain ⟨f,cf,fu,rf,paid⟩ := payLargest h L.av L.xh n rfl L.dx L.du
      (by omega) (by omega) (by omega) (t:=t) (by unfold t;omega) (by unfold t;omega)
      (heavyQuota h src cent L) (by unfold t;omega) high
    apply secondPay h src L.av L.au L.ne L.xh L.dx L.du qi (by omega) bs ks st L.bal cf fu rf hv
    change (DX ≤ _ ∧ DY ≤ DX) ∨ _
    unfold t at paid
    omega
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have hi : 2*(B o u).card ≤ N+1 := by change 2*b ≤ _;omega
  have nk : N=M+(B o k).card+(group B o (rest D o v k)).card := one_drop h src L.av L.ak L.nk
  have tight : M < 2*(group B o (rest D o v k)).card := L.tight
  have ub : b ≤ (B o k).card := L.runner u (mem_erase.mpr ⟨L.ne,kid.mpr L.au⟩)
  obtain ⟨f,cf,fu,rf,paid⟩ := smallPayment h L.au L.xh L.dx L.du (t:=DY) rfl (by omega) (by omega)
    le_rfl (by change 5*b ≤ _;omega) (by change 2*b+_+_ ≤ _;omega)
  exact secondPay h src L.au L.av L.ne.symm L.xh L.dx L.du (p:=q) (by rw [eqr];exact qi) (by omega)
    ks bs (by rw [eqr];exact st) (by change DX+_ < _;omega) cf fu rf hi
    (Or.inl ⟨paid,le_of_not_ge order⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem noSource (src : ∀ z, ¬D z o) (cent : Centroid T B o) : False := by
  obtain ⟨_,_,_,_,_,_,L⟩ := hardSource h src cent
  exact noNarrow h src cent L

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sumner : SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  exact noSource h src cent
end SumnerCut.Mixed
end
