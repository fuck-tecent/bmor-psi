import Conjectures.MathEncyclopedia.SumnerTournament.Part086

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
theorem forcedQuota (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (lo : 3 ≤ (B o u).card)
    (upper : (B o u).card ≤ 2*(group B o (rest D o v u)).card)
    (le : q ≤ reachQuota D (B o u) u)
    (cap : q+2 ≤ (group B o (rest D o v u)).card)
    (diff : reachQuota D (B o u) u ≤ (group B o (rest D o v u)).card+q)
    (qt : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q) :
    fanMax D B o u+r < q ∧ reachQuota D (B o v) v ≤ (group B o (rest D o v u)).card+q := by
  let s := (group B o (rest D o v u)).card
  let X := reachQuota D (B o v) v
  let M := (B o v).card
  let K := (B o u).card
  have n : N=M+K+s := one_drop h src av a ne
  have half' : 2*(B o u).card ≤ N+1 := by omega
  have l := singleFirst h a ne half' qt
  rw [max_eq_right (Nat.sub_le_iff_le_add.mpr (by omega))] at l
  have pr := quotaFloor h src av half xh dx l
  have lim : 2*X+1 < M+2*q := branchLimit h src av half l
  change q+2 ≤ s at cap
  change K ≤ M at major
  change 2*M ≤ _ at half
  change K ≤ 2*s at upper
  have lx : X ≤ s+q := by
    by_contra! huge
    have sv : ∀ z, ¬D v z := fun z d =>
      mixedSourceWide h src av a ne lo major half (by change 2*s ≤ M;omega)
        (by change s ≤ K;omega) ⟨z,d⟩
    have bad := sinkLimit h src av sv half xh dx du l (by change 0 < X;omega)
    change q > X+r+1 ∨ N+2*X+1 < 2*M+r+2*q at bad
    omega
  refine ⟨?_,lx⟩
  by_contra! enough
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have m := singleFirst h av ne.symm half (q:=q) (by rw [eqr];exact qt)
  rw [eqr,max_eq_right (show reachQuota D (B o v) v - (group B o (rest D o v u)).card ≤ q by
    change X-s ≤ q;omega)] at m
  obtain ⟨f,cf,fu,rf,pay⟩ := smallPayment h a xh dx du (t:=q-r) (by omega) (by omega) le
    (by change q-r ≤ fanMax D B o u;omega) (by change 5*K ≤ _;omega) (by change 2*K+_+_ ≤ _;omega)
  exact paidFinish h src a m xh cf fu rf (by omega)

set_option maxHeartbeats 4000000 in
theorem forcedThird (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r) :
    ∃ z ∈ rest D o v u, fanMax D B o u + r < reachQuota D (B o z) z := by
  let s := (group B o (rest D o v u)).card
  let b := (B o u).card
  let Y := reachQuota D (B o u) u
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qi := quotaGroup h cent (erase_subset _ _) great
  have l : r < Y := quotaFloor h src av half xh dx qi
  have c : Y ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have lo : 3 ≤ b := by omega
  have upper : b ≤ 2*s := by
    by_contra! large
    exact excludeConcentrated h src av a ne lo major half large
  have d : b ≤ 2*fanMax D B o u + 1 := by
    have dim : b=_ := dims h a
    unfold fanMax
    omega
  let q := min (min Y (s-2)) (fanMax D B o u+r)
  have sl : 3 ≤ s := by
    obtain ⟨_,_,_,b',_,_⟩ := priorityQuota h src cent av a ne major great
    by_contra! small
    change _+2 ≤ s at b'
    omega
  by_contra! few
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have qr : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q := by
    apply quotaGroup h cent sub
    intro z j
    have e : reachQuota D (B o z) z ≤ Y := great z (mem_erase.mp j).2
    have f : (B o z).card ≤ s := card_le_card (subset_branch j)
    have b0 := (quota_bound h.tree h.ori h.cut (h.cut (adj h z (sub j))).inside).trans (Nat.sub_le _ _)
    have g := few z j
    unfold q;omega
  have v' := forcedQuota h src av a ne major half xh dx du lo upper
    (by change q ≤ Y;unfold q;omega) (by change q+2 ≤ s;unfold q;omega)
    (by change Y ≤ s+q;unfold q;omega) qr
  exact (not_lt_of_ge (min_le_right _ _)) v'.1
end SumnerCut.Mixed
end
