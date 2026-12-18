import Conjectures.MathEncyclopedia.SumnerTournament.Part060

section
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
variable (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkMass (a : D o u) (sink : ∀ z, ¬D u z) :
    reachQuota D (B o u) u = 0 ∨
    reachQuota D (B o u) u+1 ≤ (negativeLeaves D (B o u) u).card := by
  have i := (h.cut (h.ori.edge a)).inside
  have c := card_le_card (show outLeaves D (reach D (B o u) u) ⊆ ({u} : Finset W) from
    outLeaves_subset.trans (sink_single (fun z _ => sink z)))
  rw [card_singleton] at c
  by_cases m : u ∈ outLeaves (flip D) (reach (flip D) (B o u) u)
  · have z := (outLeaves_reach (reach_root i)).mp m
    have l := card_le_card (show outLeaves (flip D) (reach (flip D) (B o u) u) ⊆ ({u} : Finset W) from
      outLeaves_subset.trans (sink_single (fun y j d => z ⟨y,j,d⟩)))
    rw [card_singleton] at l
    unfold reachQuota
    omega
  have l := chargeExact h.tree h.ori h.cut i m
  unfold reachQuota
  omega

variable [DecidableRel R]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quotaFloor (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1) {x : V}
    (xh : x ∈ H) (top : (wins R H x).card=N+p)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) q) :
    p < q := by
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty,(sizeBranch h a)] at size
  have qu := h.ih.elementary (S:=B o u) (by have := h.positive;omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge a)).inside)
  have d := allOut h src (appendQ h a qu qi) x xh
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkLimit (src : ∀ z, ¬D z o) (a : D o u) (sink : ∀ z, ¬D u z)
    (half : 2*(B o u).card ≤ N+1) {x : V}
    (xh : x ∈ H) (top : (wins R H x).card=N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) q)
    (pos : 0 < reachQuota D (B o u) u) :
    q > reachQuota D (B o u) u+p+1 ∨
    N+2*reachQuota D (B o u) u+1 < 2*(B o u).card+p+2*q := by
  have l := quotaFloor h src a half xh top qi
  have j := sinkMass h a sink
  have b := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have c := card_le_card (show negativeLeaves D (B o u) u ⊆ B o u from
    (filter_subset _ _).trans (filter_subset _ _))
  by_contra! neg
  obtain ⟨f,cf,fu,root,pay⟩ := negPay h a (by omega) xh top mx (by omega)
    (e:=q-p) (by omega) (by omega)
  exact paidFinish h src a qi xh cf fu root (by omega)
end SumnerCut.Mixed
end
