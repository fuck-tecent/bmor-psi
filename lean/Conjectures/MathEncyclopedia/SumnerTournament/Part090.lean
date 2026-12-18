import Conjectures.MathEncyclopedia.SumnerTournament.Part089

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
theorem reducedTarget (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q)
    (st : q+2 ≤ (group B o (rest D o v u)).card)
    (cy : q ≤ reachQuota D (B o u) u)
    (bal : fanMax D B o u+r < q) :
    ∀ f, CopyOn D R (B o v) f → (B o v).image f ⊆ H.erase x → R x (f v) →
      ((B o v).image f ∩ wins (flip R) H x).card < q-r-r/2 := by
  have bound := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  intro f cf fu rf
  by_contra! ok
  exact secondPay h src av a ne xh dx du qi (by omega) (by omega) (by omega) st bal cf fu rf half
    (Or.inr (by omega))

set_option maxHeartbeats 4000000 in
theorem heavyMixed (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q)
    (st : q+2 ≤ (group B o (rest D o v u)).card)
    (cx : q < reachQuota D (B o v) v) (cy : q ≤ reachQuota D (B o u) u)
    (bal : fanMax D B o u+r < q) :
    ∃ y, D v y := by
  have miss := reducedTarget h src av a ne major half xh dx du qi st cy bal
  have n := one_drop h src av a ne
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  by_contra! sink
  have dim := dims h a
  unfold fanMax at bal
  have j := sinkMass h av sink
  have l := card_le_card (show negativeLeaves D (B o v) v ⊆ B o v from
    (filter_subset _ _).trans (filter_subset _ _))
  obtain ⟨f,cf,fu,rf,pay⟩ := negPay h av (by omega) xh dx du (by omega) (e:=q-r-r/2)
    (by omega) (by omega)
  exact (not_lt_of_ge pay) (miss f cf fu rf)
end SumnerCut.Mixed
end
