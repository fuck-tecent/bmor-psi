import Conjectures.MathEncyclopedia.SumnerTournament.Part057

section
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
set_option maxRecDepth 4096 in
theorem another (src : ∀ z, ¬D z o) (cent : Centroid T B o) (av : D o v)
    {x : V} (xh : x ∈ H) (sc : (wins R H x).card=N+p) :
    ∃ u ∈ (kids D o).erase v, p < reachQuota D (B o u) u := by
  by_contra! many
  let E := (kids D o).erase v
  have q : Quota (N+1) D R (group B o E) E p := by
    let _ : Nonempty V := ⟨x⟩
    apply group_quota h.tree h.cut (fun z m => adj h z (mem_erase.mp m).2) h.ori
    intro z j U A t sub big marks
    have e := adj h z (mem_erase.mp j).2
    have half := cent e
    rw [h.order] at half
    have l := many z j
    exact marked_root_quota h.tree h.ori h.ih (h.cut e).inside half U A t sub big (by omega)
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty,(sizeBranch h av)] at size
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qv := h.ih.elementary (S:=B o v) (by have := h.positive;omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge av)).inside)
  have d := allOut h src (appendQ h av qv q) x xh
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sourceResidual (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v u, D o v ∧ D o u ∧ u ≠ v ∧
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) ∧
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o u).card) ∧
      3 ≤ (B o u).card ∧
      (B o u).card ≤ 2*(group B o (rest D o v u)).card ∧
      (∀ x ∈ H, (wins R H x).card+3 ≤ N+(B o u).card) := by
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty] at size
  obtain ⟨v,av,mv⟩ := largest (D:=D) (B:=B) (o:=o) (by have := h.positive;omega)
  obtain ⟨x,xh,dx⟩ := largeScore h
  obtain ⟨w,wm,_⟩ := another h src cent av xh (p:=(wins R H x).card-N) (by omega)
  obtain ⟨u,um,mu⟩ := exists_max_image ((kids D o).erase v) (fun w => (B o w).card) ⟨w,wm⟩
  obtain ⟨ne,j⟩ := mem_erase.mp um
  have a := kid.mp j
  have cap (y) (yh : y ∈ H) (d : N ≤ (wins R H y).card) :
      (wins R H y).card+3 ≤ N+(B o u).card := by
    obtain ⟨z,zm,p⟩ := another h src cent av yh (p:=(wins R H y).card-N) (by omega)
    have mx := mu z zm
    have b := quota_bound h.tree h.ori h.cut (h.cut (adj h z (mem_erase.mp zm).2)).inside
    omega
  have lo : 3 ≤ (B o u).card := by have := cap x xh dx;omega
  refine ⟨v,u,av,a,ne,mv,mu,lo,?_,?_⟩
  · by_contra! minor
    have half := cent (h.ori.edge av)
    rw [h.order] at half
    exact excludeConcentrated h src av a ne lo (mv u j) half minor
  intro y yh
  by_cases d : N ≤ (wins R H y).card
  · exact cap y yh d
  omega

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem spread_suffices
    (spread : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D R) (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ x, ¬D x o) →
      ∀ v u, D o v → D o u → u ≠ v →
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) →
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o u).card) →
      3 ≤ (B o u).card → 3*(B o u).card ≤ 2*(N-(B o v).card) → False) :
    SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  obtain ⟨v,u,av,a,ne,mv,mu,lo,bound,_⟩ := sourceResidual h src cent
  have n := one_drop h src av a ne
  exact spread T B D R N h o cent src v u av a ne mv mu lo (by omega)
end SumnerCut.Mixed
end
