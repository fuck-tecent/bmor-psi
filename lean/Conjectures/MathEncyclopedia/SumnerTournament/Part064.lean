import Conjectures.MathEncyclopedia.SumnerTournament.Part063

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chargeSide (us : u ∈ S) (sub : E ⊆ kids D u)
    (incl : ∀ z ∈ S, D u z → z ∈ E) :
    reachQuota D S u ≤ (negativeLeaves D S u).card+(group B u E).card := by
  have az := fun z m => adj h z (sub m)
  have near : reach D S u ⊆ insert u (group B u E) := by
    intro z j
    apply reach_induction (P:=fun z => z ∈ insert u (group B u E)) (mem_insert_self _ _) _ j
    intro x y _ reach edge ih
    rcases mem_insert.mp ih with eq|m
    · subst x
      exact mem_insert_of_mem (group_roots h.cut az (incl y (reach_subset reach) edge))
    by_cases yes : y ∈ group B u E
    · exact mem_insert_of_mem yes
    exact mem_insert.mpr (Or.inl (group_cross h.cut az m yes (h.ori.edge edge)).2)
  have c := (card_le_card ((outLeaves_subset (D:=D)).trans near)).trans (card_insert_le _ _)
  have i := count_inward h.tree h.ori h.cut us (Subset.refl S) (Or.inr rfl)
    (fun _ _ _ _ hb _ => hb) (empty_subset _) (t:=u) (by simp)
  rw [if_pos rfl,card_empty] at i
  unfold reachQuota
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem splitCharge (a : D o u) :
    reachQuota D (B o u) u ≤ (negativeLeaves D (B o u) u).card+(side D B u).card ∧
    reachQuota D (B o u) u ≤ (negativeLeaves (flip D) (B o u) u).card+
      (group B u (ins D o u)).card := by
  have c := h.cut (h.ori.edge a)
  refine ⟨chargeSide h c.inside Subset.rfl (fun _ _ d => kid.mpr d),?_⟩
  rw [←reachQuota_reverse]
  exact chargeSide h.rev c.inside (erase_subset _ _)
    (fun z i d => mem_erase.mpr ⟨by rintro rfl;exact c.outside i,kid.mpr d⟩)
end SumnerCut.Mixed
end
