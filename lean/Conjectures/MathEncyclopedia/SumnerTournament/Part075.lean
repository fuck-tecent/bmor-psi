import Conjectures.MathEncyclopedia.SumnerTournament.Part074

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pruneSide (edge : T.Adj o u)
    (sub : E ⊆ kids (flip D) u) (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (inside : group B u E ⊆ B o u) :
    ∃ J, Trim (flip D) (B o u) J ∧ (∀ z ∈ J, ∃ y ∈ B o u, D y z) ∧
      Disjoint J (group B u E) ∧ u ∉ J ∧
      (∀ z ∈ J, ∀ y, D y z → y ∉ group B u E) ∧
      reachQuota D (B o u) u ≤ J.card+(group B u E).card := by
  let S := B o u
  let Z := reach D S u
  let J := negativeLeaves (flip D) S u ∩ Z
  let I := group B u E
  have c := h.cut edge
  have az := fun z m => adj h.rev z (sub m)
  have sep : Disjoint Z I := by
    apply Finset.disjoint_left.mpr
    intro x i j
    obtain ⟨y,ye,xy⟩ := mem_group.mp j
    have yu := (kid (D:=flip D)).mp (sub ye)
    have ys := inside (subset_branch ye (h.cut (az y ye)).inside)
    have ny : y ∉ Z := by
      intro a
      have t := mem_inter.mpr ⟨a,reach_step (D:=flip D) (reach_root c.inside) ys yu⟩
      rw [reaches_meet h.tree h.cut h.ori c.inside,mem_singleton] at t
      exact (az y ye).ne t.symm
    exact disjoint_left.mp (reach_away h.cut h.ori yu (reach_root c.inside) ny) i xy
  have tr : Trim (flip D) S J := by
    have ss : J ⊆ S := inter_subset_right.trans reach_subset
    refine ⟨ss,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp (mem_inter.mp hz).1).1
    have near (y) (e : T.Adj z y) : y ∈ S := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.reverse.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.reverse.edge dx)) y (near _ (h.ori.reverse.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.reverse.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp (mem_inter.mp m).1).1).2.2.1 ⟨z,zs,d⟩⟩
  have nc : u ∉ J := fun m => (mem_filter.mp (mem_filter.mp (mem_inter.mp m).1).1).2.1 rfl
  refine ⟨J,tr,fun _ i => (mem_filter.mp (mem_inter.mp i).1).2,sep.mono_left inter_subset_right,nc,?_,?_⟩
  · intro z j y d i
    have zy : z ∉ I := disjoint_left.mp sep (mem_inter.mp j).2
    have eq := (group_cross h.cut az i zy (h.ori.edge d)).2
    exact nc (eq ▸ j)
  have near : reach (flip D) S u ⊆ insert u I := by
    intro z j
    apply reach_induction (P:=fun z => z ∈ insert u I) (mem_insert_self _ _) _ j
    intro x y _ reach edge ih
    rcases mem_insert.mp ih with eq|m
    · subst x
      exact mem_insert_of_mem (group_roots h.cut az (incl y (reach_subset reach) edge))
    by_cases yes : y ∈ I
    · exact mem_insert_of_mem yes
    exact mem_insert.mpr (Or.inl (group_cross h.cut az m yes (h.ori.reverse.edge edge)).2)
  have l := (card_le_card ((outLeaves_subset (D:=flip D)).trans near)).trans (card_insert_le _ _)
  have r : (outLeaves D Z).card ≤ J.card+(missed D S u).card+1 := by
    by_cases z : u ∈ outLeaves D Z
    · have m := (outLeaves_reach (reach_root c.inside)).mp z
      have cap := card_le_card (show outLeaves D Z ⊆ ({u} : Finset W) from
        outLeaves_subset.trans (sink_single (fun y j d => m ⟨y,j,d⟩)))
      rw [card_singleton] at cap
      omega
    have d := chargeReached h.tree h.ori.reverse h.cut c.inside z
    rw [missed_reverse] at d
    exact d.trans (Nat.le_succ _)
  change reachQuota D S u ≤ J.card+I.card
  unfold reachQuota
  unfold Z at r
  omega
end SumnerCut.Mixed
end
