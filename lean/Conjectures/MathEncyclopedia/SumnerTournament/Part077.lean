import Conjectures.MathEncyclopedia.SumnerTournament.Part076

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem directSide (outgoing : C ⊆ kids D u) (incoming : E ⊆ kids (flip D) u)
    (split : B o u = insert u (group B u C ∪ group B u E)) (t : Tournament R U)
    {y : V} (yu : y ∈ U) (lu : A ⊆ U)
    (wide : 2*(group B u C).card ≤ (wins R U y).card)
    (back : 2*(group B u (E)).card ≤ (wins (flip R) U y).card)
    (cost : e ≤ (group B u C).card)
    (many : (group B u C).card+e ≤ (wins R A y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
        e ≤ ((B o u).image f ∩ A).card := by
  let F := group B u C
  let I := group B u (E)
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  have ds : Disjoint ({u} : Finset W) F := disjoint_singleton_left.mpr (fun j => out h u (monoG outgoing j))
  have di : Disjoint ({u} : Finset W) I := disjoint_singleton_left.mpr
    fun j => out h.rev u (monoG incoming j)
  have fi : Disjoint F I := (apart h u).mono (monoG outgoing) (monoG incoming)
  have sz := sizes h u
  have lt : F.card < N+1 := by have c : (group B u C).card ≤ (side D B u).card := card_le_card (monoG outgoing);unfold F;omega
  have ii : I.card ≤ (side (flip D) B u).card := card_le_card (monoG incoming)
  have dy : Disjoint (wins R U y) (({u} : Finset W).image (fun _ => y)) := by
    rw [image_singleton,disjoint_singleton_right];exact fun m => t.irrefl yu (mem_filter.mp m).2
  have sub : wins R A y ⊆ wins R U y := fun _ j => mem_filter.mpr
    ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  obtain ⟨l,cl,ll,ly,fl,paid⟩ := addFree h (E:=C) outgoing one
    (by simpa using yu) ds t (Subset.refl (wins R U y)) dy lt wide sub cost many
  have ly' := ly u (mem_singleton_self _)
  let L := wins (flip R) U y
  have dis : Disjoint L (({u} ∪ F).image l) := by
    rw [image_union,image_singleton,disjoint_union_right,disjoint_singleton_right,ly']
    refine ⟨fun m => t.irrefl yu (mem_filter.mp m).2,Finset.disjoint_left.mpr ?_⟩
    intro z m j
    have r := (mem_filter.mp (fl j)).2
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu r
    exact (t.arc yu (mem_filter.mp m).1 ne).mp r (mem_filter.mp m).2
  have ul : L ⊆ wins (flip R) U (l u) := by rw [ly']
  change 2*I.card ≤ L.card at back
  obtain ⟨g,cg,gu,eq,_,_⟩ := addFree h.rev (E:=E) incoming cl.reverse ll
    (disjoint_union_left.mpr ⟨di,fi⟩) t.reverse ul dis
    (show I.card < N+1 by omega) back (Subset.refl _) (Nat.zero_le _) (by change I.card+0 ≤ L.card;omega)
  have same : ({u} : Finset W) ∪ F ∪ I = B o u := by
    rw [split,union_assoc,singleton_union]
  change CopyOn (flip D) (flip R) (({u} : Finset W) ∪ F ∪ I) g at cg
  change (({u} : Finset W) ∪ F ∪ I).image g ⊆ U at gu
  rw [same] at cg gu
  have fx : F.image l ⊆ (B o u).image g := by
    rw [←same,←image_congr (show ∀ z ∈ F, g z=l z from fun _ j => eq _ (mem_union_right _ j))]
    exact image_mono g (subset_union_right.trans subset_union_left)
  exact ⟨g,cg.reverse,gu,(eq _ (mem_union_left _ (mem_singleton_self _))).trans ly',
    paid.trans (card_le_card (inter_subset_inter fx (filter_subset _ _)))⟩

end SumnerCut.Mixed
end
