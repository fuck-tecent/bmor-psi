import Conjectures.MathEncyclopedia.SumnerTournament.Part079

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
theorem launch (edge : T.Adj o u)
    (outgoing : C ⊆ kids D u) (incoming : E ⊆ kids (flip D) u)
    (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (split : B o u = insert u (group B u C ∪ group B u E))
    (dim : (B o u).card = (group B u C).card+(group B u E).card+1)
    (sm : (B o u).card < N+1)
    {L : Finset V} (t : Tournament R U) (lu : L ⊆ U) (au : A ⊆ U)
    (al : Disjoint A L) (en : 2*((B o u).card-1) ≤ L.card)
    (cost : e ≤ reachQuota D (B o u) u)
    (wide : e ≤ (group B u C).card)
    (many : 2*((B o u).card - reachQuota D (B o u) u) ≤ A.card)
    (deg : ∀ z ∈ A, (B o u).card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card ∧
      2*(group B u E).card ≤ (wins (flip R) U z).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u ∈ A ∧
      e ≤ ((B o u).image f ∩ L).card := by
  have inside : group B u E ⊆ B o u := by
    rw [split]
    exact subset_union_right.trans (subset_insert _ _)
  by_cases good : ∀ z ∈ A, 2*(group B u E).card ≤ (wins (flip R) L z).card
  · exact fund h edge incoming incl inside sm t lu au al cost many
      (fun z j => ⟨(deg z j).1,(deg z j).2.1⟩) good
  push Not at good
  obtain ⟨y,i,d⟩ := good
  have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
    intro z j
    have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp al i j
    by_cases b : R y z
    · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨j,(t.arc (lu j) (au i) ne.symm).mpr b⟩)
  have l := (card_le_card cover).trans (card_union_le _ _)
  have sub : wins R L y ⊆ wins R U y := fun _ j =>
    mem_filter.mpr ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  have more := card_le_card sub
  obtain ⟨f,cf,fu,fy,w⟩ := directSide h outgoing incoming split t (au i) lu (by omega)
    (deg y i).2.2 wide (by omega)
  exact ⟨f,cf,fu,fy.symm ▸ i,w⟩

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sites {x : V} (xh : x ∈ H) (r : ℕ) (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r) :
    wins R H x ⊆ H.erase x ∧ wins (flip R) H x ⊆ H.erase x ∧
    (wins (flip R) H x).card+r+1=N ∧
    ∀ y ∈ wins R H x, (wins R H y).card = (wins R (H.erase x) y).card ∧
      N ≤ (wins (flip R) (H.erase x) y).card+r+2 := by
  have s := h.host
  have w : wins R H x ⊆ H.erase x := by
    intro z j
    refine mem_erase.mpr ⟨?_,(mem_filter.mp j).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp j).2
  have d := h.tour.degrees xh
  refine ⟨w,?_,by omega,?_⟩
  · intro z j
    refine mem_erase.mpr ⟨?_,(mem_filter.mp j).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp j).2
  intro y j
  obtain ⟨yh,xy⟩ := mem_filter.mp j
  have n := (mem_erase.mp (w j)).1
  have eq : wins R H y = wins R (H.erase x) y := by
    ext z
    simp only [wins,mem_filter,mem_erase]
    exact ⟨fun ⟨i,k⟩ => ⟨⟨by rintro rfl;exact (h.tour.arc xh yh n.symm).mp xy k,i⟩,k⟩,
      fun ⟨⟨_,i⟩,k⟩ => ⟨i,k⟩⟩
  have l := (h.tour.restrict (erase_subset x H)).degrees (w j)
  rw [card_erase_of_mem xh,←eq] at l
  have u := mx y yh
  exact ⟨congrArg card eq,by omega⟩
end SumnerCut.Mixed
end
