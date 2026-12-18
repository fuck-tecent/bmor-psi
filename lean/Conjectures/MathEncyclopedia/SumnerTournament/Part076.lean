import Conjectures.MathEncyclopedia.SumnerTournament.Part075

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fund (edge : T.Adj o u)
    (sub : E ⊆ kids (flip D) u) (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (inside : group B u E ⊆ B o u) (sm : (B o u).card < N+1)
    {L : Finset V} (t : Tournament R U) (lu : L ⊆ U) (au : A ⊆ U)
    (al : Disjoint A L)
    (cost : e ≤ reachQuota D (B o u) u)
    (many : 2*((B o u).card - reachQuota D (B o u) u) ≤ A.card)
    (deg : ∀ z ∈ A, (B o u).card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card)
    (rev : ∀ z ∈ A, 2*(group B u E).card ≤ (wins (flip R) L z).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u ∈ A ∧
      e ≤ ((B o u).image f ∩ L).card := by
  obtain ⟨J,tr,arc,sep,un,par,bc⟩ := pruneSide h edge sub incl inside
  let I := group B u E
  let Z := B o u \ J
  let C := Z \ I
  have iz : I ⊆ Z := fun _ j => mem_sdiff.mpr ⟨inside j, disjoint_left.mp sep.symm j⟩
  have ci : Disjoint C I := sdiff_disjoint
  have cz : C ⊆ Z := sdiff_subset
  have eq : C ∪ I = Z := sdiff_union_of_subset iz
  have uc : u ∈ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h.cut edge).inside,un⟩,
    fun j => out h.rev u (monoG sub j)⟩
  have cc : C.card ≤ (B o u).card-reachQuota D (B o u) u := by
    unfold C Z I
    rw [card_sdiff_of_subset iz,card_sdiff_of_subset tr.1]
    change reachQuota D (B o u) u ≤ J.card+I.card at bc
    omega
  have m := card_le_card inside
  obtain ⟨f,cf,fa⟩ := h.ih.twice (by omega : C.card < N+1) (t.restrict au) (by omega)
  let Y := wins (flip R) L (f u)
  have yu : Y ⊆ wins (flip R) U (f u) := fun _ z =>
    mem_filter.mpr ⟨lu (mem_filter.mp z).1,(mem_filter.mp z).2⟩
  have yl : Y ⊆ L := filter_subset _ _
  have size : 2*I.card ≤ Y.card := rev _ (fa (mem_image_of_mem _ uc))
  obtain ⟨g,cg,gu,gf,gy,_⟩ := addFree h.rev sub cf.reverse (fa.trans au) ci t.reverse yu
    (al.symm.mono yl fa) (by omega) size (Subset.refl Y) (Nat.zero_le _)
    (by change I.card+0 ≤ Y.card;omega)
  change CopyOn _ _ (C ∪ I) g at cg
  change (C ∪ I).image g ⊆ U at gu
  rw [eq] at cg gu
  have pre : I.card ≤ (Z.image g ∩ L).card := by
    have i := (cg.restrict iz).size
    rw [←i]
    exact card_le_card (subset_inter (image_mono _ iz) (gy.trans yl))
  have ga : C.image g ⊆ A := by rwa [image_congr gf]
  obtain ⟨l,cl,lu',la,paid⟩ := saveFrom h.ori t au lu tr arc deg g cg.reverse gu cz ga
    (fun z j y d => mem_sdiff.mpr ⟨(tr.2 z j).2.2 y d,par z j y d⟩) pre (cost.trans bc)
  exact ⟨l,cl,lu',la (mem_image_of_mem _ uc),paid⟩
end SumnerCut.Mixed
end
