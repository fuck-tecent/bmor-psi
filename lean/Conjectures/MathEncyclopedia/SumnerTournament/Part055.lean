import Conjectures.MathEncyclopedia.SumnerTournament.Part054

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem directPay (a : D o u) (t : Tournament R U)
    {y : V} (yu : y ∈ U) (lu : A ⊆ U)
    (wide : 2*(side D B u).card ≤ (wins R U y).card)
    (back : 2*(group B u (ins D o u)).card ≤ (wins (flip R) U y).card)
    (cost : e ≤ (side D B u).card)
    (many : (side D B u).card+e ≤ (wins R A y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
        e ≤ ((B o u).image f ∩ A).card := by
  let F := side D B u
  let I := group B u (ins D o u)
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  have ds : Disjoint ({u} : Finset W) F := disjoint_singleton_left.mpr (out h u)
  have di : Disjoint ({u} : Finset W) I := disjoint_singleton_left.mpr
    fun j => out h.rev u (monoG (erase_subset _ _) j)
  have fi : Disjoint F I := (apart h u).mono_right (monoG (erase_subset _ _))
  have sz := sizes h u
  have lt : F.card < N+1 := by unfold F;omega
  have ii : I.card ≤ (side (flip D) B u).card := card_le_card (monoG (erase_subset _ _))
  have dy : Disjoint (wins R U y) (({u} : Finset W).image (fun _ => y)) := by
    rw [image_singleton,disjoint_singleton_right];exact fun m => t.irrefl yu (mem_filter.mp m).2
  have sub : wins R A y ⊆ wins R U y := fun _ j => mem_filter.mpr
    ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  obtain ⟨l,cl,ll,ly,fl,paid⟩ := addFree h (E:=kids D u) Subset.rfl one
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
  obtain ⟨g,cg,gu,eq,_,_⟩ := addFree h.rev (E:=ins D o u) (erase_subset _ _) cl.reverse ll
    (disjoint_union_left.mpr ⟨di,fi⟩) t.reverse ul dis
    (show I.card < N+1 by omega) back (Subset.refl _) (Nat.zero_le _) (by change I.card+0 ≤ L.card;omega)
  have same : ({u} : Finset W) ∪ F ∪ I = B o u := by
    rw [branch_split h a,union_assoc,singleton_union]
  change CopyOn (flip D) (flip R) (({u} : Finset W) ∪ F ∪ I) g at cg
  change (({u} : Finset W) ∪ F ∪ I).image g ⊆ U at gu
  rw [same] at cg gu
  have fx : F.image l ⊆ (B o u).image g := by
    rw [←same,←image_congr (show ∀ z ∈ F, g z=l z from fun _ j => eq _ (mem_union_right _ j))]
    exact image_mono g (subset_union_right.trans subset_union_left)
  exact ⟨g,cg.reverse,gu,(eq _ (mem_union_left _ (mem_singleton_self _))).trans ly',
    paid.trans (card_le_card (inter_subset_inter fx (filter_subset _ _)))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem goodPay (a : D o u) (small : (B o u).card < N+1)
    {x : V} (xh : x ∈ H)
    (cost : e ≤ (negativeLeaves (flip D) (B o u) u).card)
    (many : 2*((B o u).card-(negativeLeaves (flip D) (B o u) u).card) ≤
      (good R H x (B o u).card e).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      e ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let J := negativeLeaves (flip D) (B o u) u
  let C := B o u \ J
  let G := good R H x (B o u).card e
  have gx : G ⊆ wins R H x := filter_subset _ _
  have wu : wins R H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have lu : wins (flip R) H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have tr : Trim (flip D) (B o u) J := by
    have sub : J ⊆ B o u := (filter_subset _ _).trans (filter_subset _ _)
    have c := h.cut (h.ori.edge a)
    refine ⟨sub,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hz).1
    have near (y) (e : T.Adj z y) : y ∈ B o u := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.reverse.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.reverse.edge dx)) y (near _ (h.ori.reverse.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.reverse.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨z,zs,d⟩⟩
  have cc : C.card = (B o u).card-J.card := card_sdiff_of_subset tr.1
  have fit := h.ih.twice (show C.card < N+1 by omega) (h.tour.restrict (gx.trans (filter_subset _ _)))
    (by rw [cc];exact many)
  have deg : ∀ z ∈ G, (B o u).card ≤ (wins R (H.erase x) z).card+1 ∧
      e ≤ (wins R (wins (flip R) H x) z).card := by
    intro z hz
    obtain ⟨zx,l,d⟩ := mem_filter.mp hz
    have p := (mem_erase.mp (wu zx)).1
    have eq : wins R H z = wins R (H.erase x) z := by
      ext b
      simp only [wins,mem_filter,mem_erase]
      exact ⟨fun ⟨i,j⟩ => ⟨⟨by rintro rfl;exact (h.tour.arc xh (mem_filter.mp zx).1 p.symm).mp (mem_filter.mp zx).2 j,i⟩,j⟩,fun ⟨⟨_,i⟩,j⟩ => ⟨i,j⟩⟩
    rw [←eq];omega
  obtain ⟨f,cf,fu,fa,pay⟩ := saveLeaves h.ori (h.tour.restrict (erase_subset x H)) (gx.trans wu)
    lu tr (fun _ i => (mem_filter.mp i).2) deg fit cost
  have uc : u ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge a)).inside,
    fun j => (mem_filter.mp (mem_filter.mp j).1).2.1 rfl⟩
  exact ⟨f,cf,fu,(mem_filter.mp (gx (fa (mem_image_of_mem _ uc)))).2,pay⟩
end SumnerCut.Mixed
end
