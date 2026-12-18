import Conjectures.MathEncyclopedia.SumnerTournament.Part023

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
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def free (R : V → V → Prop) [DecidableRel R] (U : Finset V) (v : V) (L : Finset V) :=
  wins R U v \ L
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Leaves (D : W → W → Prop) (R : V → V → Prop) [DecidableRel R] (U : Finset V)
    (N : ℕ) (C I O : Finset W) (f : W → V) :=
  ∀ x ∉ C ∪ I ∪ O, (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
    ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (f y)).card

variable (h : Bad T B D R U N)
include h
omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem parts {v : V} {L : Finset V} (lu : L ⊆ U) (vl : v ∈ L) :
    (free (flip R) U v L).card + (free R U v L).card = U.card - L.card ∧
    Disjoint (free (flip R) U v L) (free R U v L) := by
  have dis : Disjoint (free (flip R) U v L) (free R U v L) := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    have ne : v ≠ z := by rintro rfl;exact (mem_sdiff.mp m).2 vl
    obtain ⟨zu,d⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact (h.tour.arc (lu vl) zu ne).mp d (mem_filter.mp (mem_sdiff.mp hz).1).2
  refine ⟨?_,dis⟩
  rw [←card_union_of_disjoint dis,←card_sdiff_of_subset lu]
  congr 1
  ext z
  simp only [mem_union,free,wins,mem_sdiff,mem_filter,flip]
  by_cases zl : z ∈ L
  · simp [zl]
  have ne : v ≠ z := by rintro rfl;exact zl vl
  by_cases zu : z ∈ U
  · simp [zu,zl,h.tour.arc (lu vl) zu ne,em]
  simp [zu]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem block (co : o ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (inc : E ⊆ kids D o) (di : Disjoint C (side (flip D) B o))
    (do' : Disjoint C (group B o E))
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (group B o E) E P)
    (leaves : Leaves D R U N C (side (flip D) B o) (group B o E) f)
    (left : (side (flip D) B o).card+A ≤ (free (flip R) U (f o) (C.image f)).card)
    (right : (group B o E).card+P ≤ (free R U (f o) (C.image f)).card) : False := by
  let X := side (flip D) B o
  let Y := group B o E
  let M := U \ C.image f
  let L := free (flip R) U (f o) (C.image f)
  let H := free R U (f o) (C.image f)
  have lu : L ⊆ M := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have hu : H ⊆ M := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have yo : Y ⊆ side D B o := by
    intro z hz
    obtain ⟨x,hx,i⟩ := mem_group.mp hz
    exact mem_group.mpr ⟨x,inc hx,i⟩
  have xy : Disjoint X Y := (apart h o).symm.mono_right yo
  have dy : Disjoint (C ∪ X) Y := Finset.disjoint_union_left.mpr ⟨do',xy⟩
  have size := card_le_univ (C ∪ X ∪ Y)
  rw [card_union_of_disjoint dy,card_union_of_disjoint di,h.order] at size
  change C.card + X.card + Y.card ≤ N+1 at size
  have cp := card_pos.mpr (show C.Nonempty from ⟨_,co⟩)
  have ms : M.card = 2*N-C.card := by
    unfold M;rw [card_sdiff_of_subset fu,h.host,cf.size]
  obtain ⟨count,sep⟩ := parts h fu (mem_image_of_mem _ co)
  rw [h.host,cf.size] at count
  change L.card + H.card = _ at count
  obtain ⟨g,k,cg,ck,gm,km,gl,kh,sk⟩ := pair h.ih (h.tour.restrict (show M ⊆ U from sdiff_subset))
    lu hu sep qi qo (group_roots h.cut (adj h.rev)) (group_roots h.cut (fun x i => adj h x (inc i)))
    left right (by change X.card+Y.card ≤ _;omega) (by change N+X.card+Y.card ≤ _;omega)
    (by change 2*X.card ≤ L.card ∨ 2*Y.card ≤ H.card;omega)
  obtain ⟨l,cl,lf,lg⟩ := graft h.rev (Subset.refl _) cf.reverse di cg.reverse
    (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gm j)).2 i) (gl.trans sdiff_subset)
  have eq : (C ∪ X).image l = C.image f ∪ X.image g := by
    unfold X side;rw [image_union,image_congr lf,image_congr lg]
  have ds : Disjoint ((C ∪ X).image l) (Y.image k) := by
    rw [eq]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (km j)).2 i,sk⟩
  obtain ⟨b,cb,bl,bk⟩ := graft h inc cl.reverse dy ck ds (by
    rw [lf o co];exact kh.trans sdiff_subset)
  apply missing_leaf h cb
  · rw [image_union,image_congr bl,image_congr bk]; change (C ∪ X).image l ∪ Y.image k ⊆ U;rw [eq]
    exact union_subset (union_subset fu (gm.trans sdiff_subset)) (km.trans sdiff_subset)
  · intro x nx
    obtain ⟨s,t,w⟩ := leaves x nx
    refine ⟨s,t,fun y d => ?_⟩
    obtain ⟨yc,le⟩ := w y d
    have j := mem_union_left X yc
    rw [bl y j,lf y yc]
    exact ⟨mem_union_left _ j,le⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gap {v : V} (vu : v ∈ U)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ok : (side (flip D) B o).card+A ≤ (wins (flip R) U v).card) :
    (wins R U v).card < (side D B o).card+P := by
  by_contra! high
  have one : CopyOn D R {o} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (h.ori.irr o d).elim
  apply block h (mem_singleton_self o) one (by simpa using vu) (Subset.refl _)
    (by simpa using out h.rev o) (by simpa [side] using out h o) qi qo
  · intro x nx
    have e := whole h.rev o
    rw [singleton_union,insert_union] at nx
    exact (nx (show x ∈ insert o (side (flip D) B o ∪ side (flip (flip D)) B o) by rw [e];exact mem_univ _)).elim
  · simpa only [free,image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
      (show v ∉ wins (flip R) U v from fun m => h.tour.irrefl vu (mem_filter.mp m).2)] using ok
  · simpa only [side,free,image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
      (show v ∉ wins R U v from fun m => h.tour.irrefl vu (mem_filter.mp m).2)] using high
end SumnerCut.Mixed
end
