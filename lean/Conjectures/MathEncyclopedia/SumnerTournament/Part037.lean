import Conjectures.MathEncyclopedia.SumnerTournament.Part036

section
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
theorem addFree (inc : E ⊆ kids D o) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (dis : Disjoint C (group B o E)) (tour : Tournament R U)
    {L : Finset V} (lu : L ⊆ wins R U (f o)) (ld : Disjoint L (C.image f))
    (lt : (group B o E).card < N+1) (wide : 2*(group B o E).card ≤ L.card)
    (marks : A ⊆ L) (lo : p ≤ (group B o E).card) (en : (group B o E).card+p ≤ A.card) :
    ∃ g, CopyOn D R (C ∪ group B o E) g ∧ (C ∪ group B o E).image g ⊆ U ∧
      (∀ z ∈ C, g z=f z) ∧ (group B o E).image g ⊆ L ∧
      p ≤ ((group B o E).image g ∩ A).card := by
  have l := lu.trans (filter_subset _ _)
  obtain ⟨b,cb,bl,cnt⟩ := h.ih.force lt (tour.restrict l) wide marks lo en
  obtain ⟨g,cg,gf,gb⟩ := put h inc cf dis cb (ld.symm.mono_right bl)
    ((image_mono _ (group_roots h.cut (fun x m => adj h x (inc m)))).trans (bl.trans lu))
  refine ⟨g,cg,?_,gf,?_,?_⟩
  · rw [image_union,image_congr gf,image_congr gb];exact union_subset fu (bl.trans l)
  · rw [image_congr gb];exact bl
  rw [image_congr gb];exact cnt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plug (_a : D o u) (tour : Tournament R U)
    (co : o ∈ C) (cu : u ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (di : Disjoint C (group B u (ins D o u)))
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (space : N+1+C.card+(group B u (ins D o u)).card ≤ U.card+2)
    (pred : (group B u (ins D o u)).card+e ≤ (free (flip R) U (f u) (C.image f)).card)
    (mark : f o ∈ A) :
    ∃ g, CopyOn D R (C ∪ group B u (ins D o u)) g ∧
      (C ∪ group B u (ins D o u)).image g ⊆ U ∧ g o ∈ A ∧ ∀ z ∈ C, g z=f z := by
  obtain ⟨g,cg,gu,gf⟩ := plantGroup h.rev (erase_subset o _) cu cf.reverse fu di
    tour.reverse qi.reverse space pred
  exact ⟨g,cg.reverse,gu,(gf o co).symm ▸ mark,gf⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fork (a : D o u) (tour : Tournament R U)
    (co : o ∈ C) (cu : u ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (only : ∀ z ∈ C, z ∈ B o u → z=u)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (space : N+C.card+(B o u).card ≤ U.card+2)
    (pred : (group B u (ins D o u)).card+e ≤ (free (flip R) U (f u) (C.image f)).card)
    (succ : 2*(side D B u).card ≤ (free R U (f u) (C.image f)).card)
    (mark : f o ∈ A) :
    ∃ g, CopyOn D R (B o u ∪ C) g ∧ (B o u ∪ C).image g ⊆ U ∧
      g o ∈ A ∧ ∀ z ∈ C, g z=f z := by
  let L := free R U (f u) (C.image f)
  have sub : L ⊆ wins R U (f u) := sdiff_subset
  have ds : Disjoint L (C.image f) := Finset.disjoint_left.mpr fun _ t => (mem_sdiff.mp t).2
  let I := group B u (ins D o u)
  let F := side D B u
  have di : Disjoint C I := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    have e' := only z hz (by rw [branch_split h a];exact mem_insert_of_mem (mem_union_right _ m))
    have t : I ⊆ side (flip D) B u := monoG (erase_subset _ _)
    exact out h.rev u (e' ▸ t m)
  have df : Disjoint C F := Finset.disjoint_left.mpr fun z hz m =>
    out h u (show u ∈ F by rw [←only z hz (subOut h a m)];exact m)
  have fi : Disjoint F I := (apart h u).mono_right (monoG (erase_subset _ _))
  have sz := sizes h u
  have lt : F.card < N+1 := by unfold F;omega
  obtain ⟨l,cl,lu,lf,ll,_⟩ := addFree h (E:=kids D u) (Subset.refl _) cf fu df tour
    sub ds lt succ (Subset.refl L) (Nat.zero_le _) (by
      change F.card+0 ≤ L.card; change 2*F.card ≤ L.card at succ;omega)
  have li : free (flip R) U (f u) (C.image f) ⊆ free (flip R) U (l u) ((C ∪ F).image l) := by
    rw [lf u cu,image_union,image_congr lf]
    intro z hz
    obtain ⟨zv,ne⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨zv,fun t => ?_⟩
    have j := sub (ll ((mem_union.mp t).resolve_left ne))
    have zu := (mem_filter.mp j).1
    have neq : f u ≠ z := by rintro rfl;exact tour.irrefl zu (mem_filter.mp j).2
    exact (tour.arc (fu (mem_image_of_mem _ cu)) zu neq).mp (mem_filter.mp j).2 (mem_filter.mp zv).2
  have size := dims h a
  obtain ⟨g,cg,gu,ga,gl⟩ := plug h a tour (mem_union_left F co) (mem_union_left F cu) cl lu
    (Finset.disjoint_union_left.mpr ⟨di,fi⟩) qi (by
      rw [card_union_of_disjoint df];unfold F;omega) (pred.trans (card_le_card li)) (by rw [lf o co];exact mark)
  have eq : C ∪ F ∪ I = B o u ∪ C := by
    rw [branch_split h a]
    ext z
    simp only [F,I,mem_union,mem_insert]
    by_cases k : z=u
    · subst z; simp [cu]
    tauto
  change CopyOn D R (C ∪ F ∪ I) g at cg
  change (C ∪ F ∪ I).image g ⊆ U at gu
  rw [eq] at cg gu
  exact ⟨g,cg,gu,ga,fun z hz => (gl z (mem_union_left _ hz)).trans (lf z hz)⟩
end SumnerCut.Mixed
end
