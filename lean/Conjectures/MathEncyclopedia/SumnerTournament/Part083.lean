import Conjectures.MathEncyclopedia.SumnerTournament.Part082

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
variable [DecidableRel R]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forestFinish (src : ∀ z, ¬D z o)
    (sub : C ⊆ kids D o) (se : E ⊆ kids D o) (part : C ∪ E = kids D o) (ds : Disjoint C E)
    (qi : Quota (N+1) D R (group B o E) E p)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (group B o C) f)
    (fu : (group B o C).image f ⊆ H.erase x) (root : C.image f ⊆ wins R H x)
    (pay : N+p ≤ (wins R H x).card+((group B o C).image f ∩ wins (flip R) H x).card) :
    False := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  have no : o ∉ group B o C := fun m => out h o (monoG sub m)
  obtain ⟨g,cg,gx,gf⟩ := put h sub one (disjoint_singleton_left.mpr no) cf
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => (mem_erase.mp (fu m)).1 rfl) root
  let Z := ({o} : Finset W) ∪ group B o C
  have oz : o ∈ Z := mem_union_left _ (mem_singleton_self _)
  have gu : Z.image g ⊆ H := by
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton]
    exact union_subset (singleton_subset_iff.mpr xh) (fu.trans (erase_subset _ _))
  have dis : Disjoint Z (group B o E) := disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr fun m => out h o (monoG se m),
      group_disjoint h.tree h.cut (fun y j => adj h y (sub j)) (fun y j => adj h y (se j)) ds⟩
  have all : Z ∪ group B o E = univ := by
    unfold Z
    rw [union_assoc,←group_union,part,singleton_union]
    have t := whole h o
    rw [sinkSide (D:=flip D) (fun z => src z),union_empty] at t
    exact t
  have ord := congrArg card all
  rw [card_union_of_disjoint dis,card_univ,h.order] at ord
  have zc : Z.card = (group B o C).card+1 := by unfold Z;rw [singleton_union,card_insert_of_notMem no]
  have bound : (group B o E).card+p ≤ (wins R H (g o) \ Z.image g).card := by
    rw [gx o (mem_singleton_self _)]
    let L := (group B o C).image f
    have dis : Disjoint (wins R H x) (wins (flip R) H x) := by
      apply Finset.disjoint_left.mpr
      intro y hy j
      have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
      exact (h.tour.arc xh (mem_filter.mp hy).1 ne).mp (mem_filter.mp hy).2 (mem_filter.mp j).2
    have co := card_le_card (show (L ∩ wins R H x) ∪ (L ∩ wins (flip R) H x) ⊆ L from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at co
    have id : L.card = (group B o C).card := cf.size
    change _ ≤ _+(L ∩ wins (flip R) H x).card at pay
    have w := card_sdiff_add_card_inter (wins R H x) L
    rw [inter_comm] at w
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton,singleton_union]
    have tr : wins R H x \ L ⊆ wins R H x \ insert x L := by
      intro y m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨i,fun e => (mem_insert.mp e).elim
        (fun eq => h.tour.irrefl xh (eq ▸ (mem_filter.mp i).2)) j⟩
    exact le_trans (by omega) (card_le_card tr)
  obtain ⟨l,cl,lu,_⟩ := plantGroup (E:=E) h se oz cg gu dis h.tour qi
    (by have := h.host;omega) bound
  rw [all] at cl lu
  exact h.miss ⟨l,cl,lu⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairFinish (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    {x : V} (xh : x ∈ H) {g : W → V}
    (cf : CopyOn D R (B o v) f) (fu : (B o v).image f ⊆ H.erase x) (rf : R x (f v))
    (cg : CopyOn D R (B o u) g) (gu : (B o u).image g ⊆ H.erase x \ (B o v).image f)
    (rg : R x (g u))
    (pay : N+p ≤ (wins R H x).card+((B o v).image f ∩ wins (flip R) H x).card+
       ((B o u).image g ∩ (wins (flip R) H x \ (B o v).image f)).card) : False := by
  have vu := kid.mpr av
  have uu := kid.mpr a
  have one : ∀ y ∈ ({v} : Finset W), T.Adj o y := by simpa using h.ori.edge av
  have two : ∀ y ∈ ({u} : Finset W), T.Adj o y := by simpa using h.ori.edge a
  have ds : Disjoint ({v} : Finset W) {u} := by simp [ne.symm]
  have dis := group_disjoint h.tree h.cut one two ds
  have link := group_unlinked h.tree h.cut one h.ori two ds
  rw [group_single,group_single] at dis link
  have host : Disjoint ((B o v).image f) ((B o u).image g) :=
    Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gu j)).2 i
  obtain ⟨l,cl,lf,lg⟩ := cf.glue cg dis host (fun _ i _ j =>
    ⟨fun d => (link i j).1 d |>.elim,fun d => (link i j).2 d |>.elim⟩)
  have eq : group B o ({v} ∪ {u}) = B o v ∪ B o u := by rw [group_union,group_single,group_single]
  have im : (group B o ({v} ∪ {u})).image l = (B o v).image f ∪ (B o u).image g := by
    rw [eq,image_union,image_congr lf,image_congr lg]
  have roots : ({v} ∪ {u} : Finset W).image l ⊆ wins R H x := by
    have v0 := (h.cut (h.ori.edge av)).inside
    have u0 := (h.cut (h.ori.edge a)).inside
    rw [image_union,image_singleton,image_singleton,lf _ v0,lg _ u0]
    exact union_subset (singleton_subset_iff.mpr (mem_filter.mpr
      ⟨(mem_erase.mp (fu (mem_image_of_mem _ v0))).2,rf⟩)) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp (gu (mem_image_of_mem _ u0))).1).2,rg⟩))
  apply forestFinish h src (union_subset (singleton_subset_iff.mpr vu) (singleton_subset_iff.mpr uu))
    ((erase_subset _ _).trans (erase_subset _ _)) _ _ qi xh (f:=l) (by rwa [eq])
    (by rw [im]; exact union_subset fu (gu.trans sdiff_subset)) roots
  · rw [im,union_inter_distrib_right,card_union_of_disjoint (host.mono inter_subset_left inter_subset_left)]
    have le := card_le_card (inter_subset_inter (Subset.refl ((B o u).image g))
      (show wins (flip R) H x \ (B o v).image f ⊆ wins (flip R) H x from sdiff_subset))
    omega
  · rw [union_assoc,singleton_union,singleton_union,insert_erase (mem_erase.mpr ⟨ne,uu⟩),insert_erase vu]
  · simp
end SumnerCut.Mixed
end
