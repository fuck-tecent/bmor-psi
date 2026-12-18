import Conjectures.MathEncyclopedia.SumnerTournament.Part042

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem extendRegion [DecidableRel R] (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (ec : C = B o u ∪ reach D S o)
    (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, z ∉ B o u → S.card+s ≤ (wins (flip R) U (f z)).card+1)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  subst C
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have oroot : o ∈ reach D S o := reach_root os
  have step : ∀ z ∈ B o u ∪ reach D S o, ∀ w ∈ S, w ∉ B o u ∪ reach D S o →
      T.Adj z w → z ∉ B o u ∧ z ∈ reach D S o ∧ w ∉ reach D S o := by
    intro z hz w _ no d
    simp only [mem_union,not_or] at no
    have l : z ∉ B o u := fun j => no.2 ((c.cross j no.1 d).2.symm ▸ oroot)
    exact ⟨l,(mem_union.mp hz).resolve_left l,no.2⟩
  obtain ⟨l,cl,lu,eq⟩ := restore h.ori h.cut h.ih small t big cf fu (union_subset sx reach_subset)
    (by
      intro z i w j d
      by_contra no
      obtain ⟨_,k,b⟩ := step z i w j no (h.ori.edge d)
      exact b (reach_step k j d)) (by
      intro z hz w hw no d
      obtain ⟨nz,zo,nw⟩ := step z hz w hw no (h.ori.edge d).symm
      have gate : Gate (flip D) S o z w := ⟨zo,hw,nw,d⟩
      have r := region h a os us gate
      have ds : Disjoint (B o u ∪ reach D S o) (B z w) :=
        disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x i j => nz ((r x j).mp i),
          gate.avoid h.ori.reverse h.cut⟩
      have bound := card_le_card (union_subset (union_subset sx (show reach D S o ⊆ S from reach_subset))
        (show S ∩ B z w ⊆ S from inter_subset_left))
      rw [card_union_of_disjoint (ds.mono_right inter_subset_right)] at bound
      have lo := card_le_card (show B o u ⊆ B o u ∪ reach D S o from subset_union_left)
      have d1 := deg z zo nz
      exact ⟨ds,_,h.ih.elementary (by omega)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw,(h.cut (h.ori.edge d).symm).inside⟩)),by omega⟩)
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq o (mem_union_right _ oroot)]
  exact singleton_subset_iff.mpr mark

set_option maxHeartbeats 4000000 in
theorem swapRegion [DecidableRel R] (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (cf : CopyOn D R (reach D S o) f) (fu : (reach D S o).image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, S.card+s ≤ (wins (flip R) U (f z)).card+1)
    (pred : (group B u (ins D o u)).card+e+s+1 ≤ (wins (flip R) U (f u)).card)
    (succ : 2*(side D B u).card+s ≤ (wins R U (f u)).card)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  let Z := insert u (reach D S o \ B o u)
  have c := h.cut (h.ori.edge a)
  have zo : o ∈ Z := mem_insert_of_mem (mem_sdiff.mpr ⟨reach_root os,c.outside⟩)
  have zu : u ∈ Z := mem_insert_self _ _
  have only (z) (m : z ∈ Z) (j : z ∈ B o u) : z=u :=
    (mem_insert.mp m).resolve_right fun k => (mem_sdiff.mp k).2 j
  have inc : Z ⊆ reach D S o := insert_subset (reach_step (reach_root os) (sx c.inside) a) sdiff_subset
  have eq : B o u ∪ Z = B o u ∪ reach D S o := by
    ext x
    simp only [Z,mem_union,mem_insert,mem_sdiff]
    by_cases e : x=u
    · subst x;simp [c.inside]
    tauto
  have zc : Z.card ≤ s+2 := by
    have l := card_le_card (sdiff_subset_sdiff (show reach D S o ⊆ S from reach_subset) (Subset.refl (B o u)))
    rw [card_sdiff_of_subset sx] at l
    exact (card_insert_le _ _).trans (by omega)
  have cz := cf.restrict inc
  have uz := (image_mono f inc).trans fu
  have sp := spare t (uz (mem_image_of_mem _ zu)) (mem_image_of_mem f zu)
  rw [cz.size] at sp
  have pr := spare t.reverse (uz (mem_image_of_mem _ zu)) (mem_image_of_mem f zu)
  rw [cz.size] at pr
  have pos := card_pos.mpr (show (Z.image f ∩ wins (flip R) U (f u)).Nonempty from
    ⟨f o,mem_inter.mpr ⟨mem_image_of_mem _ zo,mem_filter.mpr ⟨uz (mem_image_of_mem _ zo),cz.arcs zo zu a⟩⟩⟩)
  change (wins R U (f u)).card + (Z.image f ∩ wins (flip R) U (f u)).card + 1 ≤
    (free R U (f u) (Z.image f)).card + Z.card at pr
  obtain ⟨g,cg,gu,ma,gf⟩ := fork h a t zo zu cz uz only qi (by omega) (by omega) (by omega) mark
  apply extendRegion h a os sx sc small t big eq cg gu _ ma
  intro z hz nz
  rw [gf z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz,nz⟩))]
  exact deg z hz
end SumnerCut.Mixed
end
