import Conjectures.MathEncyclopedia.SumnerTournament.Part041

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem region (a : D o u) (os : o ∈ S) (us : u ∈ S)
    {z : W} (g : Gate (flip D) S o z w) :
    ∀ t ∈ B z w, (t ∈ B o u ↔ z ∈ B o u) := by
  have av : Disjoint (reach D S o) (B z w) := g.avoid h.ori.reverse h.cut
  have oo := disjoint_left.mp av (reach_root os)
  have uu := disjoint_left.mp av (reach_step (reach_root os) us a)
  have c := h.cut (h.ori.edge a)
  have d := h.cut (h.ori.edge g.edge).symm
  apply propagate h.tree (P:=fun t => t ∈ B z w → (t ∈ B o u ↔ z ∈ B o u))
    (a:=o) (fun m => (oo m).elim)
  intro i j ih ij m
  have same : j ∈ B o u ↔ i ∈ B o u := by
    constructor
    · intro x
      by_contra no
      exact uu ((c.cross x no ij.symm).1 ▸ m)
    intro x
    by_contra no
    exact oo ((c.cross x no ij).2 ▸ m)
  apply same.trans
  by_cases l : i ∈ B z w
  · exact ih l
  rw [(d.cross m l ij.symm).2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem direct [DecidableRel R] (src : ∀ y, ¬D y o) (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (half : 2*(B o u).card ≤ N+1) (small : S.card < N+1)
    (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (le : ∀ w ∈ ins D o u, reachQuota D (B u w) w ≤ e)
    (cf : CopyOn D R (reach D S o) f) (fu : (reach D S o).image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, S.card+s ≤ (wins (flip R) U (f z)).card+1 ∧
      S.card+(B o u).card ≤ (wins (flip R) U (f z)).card+1+reachQuota D (B o u) u)
    (ud : S.card+e ≤ (wins (flip R) U (f u)).card+1)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have g : Gate D S o o u := ⟨reach_root os,us,fun m =>
    (h.ori.edge a).ne (mem_singleton.mp (sink_single (D:=flip D) (S:=S)
      (top:=o) (fun z _ => src z) m)).symm,a⟩
  obtain ⟨l,cl,lu,eq⟩ := restore h.ori h.cut h.ih small t big cf fu reach_subset
    (fun _ i _ j => reach_step i j) (by
      intro z hz w hw no d
      have gate : Gate (flip D) S o z w := ⟨hz,hw,no,d⟩
      have av : Disjoint (reach D S o) (B z w) := gate.avoid h.ori.reverse h.cut
      have b := h.cut (h.ori.edge d).symm
      have base := mem_inter.mpr ⟨hw,b.inside⟩
      have r := region h a os us gate
      have d1 := deg z hz
      refine ⟨av,?_⟩
      by_cases zx : z ∈ B o u
      · have sub : S ∩ B z w ⊆ B o u := fun x m => (r x (mem_inter.mp m).2).mpr zx
        have le' := card_le_card sub
        have q0 := marked_root_quota h.tree h.ori h.ih base (by omega)
        refine ⟨_,q0,?_⟩
        by_cases eq : z=u
        · subst z
          have wo : w ≠ o := by rintro rfl;exact no (reach_root os)
          have j := le w (mem_erase.mpr ⟨wo,(kid (D:=flip D)).mpr d⟩)
          rw [inter_eq_right.mpr ((child_smaller h.tree h.cut (h.ori.edge a)
            (h.ori.edge d).symm wo).1.trans sx)]
          omega
        have ds : Disjoint (spanR D (S ∩ B o u) u) (B z w) :=
          Finset.disjoint_left.mpr fun _ i j => eq (g.nested gate h.tree h.ori h.cut os i j zx).2
        rw [inter_eq_right.mpr sx] at ds
        have bound := card_le_card (union_subset (show spanR D (B o u) u ⊆ B o u from span_sub) sub)
        rw [card_union_of_disjoint (ds.mono_right inter_subset_right)] at bound
        have j := span_bound h.tree h.ori h.cut c.inside
        have l := (span_bound h.tree h.ori h.cut base).trans (card_le_card span_sub)
        omega
      have ds : Disjoint (insert o (B o u)) (S ∩ B z w) := by
        apply Finset.disjoint_left.mpr
        intro x i j
        rcases mem_insert.mp i with rfl|m
        · exact disjoint_left.mp av (reach_root os) (mem_inter.mp j).2
        exact zx ((r x (mem_inter.mp j).2).mp m)
      have bnd := card_le_card (union_subset (insert_subset os sx)
        (show S ∩ B z w ⊆ S from inter_subset_left))
      rw [card_union_of_disjoint ds,card_insert_of_notMem c.outside] at bnd
      exact ⟨_,h.ih.elementary (by omega) (singleton_subset_iff.mpr base),by omega⟩)
  exact ⟨l,cl,lu,by rw [image_singleton,eq o (reach_root os)];exact singleton_subset_iff.mpr mark⟩
end SumnerCut.Mixed
end
