import Conjectures.MathEncyclopedia.SumnerTournament.Part058

section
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
theorem paidFinish (src : ∀ z, ¬D z o) (a : D o u)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) p)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (B o u) f)
    (fu : (B o u).image f ⊆ H.erase x) (root : R x (f u))
    (pay : N+p ≤ (wins R H x).card+((B o u).image f ∩ wins (flip R) H x).card) :
    False := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  have c := h.cut (h.ori.edge a)
  obtain ⟨g,cg,gx,gf⟩ := one.glue cf (by simpa using c.outside)
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => (mem_erase.mp (fu m)).1 rfl) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun d => by rw [(c.cross hj c.outside (h.ori.edge d).symm).1];exact root,
        fun d => (src _ d).elim⟩)
  let Z := ({o} : Finset W) ∪ B o u
  let E := (kids D o).erase u
  have oz : o ∈ Z := mem_union_left _ (mem_singleton_self _)
  have gu : Z.image g ⊆ H := by
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton]
    exact union_subset (singleton_subset_iff.mpr xh) (fu.trans (erase_subset _ _))
  have ds : Disjoint Z (group B o E) := disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr fun m => out h o (monoG (erase_subset _ _) m),(splitBranch h a).2⟩
  have all : Z ∪ group B o E = univ := by
    unfold Z E;rw [union_assoc,←(splitBranch h a).1,singleton_union]
    have t := whole h o
    rw [sinkSide (D:=flip D) (fun z => src z),union_empty] at t
    exact t
  have ord := congrArg card all
  rw [card_union_of_disjoint ds,card_univ,h.order] at ord
  have zc : Z.card = (B o u).card+1 := by unfold Z;rw [singleton_union,card_insert_of_notMem c.outside]
  have bound : (group B o E).card+p ≤ (wins R H (g o) \ Z.image g).card := by
    rw [gx o (mem_singleton_self _)]
    let L := (B o u).image f
    have dis : Disjoint (wins R H x) (wins (flip R) H x) := by
      apply Finset.disjoint_left.mpr
      intro y hy j
      have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
      exact (h.tour.arc xh (mem_filter.mp hy).1 ne).mp (mem_filter.mp hy).2 (mem_filter.mp j).2
    have co := card_le_card (show (L ∩ wins R H x) ∪ (L ∩ wins (flip R) H x) ⊆ L from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at co
    have id : L.card = (B o u).card := cf.size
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
  obtain ⟨l,cl,lu,_⟩ := plantGroup (E:=E) h (erase_subset _ _) oz cg gu ds h.tour qi
    (by have := h.host;omega) bound
  rw [all] at cl lu
  exact h.miss ⟨l,cl,lu⟩
end SumnerCut.Mixed
end
