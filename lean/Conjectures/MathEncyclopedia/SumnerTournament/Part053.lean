import Conjectures.MathEncyclopedia.SumnerTournament.Part052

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem abundant (src : ∀ z, ¬D z o) (a : D o u) (os : o ∈ S)
    (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (mix : ∃ y, D u y) (pos : 0 < reachQuota D S o) :
    reachQuota D S o + 1 ≤ (negativeLeaves (flip D) (B o u) u).card+s ∧
    reachQuota D S o + 1 ≤ (side D B u).card+s := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have i := sink_single (D:=flip D) (S:=S) (top:=o) (fun z _ => src z)
  have g : Gate D S o o u := ⟨reach_root os,us,
    fun z => (h.ori.edge a).ne (mem_singleton.mp (i z)).symm,a⟩
  have k := card_le_card ((outLeaves_subset (D:=flip D)).trans i)
  rw [card_singleton] at k
  have notLeaf : o ∉ outLeaves D (reach D S o) := fun hz =>
    (outLeaves_reach (reach_root os)).mp hz ⟨u,us,a⟩
  have j := chargeExact h.tree h.ori.reverse h.cut os notLeaf
  rw [missed_reverse] at j
  have sub : insert o (B o u) ⊆ S := insert_subset os sx
  have count := card_sdiff_of_subset sub
  rw [card_insert_of_notMem c.outside] at count
  obtain ⟨y,d⟩ := mix
  have yu := (h.cut (h.ori.edge d)).inside
  have ys := sx (subOut h a (subset_branch (kid.mpr d) yu))
  have l : negativeLeaves (flip D) S o ⊆
      negativeLeaves (flip D) (B o u) u ∪ (S \ insert o (B o u)) := by
    intro z m
    obtain ⟨j',b,bm,db⟩ := mem_filter.mp m
    obtain ⟨zs,zo,no,un⟩ := mem_filter.mp j'
    by_cases zx : z ∈ B o u
    · have ne : z ≠ u := by rintro rfl;exact no ⟨y,ys,d⟩
      have bx : b ∈ B o u := by by_contra out;exact ne (c.cross zx out (h.ori.edge db).symm).1
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zx,ne,
        fun ⟨b,i,e⟩ => no ⟨b,sx i,e⟩,fun i m k n => un i (sx m) k (sx n)⟩,b,bx,db⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨zs,fun z => (mem_insert.mp z).elim zo zx⟩)
  have bound := (card_le_card l).trans (card_union_le _ _)
  have sl : outLeaves D (reach D S o) ⊆ side D B u ∪ (S \ insert o (B o u)) := by
    intro z m
    have zo : z ≠ o := by rintro rfl;exact notLeaf m
    have zh := outLeaves_subset m
    by_cases zx : z ∈ B o u
    · have r := (g.enter h.tree h.ori h.cut os zh zx).2
      have nu : z ≠ u := by rintro rfl;exact (outLeaves_reach zh).mp m ⟨y,ys,d⟩
      have within : z ∈ insert u (down D B S u) := by
        obtain ⟨_,_,child,cross,_⟩ := down_info h.tree h.ori h.cut a (S:=S) rfl
        apply reach_induction (P := fun v => v ∈ insert u (down D B S u)) (mem_insert_self _ _) _ r
        intro i w _ jw ij ih
        have ws := (mem_inter.mp (reach_subset jw)).1
        rcases mem_insert.mp ih with eq|ip
        · subst i;exact mem_insert_of_mem (child w ws ij)
        by_cases wp : w ∈ down D B S u
        · exact mem_insert_of_mem wp
        exact mem_insert.mpr (Or.inl (cross i ip w ws wp (h.ori.edge ij)).1)
      have ds : down D B S u ⊆ side D B u :=
        inter_subset_right.trans (monoG (fun _ hz => kid.mpr (mem_filter.mp hz).2))
      exact mem_union_left _ (ds ((mem_insert.mp within).resolve_left nu))
    exact mem_union_right _ (mem_sdiff.mpr ⟨reach_subset zh,fun i => (mem_insert.mp i).elim zo zx⟩)
  have cap := (card_le_card sl).trans (card_union_le _ _)
  change (outLeaves D (reach D S o)).card ≤ (negativeLeaves (flip D) S o).card+(missed D S o).card at j
  unfold reachQuota at *
  omega

variable [DecidableRel R]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem escape (src : ∀ z, ¬D z o) (a : D o u) (av : D o v) (ne : u ≠ v)
    (sm : 2*(group B o (rest D o v u)).card < (B o u).card)
    (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (B o u) f)
    (fu : (B o u).image f ⊆ H.erase x) (root : R x (f u))
    (pay : N+(B o v).card ≤ (wins R H x).card+(group B o (rest D o v u)).card+
      ((B o u).image f ∩ wins (flip R) H x).card+2)
    (base : N ≤ (wins R H x).card) : False := by
  have eq : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨p,qi,_,le⟩ := listOrder h av ne.symm half (by rw [eq];omega)
  rw [eq] at le
  have b := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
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
    change _ ≤ _+_+(L ∩ wins (flip R) H x).card+2 at pay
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
