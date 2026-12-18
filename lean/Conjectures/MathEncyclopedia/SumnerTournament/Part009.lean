import Conjectures.MathEncyclopedia.SumnerTournament.Part008

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reaches_meet (tree : T.IsTree) (cut : Branches T B) (ori : Arcs T D)
    (base : top ∈ S) :
    reach D S top ∩ reach (flip D) S top = {top} := by
  ext x
  rw [mem_inter, mem_singleton]
  refine ⟨fun ⟨ho,hi⟩ => ?_,by rintro rfl; exact ⟨reach_root base,reach_root base⟩⟩
  by_contra ne
  obtain ⟨z,hz,zx⟩ := (reach_outward base).incoming x ho ne
  have dir : ∀ ⦃u v⦄, D u v → T.Adj u v ∧ ¬D v u := fun _ _ a => ⟨ori.edge a,ori.no a⟩
  have root := Outward.root_side tree dir (reach_outward base) cut hz zx
  have away : ∀ y ∈ reach (flip D) S top, y ∈ B x z := by
    intro y hy
    apply reach_induction (P:=fun t => t ∈ B x z) root _ hy
    intro a b _ _ ba ha
    by_contra hb
    obtain ⟨rfl,rfl⟩ := (cut (ori.edge zx).symm).cross ha hb (ori.edge ba).symm
    exact ori.no zx ba
  exact (cut (ori.edge zx).symm).outside (away x hi)

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_away (cut : Branches T B) (ori : Arcs T D) {x y : W}
    (xy : D x y) (hy : y ∈ reach D S top) (hx : x ∉ reach D S top) :
    Disjoint (reach D S top) (B y x) := by
  have c := cut (ori.edge xy).symm
  have ht : top ∉ B y x := by
    intro hit
    apply c.outside
    apply reach_induction (P:=fun z => z ∈ B y x) hit _ hy
    intro i j hi _ ij ii
    by_contra jj
    exact hx ((c.cross ii jj (ori.edge ij)).1 ▸ hi)
  refine disjoint_left.mpr fun z hz => ?_
  apply reach_induction (P:=fun t => t ∉ B y x) ht _ hz
  intro i j _ hj ij ii jj
  exact hx ((c.cross jj ii (ori.edge ij).symm).1 ▸ hj)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem restore [DecidableRel R] (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n)
    (tour : Tournament R U) (big : n + S.card ≤ U.card + 2)
    {g : W → V} (cg : CopyOn D R C g) (inside : C.image g ⊆ U)
    (sub : C ⊆ S) (closed : ∀ y ∈ C, ∀ x ∈ S, D y x → x ∈ C)
    (attach : ∀ y ∈ C, ∀ x ∈ S, x ∉ C → D x y →
       Disjoint C (B y x) ∧ ∃ p, Quota n D R (S ∩ B y x) {x} p ∧
          S.card + p ≤ (wins (flip R) U (g y)).card + 1) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ ∀ y ∈ C, f y = g y := by
  classical
  let ok := fun F : Finset W => C ⊆ F ∧ F ⊆ S ∧
    (∀ z ∈ F, ∀ w ∈ S, w ∉ F → T.Adj z w → z ∈ C) ∧
    ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ ∀ y ∈ C, f y = g y
  have start : ok C := ⟨Subset.rfl,sub,fun _ h _ _ _ _ => h,g,cg,inside,fun _ _ => rfl⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sub,start⟩⟩
  obtain ⟨cf,fs,bound,f,hf,fu,eq⟩ := (mem_filter.mp hF).2
  have addPiece {E : Finset W} (he : ok E) {k0 : W → V} (copy : CopyOn D R E k0)
      (inu : E.image k0 ⊆ U) (fix : ∀ y ∈ C, k0 y = g y) (P : Finset W) (ps : P ⊆ S) (dis : Disjoint E P)
      (wall : ∀ z ∈ P, ∀ w ∈ S, w ∉ P → T.Adj z w → w ∈ E)
      (l : W → V) (cl : CopyOn D R P l) (lu : P.image l ⊆ U \ E.image k0)
      (across : ∀ z ∈ E, ∀ w ∈ P, (D z w → R (k0 z) (l w)) ∧
        (D w z → R (l w) (k0 z))) : (E ∪ P).card ≤ F.card := by
    obtain ⟨ec,es,bd,_⟩ := he
    obtain ⟨k,hk,kf,kl⟩ := copy.glue cl dis
      (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (lu b)).2 a) across
    have next : ok (E ∪ P) := by
      refine ⟨ec.trans subset_union_left,union_subset es ps,?_,k,hk,?_,
        fun y hy => (kf y (ec hy)).trans (fix y hy)⟩
      · intro z hz w hw nw zw
        rcases mem_union.mp hz with hz|hz
        · exact bd z hz w hw (fun h => nw (mem_union_left _ h)) zw
        · exact (nw (mem_union_left _ (wall z hz w hw (fun h => nw (mem_union_right _ h)) zw))).elim
      · rw [image_union,image_congr kf,image_congr kl]
        exact union_subset inu (lu.trans sdiff_subset)
    exact maxF _ (mem_filter.mpr ⟨mem_powerset.mpr next.2.1,next⟩)
  have free := le_card_sdiff (F.image f) U
  rw [hf.size] at free
  by_cases link : ∃ y ∈ F, ∃ x ∈ S, x ∉ F ∧ T.Adj y x
  · obtain ⟨y,yf,x,xs,xf,yx⟩ := link
    have yc := bound y yf x xs xf yx
    have xy := (ori.dir yx.symm).mpr (fun a => xf (cf (closed y yc x xs a)))
    obtain ⟨away,p,quota,deg⟩ := attach y yc x xs (fun h => xf (cf h)) xy
    let P := S ∩ B y x
    have xp : x ∈ P := mem_inter.mpr ⟨xs,(cut yx).inside⟩
    have ps : P ⊆ S := inter_subset_left
    let E := F \ P
    have ok' : ok E := by
        refine ⟨fun v h => mem_sdiff.mpr ⟨cf h,fun m => disjoint_left.mp away h (mem_inter.mp m).2⟩,
          sdiff_subset.trans fs,?_,f,hf.restrict sdiff_subset,(image_mono f sdiff_subset).trans fu,eq⟩
        intro z hz w hw nw zw
        obtain ⟨zf,zp⟩ := mem_sdiff.mp hz
        apply bound z zf w hw _ zw
        intro wf
        have wp : w ∈ P := by by_contra e;exact nw (mem_sdiff.mpr ⟨wf,e⟩)
        have we := ((cut yx).cross (mem_inter.mp wp).2
          (fun h => zp (mem_inter.mpr ⟨fs zf,h⟩)) zw.symm).1
        exact xf (we ▸ wf)
    have dis : Disjoint E P := disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 j
    have es : E ⊆ S := ok'.2.1
    have he := hf.restrict (show E ⊆ F from sdiff_subset)
    have eu := (image_mono f (show E ⊆ F from sdiff_subset)).trans fu
    have ye := ok'.1 yc
    have space := le_card_sdiff (E.image f) U
    rw [he.size] at space
    have total := (card_union_of_disjoint dis).symm.le.trans (card_le_card (union_subset es ps))
    rw [←eq y yc] at deg
    let L := wins (flip R) U (f y)
    have reserve := le_card_sdiff ((E.erase y).image f) L
    rw [(he.restrict (erase_subset y E)).size,card_erase_of_mem ye] at reserve
    have pos := card_pos.mpr (show E.Nonempty from ⟨y,ye⟩)
    have incl : L \ (E.erase y).image f ⊆ U \ E.image f := by
      intro v hv
      obtain ⟨vl,ne⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨(mem_filter.mp vl).1,?_⟩
      rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      by_cases e : z = y
      · subst z; exact tour.irrefl (eu (mem_image_of_mem _ ye)) (mem_filter.mp vl).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨e,hz⟩))
    change S.card + p ≤ L.card + 1 at deg
    change Quota n D R P {x} p at quota
    obtain ⟨l,cl,lu,root⟩ := quota _ _ (tour.restrict sdiff_subset) incl (by omega) (by omega)
    have cross : ∀ z ∈ P, ∀ w ∈ S, w ∉ P → T.Adj z w → z=x ∧ w=y :=
      fun _ h _ j k a => (cut yx).cross (mem_inter.mp h).2 (fun m => k (mem_inter.mpr ⟨j,m⟩)) a
    have zero := addPiece ok' he eu eq P ps dis (fun z h w j k a => (cross z h w j k a).2.symm ▸ ye) l cl lu (by
      intro w hw z hz
      have e := fun a => cross z hz w (es hw) (disjoint_left.mp dis hw) a
      constructor
      · intro a
        obtain ⟨rfl,rfl⟩ := e (ori.edge a).symm
        exact (ori.no xy a).elim
      · intro a
        obtain ⟨rfl,rfl⟩ := e (ori.edge a)
        exact (mem_filter.mp (mem_sdiff.mp (root (mem_image_of_mem _ (mem_singleton_self _)))).1).2)
    have inc : F ⊆ E ∪ P := by
      intro i hi
      by_cases m : i ∈ P
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,m⟩)
    have same := eq_of_subset_of_card_le inc zero
    exact (xf (same.symm ▸ (show x ∈ E ∪ P from mem_union_right _ xp))).elim
  · let P := S \ F
    have ps : P ⊆ S := sdiff_subset
    have sz := card_sdiff_of_subset fs
    have le := card_le_card fs
    have no : ∀ z ∈ F, ∀ w ∈ P, ¬T.Adj z w :=
      fun z i w j a => link ⟨z,i,w,ps j,(mem_sdiff.mp j).2,a⟩
    obtain ⟨l,cl,lu⟩ := ih P _ (lt_of_le_of_lt (card_le_card ps) small)
      (tour.restrict (show U \ F.image f ⊆ U from sdiff_subset)) (by unfold P;omega)
      (fun h => card_pos.mp (by unfold P at h;omega))
    have zero := addPiece (mem_filter.mp hF).2 hf fu eq P ps (disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i)
      (fun z j w h k _ => by by_contra m; exact k (mem_sdiff.mpr ⟨h,m⟩)) l cl lu
      (fun z i w j => ⟨fun a => (no z i w j (ori.edge a)).elim,
      fun a => (no z i w j (ori.edge a).symm).elim⟩)
    rw [show F ∪ P = S by unfold P; exact union_sdiff_of_subset fs] at zero
    have same := eq_of_subset_of_card_le fs (by omega)
    rw [←same]
    exact ⟨f,hf,fu,eq⟩
end SumnerCut
end
