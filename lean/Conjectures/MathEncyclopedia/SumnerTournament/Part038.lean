import Conjectures.MathEncyclopedia.SumnerTournament.Part037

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
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R]
omit [DecidableEq W] [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem spare {L : Finset V} {y : V} (t : Tournament R U) (yu : y ∈ U) (yl : y ∈ L) :
    (wins (flip R) U y).card + (L ∩ wins R U y).card + 1 ≤
      (free (flip R) U y L).card + L.card := by
  let M := wins (flip R) U y
  have sub : insert y (L ∩ wins R U y) ⊆ L \ M := by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact mem_sdiff.mpr ⟨yl,fun a => t.irrefl yu (mem_filter.mp a).2⟩
    obtain ⟨zl,w⟩ := mem_inter.mp m
    obtain ⟨zu,d⟩ := mem_filter.mp w
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu d
    exact mem_sdiff.mpr ⟨zl,fun a => (t.arc yu zu ne).mp d (mem_filter.mp a).2⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (show y ∉ L ∩ wins R U y from fun h => t.irrefl yu (mem_filter.mp (mem_inter.mp h).2).2)] at le
  have l := card_sdiff_add_card_inter L M
  have r := card_sdiff_add_card_inter M L
  rw [inter_comm] at l
  change M.card+_+_ ≤ (M \ L).card+_
  omega

variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
theorem fan (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (t : Tournament R U) (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (rs : E = group B o (rest D o v u)) (fi : F = side D B u)
    {x : V} (xa : x ∈ A) (xu : x ∈ U)
    (gsub : C ⊆ F) (cg : CopyOn D R (insert u C) f)
    (gx : (insert u C).image f ⊆ wins R U x)
    (deg : 2*E.card+C.card+1 ≤ (wins R U x).card)
    {δ : ℕ} (ds : δ ≤ E.card)
    (share : δ=0 ∨ E.card+δ+C.card ≤ (wins R U x ∩ wins R U (f u)).card)
    (en : ((C=F) ∧ (group B u (ins D o u)).card+e+E.card+C.card+1 ≤
         (wins (flip R) U (f u)).card) ∨
      (2*F.card+E.card ≤ (wins R U (f u)).card ∧
       (group B u (ins D o u)).card+e+E.card+1 ≤ (wins (flip R) U (f u)).card+δ)) :
    Roots D R (B v o) {o} U A := by
  have c := h.cut (h.ori.edge a)
  have se : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have eo : o ∉ E := by rw [rs];exact fun m => out h o (monoG se m)
  have ex : Disjoint (B o u) E := by rw [rs];exact (split_rest h a ne).2
  have fs : F ⊆ B o u := by rw [fi];exact subOut h a
  have sc := insert_subset c.inside (gsub.trans fs)
  have nc : u ∉ C := fun m => out h u (fi ▸ gsub m)
  have eq : B v o = insert o (B o u ∪ E) := by rw [source_split h src av,(split_rest h a ne).1,rs]
  have sz := congrArg card eq
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim c.outside eo),card_union_of_disjoint ex] at sz
  have sm := one_drop h src av a ne
  rw [←rs] at sm
  let Y := insert u C
  let L := wins R U x \ Y.image f
  have xx : x ∉ wins R U x := fun m => t.irrefl xu (mem_filter.mp m).2
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  obtain ⟨b,cb,bx,bg⟩ := one.glue cg
    (by rw [disjoint_singleton_left];exact fun m => c.outside (sc m))
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => xx (gx m)) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun _ => (mem_filter.mp (gx (mem_image_of_mem _ hj))).2,fun d => (src j d).elim⟩)
  have ox := bx o (mem_singleton_self _)
  have y := mem_insert_self u C
  have yu := (mem_filter.mp (gx (mem_image_of_mem _ y))).1
  have co : o ∈ {o} ∪ Y := mem_union_left _ (mem_singleton_self _)
  have cu : u ∈ {o} ∪ Y := mem_union_right _ y
  have im : ({o} ∪ Y).image b = insert x (Y.image f) := by
    unfold Y;rw [image_union,image_congr bx,image_congr bg,image_singleton,singleton_union]
  have bu : ({o} ∪ Y).image b ⊆ U := by rw [im];exact insert_subset xu (gx.trans (filter_subset _ _))
  have dl : Disjoint L (({o} ∪ Y).image b) := by
    rw [im]
    exact Finset.disjoint_left.mpr fun z hz i => (mem_insert.mp i).elim
      (fun e => xx (e ▸ (mem_sdiff.mp hz).1)) (mem_sdiff.mp hz).2
  have lc := le_card_sdiff (Y.image f) (wins R U x)
  have fy : (Y.image f).card = C.card+1 := cg.size.trans (card_insert_of_notMem nc)
  rw [fy] at lc
  let G := if δ=0 then L else L ∩ wins R U (f u)
  have gl : G ⊆ L := by unfold G;split;exact Subset.rfl;exact inter_subset_left
  have count : E.card+δ ≤ G.card := by
    unfold G
    split
    · next z => unfold L;omega
    · next z =>
        have r := share.resolve_left z
        have l := le_card_sdiff (C.image f) (wins R U x ∩ wins R U (f u))
        rw [(cg.restrict (subset_insert _ _)).size] at l
        have sub : (wins R U x ∩ wins R U (f u)) \ C.image f ⊆ L ∩ wins R U (f u) := by
          intro z hz
          obtain ⟨m,no⟩ := mem_sdiff.mp hz
          obtain ⟨i,j⟩ := mem_inter.mp m
          refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨i,?_⟩,j⟩
          unfold Y;rw [image_insert]
          intro r
          rcases mem_insert.mp r with rfl|q
          · exact t.irrefl yu (mem_filter.mp j).2
          exact no q
        exact le_trans (by omega) (l.trans (card_le_card sub))
  have sep : Disjoint ({o} ∪ Y) E := Finset.disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr eo,ex.mono_left sc⟩
  have sub : L ⊆ wins R U (b o) := by rw [ox];exact sdiff_subset
  rw [rs] at count sep ds
  have lt : (group B o (rest D o v u)).card < N+1 := by rw [←rs];omega
  obtain ⟨g,cg',gu,gb,_,hit⟩ := addFree h se cb bu sep t sub dl lt
    (by rw [←rs];unfold L;omega) gl ds count
  rw [←rs] at cg' gu hit
  have go : g o=x := (gb o co).trans ox
  have gy : g u=f u := (gb u cu).trans (bg u y)
  let R0 := {o} ∪ Y ∪ E
  have ro : o ∈ R0 := mem_union_left _ co
  have ru : u ∈ R0 := mem_union_left _ cu
  have size : R0.card = C.card+2+E.card := by
    unfold R0
    rw [rs,card_union_of_disjoint sep,←rs,singleton_union,
      card_insert_of_notMem (fun m => c.outside (sc m))]
    rw [card_insert_of_notMem nc]
  have dims' := dims h a
  rw [←fi] at dims'
  rcases en with ⟨full,pred⟩|⟨en,pred⟩
  · have di : Disjoint R0 (group B u (ins D o u)) := by
      have bs := branch_split h a
      rw [←fi,←full] at bs
      have dx := (apart h u).mono_right (monoG (erase_subset o (kids (flip D) u)))
      rw [←fi,←full] at dx
      apply Finset.disjoint_left.mpr
      intro z hz m
      have zx : z ∈ B o u := by rw [bs];exact mem_insert_of_mem (mem_union_right _ m)
      rcases mem_union.mp hz with r|r
      · rcases mem_union.mp r with i|i
        · rw [mem_singleton] at i;exact c.outside (i ▸ zx)
        rcases mem_insert.mp i with eq|i
        · have no := out h.rev u
          apply no;have mm : z ∈ side (flip D) B u := monoG (erase_subset _ _) m;rw [eq] at mm;exact mm
        exact disjoint_left.mp dx i m
      exact disjoint_left.mp ex zx r
    have sp := spare (y:=g u) t (gy.symm ▸ yu) (mem_image_of_mem g ru)
    rw [gy,(show (R0.image g).card=R0.card from cg'.size),size] at sp
    obtain ⟨l,cl,lu,lx,_⟩ := plug h a t ro ru cg' gu di qi (by rw [size,full];omega)
      (by rw [gy];omega) (by rw [go];exact xa)
    have same : R0 ∪ group B u (ins D o u) = B v o := by
      rw [eq,branch_split h a,←fi,←full]
      unfold R0 Y
      ext; simp only [mem_union,mem_singleton,mem_insert];tauto
    rw [same] at cl lu
    exact ⟨l,cl,lu,by simpa using lx⟩
  let Z := insert o (insert u E)
  have zo : o ∈ Z := mem_insert_self _ _
  have zu : u ∈ Z := mem_insert_of_mem (mem_insert_self _ _)
  have ze : E ⊆ Z := (subset_insert _ _).trans (subset_insert _ _)
  have zsub : Z ⊆ R0 := insert_subset ro (insert_subset ru subset_union_right)
  have cz := cg'.restrict zsub
  have oz := (h.ori.edge a).ne
  have zc : Z.card = E.card+2 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [oz,eo]),card_insert_of_notMem (disjoint_left.mp ex c.inside)]
  have used : δ ≤ (Z.image g ∩ wins R U (g u)).card := by
    rw [gy]
    by_cases z : δ=0
    · omega
    unfold G at hit
    rw [if_neg z] at hit
    exact hit.trans (card_le_card (inter_subset_inter (image_mono _ ze) inter_subset_right))
  have sp := spare (y:=g u) t (gy.symm ▸ yu) (mem_image_of_mem g zu)
  rw [gy,cz.size,zc] at sp
  rw [gy] at used
  have suc : 2*F.card ≤ (free R U (g u) (Z.image g)).card := by
    have l := le_card_sdiff (E.image g) (wins R U (g u))
    rw [(cz.restrict ze).size] at l
    have sub' : wins R U (g u) \ E.image g ⊆ free R U (g u) (Z.image g) := by
      intro z hz
      obtain ⟨m,no⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨m,?_⟩
      unfold Z;rw [image_insert,image_insert]
      intro r
      rcases mem_insert.mp r with eq|r
      · rw [eq] at m
        exact (t.arc (gu (mem_image_of_mem _ ro)) (gu (mem_image_of_mem _ ru))
          (fun j => oz (cz.inj zo zu j))).mp (cz.arcs zo zu a) (mem_filter.mp m).2
      rcases mem_insert.mp r with eq|r
      · rw [eq] at m;exact t.irrefl (gu (mem_image_of_mem _ ru)) (mem_filter.mp m).2
      exact no r
    apply le_trans _ (l.trans (card_le_card sub'))
    rw [gy];omega
  have only (z) (hz : z ∈ Z) (m : z ∈ B o u) : z=u := by
    rcases mem_insert.mp hz with rfl|i
    · exact (c.outside m).elim
    exact (mem_insert.mp i).resolve_right (disjoint_left.mp ex m)
  obtain ⟨l,cl,lu,lx,_⟩ := fork h a t zo zu cz ((image_mono _ zsub).trans gu) only qi
    (by rw [zc];omega) (by rw [gy];omega) (by rw [←fi];exact suc) (by rw [go];exact xa)
  have same : B o u ∪ Z = B v o := by
    rw [eq];unfold Z;ext z;simp only [mem_insert,mem_union]
    have j : z=u → z ∈ B o u := fun k => k.symm ▸ c.inside
    tauto
  rw [same] at cl lu
  exact ⟨l,cl,lu,by simpa using lx⟩
end SumnerCut.Mixed
end
