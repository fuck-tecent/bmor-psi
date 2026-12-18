import Conjectures.MathEncyclopedia.SumnerTournament.Part015

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def down (D : W → W → Prop) (B : W → W → Finset W) (S : Finset W) (u : W) :=
  S ∩ group B u (S.filter (D u))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem down_info (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (tu : D top u) {P : Finset W} (ep : P = down D B S u) :
    P ⊆ S ∩ B top u ∧ u ∉ P ∧ (∀ z ∈ S, D u z → z ∈ P) ∧
    (∀ z ∈ P, ∀ y ∈ S, y ∉ P → T.Adj z y → y=u ∧ D u z) ∧
    (∀ x ∈ S, D x u → Disjoint P (B u x)) := by
  classical
  subst P
  unfold down
  have adj : ∀ x ∈ S.filter (D u), T.Adj u x := fun x hx => ori.edge (mem_filter.mp hx).2
  have sep : ∀ x, D x u → Disjoint (group B u (S.filter (D u))) (B u x) := by
    intro x d
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨y,hy,zy⟩ := mem_group.mp hz
    exact disjoint_left.mp (separate tree cut (adj y hy) (ori.edge d).symm
      (by rintro rfl;exact ori.no d (mem_filter.mp hy).2)) zy h
  refine ⟨?_,fun m => group_away cut adj (mem_inter.mp m).2,
    fun z hz d => mem_inter.mpr ⟨hz,group_roots cut adj (mem_filter.mpr ⟨hz,d⟩)⟩,?_,
    fun x _ d => (sep x d).mono_left inter_subset_right⟩
  · intro t ht
    obtain ⟨ts,tg⟩ := mem_inter.mp ht
    refine mem_inter.mpr ⟨ts,?_⟩
    by_contra nb
    apply disjoint_left.mp (sep top tu) tg
    rw [opposite tree cut (ori.edge tu)]
    exact mem_sdiff.mpr ⟨mem_univ _,nb⟩
  · intro z hz y hy ny e
    obtain ⟨m,eq⟩ := group_cross cut adj (mem_inter.mp hz).2
      (fun h => ny (mem_inter.mpr ⟨hy,h⟩)) e
    exact ⟨eq,(mem_filter.mp m).2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.swap (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ih : Smaller n D R) (prior : Prior n D R S)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {P : Finset W} (ep : P = down D B S u)
    (budget : C.card+p+q ≤ n+P.card) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  apply a.split tree ori cut base half ih prior tour sub big many
  intro L la deg fit _
  obtain ⟨ot,uo,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have c := cut (ori.edge a.first.edge)
  have us := a.first.mem
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have lp := terminal_pos ori tree cut base
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have dir : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x := fun _ _ e => ⟨ori.edge e,ori.no e⟩
  obtain ⟨f,hf,fl⟩ := Outward.dross_havet tree dir (reach_outward base)
    (tour.restrict (la.trans sub)) (card_pos.mp (by omega)) fit
  have safe (z) (hz : z ∈ reach D S top) := fl (mem_image_of_mem _ hz)
  have fu := fl.trans (la.trans sub)
  by_cases high : S.card+q ≤ (wins (flip R) U (f u)).card+1
  · obtain ⟨k,hk,ku,eq⟩ := a.restore_off tree ori cut base half prior ih tour big hf fu
      (fun z hz _ => deg _ (safe z hz)) high
    refine ⟨k,hk,ku,?_⟩
    rw [image_singleton,eq top (reach_root base)]
    exact singleton_subset_iff.mpr (la (safe top (reach_root base)))
  obtain ⟨px,nu,child,cross,sep⟩ := down_info tree ori cut a.first.edge ep
  have pc : P ⊆ C := by rw [ec];exact px.trans subset_union_left
  have ps := pc.trans cs
  have small := card_le_card cs
  have pl := card_le_card pc
  let E := reach D S top \ B top u
  let F := insert u E
  let Q := C \ P
  have ec' : E ⊆ C := by rw [ec];exact subset_union_right
  have uc : u ∈ C := by rw [ec];exact mem_union_left _ (mem_inter.mpr ⟨us,c.inside⟩)
  have fq : F ⊆ Q := insert_subset (mem_sdiff.mpr ⟨uc,nu⟩) (fun z hz =>
    mem_sdiff.mpr ⟨ec' hz,fun m => (mem_sdiff.mp hz).2 (mem_inter.mp (px m)).2⟩)
  have fo : F ⊆ reach D S top := insert_subset uo sdiff_subset
  have fs : F ⊆ S := fo.trans reach_subset
  have ue : u ∉ E := fun h => (mem_sdiff.mp h).2 c.inside
  have sz : F.card = E.card+1 := card_insert_of_notMem ue
  have total : (S ∩ B top u).card + E.card = C.card := by
    rw [ec]
    exact (card_union_of_disjoint (show Disjoint (S ∩ B top u) E from
      Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)).symm
  have ws := a.second.mem
  have wu : D w u := a.second.edge
  have wy := (cut (ori.edge wu).symm).inside
  have wo : top ≠ w := by rintro rfl;exact a.second.outside (reach_root base)
  have yx : S ∩ B u w ⊆ S ∩ B top u := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have d := separate tree cut (ori.edge a.first.edge).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a.first.edge)] at d
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have le := card_le_card (union_subset px yx)
  rw [card_union_of_disjoint ((sep w ws wu).mono_right inter_subset_right)] at le
  have ql := (span_bound tree ori.reverse cut (mem_inter.mpr ⟨ws,wy⟩)).trans
    (card_le_card (span_sub.trans (Subset.refl _)))
  rw [←a.eqq] at ql
  let Z := wins R U (f u) \ F.image f
  have uu := fu (mem_image_of_mem _ uo)
  have sum := tour.degrees uu
  have space := le_card_sdiff (F.image f) (wins R U (f u))
  rw [(hf.restrict fo).size] at space
  have ep1 := card_pos.mpr (show E.Nonempty from ⟨_,ot⟩)
  have yp1 := card_pos.mpr (show (S ∩ B u w).Nonempty from ⟨_,mem_inter.mpr ⟨ws,wy⟩⟩)
  obtain ⟨g,hg,gz⟩ := ih.twice (show P.card < n by omega)
    (tour.restrict (show Z ⊆ U from sdiff_subset.trans (filter_subset _ _))) (by unfold Z;omega)
  let M := U \ P.image g
  have mm : M ⊆ U := sdiff_subset
  have fm : F.image f ⊆ M := by
    intro t ht
    exact mem_sdiff.mpr ⟨fu (image_mono _ fo ht),fun h => (mem_sdiff.mp (gz h)).2 ht⟩
  have indeg : wins (flip R) U (f u) ⊆ wins (flip R) M (f u) := by
    intro t ht
    obtain ⟨hu,d⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun j => ?_⟩,d⟩
    have ne : f u ≠ t := by rintro rfl;exact tour.irrefl uu d
    exact (tour.arc uu hu ne).mp (mem_filter.mp (mem_sdiff.mp (gz j)).1).2 d
  have sq : Q.card = C.card-P.card := card_sdiff_of_subset pc
  have sm := le_card_sdiff (P.image g) U
  rw [hg.size] at sm
  have qs : Q ⊆ S := sdiff_subset.trans cs
  have key (z) (hz : z ∈ F) (x) (hx : x ∈ Q) (nx : x ∉ F) (adj : T.Adj z x) : z=u := by
    rcases mem_insert.mp hz with e|m
    · exact e
    have bx : x ∈ B top u := by
      have v := (mem_sdiff.mp hx).1
      rw [ec] at v
      exact (mem_inter.mp ((mem_union.mp v).resolve_right (fun k => nx (mem_insert_of_mem k)))).2
    exact (nx (mem_insert.mpr (Or.inl (c.cross bx (mem_sdiff.mp m).2 adj.symm).1))).elim
  obtain ⟨l,hl,lm,eq⟩ := restore (S:=Q) ori cut ih (by omega) (tour.restrict mm)
    (by unfold M;omega) (hf.restrict fo) fm fq (by
      intro z hz x hx d
      by_contra nx
      have e := key z hz x hx nx (ori.edge d)
      subst z
      exact (mem_sdiff.mp hx).2 (child x (qs hx) d)) (by
      intro z hz x hx nx d
      have e := key z hz x hx nx (ori.edge d).symm
      subst z
      have no : x ∉ reach D S top := by
        intro xo
        have v : x ∈ B top u := by
          by_contra nb
          exact nx (mem_insert_of_mem (mem_sdiff.mpr ⟨xo,nb⟩))
        have r := (a.first.enter tree ori cut base xo v).2
        have j : x ∈ reach (flip D) (S ∩ B top u) u :=
          reach_step (reach_root (mem_inter.mpr ⟨us,c.inside⟩)) (mem_inter.mpr ⟨qs hx,v⟩) d
        have z := mem_inter.mpr ⟨r,j⟩
        rw [reaches_meet tree cut ori (mem_inter.mpr ⟨us,c.inside⟩),mem_singleton] at z
        exact (ori.edge d).ne z
      have sv := qs hx
      have av := reach_away cut ori d uo no
      have sx : Q ∩ B u x = S ∩ B u x := by
        apply Subset.antisymm (inter_subset_inter_right qs)
        intro t ht
        obtain ⟨ts,tb⟩ := mem_inter.mp ht
        have bx : t ∈ B top u := by
          by_contra out
          have ne : top ≠ x := by rintro rfl;exact no (reach_root base)
          have dis := separate tree cut (ori.edge a.first.edge).symm (ori.edge d).symm ne
          rw [opposite tree cut (ori.edge a.first.edge)] at dis
          exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) tb
        have tc : t ∈ C := by rw [ec];exact mem_union_left _ (mem_inter.mpr ⟨ts,bx⟩)
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨tc,fun j => disjoint_left.mp (sep x sv d) j tb⟩,tb⟩
      rw [sx]
      have qx : Quota n D R (S ∩ B u x) {x} q :=
        a.right.cap ori.reverse cut base prior.rev u uo x sv no d
      have dd := deg _ (safe u uo)
      have l := card_le_card indeg
      exact ⟨av.mono_left fo,q,qx,by omega⟩)
  have qp : Disjoint Q P := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨k,hk,kl,kg⟩ := hl.glue hg qp (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (lm h)).2) (by
    intro z hz t ht
    have e := fun (d : T.Adj t z) => cross t ht z (qs hz) (mem_sdiff.mp hz).2 d
    constructor
    · intro d
      rw [(e (ori.edge d).symm).1,eq u (mem_insert_self _ _)]
      exact (mem_filter.mp (mem_sdiff.mp (gz (mem_image_of_mem _ ht))).1).2
    · intro d
      obtain ⟨rfl,b⟩ := e (ori.edge d)
      exact (ori.no b d).elim)
  have ke : ∀ z ∈ E, k z = f z := fun z hz =>
    (kl z (fq (mem_insert_of_mem hz))).trans (eq z (mem_insert_of_mem hz))
  have kk : (Q ∪ P).image k ⊆ U := by
    rw [image_union,image_congr kl,image_congr kg]
    exact union_subset (lm.trans mm) (gz.trans (sdiff_subset.trans (filter_subset _ _)))
  have un : Q ∪ P = C := by rw [union_comm];exact union_sdiff_of_subset pc
  rw [un] at kk hk
  apply a.extendCore tree ori cut base half ih tour big ec hk kk
  · intro z hz
    rw [ke z hz]
    exact deg _ (safe z (mem_sdiff.mp hz).1)
  · rw [ke top ot]
    exact la (safe top (reach_root base))
end SumnerCut
end
