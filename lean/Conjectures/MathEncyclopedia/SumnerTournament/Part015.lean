import Conjectures.MathEncyclopedia.SumnerTournament.Part014

section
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
theorem Hard.core (a : Hard n D B S top u w p q) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    top ∈ reach D S top \ B top u ∧ u ∈ reach D S top ∧
    S ∩ B top u ⊆ S ∧ S ∩ B top u ∪ (reach D S top \ B top u) ⊆ S :=
  ⟨mem_sdiff.mpr ⟨reach_root base,(cut (ori.edge a.first.edge)).outside⟩,
   reach_step (reach_root base) a.first.mem a.first.edge,inter_subset_left,
   union_subset inter_subset_left (sdiff_subset.trans reach_subset)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.extendCore (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    [DecidableRel R] (ih : Smaller n D R) (tour : Tournament R U) (big : n+S.card ≤ U.card+2)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {f : W → V} (cg : CopyOn D R C f) (inside : C.image f ⊆ U)
    (deg : ∀ z ∈ reach D S top \ B top u, n ≤ (wins (flip R) U (f z)).card+1+p)
    (mark : f top ∈ A) :
    Roots D R S {top} U A := by
  subst C
  obtain ⟨ot,_,_,cs⟩ := a.core ori cut base
  have c := cut (ori.edge a.first.edge)
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ps := (span_bound tree ori cut (mem_inter.mpr ⟨a.first.mem,c.inside⟩)).trans
    (card_le_card (span_sub.trans (Subset.refl _)))
  rw [←a.eqp] at ps
  have sub := card_le_card cs
  rw [card_union_of_disjoint (show Disjoint (S ∩ B top u) (reach D S top \ B top u)
    from Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)] at sub
  have step : ∀ z ∈ S ∩ B top u ∪ (reach D S top \ B top u), ∀ x ∈ S,
      x ∉ S ∩ B top u ∪ (reach D S top \ B top u) → T.Adj z x →
      z ∈ reach D S top \ B top u ∧ x ∉ reach D S top ∧ x ∉ B top u := by
    intro z hz x hx nx adj
    have nb : x ∉ B top u := fun h => nx (mem_union_left _ (mem_inter.mpr ⟨hx,h⟩))
    refine ⟨?_,fun h => nx (mem_union_right _ (mem_sdiff.mpr ⟨h,nb⟩)),nb⟩
    rcases mem_union.mp hz with h|h
    · exact (nx ((c.cross (mem_inter.mp h).2 nb adj).2.symm ▸ mem_union_right _ ot)).elim
    exact h
  obtain ⟨l,cl,lu,eq⟩ := restore ori cut ih (by omega) tour big cg inside cs (by
    intro z hz x hx d
    by_contra nx
    obtain ⟨m,k,_⟩ := step z hz x hx nx (ori.edge d)
    exact k (reach_step (mem_sdiff.mp m).1 hx d)) (by
    intro z hz x hx nx d
    obtain ⟨m,k,nb⟩ := step z hz x hx nx (ori.edge d).symm
    have av := reach_away cut ori d (mem_sdiff.mp m).1 k
    have dis : Disjoint (B top u) (B z x) := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      apply propagate tree (P := fun r => ¬(r ∈ B top u ∧ r ∈ B z x))
        (a:=top) (fun j => c.outside j.1) _ t ⟨ht,ht'⟩
      intro i j ne adj both
      by_cases io : i ∈ B top u
      · have il : i ∉ B z x := fun e => ne ⟨io,e⟩
        exact (mem_sdiff.mp m).2 (((cut (ori.edge d).symm).cross both.2 il adj.symm).2 ▸ io)
      have e := c.cross both.1 io adj.symm
      have il : i ∉ B z x := e.2.symm ▸ disjoint_left.mp av (reach_root base)
      exact nb (((cut (ori.edge d).symm).cross both.2 il adj.symm).1 ▸ both.1)
    have ds := Finset.disjoint_union_left.mpr
      ⟨dis.mono_left (show S ∩ B top u ⊆ B top u from inter_subset_right),
       av.mono_left (show reach D S top \ B top u ⊆ reach D S top from sdiff_subset)⟩
    have le := card_le_card (union_subset cs (show S ∩ B z x ⊆ S from inter_subset_left))
    rw [card_union_of_disjoint (ds.mono_right inter_subset_right),card_union_of_disjoint
      (show Disjoint (S ∩ B top u) (reach D S top \ B top u)
        from Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)] at le
    have dd := deg z m
    exact ⟨ds,_,ih.elementary (by omega)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(cut (ori.edge d).symm).inside⟩)),by omega⟩)
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq top (mem_union_right _ ot)]
  exact singleton_subset_iff.mpr mark
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem keepNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (base : top ∈ S)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (ih : Smaller n D R) (small : S.card < n)
    (en : 2*S.card ≤ A.card + 2*(neg D S top).card + 2)
    (pos : 0 < A.card) (big : S.card ≤ U.card) :
    Roots D R S (S \ neg D S top) U A := by
  classical
  let C := S \ neg D S top
  have tc : top ∈ C := mem_sdiff.mpr ⟨base,fun m => (mem_filter.mp m).2.1 rfl⟩
  have count : C.card = S.card - (neg D S top).card := card_sdiff_of_subset (filter_subset _ _)
  obtain ⟨g,cg,ga⟩ := ih C A (by omega) (tour.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ C.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx : x ∈ neg D S top := by by_contra h;exact xf (cf (mem_sdiff.mpr ⟨xs,h⟩))
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc : y ∈ C := mem_sdiff.mpr ⟨fs yf,fun h => (mem_filter.mp h).2.2.1 ⟨x,xs,xy⟩⟩
      have hy := fa (mem_image_of_mem f yc)
      have h := deg _ hy
      have size := (hf.restrict (erase_subset y F)).size
      rw [card_erase_of_mem yf] at size
      have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
      obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image f).card < (wins (flip R) U (f y)).card by omega)
      refine ⟨v,(mem_filter.mp hv).1,?_,fun w hw xw => uniq y (fs yf) w (fs hw) xy xw ▸ (mem_filter.mp hv).2⟩
      intro m
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      by_cases a : w=y
      · subst w;exact tour.irrefl (sub hy) (mem_filter.mp hv).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
    · obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image f).card < U.card by rw [hf.size];omega)
      exact ⟨v,hv,ne,fun y a b => (e ⟨y,a,b⟩).elim⟩
  obtain ⟨v,hv,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr x d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using xf) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun h => (src ⟨z,fs hz,h⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_⟩
    · rw [image_union,image_congr lf,image_congr lv,image_singleton]
      exact union_subset fu (singleton_subset_iff.mpr hv)
    · rwa [image_congr (fun z hz => lf z (cf hz))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.split (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    [DecidableRel R] (ih : Smaller n D R) (prior : Prior n D R S)
    (tour : Tournament R U) (sub : A ⊆ U) (big : n+S.card ≤ U.card+2)
    (many : S.card+reachQuota D S top ≤ A.card)
    (alt : ∀ L ⊆ A, (∀ z ∈ L, n ≤ (wins (flip R) U z).card+1+p) →
      (reach D S top).card + (outLeaves D (reach D S top)).card ≤ L.card+1 →
      A.card+2 ≤ L.card+(reach (flip D) S top).card +
        (outLeaves (flip D) (reach (flip D) S top)).card →
      Roots D R S {top} U A) : Roots D R S {top} U A := by
  let I := reach (flip D) S top
  let H := ready (flip R) U A S.card p
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ip : 0 < I.card := card_pos.mpr ⟨_,reach_root base⟩
  have lp : 0 < (outLeaves (flip D) I).card := terminal_pos ori.reverse tree cut base
  by_cases good : I.card + (outLeaves (flip D) I).card ≤ H.card+1
  · obtain ⟨g,hg,l,m⟩ := plantReach tree ori.reverse cut ih.reverse (by omega) base tour.reverse
      sub big (a.left.cap ori cut base prior) good (show H.Nonempty from card_pos.mp (by omega))
    exact ⟨g,hg.reverse,l,m⟩
  have le := card_le_card (show H ⊆ A from filter_subset _ _)
  have co := card_sdiff_of_subset (show H ⊆ A from filter_subset _ _)
  apply alt (A \ H) sdiff_subset
  · intro z hz
    obtain ⟨za,nh⟩ := mem_sdiff.mp hz
    have l : ¬ S.card+p ≤ (wins R U z).card+1 := fun m => nh (mem_filter.mpr ⟨za,m⟩)
    have sum := tour.degrees (sub za)
    omega
  · have eq := card_union_add_card_inter (reach D S top) I
    rw [reaches_meet tree cut ori base,card_singleton] at eq
    have un : reach D S top ∪ I ⊆ S := union_subset reach_subset reach_subset
    have diff := card_sdiff_of_subset un
    have cd : (missed D S top).card = S.card - (reach D S top ∪ I).card := by
      unfold missed
      convert diff using 1
      congr!
    have s := card_le_card un
    unfold reachQuota at many
    dsimp [I] at *
    omega
  · dsimp [I] at *
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.manyLeaves (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ih : Smaller n D R) (prior : Prior n D R S)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    (en : S.card ≤ 2*(neg D C top).card+2) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  apply a.split tree ori cut base half ih prior tour sub big many
  intro L la deg fit cnt
  obtain ⟨ot,_,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have lp := terminal_pos ori tree cut base
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have sz := card_le_card cs
  have oc : reach D S top ⊆ C := by
    rw [ec]
    intro z hz
    by_cases m : z ∈ B top u
    · exact mem_union_left _ (mem_inter.mpr ⟨reach_subset hz,m⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,m⟩)
  have cp : p ≤ S.card := by
    rw [a.eqp]
    exact (span_bound tree ori cut (mem_inter.mpr ⟨a.first.mem,(cut (ori.edge a.first.edge)).inside⟩)).trans
      (card_le_card (span_sub.trans inter_subset_left))
  have bound : C.card + (reach (flip D) S top).card ≤ S.card+1 := by
    have l := card_le_card (union_subset cs (show reach (flip D) S top ⊆ S from reach_subset))
    have eq := card_union_add_card_inter C (reach (flip D) S top)
    have h : C ∩ reach (flip D) S top ⊆ ({top} : Finset W) := by
      rw [ec]
      intro x hx
      obtain ⟨h,i⟩ := mem_inter.mp hx
      rcases mem_union.mp h with m|m
      · exact (disjoint_left.mp (a.first.avoid ori cut) i (mem_inter.mp m).2).elim
      rw [←reaches_meet tree cut ori base]
      exact mem_inter.mpr ⟨(mem_sdiff.mp m).1,i⟩
    have e := card_le_card h
    rw [card_singleton] at e
    omega
  have ll := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  obtain ⟨f,hf,fu,fl⟩ := keepNeg ori tour (la.trans sub) (oc (reach_root base))
    (fun z hz => by have := deg z hz;omega) ih (by omega) (by omega) (by omega) (by omega)
  have safe : ∀ z ∈ reach D S top, f z ∈ L := by
    intro z hz
    apply fl
    apply mem_image_of_mem
    refine mem_sdiff.mpr ⟨oc hz,fun h => ?_⟩
    obtain ⟨_,ne,no,_⟩ := mem_filter.mp h
    obtain ⟨r,hr,d⟩ := (reach_outward base).incoming z hz ne
    exact no ⟨r,oc hr,d⟩
  exact a.extendCore tree ori cut base half ih tour big ec hf fu
    (fun z hz => deg (f z) (safe z (mem_sdiff.mp hz).1)) (la (safe top (reach_root base)))
end SumnerCut
end
