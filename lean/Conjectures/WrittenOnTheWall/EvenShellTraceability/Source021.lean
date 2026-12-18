import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source020

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleAttached
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
omit [DecidableEq V] in
theorem finite_rows [DecidableRel G.Adj] (p : G.Walk a b) (u : V) :
    ((univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] u)).card =
      (contactPositions p u).card := by
  classical
  let F := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] u)
  have eq : F.image Fin.val=contactPositions p u := by
    ext i
    constructor
    · intro h
      obtain ⟨j,jF,rfl⟩ := mem_image.mp h
      exact (mem_contactPositions _ _ _).mpr ⟨j.isLt,by simpa only [get_at] using (mem_filter.mp jF).2⟩
    · intro h
      obtain ⟨valid,ed⟩ := (mem_contactPositions _ _ _).mp h
      exact mem_image.mpr ⟨⟨i,valid⟩,mem_filter.mpr ⟨mem_univ _,by change G.Adj p.support[i] u; rwa [get_at]⟩,rfl⟩
  rw [←eq,card_image_of_injective _ Fin.val_injective]
variable [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=6) : False := by
  classical
  obtain ⟨w,wp,wc,_,low,high,ext,tw,positive,rich,pl,nl,wd,quota⟩ :=
    Graph189FiveCycleSixData.data hcG cap degree conn minimum p hp mx C hc five off size
  let W := C.support.toFinset
  let S := G.neighborFinset w∩W
  by_cases empty : S=∅
  · exact Graph189FiveCycleIsolated.excluded hcG cap degree conn minimum p hp mx C hc five off size
      wp wc wd low (ext.trans empty) quota
  obtain ⟨u,us⟩ := nonempty_iff_ne_empty.mpr empty
  have wu := (G.mem_neighborFinset _ _).mp (mem_inter.mp us).1
  have uc := List.mem_toFinset.mp (mem_inter.mp us).2
  have half := half_degree_outside_longest p hp mx wp (off u uc) wu quota (high u uc)
  have two : S.card=2 := by
    change G.neighborFinset w\p.support.toFinset=S at ext
    rw [ext] at tw half
    omega
  have dw : G.degree w=4 := by omega
  have point (v : V) : G.distEven v≤7 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  have n := Graph189QuadraticOrder.rooted hcG w 6 point
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  have order : Fintype.card V=23 := by omega
  have len : p.support.length=17 := by omega
  let D := W\G.neighborFinset w
  have sub : D⊆W := sdiff_subset
  have many : 3 ≤ D.card := by
    have n := card_sdiff_add_card_inter W (G.neighborFinset w)
    rw [inter_comm] at n
    change D.card+S.card=W.card at n
    have five' : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
    omega
  have rows (v : V) (vd : v∈D) : 2≤((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] v)).card := by
    rw [finite_rows]
    exact rich v (List.mem_toFinset.mp (sub vd)) (fun h => (mem_sdiff.mp vd).2 ((G.mem_neighborFinset _ _).mpr h))
  obtain ⟨M,count,all,cover⟩ := Graph189FiveCycleContacts.pair p W D sub many rows (by
    intro M three f edges
    have n := Graph189FiveCycleContacts.triple p hp mx C hc five off M three f edges
    omega)
  obtain ⟨_,d,e,de,noD,noE⟩ := Graph189FiveCycleRing.outside_neighbors hcG cap degree conn p hp mx C hc five off wp wc
  have dd : d∈D := mem_sdiff.mpr ⟨List.mem_toFinset.mpr (C.fst_mem_support_of_mem_edges de),
    fun h => noD ((G.mem_neighborFinset _ _).mp h)⟩
  have ed : e∈D := mem_sdiff.mpr ⟨List.mem_toFinset.mpr (C.snd_mem_support_of_mem_edges de),
    fun h => noE ((G.mem_neighborFinset _ _).mp h)⟩
  have extreme (i : Fin p.support.length) (im : i∈M) : i.val=5 ∨ i.val=11 := by
    obtain ⟨j,jm,ji⟩ := exists_mem_ne (show 1 < M.card by omega) i
    have vi := (all d dd i).mpr im
    have vj := (all e ed j).mpr jm
    have m := Graph189FiveCycleSixData.two_marks p hp mx C hc off de
      ((mem_contactPositions _ _ _).mpr ⟨i.isLt,by simpa only [get_at] using vi⟩)
      ((mem_contactPositions _ _ _).mpr ⟨j.isLt,by simpa only [get_at] using vj⟩)
      (fun eq => ji (Fin.ext eq.symm))
    omega
  obtain ⟨v,vs,vu⟩ := exists_mem_ne (show 1 < S.card by omega) u
  have wv := (G.mem_neighborFinset _ _).mp (mem_inter.mp vs).1
  have vc := List.mem_toFinset.mp (mem_inter.mp vs).2
  have parts := card_sdiff_add_card_inter (G.neighborFinset w) p.support.toFinset
  rw [ext,G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp] at parts
  change S.card+(contactPositions p w).card=G.degree w at parts
  obtain ⟨i,im⟩ := card_pos.mp (show 0<(contactPositions p w).card by omega)
  obtain ⟨j,jm⟩ := card_pos.mp (show 0<(contactPositions p u).card by have := positive u uc; omega)
  obtain ⟨ii,ci⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨jj,cj⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,ii⟩
  let J : Fin p.support.length := ⟨j,jj⟩
  have cI : G.Adj p.support[I.val] w := by simpa only [I,get_at] using ci
  have cJ : G.Adj p.support[J.val] u := by simpa only [J,get_at] using cj
  have ex := extreme J (cover u (List.mem_toFinset.mpr uc) J cJ)
  change j=5 ∨ j=11 at ex
  obtain ⟨_,start,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  have extra {x y : V} (wx : G.Adj w x) {q : G.Walk x y} (hq : q.IsPath) (inc : ∀ v∈q.support,v∈C.support.toFinset) :
      (q.cons wx).IsPath ∧ List.Disjoint (q.cons wx).support p.support := by
    exact ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hq,fun h => wc (List.mem_toFinset.mp (inc _ h))⟩,
      List.disjoint_left.mpr (fun t h => (List.mem_cons.mp h).elim (fun e => e ▸ wp)
        (fun hq => off t (List.mem_toFinset.mp (inc t hq))))⟩
  obtain ⟨_,l,lp,long,inside⟩ := start u (List.mem_toFinset.mpr uc)
  obtain ⟨path,away⟩ := extra wu lp inside
  have first := prefix_of_detour p hp mx I (l.cons wu).reverse path.reverse
    (by rw [Walk.support_reverse]; exact List.disjoint_left.mpr fun t ht => List.disjoint_left.mp away (List.mem_reverse.mp ht)) cI.symm
  have last := suffix_of_detour p hp mx I (l.cons wu) path away cI
  rw [Walk.support_reverse,List.length_reverse,Walk.support_cons,List.length_cons] at first
  rw [Walk.support_cons,List.length_cons] at last
  change l.support.length+1≤ i at first
  change i+1+(l.support.length+1) ≤ p.support.length at last
  obtain ⟨q,hq,ql,inc⟩ := join v (List.mem_toFinset.mpr vc) u (List.mem_toFinset.mpr uc) vu
  obtain ⟨simple,dis⟩ := extra wv hq inc
  by_cases forward : i < j
  · have m := interval_of_detour p hp mx I J (show I < J from forward) (q.cons wv) simple dis cI cJ.symm
    rw [Walk.support_cons,List.length_cons] at m
    change i+1+(q.support.length+1) ≤ j at m
    omega
  · have back : j < i := by omega
    have m := interval_of_detour p hp mx J I (show J < I from back) (q.cons wv).reverse simple.reverse
      (by rw [Walk.support_reverse]; exact List.disjoint_left.mpr fun t ht => List.disjoint_left.mp dis (List.mem_reverse.mp ht)) cJ cI.symm
    rw [Walk.support_reverse,List.length_reverse,Walk.support_cons,List.length_cons] at m
    change j+1+(q.support.length+1)≤ i at m
    omega
end Graph189FiveCycleAttached
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FiveCycleLinks
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem same_anchor {a b r : V} (p : G.Walk a b) (C : G.Walk r r) (hc : C.IsCycle)
    (five : C.length=5) (off : ∀v∈C.support,v∉p.support)
    (bound : ∀ {v}, ∀ T : G.Walk v v, T.IsCycle → (∀ w∈T.support,w∉p.support) → T.length≤5)
    (F : Finset V) (away : ∀ v∈F, v∉p.support ∧ v∉C.support)
    {x y : F} (xy : x≠y) (reach : (G.induce (F : Set V)).Reachable x y)
    {u v : V} (uc : u∈C.support) (vc : v∈C.support) (ux : G.Adj u x.val) (yv : G.Adj y.val v) : u=v := by
  classical
  by_contra different
  obtain ⟨s,hs⟩ := reach.exists_isPath
  let emb := (Embedding.induce (G:=G) (F : Set V)).toHom
  let q : G.Walk x.val y.val := s.map emb
  have qp : q.IsPath := hs.map Subtype.val_injective
  have inF {z : V} (h : z∈q.support) : z∈F := by
    rw [show q.support=s.support.map emb from Walk.support_map _ _] at h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.property
  have absent (z : V) (zc : z∈C.support) : z∉q.support := fun h => (away z (inF h)).2 zc
  let l := Walk.cons ux (q.concat yv)
  have lp : l.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨qp.concat (absent v vc) yv,by
    rw [Walk.support_concat,List.mem_append]
    exact not_or.mpr ⟨absent u uc,by simpa using different⟩⟩
  obtain ⟨_,_,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  obtain ⟨h,hp,len,inside⟩ := join v (List.mem_toFinset.mpr vc) u (List.mem_toFinset.mpr uc) (Ne.symm different)
  have beg : v∉h.support.tail := by
    have nd := hp.support_nodup
    rw [←h.cons_tail_support] at nd
    exact (List.nodup_cons.mp nd).1
  have dis : l.support.tail.Disjoint h.support.tail := by
    rw [show l.support.tail=(q.concat yv).support by rfl,Walk.support_concat,List.disjoint_left]
    intro z hz ht
    rcases List.mem_append.mp hz with on|last
    · exact (away z (inF on)).2 (List.mem_toFinset.mp (inside z (List.mem_of_mem_tail ht)))
    · have e := List.mem_singleton.mp last
      exact beg (e ▸ ht)
  have enough : 1 ≤ q.length := by
    have n := s.not_nil_of_ne xy
    have h := Walk.not_nil_iff_lt_length.mp n
    change 1≤(s.map emb).length
    rw [Walk.length_map]
    omega
  have hlen := h.length_support
  have cycle := lp.isCycle_append hp dis (Or.inr (by omega))
  have low := bound (l.append h) cycle (by
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with head|tail
    · change z∈(Walk.cons ux (q.concat yv)).support at head
      simp only [Walk.support_cons,Walk.support_concat,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with e|mid|e
      · exact e ▸ off u uc
      · exact (away z (inF mid)).1
      · exact e ▸ off v vc
    · exact off z (List.mem_toFinset.mp (inside z tail)))
  simp only [l,Walk.length_append,Walk.length_cons,Walk.length_concat] at low
  omega
theorem component_three (W F : Finset V)
    (two : ∀ v∈F, (G.neighborFinset v∩W).card≤2)
    (min : ∀ v∈F, ∀ w∈F, G.Adj v w → 2≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card)
    (unique : ∀ (x y : F), x≠y → (G.induce (F : Set V)).Reachable x y →
      ∀ u∈W, ∀ v∈W, G.Adj u x.val → G.Adj y.val v → u=v)
    (x : F) (many : 3≤(G.neighborFinset x.val∩W).card+(G.neighborFinset x.val∩F).card) :
    3≤(F.filter (fun v => ∃ h : v∈F, (G.induce (F : Set V)).Reachable x ⟨v,h⟩)).card := by
  classical
  let J := G.induce (F : Set V)
  let T := F.filter (fun v => ∃ h : v∈F, J.Reachable x ⟨v,h⟩)
  by_contra! small
  change T.card<3 at small
  have neighbors {v : F} (tv : J.Reachable x v) : (G.neighborFinset v.val∩F)⊆T.erase v.val := by
    intro u hu
    obtain ⟨vu,uf⟩ := mem_inter.mp hu
    have e := (G.mem_neighborFinset _ _).mp vu
    have step : J.Adj v (⟨u,uf⟩ : F) := e
    exact mem_erase.mpr ⟨e.ne.symm,mem_filter.mpr ⟨uf,uf,tv.trans step.reachable⟩⟩
  have upper {v : F} (tv : J.Reachable x v) : (G.neighborFinset v.val∩F).card≤1 := by
    have h := card_le_card (neighbors tv)
    rw [card_erase_of_mem (mem_filter.mpr ⟨v.property,v.property,tv⟩ : v.val∈T)] at h
    change (G.neighborFinset v.val∩F).card ≤ T.card-1 at h
    omega
  have a := upper (v:=x) Reachable.rfl
  have ap := two x.val x.property
  obtain ⟨y,yn⟩ := card_pos.mp (show 0<(G.neighborFinset x.val∩F).card by omega)
  obtain ⟨xy,yF⟩ := mem_inter.mp yn
  let Y : F := ⟨y,yF⟩
  have step : J.Adj x Y := (G.mem_neighborFinset _ _).mp xy
  have smallY := upper step.reachable
  change (G.neighborFinset y∩F).card≤1 at smallY
  have needY := min y yF x.val x.property step.symm
  obtain ⟨v,vn⟩ := card_pos.mp (show 0<(G.neighborFinset y∩W).card by omega)
  obtain ⟨u,un,uv⟩ := exists_mem_ne (show 1<(G.neighborFinset x.val∩W).card by omega) v
  exact uv (unique x Y step.ne step.reachable u (mem_inter.mp un).2 v (mem_inter.mp vn).2
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp un).1).symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp vn).1))
end Graph189FiveCycleLinks
end

section
open Finset SimpleGraph
namespace Graph189FiveCycleComponent
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem layout (W F : Finset V) (small : F.card≤4)
    (two : ∀v∈F,(G.neighborFinset v∩W).card≤2)
    (min : ∀ v∈F, ∀ w∈F, G.Adj v w → 2≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card)
    (strong : ∀ v∈F, (∃ u∈W,G.Adj u v) → 3≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card)
    (unique : ∀ (x y : F), x≠y → (G.induce (F : Set V)).Reachable x y →
      ∀ u∈W, ∀ v∈W, G.Adj u x.val → G.Adj y.val v → u=v) :
    let A := W.filter (fun u => ∃ x∈F, G.Adj u x)
    A.card≤2 ∧ ∀ a∈A, ∃ x∈F, ∃ y∈F, G.Adj a x ∧ G.Adj x y := by
  classical
  let J := G.induce (F : Set V)
  let T (x : F) := F.filter (fun v => ∃ h : v∈F, J.Reachable x ⟨v,h⟩)
  let A := W.filter (fun u => ∃ x∈F, G.Adj u x)
  have linked {x y : F} (xt : ∃ u∈W, G.Adj u x.val) (yt : ∃ u∈W, G.Adj u y.val) : J.Reachable x y := by
    have sx := Graph189FiveCycleLinks.component_three W F two min unique x (strong _ x.property xt)
    have sy := Graph189FiveCycleLinks.component_three W F two min unique y (strong _ y.property yt)
    change 3≤(T x).card at sx
    change 3≤(T y).card at sy
    by_contra no
    have d : Disjoint (T x) (T y) := disjoint_left.mpr (by
      intro v vx vy
      obtain ⟨h,xv⟩ := (mem_filter.mp vx).2
      obtain ⟨_,yv⟩ := (mem_filter.mp vy).2
      exact no (xv.trans yv.symm))
    have bound := card_le_card (show T x∪T y⊆F from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint d] at bound
    omega
  have card : A.card≤2 := by
    rcases A.eq_empty_or_nonempty with emp|⟨a,ha⟩
    · simp [emp]
    obtain ⟨aw,x,xf,ax⟩ := mem_filter.mp ha
    let X : F := ⟨x,xf⟩
    by_cases other : ∃ y∈F, y≠x ∧ ∃ b∈W,G.Adj b y
    · obtain ⟨y,yf,yx,b,bw,yb⟩ := other
      let Y : F := ⟨y,yf⟩
      have ne : X≠Y := fun h => yx (congrArg Subtype.val h).symm
      have link := linked (x:=X) (y:=Y) ⟨a,aw,ax⟩ ⟨b,bw,yb⟩
      have same : a=b := unique X Y ne link a aw b bw ax yb.symm
      have singleton : A⊆{a} := by
        intro c cm
        obtain ⟨cw,z,zf,cz⟩ := mem_filter.mp cm
        let Z : F := ⟨z,zf⟩
        apply mem_singleton.mpr
        by_cases zx : z=x
        · subst z
          exact (unique X Y ne link _ cw b bw cz yb.symm).trans same.symm
        have zn : Z≠X := fun e => zx (congrArg Subtype.val e)
        exact unique Z X zn (linked ⟨c,cw,cz⟩ ⟨a,aw,ax⟩) c cw a aw cz ax.symm
      have n := card_le_card singleton
      rw [card_singleton] at n
      omega
    · have inc : A⊆G.neighborFinset x∩W := by
        intro c cm
        obtain ⟨cw,y,yf,cy⟩ := mem_filter.mp cm
        have same : y=x := by
          by_contra ne
          exact other ⟨y,yf,ne,c,cw,cy⟩
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (same ▸ cy.symm),cw⟩
      exact (card_le_card inc).trans (two x xf)
  refine ⟨card,?_⟩
  intro a am
  obtain ⟨aw,x,xf,ax⟩ := mem_filter.mp am
  have n := strong x xf ⟨a,aw,ax⟩
  have l := two x xf
  obtain ⟨y,yn⟩ := card_pos.mp (show 0<(G.neighborFinset x∩F).card by omega)
  exact ⟨x,xf,y,(mem_inter.mp yn).2,ax,(G.mem_neighborFinset _ _).mp (mem_inter.mp yn).1⟩
end Graph189FiveCycleComponent
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleTails
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b r : V}
theorem order (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    {c x y u v : V} (cc : c∈C.support) (uc : u∈C.support) (vc : v∈C.support)
    (un : u≠c) (vn : v≠c) (uv : u≠v) (cx : G.Adj c x) (xy : G.Adj x y)
    (xp : x∉p.support) (yp : y∉p.support) (xc : x∉C.support) (yc : y∉C.support)
    (rowU : 2≤(contactPositions p u).card) (rowV : 2≤(contactPositions p v).card) :
    18 ≤ p.support.length := by
  classical
  obtain ⟨_,_,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  have tail {z : V} (zc : z∈C.support) (ne : z≠c) : ExteriorRoute p z y 6 := by
    obtain ⟨q,hq,len,inc⟩ := join _ (List.mem_toFinset.mpr zc) _ (List.mem_toFinset.mpr cc) ne
    have noX : x∉q.support := fun h => xc (List.mem_toFinset.mp (inc _ h))
    have noY : y∉(q.concat cx).support := by
      rw [Walk.support_concat,List.mem_append]
      exact not_or.mpr ⟨fun h => yc (List.mem_toFinset.mp (inc _ h)),by simpa using xy.ne.symm⟩
    refine ⟨(q.concat cx).concat xy,(hq.concat noX cx).concat noY xy,?_,?_⟩
    · apply List.disjoint_left.mpr
      intro w hw
      simp only [Walk.support_concat,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with (h|e)|e
      · exact off _ (List.mem_toFinset.mp (inc _ h))
      · exact e ▸ xp
      · exact e ▸ yp
    · simp only [Walk.support_concat,List.length_append,List.length_cons,List.length_nil]
      omega
  have middle {s t : V} (sc : s∈C.support) (tc : t∈C.support) (ne : s≠t) : ExteriorRoute p s t 4 := by
    obtain ⟨q,hq,len,inc⟩ := join _ (List.mem_toFinset.mpr sc) _ (List.mem_toFinset.mpr tc) ne
    exact ⟨q,hq,List.disjoint_left.mpr (fun z hz => off z (List.mem_toFinset.mp (inc z hz))),by omega⟩
  obtain ⟨i,im⟩ := card_pos.mp (show 0<(contactPositions p u).card by omega)
  obtain ⟨j,jm,ji⟩ := exists_mem_ne (show 1<(contactPositions p v).card by omega) i
  obtain ⟨ir,ie⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨jr,je⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,ir⟩
  let J : Fin p.support.length := ⟨j,jr⟩
  have ix : G.Adj p.support[I.val] u := by simpa only [I,get_at] using ie
  have jx : G.Adj p.support[J.val] v := by simpa only [J,get_at] using je
  have apply_three {s t : V} {i j : Fin p.support.length} (before : i < j) (si : G.Adj p.support[i.val] s)
      (tj : G.Adj p.support[j.val] t) (l : ExteriorRoute p s y 6) (r : ExteriorRoute p t y 6)
      (m : ExteriorRoute p s t 4) : 18 ≤ p.support.length := by
    obtain ⟨q,hq,dq,n⟩ := l
    have h := prefix_of_detour p hp mx i q.reverse hq.reverse
      (by rw [Walk.support_reverse]; exact List.disjoint_reverse_left.mpr dq) si.symm
    rw [Walk.support_reverse,List.length_reverse] at h
    obtain ⟨q,hq,dq,n'⟩ := r
    have h' := suffix_of_detour p hp mx j q hq dq tj
    obtain ⟨q,hq,dq,n''⟩ := m
    have h'' := interval_of_detour p hp mx i j before q hq dq si tj.symm
    omega
  rcases lt_or_gt_of_ne (show I≠J from fun e => ji (congrArg Fin.val e).symm) with ij|ji
  · exact apply_three ij ix jx (tail uc un) (tail vc vn) (middle uc vc uv)
  · exact apply_three ji jx ix (tail vc vn) (tail uc un) (middle vc uc uv.symm)
end Graph189FiveCycleTails
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleLarge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : 7 ≤ p.support.toFinsetᶜ.card) : False := by
  classical
  let W := C.support.toFinset
  let E := p.support.toFinsetᶜ
  let F := E\W
  have wc : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
  have inc : W⊆E := fun v hv => mem_compl.mpr fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have fsize := card_sdiff_add_card_eq_card inc
  change F.card+W.card=E.card at fsize
  change 7 ≤ E.card at size
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have path := Graph189TwoExteriorLinks.path_of_cycle p hp mx conn C hc off
  have point (v : V) : G.distEven v≤7 := by
    have bound := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hcG z 6 point
  rw [sz,degree] at quad
  have order : Fintype.card V≤25 := by omega
  have outside {v : V} (vf : v∈F) : v∉p.support ∧ v∉C.support :=
    ⟨fun h => (mem_compl.mp (mem_sdiff.mp vf).1) (List.mem_toFinset.mpr h),
      fun h => (mem_sdiff.mp vf).2 (List.mem_toFinset.mpr h)⟩
  have parts (v : V) : (G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card=
      (G.neighborFinset v\p.support.toFinset).card := by
    rw [←card_union_of_disjoint (show Disjoint (G.neighborFinset v∩W) (G.neighborFinset v∩F) from
      disjoint_left.mpr (fun w hw hf => (mem_sdiff.mp (mem_inter.mp hf).2).2 (mem_inter.mp hw).2))]
    congr 1
    ext w
    simp only [F,mem_union,mem_inter,mem_sdiff]
    constructor
    · rintro (⟨ng,hW⟩|⟨ng,hE,hW⟩)
      · exact ⟨ng,mem_compl.mp (inc hW)⟩
      · exact ⟨ng,mem_compl.mp hE⟩
    · rintro ⟨ng,np⟩
      by_cases hW : w∈W
      · exact Or.inl ⟨ng,hW⟩
      · exact Or.inr ⟨ng,mem_compl.mpr np,hW⟩
  have quota (v : V) : (univ.filter (fun u => G.dist v u=2)).card≤6 := by
    let D := univ.filter (fun u => G.dist v u=2)
    have inc : insert v D⊆univ.filter (fun u => Even (G.dist v u)) := by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp hu).2]⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [D])] at n
    change D.card+1 ≤ G.distEven v at n
    exact Nat.le_of_succ_le_succ (n.trans (point v))
  have unique {u v : V} (lu : G.degree u<6) (lv : G.degree v<6) : u=v := by
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    omega
  have half {v u : V} (out : v∉p.support) (offU : u∉p.support) (edge : G.Adj v u) :
      G.degree v≤2*(G.neighborFinset v\p.support.toFinset).card := by
    by_cases hi : 6 ≤ G.degree v
    · exact (high_exterior_half p hp mx out (quota v) hi minimum (fun _ _ => unique)).2
    have high : 6 ≤ G.degree u := by by_contra! lo; exact edge.ne (unique (Nat.lt_of_not_ge hi) lo)
    exact half_degree_outside_longest p hp mx out offU edge (quota v) high
  have two (v : V) (vf : v∈F) : (G.neighborFinset v∩W).card≤2 :=
    (Graph189FiveCycleRing.outside_neighbors hcG cap degree conn p hp mx C hc five off (outside vf).1 (outside vf).2).1
  have minF (v : V) (vf : v∈F) (u : V) (uf : u∈F) (vu : G.Adj v u) :
      2≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card := by
    rw [parts]
    have h := half (outside vf).1 (outside uf).1 vu
    have := minimum v
    omega
  have anchors (x y : F) (ne : x≠y) (reach : (G.induce (F : Set V)).Reachable x y)
      (u : V) (uw : u∈W) (v : V) (vw : v∈W) (ux : G.Adj u x.val) (yv : G.Adj y.val v) : u=v :=
    Graph189FiveCycleLinks.same_anchor p C hc five off (fun T hT away =>
      Graph189SixCycleExtra.five_bound hcG cap degree conn p hp mx T hT away) F (fun _ h => outside h)
      ne reach (List.mem_toFinset.mp uw) (List.mem_toFinset.mp vw) ux yv
  obtain ⟨u,uf,v,vf,uv⟩ := one_lt_card.mp (show 1 < F.card by omega)
  obtain ⟨w,wf,high⟩ : ∃w∈F, 6 ≤ G.degree w := by
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v uv
    rcases pair with h|h
    · exact ⟨u,uf,by omega⟩
    · exact ⟨v,vf,by omega⟩
  have three := Graph189FiveCycleLinks.component_three W F two minF anchors ⟨w,wf⟩ (by
    change 3≤(G.neighborFinset w∩W).card+(G.neighborFinset w∩F).card
    rw [parts]
    have h := (high_exterior_half p hp mx (outside wf).1 (quota _) high minimum (fun _ _ => unique)).2
    omega)
  have nF : 3 ≤ F.card := three.trans (card_le_card (filter_subset _ _))
  have min5 (v : V) : 5 ≤ G.degree v := by have q := Graph189QuadraticOrder.rooted hcG v 6 point; omega
  have strong (v : V) (vf : v∈F) (touch : ∃ u∈W,G.Adj u v) :
      3≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card := by
    obtain ⟨u,uw,uv⟩ := touch
    rw [parts]
    have h := half (outside vf).1 (off u (List.mem_toFinset.mp uw)) uv.symm
    have := min5 v
    omega
  let A := W.filter (fun c => ∃ v∈F,G.Adj c v)
  obtain ⟨few,tails⟩ := Graph189FiveCycleComponent.layout W F (by omega) two minF strong anchors
  change A.card≤2 at few
  change ∀ c∈A, ∃ x∈F, ∃ y∈F, G.Adj c x ∧ G.Adj x y at tails
  rcases A.eq_empty_or_nonempty with empty|⟨c,cA⟩
  · have close (u : V) (uw : u∈W) (v : V) (uv : G.Adj u v) (vw : v∉W) : v∈p.support := by
      by_contra missing
      have vf : v∈F := mem_sdiff.mpr ⟨mem_compl.mpr (fun h => missing (List.mem_toFinset.mp h)),vw⟩
      have hit : u∈A := mem_filter.mpr ⟨uw,v,vf,uv⟩
      rw [empty] at hit
      exact notMem_empty _ hit
    obtain ⟨_,_,_,_,_,small⟩ := Graph189FiveExteriorData.window p W close hcG degree point wc (by
      intro M n f edges
      have large := Graph189FiveCycleContacts.triple p hp mx C hc five off M n f edges
      omega)
    omega
  let D := (W\A).filter (fun v => 6 ≤ G.degree v)
  have rich : 2 ≤ D.card := by
    have h1 := card_sdiff_add_card_eq_card (show A⊆W from filter_subset _ _)
    have h2 := card_sdiff_add_card_eq_card (show D⊆W\A from filter_subset _ _)
    have one : ((W\A)\D).card≤1 := by
      apply card_le_one.mpr
      intro u hu v hv
      apply unique
      · by_contra! high
        exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩)
      · by_contra! high
        exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩)
    omega
  have row (v : V) (vd : v∈D) : 2≤(contactPositions p v).card := by
    obtain ⟨va,hi⟩ := mem_filter.mp vd
    obtain ⟨vw,vA⟩ := mem_sdiff.mp va
    have none : G.neighborFinset v∩F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact vA (mem_filter.mpr ⟨vw,u,(mem_inter.mp hu).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1⟩)
    have h := parts v
    rw [none,card_empty,add_zero] at h
    have ub := card_le_card (show G.neighborFinset v∩W⊆W.erase v from fun u hu => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).ne.symm,(mem_inter.mp hu).2⟩)
    rw [card_erase_of_mem vw,wc] at ub
    have eq := card_sdiff_add_card_inter (G.neighborFinset v) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp] at eq
    omega
  obtain ⟨d,dD,e,eD,de⟩ := one_lt_card.mp rich
  obtain ⟨x,xf,y,yf,cx,xy⟩ := tails c cA
  have Dloc {v} (vd : v∈D) : v∈C.support ∧ v≠c := by
    obtain ⟨vw,va⟩ := mem_sdiff.mp (mem_filter.mp vd).1
    exact ⟨List.mem_toFinset.mp vw,fun zl => va (zl ▸ cA)⟩
  have long := Graph189FiveCycleTails.order p hp mx C hc five off (List.mem_toFinset.mp (mem_filter.mp cA).1)
    (Dloc dD).1 (Dloc eD).1 (Dloc dD).2 (Dloc eD).2 de cx xy
    (outside xf).1 (outside yf).1 (outside xf).2 (outside yf).2 (row d dD) (row e eD)
  omega
end Graph189FiveCycleLarge
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SixAllConnected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exterior_four (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support) : C.length≤4 := by
  classical
  have lim := Graph189SixCycleExtra.five_bound hcG cap degree conn p hp mx C hc off
  by_contra! more
  have five : C.length=5 := by omega
  have point (v : V) : G.distEven v≤7 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  let E := p.support.toFinsetᶜ
  have inc : C.support.toFinset⊆E := fun v hv => mem_compl.mpr fun h =>
    off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have lower := card_le_card inc
  have wc := Graph189SixCycleExtra.cycle_card C hc
  by_cases large : 7 ≤ E.card
  · exact Graph189FiveCycleLarge.excluded hcG cap degree conn minimum p hp mx C hc five off large
  by_cases six : E.card=6
  · exact Graph189FiveCycleAttached.excluded hcG cap degree conn minimum p hp mx C hc five off six
  exact Graph189FiveCycleSpanning.excluded hcG degree point minimum p hp mx C hc five off (by change E.card=5; omega)
theorem traceable (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v) :
    Traceable G := by
  classical
  have point (v : V) : G.distEven v≤7 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hcG z 6 point
  rw [sz,degree] at quad
  have order : Fintype.card V≤25 := by omega
  obtain ⟨a,b,p,hp,mx⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let T := univ.filter (fun w => G.dist v w=2)
    have inc : insert v T⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [T])] at n
    change T.card+1 ≤ G.distEven v at n
    exact Nat.le_of_succ_le_succ (n.trans (point v))
  let E := p.support.toFinsetᶜ
  have low (v : V) (hv : v∈E) : G.degree v<6 := by
    by_contra! high
    exact Graph189SixWideRotation.no_high_of_cycle_cap p hp mx
      (fun C hc off => exterior_four hcG cap degree conn minimum p hp mx C hc off)
      order degree minimum quota (by simpa [E] using hv) high
  have few : E.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    have l := low u hu
    have r := low v hv
    omega
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  exact Graph189SixThreeConnected.traceable_of_four hcG cap degree minimum p hp (by omega)
theorem large (hc : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (order : 20 ≤ Fintype.card V) :
    Traceable G := by
  classical
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases survives : ∀ z : V,(G.induce {v : V | v≠z}).Connected
  swap
  · push Not at survives
    exact Graph189CutH1.cut_vertex_case G hc point (by omega) survives
  have conn := Graph189ParentConnectivity.two_of_deletions hc (by omega) survives
  have minimum (v : V) : 3 ≤ G.degree v := by
    by_contra! small
    have lower := Graph189CutSides.connectivity_le_degree (G:=G) v
    have two : G.degree v=2 := by omega
    have n := Graph189LayerCutoff.order_of_small_degree G hc v 6 (fun u => by have := point u; omega) (by omega)
    rw [two] at n
    omega
  exact traceable hc cap degree conn minimum
end Graph189SixAllConnected
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ProtectedTripleFloor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem order (p : G.Walk x y) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (E : Finset V) (outside : ∀ v∈E, v∉p.support) (three : 3 ≤ E.card)
    (routes : ∀ u v : E, u≠v → ∃ q : (G.induce (E : Set V)).Walk u v, q.IsHamiltonian)
    (rows : ∀ u∈E, 3≤((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] u)).card) : 4*E.card+4 ≤ Fintype.card V := by
  classical
  obtain ⟨M,count,f,touching⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p E 3 three rows
  let A := M.orderEmbOfFin count
  let T := fun i : Fin 3 => f (M.orderIsoOfFin count i)
  have inj : Function.Injective T := f.injective.comp (M.orderIsoOfFin count).injective
  have touch (i : Fin 3) : G.Adj p.support[(A i).val] (T i).val := touching (M.orderIsoOfFin count i)
  have path (i j : Fin 3) (ne : i≠j) : ExteriorRoute p (T i).val (T j).val E.card := by
    obtain ⟨q,hq⟩ := routes _ _ (inj.ne ne)
    exact route_of_induced_hamilton p E outside hq
  have pre (safe : (A 0).val ≤ t.val) : E.card≤(A 0).val := by
    obtain ⟨q,hq,dis,len⟩ := path 1 0 (by decide)
    exact len.trans (protected_prefix_of_detour p hp t mx _ safe q hq dis (touch 0).symm)
  have post (safe : t.val≤(A 2).val) : (A 2).val+1+E.card ≤ p.support.length := by
    obtain ⟨q,hq,dis,len⟩ := path 2 0 (by decide)
    have bound := protected_suffix_of_detour p hp t mx _ safe q hq dis (touch 2)
    omega
  have inner (i j : Fin 3) (ij : i < j) (safe : (A j).val ≤ t.val ∨ t.val≤(A i).val) :
      (A i).val+1+E.card≤(A j).val := by
    obtain ⟨q,hq,dis,len⟩ := path i j ij.ne
    have bound := protected_interval_of_detour p hp t mx _ _ (A.strictMono ij) safe q hq dis (touch i) (touch j).symm
    omega
  have first := inner 0 1 (by decide)
  have last := inner 1 2 (by decide)
  have ab : (A 0).val < (A 1).val := A.strictMono (by decide : (0:Fin 3)<1)
  have bc : (A 1).val < (A 2).val := A.strictMono (by decide : (1:Fin 3)<2)
  have tail := (A 2).isLt
  have tpos := t.isLt
  have total := card_outside_add_path p hp E outside
  omega
end Graph189ProtectedTripleFloor
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SixExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem data {u v : V} (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (six : G.secondSmallestDegree=6) (order : Fintype.card V≤19)
    (cap : EvenBoundRight G)
    (high : ∀ {w : V}, w∉p.support → G.secondSmallestDegree ≤ G.degree w)
    (present : (p.support.toFinsetᶜ : Finset V).Nonempty)
    (small : (p.support.toFinsetᶜ : Finset V).card≤5) :
    let E := (p.support.toFinsetᶜ : Finset V)
    E.card=5 ∧ (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
      ∃ M : Finset (Fin p.support.length), M.card=2 ∧
        ∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  change E.card≤5 at small
  have out (w : V) (hw : w∈E) : w∉p.support := by simpa [E] using hw
  have deg (w : E) : 3 ≤ H.degree w := by
    have d := Graph189AllHighExterior.minimum p hp t mx (by omega) high cap w
    rw [six] at d
    exact d
  obtain ⟨x,hx⟩ := present
  let X : E := ⟨x,hx⟩
  have four : 4 ≤ E.card := by
    have h := H.degree_lt_card_verts X
    change H.degree X < Fintype.card E at h
    rw [Fintype.card_coe] at h
    have := deg X
    omega
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _ (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro i j _ _
    have := deg i
    have := deg j
    change Fintype.card E+1 ≤ H.degree i+H.degree j
    rw [Fintype.card_coe]
    omega
  have rows (w : V) (hw : w∈E) := Graph189DenseExteriorOrder.neighbors_on_path p E
    (fun _ _ x _ nx => by simpa [E] using nx) hw
  have five : E.card=5 := by
    by_contra diff
    have bound := Graph189ProtectedTripleFloor.order p hp t mx E out (by omega) routes (by
      intro w hw
      have A := rows w hw
      have B := high (out w hw)
      omega)
    omega
  refine ⟨five,routes,uniform_contacts_of_order p hp t mx E out (by omega) routes 2 (by omega) (by omega) ?_⟩
  intro w hw
  have A := rows w hw
  have B := high (out w hw)
  omega
end Graph189SixExterior
end
