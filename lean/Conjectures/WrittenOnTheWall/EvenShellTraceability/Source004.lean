import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source003
import Mathlib.Combinatorics.Hall.Finite

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open SimpleGraph Finset
namespace Graph189RotationLinked
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def fill (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ P x ∧ P y ∧ x≠y
  symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun ⟨px,py,ne⟩ => Or.inr ⟨py,px,ne.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => G.irrefl e) (fun h => h.2.2 rfl)⟩
theorem route_clique (R : Finset V)
    (clique : ∀ u∈R, ∀ v∈R, u≠v → G.Adj u v)
    (ports : ∀ v, v∉R → 2 ≤ (G.neighborFinset v ∩ R).card)
    (x y : V) (different : x≠y) :
    ∃ q : G.Walk x y, q.IsPath ∧ R.card ≤ q.support.length := by
  classical
  have get {w : V} (out : w∉R) (avoid : V) : ∃ v∈R, G.Adj w v ∧ v≠avoid := by
    obtain ⟨v,hv,ne⟩ := exists_mem_ne (ports w out) avoid
    exact ⟨v,(mem_inter.mp hv).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1,ne⟩
  have ends : ∃ u∈R, ∃ v∈R, u≠v ∧ (x=u ∨ x∉R ∧ G.Adj x u) ∧ (y=v ∨ y∉R ∧ G.Adj y v) := by
    by_cases hx : x∈R
    · by_cases hy : y∈R
      · exact ⟨x,hx,y,hy,different,Or.inl rfl,Or.inl rfl⟩
      obtain ⟨v,hv,edge,ne⟩ := get hy x
      exact ⟨x,hx,v,hv,ne.symm,Or.inl rfl,Or.inr ⟨hy,edge⟩⟩
    obtain ⟨u,hu,ux,uy⟩ := get hx y
    by_cases hy : y∈R
    · exact ⟨u,hu,y,hy,uy,Or.inr ⟨hx,ux⟩,Or.inl rfl⟩
    obtain ⟨v,hv,vy,ne⟩ := get hy u
    exact ⟨u,hu,v,hv,ne.symm,Or.inr ⟨hx,ux⟩,Or.inr ⟨hy,vy⟩⟩
  obtain ⟨u,hu,v,hv,ne,xu,yv⟩ := ends
  let i : R := ⟨u,hu⟩
  let j : R := ⟨v,hv⟩
  let f : (⊤ : SimpleGraph R) →g G := {
    toFun := Subtype.val
    map_rel' := fun {a b} h => clique _ a.property _ b.property (fun eq => (top_adj _ _).mp h (Subtype.ext eq)) }
  obtain ⟨q,hq⟩ := Graph189TerminalLeafClosure.complete_prescribed i j (fun eq => ne (congrArg Subtype.val eq))
  let r : G.Walk u v := q.map f
  have hpath : r.IsPath := hq.isPath.map Subtype.val_injective
  have contained (t : V) (ht : t∈r.support) : t∈R := by
    have h : t∈q.support.map f := (Walk.support_map f q) ▸ ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.property
  have size : r.support.length=R.card := by
    have mapped := congrArg List.length (Walk.support_map f q)
    rw [List.length_map,hq.length_support,Fintype.card_coe] at mapped
    exact mapped
  rcases xu with rfl|⟨xo,link⟩ <;> rcases yv with rfl|⟨yo,back⟩
  · exact ⟨r,hpath,size.ge⟩
  · refine ⟨r.concat back.symm,hpath.concat (fun h => yo (contained _ h)) back.symm,?_⟩
    simp [size]
  · refine ⟨r.cons link,hpath.cons (fun h => xo (contained _ h)),?_⟩
    simp [size]
  · let t := r.cons link
    have tp : t.IsPath := hpath.cons (fun h => xo (contained _ h))
    have fresh : y∉t.support := fun h => yo (contained _ ((List.mem_cons.mp h).resolve_left different.symm))
    refine ⟨t.concat back.symm,tp.concat fresh back.symm,?_⟩
    simp [t,size]
    omega
theorem pair_degree (B R S : Finset V) (sb : S⊆B)
    (near : ∀ r∈R, G.neighborFinset r⊆B)
    (removed : ∀ v∈B, v∉S → (G.neighborFinset v ∩ R).card ≤ 1)
    {x y : S} (xr : x.val∈R) (yr : y.val∈R) (ne : x≠y)
    (sum : B.card+1 ≤ G.degree x.val + G.degree y.val) :
    Fintype.card S+1 ≤ (G.induce (S : Set V)).degree x+(G.induce (S : Set V)).degree y := by
  classical
  let A := G.neighborFinset x.val
  let C := G.neighborFinset y.val
  have dis : Disjoint (A \ S) (C \ S) := by
    rw [Finset.disjoint_left]
    intro t hx hy
    have tx := ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1).symm
    have ty := ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1).symm
    have bound := removed t (near _ xr (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
    have many := one_lt_card.mpr (show ∃ a∈G.neighborFinset t∩R, ∃ b∈G.neighborFinset t∩R, a≠b from
      ⟨x.val,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tx,xr⟩,
       y.val,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ty,yr⟩,fun h => ne (Subtype.ext h)⟩)
    omega
  have loss := card_le_card (show (A\S) ∪ (C\S) ⊆ B\S from by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_sdiff.mpr ⟨near _ xr (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    · exact mem_sdiff.mpr ⟨near _ yr (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  rw [card_union_of_disjoint dis] at loss
  have ax := card_sdiff_add_card_inter A S
  have cy := card_sdiff_add_card_inter C S
  have rem := card_sdiff_add_card_eq_card sb
  change B.card+1 ≤ A.card+C.card at sum
  rw [Fintype.card_coe,Graph189ExteriorDegreeCycle.degree_induce_filter,Graph189ExteriorDegreeCycle.degree_induce_filter]
  have filter (T : Finset V) : T.filter (fun v => v∈(S : Set V))=T∩S := by ext v; simp
  rw [filter,filter]
  change S.card+1 ≤ (A∩S).card+(C∩S).card
  omega
theorem linked_of_window (B R : Finset V) {d : ℕ} (rows : d ≤ R.card) (rb : R⊆B)
    (small : B.card+1≤2*d) (minimum : ∀ w∈R, d ≤ G.degree w)
    (near : ∀ w∈R, G.neighborFinset w⊆B) : Graph189LinkedExterior.Linked G d := by
  classical
  let S := R ∪ B.filter (fun w => 2≤(G.neighborFinset w∩R).card)
  have rs : R⊆S := subset_union_left
  have sb : S⊆B := union_subset rb (filter_subset _ _)
  have removed (t : V) (tb : t∈B) (out : t∉S) : (G.neighborFinset t∩R).card≤1 := by
    by_contra! big
    exact out (mem_union_right _ (mem_filter.mpr ⟨tb,big⟩))
  have size : d+1 ≤ S.card := by
    by_contra! few
    have er := card_le_card rs
    have same : S=R := (eq_of_subset_of_card_le rs (by omega)).symm
    have choose (r : R) : ∃ w : ↥(B\R), G.Adj r.val w.val := by
      by_contra! all
      have inc : G.neighborFinset r.val ⊆ R.erase r.val := by
        intro t ht
        have e := (G.mem_neighborFinset _ _).mp ht
        apply mem_erase.mpr
        refine ⟨e.ne.symm,?_⟩
        by_contra missing
        exact all ⟨t,mem_sdiff.mpr ⟨near _ r.property ht,missing⟩⟩ e
      have count := card_le_card inc
      rw [G.card_neighborFinset_eq_degree,card_erase_of_mem r.property] at count
      have lo := minimum r.val r.property
      have pos := card_pos.mpr (show R.Nonempty from ⟨r.val,r.property⟩)
      omega
    choose f edge using choose
    have injective : Function.Injective f := by
      intro x y eq
      by_contra ne
      let t := (f x).val
      have xadj : G.Adj t x.val := (edge x).symm
      have yadj : G.Adj t y.val := by
        change G.Adj (f x).val y.val
        rw [eq]
        exact (edge y).symm
      have enough : 1 < (G.neighborFinset t∩R).card := one_lt_card.mpr
        ⟨x.val,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xadj,x.property⟩,
         y.val,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yadj,y.property⟩,fun h => ne (Subtype.ext h)⟩
      have bound := removed t (mem_sdiff.mp (f x).property).1 (by rw [same]; exact (mem_sdiff.mp (f x).property).2)
      omega
    have bound := card_le_card_of_injective injective
    have sizeB := card_sdiff_add_card_eq_card rb
    omega
  let H := G.induce (S : Set V)
  let P (w : S) := w.val∈R
  let J := fill H P
  let emb : R ↪ S := ⟨fun w => ⟨w.val,rs w.property⟩,fun _ _ e => Subtype.ext (congrArg (fun t : S => t.val) e)⟩
  let Z := (univ : Finset R).map emb
  have zm (w : S) : w∈Z ↔ w.val∈R := by
    constructor
    · intro h
      obtain ⟨r,_,rfl⟩ := mem_map.mp h
      exact r.property
    · intro h
      exact mem_map.mpr ⟨⟨w.val,h⟩,mem_univ _,Subtype.ext rfl⟩
  have zsize : Z.card=R.card := by simp [Z]
  have complete (u : S) (hu : u∈Z) (v : S) (hv : v∈Z) (ne : u≠v) : J.Adj u v :=
    Or.inr ⟨(zm _).mp hu,(zm _).mp hv,ne⟩
  have ports (w : S) (no : w∉Z) : 2≤(J.neighborFinset w∩Z).card := by
    have out : w.val∉R := fun h => no ((zm _).mpr h)
    have orig := (mem_filter.mp ((mem_union.mp w.property).resolve_left out)).2
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp orig
    let i : S := ⟨u,rs (mem_inter.mp hu).2⟩
    let j : S := ⟨v,rs (mem_inter.mp hv).2⟩
    have wi : J.Adj w i := Or.inl ((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1)
    have wj : J.Adj w j := Or.inl ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)
    exact one_lt_card.mpr ⟨i,mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr wi,(zm _).mpr (mem_inter.mp hu).2⟩,
      j,mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr wj,(zm _).mpr (mem_inter.mp hv).2⟩,fun h => ne (congrArg Subtype.val h)⟩
  have degree (x y : S) (xy : J.Adj x y) (nonedge : ¬H.Adj x y) : Fintype.card S+1 ≤ H.degree x+H.degree y := by
    obtain ⟨xr,yr,ne⟩ := xy.resolve_left nonedge
    have dx := minimum _ xr
    have dy := minimum _ yr
    exact pair_degree B R S sb near removed xr yr ne (by omega)
  have linked : Graph189LinkedExterior.Linked H d := by
    refine ⟨univ,by simpa using size,?_⟩
    intro x _ y _ ne
    obtain ⟨q,hq,sz⟩ := route_clique Z complete ports x y ne
    obtain ⟨r,hr,count⟩ := Graph189LongPathClosure.long_of_supergraph (G:=H) (K:=J)
      (fun _ _ h => Or.inl h) degree q hq
    rw [zsize] at sz
    exact ⟨r,hr,rows.trans (sz.trans count),fun w _ => mem_univ w⟩
  exact Graph189LinkedExterior.map (Embedding.induce (G:=G) (S : Set V)).toHom Subtype.val_injective linked
theorem of_minimum (z : V) {l : ℕ} (three : 3 ≤ l) (minimum : ∀ v, l ≤ G.degree v) :
    Graph189LinkedExterior.Linked G l := by
  let L := 2*l-3
  by_cases long : ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ L+1 ≤ q.length
  · obtain ⟨_,q,hq,sz⟩ := long
    apply Graph189NativeCycleLinked.of_cycle q hq <;> dsimp [L] at sz <;> omega
  have short (x : V) (q : G.Walk x x) (hq : q.IsCycle) : q.length ≤ L := by
    by_contra! big
    exact long ⟨x,q,hq,big⟩
  obtain ⟨B,E,sz,sub,len,near⟩ := Graph189RotationExterior.degree_window z (by dsimp [L]; omega) minimum short
  exact linked_of_window B E sz sub (by dsimp [L] at len; omega) (fun w _ => minimum w) near
end Graph189RotationLinked
end

section
open SimpleGraph Finset
namespace Graph189ExteriorCore
structure Core {V : Type u} (G : SimpleGraph V) (d : ℕ) where
  X : Type u
  [finite : Fintype X]
  root : X
  graph : SimpleGraph X
  [decAdj : DecidableRel graph.Adj]
  hom : graph →g G
  injective : Function.Injective hom
  degree : ∀ x, d ≤ graph.degree x
instance {V : Type u} {G : SimpleGraph V} {d : ℕ} (K : Core G d) : Fintype K.X := K.finite
instance {V : Type u} {G : SimpleGraph V} {d : ℕ} (K : Core G d) : DecidableRel K.graph.Adj := K.decAdj
def Core.map_into {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (K : Core G d) (f : G →g H) (inj : Function.Injective f) : Core H d where
  X := K.X
  root := K.root
  graph := K.graph
  hom := f.comp K.hom
  injective := inj.comp K.injective
  degree := K.degree
theorem of_nonisolated {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (edge : ∃ x y, G.Adj x y)
    (degree : ∀ x y, G.Adj x y → d ≤ G.degree x) : Nonempty (Core G d) := by
  classical
  let S : Set V := {v | ∃ w, G.Adj v w}
  obtain ⟨x,y,e⟩ := edge
  refine ⟨{
    X := S
    root := ⟨x,y,e⟩
    graph := G.induce S
    hom := (Embedding.induce (G:=G) S).toHom
    injective := Subtype.val_injective
    degree := ?_ }⟩
  intro a
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  have eq : (G.neighborFinset a.val).filter (fun u => u ∈ S) = G.neighborFinset a.val := by
    apply filter_eq_self.mpr
    exact fun u hu => ⟨a.val,((G.mem_neighborFinset _ _).mp hu).symm⟩
  rw [eq,G.card_neighborFinset_eq_degree]
  obtain ⟨b,adj⟩ := a.property
  exact degree a.val b adj
end Graph189ExteriorCore
end

section
namespace Graph189ExteriorDegreeCycle
open Finset SimpleGraph Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem insert_two {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (hp : p.IsPath) (i : ℕ) (valid : i+1 < p.support.length)
    (ha : a ∉ p.support) (hb : b ∉ p.support) (ab : G.Adj a b)
    (first : G.Adj (p.getVert i) a) (last : G.Adj b (p.getVert (i+1)))
    (covers : ∀ z, z=a ∨ z=b ∨ z ∈ p.support) :
    Traceable G := by
  let A := p.support.take (i+1)
  let B := p.support.drop (i+1)
  have pl : p.support=A++B := (List.take_append_drop _ _).symm
  have nd := hp.support_nodup
  have chain := p.isChain_adj_support
  rw [pl] at nd chain ha hb
  have front : i < p.support.length := by omega
  have la : A.getLast? = some p.support[i] :=
    (congrArg List.getLast? (List.take_succ_eq_append_getElem front)).trans List.getLast?_concat
  have fb : B.head? = some p.support[i+1] := by simp [B,List.head?_drop]
  have ca : (A++[a,b]).IsChain G.Adj := by
    apply chain.left_of_append.append (by simp [ab])
    intro z hz w hw
    rw [la] at hz
    have zz : p.support[i]=z := by simpa using hz
    have ww : a=w := by simpa using hw
    subst w
    exact zz ▸ (by simpa [get_at] using first)
  let L := (A++[a,b])++B
  have ch : L.IsChain G.Adj := by
    apply ca.append chain.right_of_append
    intro z hz w hw
    have zz : b=z := by simpa [List.getLast?_append] using hz
    rw [fb] at hw
    have ww : p.support[i+1]=w := by simpa using hw
    subst z
    exact ww ▸ (by simpa [get_at] using last)
  have new : L.Nodup := by
    refine List.Nodup.append ?_ nd.of_append_right ?_
    · apply List.Nodup.append nd.of_append_left (by simp [ab.ne])
      apply List.disjoint_left.mpr
      intro z hz hz'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
      rcases hz' with rfl|rfl
      · exact ha (List.mem_append_left _ hz)
      · exact hb (List.mem_append_left _ hz)
    · apply List.disjoint_left.mpr
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA|hz'
      · exact List.disjoint_left.mp nd.disjoint hzA hzB
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
        rcases hz' with rfl|rfl
        · exact ha (List.mem_append_right _ hzB)
        · exact hb (List.mem_append_right _ hzB)
  have non : L≠[] := by simp [L]
  let q := Walk.ofSupport L non ch
  have qs : q.support=L := Walk.support_ofSupport non ch
  refine ⟨_,_,q,(Walk.IsPath.mk' (by rwa [qs] : q.support.Nodup)).isHamiltonian_of_mem ?_⟩
  intro z
  rw [qs]
  rcases covers z with rfl|rfl|old
  · simp [L]
  · simp [L]
  · rw [pl,List.mem_append] at old
    simp only [L,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
theorem singleton_minimum_deletion_traceable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V) (minw : G.degree w=G.minDegree)
    {u v : {x : V | x ≠ w}} (p : (G.induce {x : V | x ≠ w}).Walk u v) (hp : p.IsPath)
    (longest : ∀ {i j}, ∀ q : (G.induce {x : V | x ≠ w}).Walk i j, q.IsPath → q.length ≤ p.length)
    (x : {z : V | z ≠ w}) (outside : x∉p.support) (sole : ∀ y, y ≠ x → y∈p.support)
    (large : 3 ≤ G.secondSmallestDegree) (cap : EvenBoundRight G) :
    Traceable G := by
  classical
  let S := {v : V | v ≠ w}
  let H := G.induce S
  have high (z : S) : G.secondSmallestDegree ≤ G.degree z.val := by
    rcases degree_pair (G:=G) z.val w z.property with h|h
    · exact h
    · rw [minw] at h
      exact h.trans (G.minDegree_le_degree z.val)
  have iso (y : S) (adj : H.Adj x y) : y ∈ p.support := sole y adj.ne.symm
  obtain ⟨xw,full⟩ := high_isolated_saturation w p hp longest x outside iso (by omega) (high x) (cap x.val)
  have count : (contactPositions p x).card=H.degree x := by
    rw [contact_card_neighbors p hp x,inter_eq_left.mpr (fun y hy =>
      List.mem_toFinset.mpr (iso y ((H.mem_neighborFinset x y).mp hy))),H.card_neighborFinset_eq_degree]
  have lost := degree_le_deletion_add_one (G:=G) w x
  change G.degree x.val ≤ H.degree x+1 at lost
  obtain ⟨i,hi,hi₂⟩ : ∃ i∈contactPositions p x, i+2∈contactPositions p x := by
    by_contra! no
    have wide (i : ℕ) (hi : i∈contactPositions p x) (j : ℕ) (hj : j∈contactPositions p x)
        (lt : i < j) : i+3 ≤ j := by
      obtain ⟨ir,ic⟩ := (mem_contactPositions p x i).mp hi
      obtain ⟨jr,jc⟩ := (mem_contactPositions p x j).mp hj
      have sep := omitted_contact_spacing p hp longest outside ⟨i,ir⟩ ⟨j,jr⟩ lt
        (by simpa [get_at] using ic) (by simpa [get_at] using jc)
      change i+2 ≤ j at sep
      by_contra! bad
      exact no i hi ((show j=i+2 by omega) ▸ hj)
    have expensive := double_positions_le_path_shell p hp longest outside wide
    rw [full,count] at expensive
    have := high x
    omega
  obtain ⟨ir,ic⟩ := (mem_contactPositions p x i).mp hi
  obtain ⟨jr,jc⟩ := (mem_contactPositions p x (i+2)).mp hi₂
  let m := p.getVert (i+1)
  have mx : m≠x := fun h => outside (h ▸ p.getVert_mem_support (i+1))
  obtain ⟨b,c,q,hq,len,sup⟩ := swap_contact_midpoint p hp outside i jr ic jc
  have never : m∉q.support := by
    intro h
    have member := List.mem_toFinset.mpr h
    rw [sup] at member
    exact (mem_insert.mp member).elim mx (fun t => (mem_erase.mp t).1 rfl)
  have iso' (y : S) (adj : H.Adj m y) : y∈q.support := by
    apply List.mem_toFinset.mp
    rw [sup]
    by_cases same : y=x
    · exact mem_insert.mpr (Or.inl same)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨adj.ne.symm,List.mem_toFinset.mpr (sole y same)⟩))
  have qlong {a b} (r : H.Walk a b) (hr : r.IsPath) : r.length ≤ q.length := by
    rw [len]
    exact longest r hr
  obtain ⟨mw,_⟩ := high_isolated_saturation w q hq qlong m never iso' (by omega) (high m) (cap m.val)
  let f := (Embedding.induce (G:=G) S).toHom
  let P := p.map f
  have path : P.IsPath := (Walk.isPath_map_iff_of_injective (f:=f) Subtype.val_injective).mpr hp
  have members (z : V) : z∈P.support ↔ ∃ t : S, t∈p.support ∧ (t.val:V)=z := by
    rw [show P=p.map f from rfl,Walk.support_map]
    exact List.mem_map
  have PL := P.length_support
  have old := p.length_support
  have eqLen : P.length=p.length := Walk.length_map f p
  refine insert_two P path i (by omega) (a:=x.val) (b:=w) ?_ ?_ xw ?_ ?_ ?_
  · intro h
    obtain ⟨t,ht,te⟩ := (members _).mp h
    exact outside ((Subtype.ext te : t=x) ▸ ht)
  · intro h
    obtain ⟨t,_,te⟩ := (members _).mp h
    exact t.property te
  · change G.Adj ((p.map f).getVert i) x.val
    rw [Walk.getVert_map]
    exact ic
  · change G.Adj w ((p.map f).getVert (i+1))
    rw [Walk.getVert_map]
    exact mw.symm
  · intro z
    by_cases zw : z=w
    · exact Or.inr (Or.inl zw)
    · let t : S := ⟨z,zw⟩
      by_cases tx : t=x
      · exact Or.inl (congrArg Subtype.val tx)
      · exact Or.inr (Or.inr ((members z).mpr ⟨t,sole t tx,rfl⟩))
end Graph189ExteriorDegreeCycle
end

section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem minimum_deletion_exterior_edge (w : V) (minw : G.degree w=G.minDegree)
    {u v : {x : V | x ≠ w}} (p : (G.induce {x : V | x ≠ w}).Walk u v) (hp : p.IsPath)
    (longest : ∀ {i j}, ∀ q : (G.induce {x : V | x ≠ w}).Walk i j, q.IsPath → q.length ≤ p.length)
    (notTrace : ¬ Traceable G)
    (notH : ¬ ∃ a b, ∃ q : (G.induce {x : V | x ≠ w}).Walk a b, q.IsHamiltonian)
    (large : 3 ≤ G.secondSmallestDegree) (cap : EvenBoundRight G) :
    ∃ a ∉ p.support, ∃ b ∉ p.support, (G.induce {x : V | x ≠ w}).Adj a b := by
  classical
  by_contra! independent
  obtain ⟨a,ha⟩ : ∃ a, a ∉ p.support := by
    by_contra! all
    exact notH ⟨u,v,p,hp.isHamiltonian_of_mem all⟩
  have high (a : {x : V | x ≠ w}) : G.secondSmallestDegree ≤ G.degree a.val := by
    rcases degree_pair (G:=G) a.val w a.property with h|h
    · exact h
    · rw [minw] at h
      exact h.trans (G.minDegree_le_degree a.val)
  have sole (b : {x : V | x ≠ w}) (ne : b≠a) : b∈p.support := by
    by_contra hb
    exact ne (unique_high_isolated w p hp longest independent (by omega) cap hb ha (high b) (high a))
  exact notTrace (singleton_minimum_deletion_traceable w minw p hp longest a ha sole large cap)
end Graph189ExteriorDegreeCycle
end

section
open SimpleGraph Finset Graph189UniversalCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem minimum_completion_exterior_core (w : V) (minw : G.degree w=G.minDegree)
    {a : V} (C : (completeAt G w).Walk a a) (hC : C.IsCycle)
    (longest : ∀ v (q : (completeAt G w).Walk v v), q.IsCycle → q.length ≤ C.length)
    (notTrace : ¬ Traceable G)
    (notH : ¬ ∃ a b, ∃ p : (G.induce {x : V | x ≠ w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G) (k5 : 5 ≤ G.secondSmallestDegree) :
    Nonempty (Graph189ExteriorCore.Core ((completeAt G w).induce {v : V | v ∉ C.support})
      ((G.secondSmallestDegree-1)/2)) := by
  classical
  let U : Set V := {v | v ≠ w}
  let H := G.induce U
  obtain ⟨u,v,p,hp,_,support,maxp⟩ := longest_in_deletion G w C hC longest
  have mx {x y} (r : H.Walk x y) (hr : r.IsPath) : r.length ≤ p.length := maxp _ _ r hr
  let T : Set U := {t | t ∉ p.support.toFinset}
  let J := H.induce T
  have edge := minimum_deletion_exterior_edge w minw p hp mx notTrace notH (by omega) cap
  have high (v : U) : G.secondSmallestDegree ≤ G.degree v.val := by
    rcases degree_pair (G:=G) v.val w v.property with h|h
    · exact h
    · rw [minw] at h
      exact h.trans (G.minDegree_le_degree _)
  have connectedEdge : ∃ x y, J.Adj x y := by
    obtain ⟨x,hx,y,hy,xy⟩ := edge
    exact ⟨⟨x,fun h => hx (List.mem_toFinset.mp h)⟩,⟨y,fun h => hy (List.mem_toFinset.mp h)⟩,xy⟩
  have degree (x y : T) (adj : J.Adj x y) : (G.secondSmallestDegree-1)/2 ≤ J.degree x := by
    let D := G.secondSmallestDegree-1
    have bound (v : U) : D+1 ≤ G.degree v.val := by dsimp [D]; have := high v; omega
    have da := deletion_exterior_local_degree w p hp mx
      (a:=x.val) (b:=y.val) (fun h => x.property (List.mem_toFinset.mpr h))
      (fun h => y.property (List.mem_toFinset.mpr h)) adj (cap x.val.val) (bound x.val) (bound y.val)
    change 2*D ≤ G.secondSmallestDegree+2*(H.neighborFinset x.val \ p.support.toFinset).card at da
    change _ ≤ (H.induce T).degree x
    rw [degree_induce_filter]
    have same : (H.neighborFinset x.val).filter (fun v => v ∈ T) = H.neighborFinset x.val \ p.support.toFinset := by
      ext v
      simp [T]
    rw [same]
    dsimp [D] at da
    omega
  obtain ⟨core⟩ := Graph189ExteriorCore.of_nonisolated connectedEdge degree
  let f : J →g (completeAt G w).induce {v : V | v ∉ C.support} := {
    toFun := fun v => ⟨v.val.val,fun h => v.property (List.mem_toFinset.mpr ((support _).mpr h))⟩
    map_rel' := fun h => Or.inl h }
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (congrArg (fun v : {u : V | u ∉ C.support} => v.val) eq))
  exact ⟨core.map_into f inj⟩
end Graph189ExteriorDegreeCycle
end

section
abbrev Arxiv.P260603696.offWalk {V : Type*} {G : SimpleGraph V} {x y : V} (q : G.Walk x y) : Set V :=
  OMA.BondyK.offWalk q
end

section
namespace OMA.BondyK
open SimpleGraph Finset Arxiv.P260603696
theorem graph189_linked_witness {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (deletion : ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle)
    (longest : ∀ b, ∀ Q : G.Walk b b, Q.IsCycle → Q.length ≤ C.length)
    (linked : Graph189LinkedExterior.Linked (G.induce (offWalk C)) k) :
    ∃ H D : Finset V, Cy G C.length (cyc C) ∧ Comp G (cyc C) H ∧ KSep G k ∧
      D⊆H ∧ k+1 ≤ D.card ∧ ∀ x∈D,∀ y∈D,x≠y → ∃ L, HP G D x y L ∧ k ≤ L.length := by
  classical
  let L : Set ℕ := {m | ∃ b, ∃ q : G.Walk b b, q.IsCycle ∧ q.length=m}
  have mem : C.length∈L := ⟨a,C,hC,rfl⟩
  have upper : ∀ m∈L, m ≤ C.length := by
    rintro m ⟨b,q,hq,rfl⟩
    exact longest b q hq
  have hlong : C.length=G.circumference :=
    (le_csSup ⟨C.length,upper⟩ mem).antisymm (csSup_le ⟨_,mem⟩ upper)
  obtain ⟨D,size,paths⟩ := linked
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hD := cy_of C hC hlong
  have hsupp := mem_support_cyc C hC
  have mem_s : ∀ y, y ∈ offWalk C ↔ y ∉ C.support := fun y => Iff.rfl
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = Finset.univ.filter
      (fun y => ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩) := ⟨_, rfl⟩
  have memH : ∀ y, y ∈ H ↔ ∃ hy : y ∈ offWalk C, (G.induce (offWalk C)).Reachable u ⟨y, hy⟩ := by
    intro y; simp [hH]
  have hComp : Comp G (cyc C) H := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hxs, -⟩ := (memH x).mp hx
      exact (mem_s x).mp hxs ((hsupp x).mpr ⟨t, ht⟩)
    · intro x hx y hxy
      obtain ⟨hxs, hr⟩ := (memH x).mp hx
      by_cases hy : y ∈ C.support
      · exact Or.inr ((hsupp y).mp hy)
      · left
        have hys : y ∈ offWalk C := (mem_s y).mpr hy
        exact (memH y).mpr ⟨hys, hr.trans (Adj.reachable (G := G.induce (offWalk C))
          (u := ⟨x, hxs⟩) (v := ⟨y, hys⟩) hxy)⟩
    · intro x hx y hy
      obtain ⟨hxs, hrx⟩ := (memH x).mp hx
      obtain ⟨hys, hry⟩ := (memH y).mp hy
      obtain ⟨w⟩ := hrx.symm.trans hry
      obtain ⟨p, hp⟩ := w.toPath
      refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
      · exact hp.support_nodup.map Subtype.val_injective
      · exact (List.isChain_map Subtype.val).mpr p.isChain_adj_support
      · intro z hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact (memH z').mpr ⟨z'.2, hrx.trans (reach_mem p hz')⟩
      · rw [← p.cons_tail_support, List.map_cons, List.head?_cons]
      · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
          Walk.getLast_support]; rfl
  have hKs : KSep G k := by
    intro S hS X hXS hXcl hXne y hyS hyX
    obtain ⟨x, hx⟩ := hXne
    have hconn := deletion S (by omega)
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
    have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
        p.1 ∈ X → q.1 ∈ X := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p0 p1 q h w ih =>
        intro hp
        exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
    exact hyX (key _ _ w hx)
  let e : offWalk C ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let M := D.map e
  have sub : M⊆H := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    apply (memH _).mpr
    refine ⟨y.property,?_⟩
    by_cases eq : u=y
    · subst y
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨p,_,_,_⟩ := paths u hu y hy eq
      exact ⟨p⟩
  have msize : k+1 ≤ M.card := by simpa [M] using size
  refine ⟨H,M,hD,hComp,hKs,sub,msize,?_⟩
  intro x hx y hy ne
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨p,hp,plen,within⟩ := paths v hv w hw (fun same => ne (congrArg e same))
  refine ⟨p.support.map Subtype.val,?_,by simpa only [List.length_map] using plen⟩
  refine ⟨hp.support_nodup.map Subtype.val_injective,
    (List.isChain_map Subtype.val).mpr p.isChain_adj_support,?_,?_,?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨b,within b hb,rfl⟩
  · rw [← p.cons_tail_support, List.map_cons, List.head?_cons]
    all_goals rfl
  · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
        Walk.getLast_support]
    rfl
theorem graph189_order_of_linked {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (min : k ≤ G.minDegree)
    (deletion : ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle)
    (longest : ∀ b, ∀ Q : G.Walk b b, Q.IsCycle → Q.length ≤ C.length)
    (linked : Graph189LinkedExterior.Linked (G.induce (offWalk C)) k) :
    (k+1)*(G.minDegree-k+2)-1 ≤ Fintype.card V := by
  classical
  by_contra! fail
  have order : Fintype.card V+2≤(k+1)*(G.minDegree-k+2) := by omega
  have hkn : Fintype.card V+k*(k-1)≤(k+1)*G.minDegree := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le min
    rw [hd,Nat.add_sub_cancel_left] at order
    rw [hd]
    obtain ⟨h,hl⟩ := Nat.exists_eq_add_of_le hk
    rw [hl,Nat.add_sub_cancel_left]
    rw [hl] at order
    nlinarith
  obtain ⟨H,D,cy,comp,sep,sub,size,paths⟩ := graph189_linked_witness deletion C hC longest linked
  exact linked_contra cy comp (fun x => G.minDegree_le_degree x) hk hkn sep sub size paths
end OMA.BondyK
end

section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem splice_support (p : G.Walk x y) (hp : p.IsPath)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ r.support = A ++ q.support ++ B := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  exact ⟨_,_,r,Walk.IsPath.mk' (by rwa [rs]),rs⟩
theorem kept_gap (p : G.Walk x y) (hp : p.IsPath) (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support →
      r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (kept : p.support[t.val] ∈ A ∨ p.support[t.val] ∈ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_support p hp A J B split q hq disjoint left right
  have member : p.support[t.val] ∈ r.support := by
    rw [rs]
    rcases kept with h | h <;> simp [h]
  have cmp := longest r hr member
  have pr := p.length_support
  have qr := r.length_support
  rw [split] at pr
  rw [rs] at qr
  simp only [List.length_append] at pr qr
  omega
theorem mem_kept_suffix {L : List V} {t i : Fin L.length} (hi : i ≤ t) :
    L[t.val] ∈ L.drop i.val := by
  apply List.mem_drop_iff_getElem.mpr
  have le : i.val ≤ t.val := hi
  exact ⟨t.val-i.val,by have := t.isLt; omega,by simp [Nat.add_sub_of_le le]⟩
theorem mem_kept_prefix {L : List V} {t i : Fin L.length} (hi : t ≤ i) :
    L[t.val] ∈ L.take (i.val+1) := by
  apply List.mem_take_iff_getElem.mpr
  exact ⟨t.val,lt_min (by change t.val ≤ i.val at hi; omega) t.isLt,rfl⟩
theorem protected_prefix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (hi : i ≤ t) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := kept_gap p hp t longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (Or.inr (mem_kept_suffix hi)) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem protected_suffix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (ht : t ≤ i) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := kept_gap p hp t longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (Or.inl (mem_kept_prefix ht)) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have ilt := i.isLt
  omega
theorem protected_interval_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (ht : j ≤ t ∨ t ≤ i) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := kept_gap p hp t longest _ _ _ split (ht.elim (fun h => Or.inr (mem_kept_suffix h))
    (fun h => Or.inl (mem_kept_prefix h))) q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem route_of_induced_hamilton (p : G.Walk x y) (K : Finset V)
    (outside : ∀ z∈K, z∉p.support) {a b : K}
    {q : (G.induce (K : Set V)).Walk a b} (hq : q.IsHamiltonian) :
    ExteriorRoute p a.val b.val K.card := by
  let e := SimpleGraph.Embedding.induce (G := G) (K : Set V)
  let r := q.map e.toHom
  refine ⟨r, hq.isPath.map e.injective, ?_, ?_⟩
  · rw [List.disjoint_left]
    intro z hz hp
    change z∈(q.map e.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact outside w.val w.property hp
  · change K.card≤(q.map e.toHom).support.length
    rw [Walk.support_map,List.length_map,hq.length_support]
    simp
theorem exterior_hamilton_connected_matching (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (K : Finset V) (size : 1 < K.card) (outside : ∀ z∈K, z∉p.support)
    (hconn : ∀ a b : K, a≠b → ∃ q : (G.induce (K : Set V)).Walk a b, q.IsHamiltonian)
    (marks : Finset (Fin p.support.length)) (nonempty : marks.Nonempty)
    (attach : marks ↪ K) (contacts : ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val) :
    (marks.card+2)*K.card + marks.card ≤ Fintype.card V := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : ℕ, marks.card=j+1 := ⟨marks.card-1, by
    have := Finset.card_pos.mpr nonempty
    omega⟩
  let iso := marks.orderIsoOfFin hj
  let M := marks.orderEmbOfFin hj
  let T := fun i : Fin (j+1) => attach (iso i)
  have touching (i : Fin (j+1)) : G.Adj p.support[(M i).val] (T i).val := contacts (iso i)
  have inj : Function.Injective T := attach.injective.comp iso.injective
  have route (a b : K) (ne : a≠b) : ExteriorRoute p a.val b.val K.card := by
    obtain ⟨q,hq⟩ := hconn a b ne
    exact route_of_induced_hamilton p K outside hq
  have another (w : K) : ∃ z : K, z≠w := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp size
    by_cases eq : a=w.val
    · exact ⟨⟨b,hb⟩,fun h => hab (eq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨a,ha⟩,fun h => eq (congrArg Subtype.val h)⟩
  have inner (i : Fin j) : ExteriorRoute p (T i.castSucc).val (T i.succ).val K.card :=
    route _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
  obtain ⟨a,ha⟩ := another (T 0)
  obtain ⟨b,hb⟩ := another (T (Fin.last j))
  have bound := longest_matched_route_order p hp longest M (fun i => (T i).val) touching inner
    ⟨a.val,route _ _ ha⟩ ⟨b.val,route _ _ hb.symm⟩
  have total := card_outside_add_path p hp K outside
  rw [hj]
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at bound ⊢
  omega
end Graph189ExteriorGap
end

section
open Finset
namespace Graph189ExteriorGap
variable {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
theorem hall_at_least (neighbors : L → Finset R) (s : ℕ) (small : s ≤ Fintype.card L)
    (hall : ∀ T : Finset L, T.card ≤ (T.biUnion neighbors).card + (Fintype.card L-s)) :
    ∃ U : Finset L, s ≤ U.card ∧ ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let d := Fintype.card L-s
  let choices := fun u : L => (neighbors u).disjSum (Finset.univ : Finset (Fin d))
  have full (T : Finset L) : T.card ≤ (T.biUnion choices).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have eq : T.biUnion choices = (T.biUnion neighbors).disjSum (Finset.univ : Finset (Fin d)) := by
      ext k
      cases k with
      | inl x => simp [choices]
      | inr y =>
        simp [choices]
        exact ⟨u,hu⟩
    rw [eq,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
    exact hall T
  obtain ⟨f,hf,acceptable⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp full
  let U := (Finset.univ : Finset L).filter (fun u => ∃ r : R, f u = Sum.inl r)
  have real (u : U) : ∃ r : R, f u.val = Sum.inl r := (Finset.mem_filter.mp u.property).2
  let g := fun u : U => (real u).choose
  have hg (u : U) : f u.val = Sum.inl (g u) := (real u).choose_spec
  have gi : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (hg u).trans ((congrArg Sum.inl eq).trans (hg v).symm)
  let D := (Finset.univ : Finset L) \ U
  have dummy (u : D) : ∃ i : Fin d, f u.val = Sum.inr i := by
    cases eq : f u.val with
    | inr j => exact ⟨j,rfl⟩
    | inl r => exact ((Finset.mem_sdiff.mp u.property).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,r,eq⟩)).elim
  let index := fun u : D => (dummy u).choose
  have di : Function.Injective index := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (dummy u).choose_spec.trans ((congrArg Sum.inr eq).trans (dummy v).choose_spec.symm)
  have cap := Fintype.card_le_of_injective index di
  change Fintype.card D ≤ Fintype.card (Fin d) at cap
  simp only [Fintype.card_coe,Fintype.card_fin] at cap
  have part := Finset.card_sdiff_add_card_inter (Finset.univ : Finset L) U
  simp only [Finset.univ_inter,Finset.card_univ] at part
  change D.card+U.card=Fintype.card L at part
  refine ⟨U,by dsimp [d] at cap; omega,⟨g,gi⟩,?_⟩
  intro u
  have spec := acceptable u.val
  rw [hg] at spec
  simpa [choices] using spec
theorem hall_on_dense_vertices (neighbors : L → Finset R) (s : ℕ)
    (U : Finset L) (size : U.card=s) (degree : ∀ u∈U, s ≤ (neighbors u).card) :
    ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let links := fun u : U => neighbors u.val
  have h (T : Finset U) : T.card ≤ (T.biUnion links).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have subset : links u ⊆ T.biUnion links := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨u,hu,hz⟩
    have small : T.card ≤ U.card := by simpa using T.card_le_univ
    exact (small.trans (size.le.trans (degree u.val u.property))).trans (Finset.card_le_card subset)
  obtain ⟨f,hi,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' links).mp h
  exact ⟨⟨f,hi⟩,good⟩
end Graph189ExteriorGap
end

section
open Finset SimpleGraph
namespace Graph189ExteriorAttachment
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem marks_of_many_neighbors (p : G.Walk x y) (W : Finset V) (j : ℕ)
    (size : j ≤ W.card)
    (rows : ∀ w ∈ W, j ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card) :
    ∃ marks : Finset (Fin p.support.length), marks.card = j ∧
      ∃ attach : marks ↪ W, ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val := by
  classical
  obtain ⟨U,uw,us⟩ := exists_subset_card_eq size
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  obtain ⟨f,edges⟩ := Graph189ExteriorGap.hall_on_dense_vertices N j U us (fun w hw => rows w (uw hw))
  let M := (univ : Finset U).image f
  let f' (u : U) : M := ⟨f u,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective f' := by
    constructor
    · intro a b eq; exact f.injective (congrArg Subtype.val eq)
    · intro m
      obtain ⟨u,_,eq⟩ := mem_image.mp m.property
      exact ⟨u,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective f' bij
  let inc : U ↪ W := ⟨fun u => ⟨u.val,uw u.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun w : W => w.val) eq)⟩
  have card : M.card = U.card := by simpa using Fintype.card_congr equiv.symm
  refine ⟨M,card.trans us,equiv.symm.toEmbedding.trans inc,?_⟩
  intro m
  have eq : f (equiv.symm m) = m.val := congrArg Subtype.val (equiv.apply_symm_apply m)
  have edge := (mem_filter.mp (edges (equiv.symm m))).2
  rw [eq] at edge
  exact edge
end Graph189ExteriorAttachment
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem protected_matched_route_order (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → p.support[t.val] ∈ r.support →
      r.length ≤ p.length)
    {j m : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length)
    (port : Fin (j+1) → V) (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) m)
    (before : ∃ a, ExteriorRoute p a (port 0) m)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b m) :
    (j+1)*(m+1) ≤ p.support.length := by
  let pos (i : Fin (j+1)) := (mark i).val + if t < mark i then m else 0
  have first : m ≤ pos 0 := by
    by_cases h : t < mark 0
    · simp [pos,h]
    obtain ⟨a,q,hq,dis,order⟩ := before
    have bound := protected_prefix_of_detour p hp t longest (mark 0) (le_of_not_gt h)
      q hq dis (contacts 0).symm
    simpa [pos,h] using order.trans bound
  have step (i : Fin j) : pos i.castSucc + (m+1) ≤ pos i.succ := by
    have lt := mark.strictMono i.castSucc_lt_succ
    by_cases left : t < mark i.castSucc
    · obtain ⟨q,hq,dis,order⟩ := inner i
      have bound := protected_interval_of_detour p hp t longest _ _ lt (Or.inr left.le)
        q hq dis (contacts _) (contacts _).symm
      simp only [pos,if_pos left,if_pos (left.trans lt)]
      omega
    by_cases right : t < mark i.succ
    · simp only [pos,if_neg left,if_pos right]
      change (mark i.castSucc).val < (mark i.succ).val at lt
      omega
    obtain ⟨q,hq,dis,order⟩ := inner i
    have bound := protected_interval_of_detour p hp t longest _ _ lt (Or.inl (le_of_not_gt right))
      q hq dis (contacts _) (contacts _).symm
    simp only [pos,if_neg left,if_neg right]
    omega
  have positions (i : Fin (j+1)) : m+i.val*(m+1) ≤ pos i := by
    induction i using Fin.induction with
    | zero => simpa using first
    | succ i ih =>
      have hs := step i
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have finish : pos (Fin.last j)+1 ≤ p.support.length := by
    by_cases h : t < mark (Fin.last j)
    · obtain ⟨b,q,hq,dis,order⟩ := after
      have bound := protected_suffix_of_detour p hp t longest _ h.le q hq dis (contacts _)
      simp only [pos,if_pos h]
      omega
    · simpa [pos,h] using (mark (Fin.last j)).isLt
  have last := positions (Fin.last j)
  simp only [Fin.val_last,Nat.succ_mul] at last ⊢
  omega
theorem protected_hamilton_connected_matching [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (K : Finset V) (size : 1 < K.card) (outside : ∀ z∈K, z∉p.support)
    (hconn : ∀ a b : K, a≠b → ∃ q : (G.induce (K : Set V)).Walk a b, q.IsHamiltonian)
    (marks : Finset (Fin p.support.length)) (nonempty : marks.Nonempty)
    (attach : marks ↪ K) (contacts : ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val) :
    (marks.card+1)*K.card + marks.card ≤ Fintype.card V := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : ℕ, marks.card=j+1 := ⟨marks.card-1, by
    have := Finset.card_pos.mpr nonempty
    omega⟩
  let iso := marks.orderIsoOfFin hj
  let M := marks.orderEmbOfFin hj
  let T := fun i : Fin (j+1) => attach (iso i)
  have touching (i : Fin (j+1)) : G.Adj p.support[(M i).val] (T i).val := contacts (iso i)
  have inj : Function.Injective T := attach.injective.comp iso.injective
  have route (a b : K) (ne : a≠b) : ExteriorRoute p a.val b.val K.card := by
    obtain ⟨q,hq⟩ := hconn a b ne
    exact route_of_induced_hamilton p K outside hq
  have another (w : K) : ∃ z : K, z≠w := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp size
    by_cases eq : a=w.val
    · exact ⟨⟨b,hb⟩,fun h => hab (eq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨a,ha⟩,fun h => eq (congrArg Subtype.val h)⟩
  have inner (i : Fin j) : ExteriorRoute p (T i.castSucc).val (T i.succ).val K.card :=
    route _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
  obtain ⟨a,ha⟩ := another (T 0)
  obtain ⟨b,hb⟩ := another (T (Fin.last j))
  have bound := protected_matched_route_order p hp t longest M (fun i => (T i).val) touching inner
    ⟨a.val,route _ _ ha⟩ ⟨b.val,route _ _ hb.symm⟩
  have total := card_outside_add_path p hp K outside
  rw [hj]
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at bound ⊢
  omega
theorem protected_order_of_contacts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath) {z : V} (zp : z ∈ p.support)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → z ∈ r.support → r.length ≤ p.length)
    (W : Finset V) (size : 1 < W.card) (outside : ∀ a ∈ W, a ∉ p.support)
    (hconn : ∀ a b : W, a ≠ b → ∃ q : (G.induce (W : Set V)).Walk a b, q.IsHamiltonian)
    {u : ℕ} (nonzero : 0 < u) (enough : u ≤ W.card)
    (rows : ∀ w ∈ W, u ≤ ((Finset.univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card) :
    (u+1)*W.card+u ≤ Fintype.card V := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp zp
  let t : Fin p.support.length := ⟨i,hi⟩
  obtain ⟨marks,card,attach,contacts⟩ :=
    Graph189ExteriorAttachment.marks_of_many_neighbors p W u enough rows
  have bound := protected_hamilton_connected_matching p hp t
    (fun r hr member => longest r hr (e ▸ member)) W size outside hconn marks
      (card_pos.mp (by omega)) attach contacts
  rwa [card] at bound
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem protected_contact_internal (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i : Fin p.support.length) (contact : G.Adj p.support[i.val] a) :
    0 < i.val ∧ i.val + 1 < p.support.length := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  constructor
  · by_contra! zero
    have le : i ≤ t := by change i.val ≤ t.val; omega
    have bound := protected_prefix_of_detour p hp t longest i le q hq hd contact.symm
    simp only [q,Walk.support_nil,List.length_singleton] at bound
    omega
  · by_contra! last
    have le : t ≤ i := by change t.val ≤ i.val; have := t.isLt; omega
    have bound := protected_suffix_of_detour p hp t longest i le q hq hd contact
    simp only [q,Walk.support_nil,List.length_singleton] at bound
    omega
theorem protected_contact_spacing (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] a) :
    i.val+2 ≤ j.val := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  by_contra! close
  have le : j ≤ t ∨ t ≤ i := by
    change j.val ≤ t.val ∨ t.val ≤ i.val
    change i.val < j.val at ordered
    omega
  have h := protected_interval_of_detour p hp t longest i j ordered le q hq hd first second.symm
  simp only [q,Walk.support_nil,List.length_singleton] at h
  omega
theorem protected_cross_spacing (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] b) :
    i.val+3 ≤ j.val ∨ i.val+1=t.val ∧ t.val+1=j.val := by
  let q : G.Walk a b := Walk.cons ab Walk.nil
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,ab.ne])
  have hd : List.Disjoint q.support p.support := by
    rw [List.disjoint_left]
    intro z hz h
    rcases (show z=a ∨ z=b by simpa [q] using hz) with rfl | rfl
    · exact ha h
    · exact hb h
  by_cases le : j ≤ t ∨ t ≤ i
  · left
    exact protected_interval_of_detour p hp t longest i j ordered le q hq hd first second.symm
  · change ¬(j.val ≤ t.val ∨ t.val ≤ i.val) at le
    omega
theorem card_protected_cross (A B : Finset ℕ) (t : ℕ) (positive : ∀ i∈A, 0 < i)
    (separated : ∀ i∈A, ∀ j∈B, i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨ (i+1=t ∧ t+1=j) ∨ (j+1=t ∧ t+1=i)) :
    A.card+B.card ≤ (crossIndices A B).card+1 := by
  have overlap : ((A.image (fun i => i-1)) ∩ ((A∩B).image (fun i => i+1))) ⊆ {t} := by
    intro v hv
    obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_inter.mp hv).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_inter.mp hv).2
    have := positive i hi
    have := separated i hi j (mem_inter.mp hj).2
    apply mem_singleton.mpr
    omega
  have loss := Finset.card_le_card overlap
  rw [card_singleton] at loss
  have dis₂ : Disjoint (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    have hb := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := positive i hi
      have := separated i hi t hb
      omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := separated i (Finset.mem_inter.mp hi).1 t hb
      omega
  have inj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj heq
    change i-1=j-1 at heq
    have := positive i hi
    have := positive j hj
    omega
  have cover : (B \ A) ∪ (A∩B) = B := by ext t; simp; tauto
  have dis : Disjoint (B \ A) (A∩B) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have hc := Finset.card_union_of_disjoint dis
  rw [cover] at hc
  have total := card_union_add_card_inter (A.image (fun i => i-1)) ((A∩B).image (fun i => i+1))
  rw [card_image_of_injOn inj,card_image_of_injective _
    (show Function.Injective (fun i : ℕ => i+1) by intro i j h; change i+1=j+1 at h; omega)] at total
  rw [crossIndices,card_union_of_disjoint dis₂]
  omega
theorem protected_cross_indices [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    ((contactPositions p a).card + (contactPositions p b).card ≤
      (crossIndices (contactPositions p a) (contactPositions p b)).card+1) ∧
      ∀ i ∈ crossIndices (contactPositions p a) (contactPositions p b),
        i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  have inside (i : ℕ) (h : i∈A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨hi,hc⟩ := (mem_contactPositions p a i).mp h
    exact protected_contact_internal p hp t longest ha ⟨i,hi⟩ (by simpa [get_at] using hc)
  have own (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact protected_contact_spacing p hp t longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  have separate (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈B) :
      i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨ (i+1=t.val ∧ t.val+1=j) ∨ (j+1=t.val ∧ t.val+1=i) := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p b j).mp hj
    rcases lt_trichotomy i j with lt | same | gt
    · have h := protected_cross_spacing p hp t longest ha hb ab ⟨i,ri⟩ ⟨j,rj⟩ lt
        (by simpa [get_at] using ci) (by simpa [get_at] using cj)
      change i+3 ≤ j ∨ i+1=t.val ∧ t.val+1=j at h
      tauto
    · exact Or.inl same
    · have h := protected_cross_spacing p hp t longest hb ha ab.symm ⟨j,rj⟩ ⟨i,ri⟩ gt
        (by simpa [get_at] using cj) (by simpa [get_at] using ci)
      change j+3 ≤ i ∨ j+1=t.val ∧ t.val+1=i at h
      tauto
  have shell (i : ℕ) (hi : i∈crossIndices A B) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    have different (j : ℕ) : a≠p.getVert j := fun eq => ha (eq ▸ p.getVert_mem_support j)
    have ls := p.length_support
    have via (i j : ℕ) (hpi : i < p.support.length) (hj : j∈A) (no : i∉A)
        (ij : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i)=2 := by
      have hc := ((mem_contactPositions p a j).mp hj).2
      exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hpi,h.symm⟩)) hc.symm ij
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨pos,back⟩ := inside j hj
        have inrange : j-1 < p.support.length := by omega
        refine ⟨inrange,via (j-1) j inrange hj (fun hi => ?_) ?_⟩
        · have aux := own (j-1) j hi hj (by omega)
          omega
        · have edge := p.adj_getVert_succ (i := j-1) (by omega)
          rwa [show j-1+1=j by omega] at edge
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have jA := (Finset.mem_inter.mp hj).1
        obtain ⟨_,back⟩ := inside j jA
        refine ⟨back,via (j+1) j back jA (fun hi => ?_) ?_⟩
        · have aux := own j (j+1) jA hi (by omega)
          omega
        · exact (p.adj_getVert_succ (i := j) (by omega)).symm
    · obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ri,ci⟩ := (mem_contactPositions p b i).mp hB
      exact ⟨ri,two_step_metric (different _) (fun h => hA ((mem_contactPositions p a i).mpr ⟨ri,h.symm⟩)) ab ci⟩
  exact ⟨card_protected_cross A B t.val (fun i h => (inside i h).1) separate,shell⟩
theorem protected_cross_positions [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    (contactPositions p a).card + (contactPositions p b).card ≤
      (p.support.toFinset.filter (fun z => G.dist a z=2)).card+1 := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  obtain ⟨count,shell⟩ := protected_cross_indices p hp t longest ha hb ab
  have inj : Set.InjOn p.getVert ((crossIndices A B : Finset ℕ) : Set ℕ) := by
    intro i hi j hj same
    exact hp.getVert_injOn (by change i ≤ p.length; have := (shell i hi).1; have := p.length_support; omega)
      (by change j ≤ p.length; have := (shell j hj).1; have := p.length_support; omega) same
  have incl : (crossIndices A B).image p.getVert ⊆ p.support.toFinset.filter (fun z => G.dist a z=2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),(shell i hi).2⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bound
  exact count.trans (Nat.add_le_add_right bound 1)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem protected_exterior_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+2+((G.neighborFinset b \ p.support.toFinset) ∩ G.neighborFinset a).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let D := B \ P
  let C := D ∩ A
  let X := (D.erase a) \ A
  let Q := P.filter (fun z => G.dist a z=2)
  have acol := protected_cross_positions p hp t longest ha hb ab
  rw [contact_card_neighbors p hp a,contact_card_neighbors p hp b] at acol
  change (A∩P).card+(B∩P).card ≤ Q.card+1 at acol
  have ain : a∈D := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,
    fun h => ha (List.mem_toFinset.mp h)⟩
  have inter : (D.erase a) ∩ A = C := by
    ext z
    simp only [C,Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hd⟩,hA⟩
      exact ⟨hd,hA⟩
    · rintro ⟨hd,hA⟩
      exact ⟨⟨fun eq => G.irrefl (eq ▸ (G.mem_neighborFinset a z).mp hA),hd⟩,hA⟩
  have part₁ := Finset.card_sdiff_add_card_inter B P
  have part₂ := Finset.card_erase_add_one ain
  have part₃ := Finset.card_sdiff_add_card_inter (D.erase a) A
  rw [inter] at part₃
  change X.card+C.card=(D.erase a).card at part₃
  have shell (z : V) (hz : z∈X) : G.dist a z=2 := by
    obtain ⟨hD,hA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hD
    have hzB := (Finset.mem_sdiff.mp hd).1
    exact two_step_metric ne.symm (fun hadj => hA ((G.mem_neighborFinset a z).mpr hadj)) ab
      ((G.mem_neighborFinset b z).mp hzB).symm
  have dis : Disjoint Q X := Finset.disjoint_left.mpr (by
    intro z hQ hX
    have dm := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).2
    exact (Finset.mem_sdiff.mp dm).2 (Finset.mem_filter.mp hQ).1)
  have incl : Q ∪ X ⊆ Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact shell z h
  have total := (Finset.card_le_card incl).trans quota
  rw [Finset.card_union_of_disjoint dis] at total
  change D.card+(B∩P).card=B.card at part₁
  change (A∩P).card+B.card ≤ k+2+C.card
  omega
theorem protected_cross_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+1+(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let C := (B \ P) ∩ A
  have bound := protected_exterior_contact_degree p hp t longest ha hb ab quota
  change (A∩P).card+G.degree b ≤ k+2+C.card at bound
  have absent : b∉C := by
    intro h
    have nb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp nb)
  have share : insert b C ⊆ A \ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,
        fun h => hb (List.mem_toFinset.mp h)⟩
    · obtain ⟨hD,hA⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨hA,(Finset.mem_sdiff.mp hD).2⟩
  have count := Finset.card_le_card share
  rw [Finset.card_insert_of_notMem absent] at count
  change (A∩P).card+G.degree b ≤ k+1+(A \ P).card
  omega
theorem protected_half_degree (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree b) :
    G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card+1 := by
  have cross := protected_cross_contact_degree p hp t longest ha hb ab quota
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change (G.neighborFinset a).card ≤ 2*(G.neighborFinset a \ p.support.toFinset).card+1
  omega
omit [Fintype V] [DecidableRel G.Adj] in
theorem protected_single_shell (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (touch : (contactPositions p a).Nonempty) :
    (contactPositions p a).card + 1 ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  let m := A.max' touch
  have hm : m ∈ A := Finset.max'_mem _ _
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact protected_contact_internal p hp t longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact protected_contact_spacing p hp t longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let W := insert (m+1) B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_insert.mp hi with rfl|h
    · have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have maxoutside : m+1 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have lim : i ≤ m := Finset.le_max' _ _ hi
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = insert (m+1) B from rfl,card_insert_of_notMem maxoutside,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj] at count
  exact count
end Graph189ExteriorGap
end

section
open SimpleGraph Finset Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem protected_exterior_minimum (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : EvenBoundRight G) (x : (p.support.toFinsetᶜ : Finset V)) :
    G.secondSmallestDegree / 2 ≤ (G.induce ((p.support.toFinsetᶜ : Finset V) : Set V)).degree x := by
  classical
  let P := p.support.toFinset
  let E := Pᶜ
  let k := G.secondSmallestDegree
  have quota (v : V) : (univ.filter (fun y => G.dist v y = 2)).card ≤ k := by
    let T := univ.filter (fun y => G.dist v y = 2)
    have miss : v ∉ T := by simp [T]
    have sub : insert v T ⊆ univ.filter (fun y => Even (G.dist v y)) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem miss] at h
    change T.card+1 ≤ G.distEven v at h
    have capv := cap v
    change G.distEven v ≤ k+1 at capv
    change T.card ≤ k
    omega
  have high {v : V} (out : v ∉ p.support) : k ≤ G.degree v := by
    have ne : v ≠ p.support[t.val] := fun h => out (h ▸ List.getElem_mem _)
    exact (degree_pair (G:=G) v _ ne).resolve_right (Nat.not_le.mpr low)
  have outside : x.val ∉ p.support := fun h => (mem_compl.mp x.property) (List.mem_toFinset.mpr h)
  have gram : ((G.neighborFinset x.val).filter (fun u => u ∈ (E : Set V))) = G.neighborFinset x.val \ P := by
    ext v
    simp [E]
  change k/2 ≤ (G.induce (E : Set V)).degree x
  rw [degree_induce_filter,gram]
  obtain ⟨y,hy⟩ : (G.neighborFinset x.val \ P).Nonempty := by
    apply Classical.byContradiction
    intro empty
    have sub : G.neighborFinset x.val ⊆ P := by
      intro v hv
      by_contra out
      exact empty ⟨v,mem_sdiff.mpr ⟨hv,out⟩⟩
    have eq : (contactPositions p x.val).card = G.degree x.val := by
      rw [contact_card_neighbors p hp]
      change (G.neighborFinset x.val ∩ P).card = G.degree x.val
      rw [inter_eq_left.mpr sub, G.card_neighborFinset_eq_degree]
    have hx := high outside
    have pos : (contactPositions p x.val).Nonempty := card_pos.mp (by change _ < k at low; omega)
    have shift := protected_single_shell p hp t longest outside pos
    have shell : P.filter (fun y => G.dist x.val y=2) ⊆ univ.filter (fun y => G.dist x.val y=2) :=
      filter_subset_filter _ (subset_univ _)
    have count := (card_le_card shell).trans (quota _)
    change (contactPositions p x.val).card + 1 ≤ (P.filter _).card at shift
    omega
  have outy : y ∉ p.support := fun h => (mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h)
  have bound := protected_half_degree p hp t longest outside outy
    ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1) (quota _) (high outy)
  have := high outside
  change G.degree x.val ≤ 2*(G.neighborFinset x.val \ P).card+1 at bound
  omega
theorem protected_exterior_hamilton_connected (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (room : (p.support.toFinsetᶜ : Finset V).card + 2 ≤ G.secondSmallestDegree)
    (x y : (p.support.toFinsetᶜ : Finset V)) (ne : x ≠ y) :
    ∃ q : (G.induce ((p.support.toFinsetᶜ : Finset V) : Set V)).Walk x y, q.IsHamiltonian := by
  classical
  let E := p.support.toFinsetᶜ
  let H := G.induce (E : Set V)
  apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _ (Graph189TerminalLeafClosure.complete_prescribed x y ne)
  intro i j _ _
  have hi := protected_exterior_minimum p hp t longest low cap i
  have hj := protected_exterior_minimum p hp t longest low cap j
  change G.secondSmallestDegree / 2 ≤ H.degree i at hi
  change G.secondSmallestDegree / 2 ≤ H.degree j at hj
  change E.card+2 ≤ _ at room
  change Fintype.card E+1 ≤ H.degree i + H.degree j
  rw [Fintype.card_coe]
  omega
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem vertex_positions_equiv (p : G.Walk x y) (M : Finset V) (onPath : ∀ z∈M, z∈p.support) :
    ∃ marks : Finset (Fin p.support.length), ∃ e : marks ≃ M,
      ∀ i : marks, p.support[i.val.val]=(e i).val := by
  classical
  let pos (u : M) : Fin p.support.length :=
    ⟨p.support.idxOf u.val,List.idxOf_lt_length_iff.mpr (onPath u.val u.property)⟩
  have eval (u : M) : p.support[(pos u).val] = u.val := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (onPath u.val u.property))
  have inj : Function.Injective pos := by
    intro a b h
    apply Subtype.ext
    calc
      a.val = p.support[(pos a).val] := (eval a).symm
      _ = p.support[(pos b).val] := by rw [h]
      _ = b.val := eval b
  let marks := M.attach.image pos
  let embed (u : M) : marks := ⟨pos u, Finset.mem_image.mpr ⟨u,Finset.mem_attach _ _,rfl⟩⟩
  have bij : Function.Bijective embed := by
    constructor
    · intro a b eq
      exact inj (congrArg Subtype.val eq)
    · intro i
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp i.property
      exact ⟨u,Subtype.ext eq⟩
  let e := Equiv.ofBijective embed bij
  refine ⟨marks,e.symm,?_⟩
  intro i
  have posEq : pos (e.symm i)=i.val := congrArg Subtype.val (e.apply_symm_apply i)
  have value := eval (e.symm i)
  rwa [posEq] at value
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem closed_mem_end {W : Type*} {H : SimpleGraph W} {S : Set W} {a b : W}
    (closed : ∀ u∈S, ∀ v, H.Adj u v → v∈S) (walk : H.Walk a b) (ha : a∈S) : b∈S := by
  induction walk with
  | nil => exact ha
  | cons h q ih => exact ih (closed _ ha _ h)
omit [Fintype V] in
theorem matching_at_buffered_boundary (P K F : Finset V) (apart : Disjoint P K)
    (fP : Disjoint F P) (fK : Disjoint F K)
    (boundary : ∀ u∈K, ∀ v∉K, G.Adj u v → v∈P ∨ v∈F)
    {s : ℕ} (smallP : s ≤ P.card) (smallK : s ≤ K.card)
    (connected : ∀ cut : Finset V, cut.card < s+F.card → (G.induce {u : V | u∉cut}).Connected) :
    ∃ A : Finset V, A⊆P ∧ s ≤ A.card ∧ ∃ f : A ↪ K, ∀ u, G.Adj u.val (f u).val := by
  classical
  let links := fun u : P => K.attach.filter (fun v => G.Adj u.val v.val)
  have hall (T : Finset P) : T.card ≤ (T.biUnion links).card+(Fintype.card P-s) := by
    let A := T.image (fun u : P => u.val)
    let N := T.biUnion links
    let B := N.image (fun v : K => v.val)
    let base := (P \ A) ∪ B
    let cut := base ∪ F
    have aP : A⊆P := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact u.property
    have bK : B⊆K := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
      exact v.property
    have ca : A.card=T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have cb : B.card=N.card := Finset.card_image_of_injective _ Subtype.val_injective
    have tP : T.card ≤ P.card := by simpa using T.card_le_univ
    by_contra! bad
    change (T.biUnion links).card+(Fintype.card P-s) < T.card at bad
    change N.card+(Fintype.card P-s) < T.card at bad
    simp only [Fintype.card_coe] at bad
    have shortBase : base.card < s := by
      have bound := Finset.card_union_le (P \ A) B
      rw [Finset.card_sdiff_of_subset aP,ca,cb] at bound
      change ((P \ A) ∪ B).card < s
      omega
    have short : cut.card < s+F.card := (Finset.card_union_le base F).trans_lt (Nat.add_lt_add_right shortBase _)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (K \ B).card by
      rw [Finset.card_sdiff_of_subset bK,cb]
      omega)
    obtain ⟨vK,vB⟩ := Finset.mem_sdiff.mp hv
    have uA : u.val∈A := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have uSafe : u.val∉cut := by
      intro h
      rcases Finset.mem_union.mp h with core | barrier
      · rcases Finset.mem_union.mp core with h | h
        · exact (Finset.mem_sdiff.mp h).2 uA
        · exact Finset.disjoint_left.mp apart u.property (bK h)
      · exact Finset.disjoint_left.mp fP barrier u.property
    have vSafe : v∉cut := by
      intro h
      rcases Finset.mem_union.mp h with core | barrier
      · rcases Finset.mem_union.mp core with h | h
        · exact Finset.disjoint_left.mp apart (Finset.mem_sdiff.mp h).1 vK
        · exact vB h
      · exact Finset.disjoint_left.mp fK barrier vK
    let H := G.induce {z : V | z∉cut}
    let S : Set {z : V // z∉cut} := {z | z.val∈K}
    have closed : ∀ z∈S, ∀ w, H.Adj z w → w∈S := by
      intro z zk w edge
      change z.val∈K at zk
      change w.val∈K
      by_contra wk
      have ambient : G.Adj z.val w.val := edge
      have wp : w.val∈P := (boundary z.val zk w.val wk ambient).resolve_right
        (fun barrier => w.property (Finset.mem_union_right _ barrier))
      have wa : w.val∈A := by
        by_contra no
        exact w.property (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨wp,no⟩)))
      obtain ⟨t,ht,teq⟩ := Finset.mem_image.mp wa
      let zk' : K := ⟨z.val,zk⟩
      have hit : zk'∈N := Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _,show G.Adj t.val z.val by rw [teq]; exact ambient.symm⟩⟩
      exact z.property (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨zk',hit,rfl⟩)))
    obtain ⟨walk⟩ := (connected cut short).preconnected ⟨v,vSafe⟩ ⟨u.val,uSafe⟩
    have uk := closed_mem_end (S := S) closed walk (show (⟨v,vSafe⟩ : {z : V // z∉cut})∈S from vK)
    exact Finset.disjoint_left.mp apart u.property uk
  obtain ⟨U,wide,f,acceptable⟩ := hall_at_least links s (by simpa using smallP) hall
  let A := U.image (fun u : P => u.val)
  have fromA (z : A) : ∃ u : U, u.val.val=z.val := by
    obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨t,ht⟩,eq⟩
  let pick := fun z : A => (fromA z).choose
  have pickEq (z : A) : (pick z).val.val=z.val := (fromA z).choose_spec
  have pi : Function.Injective pick := by
    intro z w h
    apply Subtype.ext
    exact (pickEq z).symm.trans ((congrArg (fun u : U => u.val.val) h).trans (pickEq w))
  let assign := (⟨pick,pi⟩ : A ↪ U).trans f
  refine ⟨A,?_,?_,assign,?_⟩
  · intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    exact t.property
  · simpa [A,Finset.card_image_of_injective _ Subtype.val_injective] using wide
  · intro z
    have adj := (Finset.mem_filter.mp (acceptable (pick z))).2
    change G.Adj (pick z).val.val (assign z).val at adj
    rwa [pickEq] at adj
omit [Fintype V] in
theorem matching_at_component_boundary (P K : Finset V) (apart : Disjoint P K)
    (boundary : ∀ u∈K, ∀ v∉K, G.Adj u v → v∈P)
    {s : ℕ} (smallP : s ≤ P.card) (smallK : s ≤ K.card)
    (connected : ∀ cut : Finset V, cut.card < s → (G.induce {u : V | u∉cut}).Connected) :
    ∃ A : Finset V, A⊆P ∧ s ≤ A.card ∧ ∃ f : A ↪ K, ∀ u, G.Adj u.val (f u).val := by
  apply matching_at_buffered_boundary P K ∅ apart (by simp) (by simp)
    (fun u hu v hv e => Or.inl (boundary u hu v hv e)) smallP smallK
  simpa using connected
end Graph189ExteriorGap
end

section
open Finset SimpleGraph
namespace Graph189DenseExteriorOrder
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V}
theorem neighbors_on_path (p : G.Walk x y) (W : Finset V)
    (boundary : ∀ w ∈ W, ∀ v, G.Adj w v → v ∉ W → v ∈ p.support)
    {w : V} (hw : w ∈ W) :
    G.degree w+1 ≤ W.card+((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card := by
  classical
  let R := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let P := R.image (fun i => p.support[i.val])
  have sub : insert w (G.neighborFinset w) ⊆ W ∪ P := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact mem_union_left _ hw
    have edge := (G.mem_neighborFinset _ _).mp h
    by_cases vw : v ∈ W
    · exact mem_union_left _ vw
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (boundary w hw v edge vw)
    exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,
      mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using edge.symm⟩,eq⟩)
  have h := (card_le_card sub).trans (card_union_le W P)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at h
  exact h.trans (Nat.add_le_add_left card_image_le _)
end Graph189DenseExteriorOrder
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem protected_contact_witness (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → p.support[t.val] ∈ q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (omits : (p.support.toFinsetᶜ : Finset V).Nonempty)
    {s : ℕ} (s3 : 3 ≤ s) (small : 2*s ≤ G.secondSmallestDegree)
    (room : (p.support.toFinsetᶜ : Finset V).card+s ≤ G.secondSmallestDegree+1) :
    let m := (p.support.toFinsetᶜ : Finset V).card
    let u := G.secondSmallestDegree+1-m
    u ≤ m ∧ (u+1)*m+u ≤ Fintype.card V ∧
      ∀ v ∈ (p.support.toFinsetᶜ : Finset V), u ≤ ((univ : Finset (Fin p.support.length)).filter
        (fun i => G.Adj p.support[i.val] v)).card := by
  classical
  let E := p.support.toFinsetᶜ
  let m := E.card
  let k := G.secondSmallestDegree
  let u := k+1-m
  change m+s ≤ k+1 at room
  change 2*s ≤ k at small
  obtain ⟨v,hv⟩ := omits
  let w : E := ⟨v,hv⟩
  have half := protected_exterior_minimum p hp t longest low cap w
  have upper := (G.induce (E : Set V)).degree_lt_card_verts w
  change (G.induce (E : Set V)).degree w < Fintype.card E at upper
  rw [Fintype.card_coe] at upper
  change _ < m at upper
  change k/2 ≤ (G.induce (E : Set V)).degree w at half
  have enough : u ≤ m := by dsimp [u]; omega
  have su : s ≤ u := by dsimp [u]; omega
  have sm : s ≤ m := by omega
  have sum : m+u=k+1 := by dsimp [u]; omega
  have outside {v : V} (hv : v ∈ E) : v ∉ p.support :=
    fun h => (mem_compl.mp hv) (List.mem_toFinset.mpr h)
  have boundary (w : V) (_ : w ∈ E) (v : V) (_ : G.Adj w v) (hv : v ∉ E) : v ∈ p.support := by
    simpa [E] using hv
  have rows (v : V) (hv : v ∈ E) : u ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] v)).card := by
    have ne : v ≠ p.support[t.val] := fun eq => outside hv (eq ▸ List.getElem_mem _)
    have high := (degree_pair (G:=G) v _ ne).resolve_right (not_le.mpr low)
    have d := Graph189DenseExteriorOrder.neighbors_on_path p E boundary hv
    change k ≤ G.degree v at high
    change G.degree v+1 ≤ m+_ at d
    omega
  have bound := protected_order_of_contacts p hp (List.getElem_mem (l:=p.support) t.isLt) longest E
    (by change 1 < m; omega) (fun _ hv => outside hv)
    (protected_exterior_hamilton_connected p hp t longest low cap (by change m+2 ≤ k; omega))
    (by omega : 0 < u) enough rows
  exact ⟨enough,bound,rows⟩
theorem protected_order_of_exterior_size (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {x y}, ∀ q : G.Walk x y, q.IsPath → p.support[t.val] ∈ q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (omits : (p.support.toFinsetᶜ : Finset V).Nonempty)
    {s : ℕ} (s3 : 3 ≤ s) (small : 2*s ≤ G.secondSmallestDegree)
    (room : (p.support.toFinsetᶜ : Finset V).card+s ≤ G.secondSmallestDegree+1) :
    (s+1)*(G.secondSmallestDegree-s+2) ≤ Fintype.card V+1 := by
  let m := (p.support.toFinsetᶜ : Finset V).card
  let k := G.secondSmallestDegree
  let u := k+1-m
  obtain ⟨enough,bound,_⟩ := protected_contact_witness p hp t longest low cap omits s3 small room
  change m+s ≤ k+1 at room
  change 2*s ≤ k at small
  change u ≤ m at enough
  change (u+1)*m+u ≤ Fintype.card V at bound
  have su : s ≤ u := by dsimp [u]; omega
  have sm : s ≤ m := by omega
  have sum : m+u=k+1 := by dsimp [u]; omega
  change (s+1)*(k-s+2) ≤ Fintype.card V+1
  zify [show s ≤ k by omega] at bound sum ⊢
  have x : 0 ≤ (m:ℤ)-s := by omega
  have y : 0 ≤ (u:ℤ)-s := by omega
  nlinarith only [bound,mul_nonneg x y,sum,congrArg (fun i : ℤ => (s:ℤ)*i) sum]
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem singleton_gap (p : G.Walk x y) (hp : p.IsPath) {z : V}
    (outside : z ∉ p.support) {m : ℕ}
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length+m ≤ p.support.length+1)
    (A J B : List V) (split : p.support=A++J++B)
    (left : ∀ v∈A.getLast?, G.Adj v z) (right : ∀ v∈B.head?, G.Adj z v) :
    m ≤ J.length := by
  let q : G.Walk z z := Walk.nil
  have dis : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  obtain ⟨a,b,r,hr,rs⟩ := splice_support p hp A J B split q (by simp [q]) dis left right
  have count := maximal r hr (by simp [rs,q])
  rw [rs,split] at count
  simp only [q,Walk.support_nil,List.length_append,List.length_singleton] at count
  omega
theorem first_tail (p : G.Walk x y) (hp : p.IsPath)
    {m : ℕ} {z : V} (outside : z ∉ p.support)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length + m ≤ p.support.length+1)
    (i : Fin p.support.length)
    (contact : G.Adj z p.support[i.val]) : m ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := singleton_gap p hp outside maximal [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem last_tail (p : G.Walk x y) (hp : p.IsPath)
    {m : ℕ} {z : V} (outside : z ∉ p.support)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length + m ≤ p.support.length+1)
    (i : Fin p.support.length)
    (contact : G.Adj p.support[i.val] z) : i.val + 1 + m ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := singleton_gap p hp outside maximal (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
theorem inner_gap (p : G.Walk x y) (hp : p.IsPath)
    {m : ℕ} {z : V} (outside : z ∉ p.support)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length + m ≤ p.support.length+1)
    (i j : Fin p.support.length) (hij : i < j)
    (left : G.Adj p.support[i.val] z) (right : G.Adj z p.support[j.val]) :
    i.val+1+m ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := singleton_gap p hp outside maximal _ _ _ split (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
theorem protected_exterior_size_upper (p : G.Walk x y) (hp : p.IsPath) {z : V}
    (outside : z ∉ p.support) (all : ∀ v, v ≠ z → v ∈ p.support)
    (pos : 0 < G.degree z) {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length) :
    1+G.degree z+(G.degree z+1)*(Q.support.toFinsetᶜ : Finset V).card ≤ Fintype.card V := by
  classical
  let m := (Q.support.toFinsetᶜ : Finset V).card
  have size : p.support.length+1=Fintype.card V := by
    have h : insert z p.support.toFinset=univ := by
      ext v
      by_cases e : v=z
      · simp [e]
      · simp [all v e]
    have eq := congrArg Finset.card h
    rwa [card_insert_of_notMem (by simpa using outside),
      List.toFinset_card_of_nodup hp.support_nodup,card_univ] at eq
  have mx {u v} (r : G.Walk u v) (hr : r.IsPath) (contains : z∈r.support) :
      r.support.length + m ≤ p.support.length+1 := by
    have bound := maximal r hr contains
    have total := card_add_card_compl Q.support.toFinset
    rw [List.toFinset_card_of_nodup hQ.support_nodup] at total
    change Q.support.length+m=Fintype.card V at total
    have := Q.length_support
    have := r.length_support
    omega
  let N := G.neighborFinset z
  have onPath (v : V) (hv : v∈N) : v∈p.support :=
    all v ((G.mem_neighborFinset _ _).mp hv).ne.symm
  obtain ⟨marks,e,values⟩ := vertex_positions_equiv p N onPath
  have card : marks.card = G.degree z := by
    have eq : marks.card = N.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr e
    exact eq.trans (G.card_neighborFinset_eq_degree z)
  let j := marks.card-1
  have hj : marks.card = j+1 := by dsimp [j]; omega
  let iso := marks.orderIsoOfFin hj
  let M := marks.orderEmbOfFin hj
  have adj (i : Fin (j+1)) : G.Adj z p.support[(M i).val] := by
    change G.Adj z p.support[(iso i).val.val]
    rw [values (iso i)]
    exact (G.mem_neighborFinset _ _).mp (e (iso i)).property
  have fst := first_tail p hp outside mx (M 0) (adj _)
  have lst := last_tail p hp outside mx (M (Fin.last j)) (adj _).symm
  have spread (i : Fin j) : (M i.castSucc).val+1+m ≤ (M i.succ).val :=
    inner_gap p hp outside mx (M i.castSucc) (M i.succ) (M.strictMono i.castSucc_lt_succ)
      (adj _).symm (adj _)
  have lower (i : Fin (j+1)) : (i.val+1)*m+i.val ≤ (M i).val := by
    induction i using Fin.induction with
    | zero => simpa using fst
    | succ i ih =>
      have step := spread i
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.succ_mul] at ih step ⊢
      omega
  have final := lower (Fin.last j)
  simp only [Fin.val_last] at final
  change 1+G.degree z+(G.degree z+1)*m ≤ _
  rw [←card,hj]
  rw [Nat.succ_mul]
  omega
omit [DecidableRel G.Adj] [DecidableEq V] in
theorem exists_longest_through (G : SimpleGraph V) (z : V) :
    ∃ a b, ∃ Q : G.Walk a b, Q.IsPath ∧ ∃ t : Fin Q.support.length,
      Q.support[t.val] = z ∧
        ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length := by
  classical
  let Good (n : ℕ) := ∃ a b, ∃ Q : G.Walk a b, Q.IsPath ∧ z ∈ Q.support ∧ Q.length=n
  have base : Good 0 := ⟨z,z,.nil,by simp,by simp,rfl⟩
  obtain ⟨a,b,Q,hQ,mem,sz⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  refine ⟨a,b,Q,hQ,⟨i,hi⟩,eq,?_⟩
  intro u v r hr member
  rw [sz]
  have len := r.length_support
  have bound := hr.support_nodup.length_le_card
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,member,rfl⟩)
theorem protected_size_of_traceable_deletion (z : V) (pos : 0 < G.degree z)
    {x y : {v : V | v ≠ z}} (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian)
    {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length) :
    1+G.degree z+(G.degree z+1)*(Q.support.toFinsetᶜ : Finset V).card ≤ Fintype.card V := by
  let e := Embedding.induce (G:=G) {v : V | v ≠ z}
  apply protected_exterior_size_upper (p.map e.toHom) (hp.isPath.map e.injective) _ _ pos Q hQ maximal
  · rw [Walk.support_map]
    intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    exact v.property eq
  · intro v ne
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨v,ne⟩,hp.mem_support _,rfl⟩
theorem protected_size_under_base_failure (z : V) (pos : 0 < G.degree z)
    {x y : {v : V | v ≠ z}} (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian)
    {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length)
    {s k : ℕ} (sk : s ≤ k) (sd : s ≤ G.degree z)
    (failure : Fintype.card V+1 < (s+1)*(k-s+2)) :
    (Q.support.toFinsetᶜ : Finset V).card+s ≤ k := by
  let m := (Q.support.toFinsetᶜ : Finset V).card
  have lower := protected_size_of_traceable_deletion z pos p hp Q hQ maximal
  change 1+G.degree z+(G.degree z+1)*m ≤ _ at lower
  change m+s ≤ k
  by_contra! small
  have cmp := Nat.mul_le_mul (Nat.add_le_add_right sd 1)
    (show k-s+2 ≤ m+1 by omega)
  rw [show (G.degree z+1)*(m+1) = (G.degree z+1)*m+(G.degree z+1) from Nat.mul_succ _ _] at cmp
  omega
end Graph189ExteriorGap
end

section
open Finset SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order_of_traceable_low_deletion (z : V)
    (low : G.degree z < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (nontrace : ¬ Traceable G)
    {x y : {v : V | v ≠ z}} (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian)
    {s : ℕ} (s3 : 3 ≤ s) (small : 2*s ≤ G.secondSmallestDegree) (sd : s ≤ G.degree z) :
    (s+1)*(G.secondSmallestDegree-s+2) ≤ Fintype.card V+1 := by
  classical
  by_contra! fail
  obtain ⟨a,b,Q,hQ,t,eq,maximal⟩ := exists_longest_through G z
  have size := protected_size_under_base_failure z (by omega) p hp Q hQ maximal
    (by omega : s ≤ G.secondSmallestDegree) sd fail
  have out : (Q.support.toFinsetᶜ : Finset V).Nonempty := by
    by_contra empty
    apply nontrace
    refine ⟨a,b,Q,hQ.isHamiltonian_of_mem (fun v => ?_)⟩
    by_contra absent
    exact empty ⟨v,by simpa using absent⟩
  have bound := protected_order_of_exterior_size Q hQ t (fun q hq h => maximal q hq (eq ▸ h))
    (eq ▸ low) cap out s3 small (by omega)
  omega
end Graph189ExteriorGap
end

section
open SimpleGraph
namespace Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem low_of_traceable_minimum_deletion (hk : 5 ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (nontrace : ¬ Traceable G) (z : V)
    (minimum : G.degree z=G.minDegree) {x y : {v : V | v ≠ z}}
    (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian) :
    G.degree z < G.secondSmallestDegree := by
  classical
  by_contra! high
  have all (v : V) : G.secondSmallestDegree < 2*G.degree v := by
    have h := G.minDegree_le_degree v
    rw [←minimum] at h
    omega
  let inc := (Embedding.induce (G:=G) {v : V | v ≠ z}).toHom
  have gap := high_min_all_paths_gap nontrace hk cap all _ _ (p.map inc) (hp.isPath.map Subtype.val_injective)
  rw [Walk.support_map,List.length_map,hp.length_support] at gap
  have one : Fintype.card {v : V | v ≠ z}=Fintype.card V-1 := by
    change Fintype.card {v : V // ¬ v=z} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [one] at gap
  omega
end Graph189ExteriorDegreeCycle
end

section
open SimpleGraph Finset
namespace Graph189CutSides
variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem connectivity_le_degree (z : V) : G.vertexConnectivity ≤ G.degree z := by
  classical
  let S := G.neighborFinset z
  have sz : S.card=G.degree z := G.card_neighborFinset_eq_degree z
  have convention : G.vertexConnectivity ≤ Fintype.card V-1 := by
    unfold vertexConnectivity
    rw [if_neg (not_le.mpr (Fintype.one_lt_card (α:=V)))]
    exact Nat.sInf_le ⟨univ.erase z,by simp,Or.inr (by simp)⟩
  by_contra! fail
  have conn := connected_after_smaller_deletion (G:=G) S (sz ▸ fail)
  let W := {v : V | v ∉ S}
  let z' : W := ⟨z, show z ∉ G.neighborFinset z by simp⟩
  have card : 1 < Fintype.card W := by
    have same : W = ((Sᶜ : Finset V) : Set V) := by ext v; simp [W]
    rw [Fintype.card_congr (Set.equivOfEq same)]
    change 1 < Fintype.card (Sᶜ : Finset V)
    rw [Fintype.card_coe,Finset.card_compl]
    omega
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨w,edge⟩ := conn.preconnected.exists_adj_of_nontrivial z'
  exact w.property ((G.mem_neighborFinset z w.val).mpr edge)
end Graph189CutSides
end

section
open SimpleGraph Finset Graph189UniversalCycle
namespace Graph189RotationLinked
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order_of_core {l d : ℕ} (three : 3 ≤ l) (conn : l ≤ G.vertexConnectivity) (min : l ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle)
    (longest : ∀ b (q : G.Walk b b), q.IsCycle → q.length ≤ C.length)
    (core : Graph189ExteriorCore.Core (G.induce {v : V | v∉C.support}) d) (enough : l ≤ d) :
    (l+1)*(G.minDegree-l+2)-1 ≤ Fintype.card V := by
  classical
  have linked := of_minimum (G:=core.graph) core.root three (fun w => enough.trans (core.degree w))
  exact OMA.BondyK.graph189_order_of_linked (by omega) min (fun S h =>
    Graph189CutSides.connected_after_smaller_deletion S (h.trans_le conn)) C hC longest
    (Graph189LinkedExterior.map core.hom core.injective linked)
theorem minimum_order (w : V) (minw : G.degree w=G.minDegree)
    (notTrace : ¬Traceable G)
    (notH : ¬∃ a b, ∃ p : (G.induce {x : V | x≠w}).Walk a b, p.IsHamiltonian)
    (cap : EvenBoundRight G)
    {l : ℕ} (three : 3 ≤ l) (conn : l≤(completeAt G w).vertexConnectivity)
    (enough : 2*l+1 ≤ G.secondSmallestDegree) :
    (l+1)*(G.secondSmallestDegree-l+2)-1 ≤ Fintype.card V := by
  classical
  let K := completeAt G w
  have mindeg := secondDegree_le_completeAt_minDegree (G:=G) w minw
  change G.secondSmallestDegree ≤ K.minDegree at mindeg
  have two (v : V) : 2 ≤ K.degree v := by have := K.minDegree_le_degree v; omega
  obtain ⟨a,R,hR,_⟩ := Graph189ExteriorDegreeCycle.cycle_of_degree (G:=K) w (d:=2) (by decide) two
  obtain ⟨a,C,hC,mx⟩ := Graph189ExteriorDegreeCycle.exists_longest_cycle K ⟨a,R,hR⟩
  obtain ⟨core⟩ := Graph189ExteriorDegreeCycle.minimum_completion_exterior_core w minw C hC mx notTrace notH cap (by omega)
  have lower := order_of_core (G:=K) three conn (by omega) C hC mx core (by omega)
  have cmp := Nat.mul_le_mul_left (l+1) (show G.secondSmallestDegree-l+2 ≤ K.minDegree-l+2 by omega)
  omega
theorem base_order (notTrace : ¬Traceable G)
    (cap : EvenBoundRight G)
    {l : ℕ} (three : 3 ≤ l) (conn : l ≤ G.vertexConnectivity)
    (enough : 2*l+1 ≤ G.secondSmallestDegree) :
    (l+1)*(G.secondSmallestDegree-l+2) ≤ Fintype.card V+1 := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  by_cases deletion : ∃ u v, ∃ p : (G.induce {v : V | v≠z}).Walk u v, p.IsHamiltonian
  · obtain ⟨u,v,p,hp⟩ := deletion
    have low := Graph189ExteriorDegreeCycle.low_of_traceable_minimum_deletion (by omega) cap notTrace z hz.symm p hp
    exact Graph189ExteriorGap.order_of_traceable_low_deletion z low cap notTrace p hp three
      (by omega) (conn.trans (Graph189CutSides.connectivity_le_degree z))
  have order := minimum_order z hz.symm notTrace deletion cap three (conn.trans (completeAt_connectivity z)) enough
  omega
end Graph189RotationLinked
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
theorem order_of_three_selected (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (maximal : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (E W : Finset V) (outside : ∀ a∈E, a∉p.support)
    (many : 3 ≤ W.card)
    (contacts : ∀ a∈W, 3 ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] a)).card)
    (paths : ∀ a b : W, a≠b → ExteriorRoute p a.val b.val E.card) :
    4*E.card+3 ≤ Fintype.card V := by
  classical
  obtain ⟨M,sz,f,attached⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p W 3 many contacts
  let A := M.orderEmbOfFin (show M.card=2+1 from sz)
  let B := M.orderIsoOfFin sz
  let T (i : Fin 3) := f (B i)
  have inj : Function.Injective T := f.injective.comp B.injective
  have touch (i : Fin 3) : G.Adj p.support[(A i).val] (T i).val := attached (B i)
  have inner (i : Fin 2) : ExteriorRoute p (T i.castSucc).val (T i.succ).val E.card :=
    paths _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
  have before := paths (T 1) (T 0) (inj.ne (by decide))
  have after := paths (T (Fin.last 2)) (T 0) (inj.ne (by decide))
  have bound := protected_matched_route_order p hp t maximal A (fun i => (T i).val) touch inner
    ⟨_,before⟩ ⟨_,after⟩
  have total := card_outside_add_path p hp E outside
  change 3*(E.card+1) ≤ p.support.length at bound
  omega
end Graph189ExteriorGap
end

section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
def fillInside (W : Finset V) : SimpleGraph V where
  Adj x y := x∈W ∧ y∈W ∧ x≠y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩
theorem degree_in_filled {H : SimpleGraph V} [DecidableRel H.Adj] (W : Finset V)
    {v : V} (hv : v∈W) (all : fillInside W ≤ H) : W.card ≤ H.degree v + 1 := by
  classical
  have incl : W.erase v ⊆ H.neighborFinset v := by
    intro x hx
    obtain ⟨hneq, hxW⟩ := Finset.mem_erase.mp hx
    simp only [SimpleGraph.mem_neighborFinset]
    exact all ⟨hv,hxW,hneq.symm⟩
  have card := Finset.card_le_card incl
  rw [Finset.card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree] at card
  omega
theorem exterior_one_low {G : SimpleGraph V} [DecidableRel G.Adj] (low u v : V) (huv : u≠v)
    (minimum : ∀ z, 3 ≤ G.degree z)
    (high : ∀ z, z≠low → Fintype.card V+1 ≤ 2*G.degree z) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let W := Finset.univ.erase low
  let H := G⊔fillInside W
  have inc : G ≤ H := le_sup_left
  apply prescribed_of_supergraph inc
  · intro a b h hn
    rcases h with h | h
    · exact (hn h).elim
    · have ha := high a (Finset.mem_erase.mp h.1).1
      have hb := high b (Finset.mem_erase.mp h.2.1).1
      omega
  apply prescribed_of_supergraph (le_top : H≤⊤) _ (complete_prescribed u v huv)
  intro a b hab hnot
  have hne : a≠b := (top_adj _ _).mp hab
  have upper (z : V) (hz : z≠low) : Fintype.card V ≤ H.degree z+2 := by
    have hm : z∈W := by simp [W,hz]
    have hr := degree_in_filled W hm (show fillInside W ≤ H from le_sup_right)
    have wc : W.card = Fintype.card V-1 := by simp [W,Finset.card_erase_of_mem]
    omega
  have min (z : V) : 3 ≤ H.degree z := (minimum z).trans (degree_le_of_le inc)
  by_cases ha : a=low
  · have hb : b≠low := fun h => hne (ha.trans h.symm)
    have := upper b hb
    have := min a
    omega
  · have := upper a ha
    have := min b
    omega
end Graph189TerminalLeafClosure
end

section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem endpoint_degree_gain (G : SimpleGraph V) [DecidableRel G.Adj] (u v a : V)
    (endpoint : a=u ∨ a=v) :
    G.degree a+1 ≤ (terminalLeaves G u v).degree (.inl a) := by
  classical
  obtain ⟨l,attached⟩ : ∃ l : Bool, (terminalLeaves G u v).Adj (.inl a) (.inr l) := by
    rcases endpoint with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let core := (G.neighborFinset a).image (Sum.inl : V → V⊕Bool)
  have absent : Sum.inr l∉core := by simp [core]
  have incl : insert (.inr l) core ⊆ (terminalLeaves G u v).neighborFinset (.inl a) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hc
    · exact ((terminalLeaves G u v).mem_neighborFinset _ _).mpr attached
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
      simp only [SimpleGraph.mem_neighborFinset] at hb ⊢
      exact hb
  have count := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem absent,show core.card=G.degree a from
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)] at count
  exact count
theorem prescribed_of_incident_edge {G : SimpleGraph V} [DecidableRel G.Adj] {u v a b : V}
    (distinct : a≠b) (missing : ¬G.Adj a b)
    (incident : (a=u ∨ a=v) ∨ (b=u ∨ b=v))
    (degree : Fintype.card V ≤ G.degree a+G.degree b)
    (path : ∃ p : (G⊔edge a b).Walk u v, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨p,hp⟩ := path
  have aug := leaf_traceable_of_prescribed hp
  rw [terminalLeaves_sup_edge] at aug
  apply prescribed_of_leaf_traceable
  apply Graph189.traceable_of_sup_edge (G := terminalLeaves G u v) (x := .inl a) (y := .inl b)
  · exact fun h => distinct (Sum.inl.inj h)
  · exact missing
  · have ha := core_degree_le G u v a
    have hb := core_degree_le G u v b
    simp only [Fintype.card_sum,Fintype.card_bool]
    rcases incident with atA | atB
    · have := endpoint_degree_gain G u v a atA
      omega
    · have := endpoint_degree_gain G u v b atB
      omega
  · exact aug
theorem add_edge_degree_gain (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (distinct : a≠b)
    (missing : ¬G.Adj a b) : G.degree a+1 ≤ (G⊔edge a b).degree a := by
  classical
  have inc : insert b (G.neighborFinset a) ⊆ (G⊔edge a b).neighborFinset a := by
    intro z hz
    simp only [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | inside
    · exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,distinct⟩)
    · exact Or.inl ((G.mem_neighborFinset _ _).mp inside)
  have card := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem (fun h => missing ((G.mem_neighborFinset _ _).mp h))] at card
  exact card
end Graph189TerminalLeafClosure
end

section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem prescribed_of_simplicial (x y : V) (ne : x≠y)
    (half : ∀ v, Fintype.card V ≤ 2*G.degree v)
    (clique : ∀ a b, G.Adj x a → G.Adj x b → a≠b → G.Adj a b) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  suffices all : ∀ J : SimpleGraph V, G ≤ J → ∃ p : J.Walk x y, p.IsHamiltonian by
    exact all G le_rfl
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
    intro incl
    by_cases universal : ∀ a, x≠a → J.Adj x a
    · apply prescribed_of_supergraph (H:=⊤) le_top _ (complete_prescribed x y ne)
      intro a b hab missing
      have ax : x≠a := by rintro rfl; exact missing (universal b hab.ne)
      have bx : x≠b := by rintro rfl; exact missing (universal a hab.ne.symm).symm
      have gain (v : V) (dv : x≠v) (old : ¬G.Adj x v) : G.degree v+1 ≤ J.degree v := by
        have sub : insert x (G.neighborFinset v) ⊆ J.neighborFinset v := by
          intro z hz
          rcases mem_insert.mp hz with rfl|h
          · exact (J.mem_neighborFinset _ _).mpr (universal v dv).symm
          · exact (J.mem_neighborFinset _ _).mpr (incl ((G.mem_neighborFinset _ _).mp h))
        have count := card_le_card sub
        rw [card_insert_of_notMem (fun h => old ((G.mem_neighborFinset _ _).mp h).symm)] at count
        exact count
      have da := degree_le_of_le (v:=a) incl
      have db := degree_le_of_le (v:=b) incl
      have ha := half a
      have hb := half b
      by_cases old : G.Adj x a
      · have lost : ¬G.Adj x b := fun h => missing (incl (clique a b old h hab.ne))
        have := gain b bx lost
        omega
      · have := gain a ax old
        omega
    · push_neg at universal
      obtain ⟨a,ax,missing⟩ := universal
      have strict : J < J⊔edge x a := by
        apply lt_of_le_of_ne le_sup_left
        intro same
        have added : (J⊔edge x a).Adj x a :=
          Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ax⟩)
        exact missing (same.symm ▸ added)
      have dx := degree_le_of_le (v:=x) incl
      have da := degree_le_of_le (v:=a) incl
      have hx := half x
      have ha := half a
      exact prescribed_of_incident_edge ax missing (Or.inl (Or.inl rfl)) (by omega)
        (ih _ strict (incl.trans le_sup_left))
theorem prescribed_of_two_exceptions {d : ℕ} (order : Fintype.card V=2*d) (three : 3 ≤ d)
    (half : ∀ v, d ≤ G.degree v) (L : Finset V) (few : L.card≤2)
    (better : ∀ v∉L, d < G.degree v) (x y : V) (ne : x≠y) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  let K : SimpleGraph V := {
    Adj a b := G.Adj a b ∨ (a≠b ∧ (a∉L ∨ b∉L))
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm)
      (fun h => Or.inr ⟨h.1.symm,h.2.symm⟩)⟩
    loopless := ⟨fun a h => h.elim (G.irrefl) (fun h => h.1 rfl)⟩ }
  have incl : G ≤ K := fun _ _ h => Or.inl h
  apply prescribed_of_supergraph (H:=K) incl
  · intro a b h missing
    obtain ⟨_,ha|hb⟩ := h.resolve_left missing
    · have := better a ha
      have := half b
      omega
    · have := better b hb
      have := half a
      omega
  apply prescribed_of_supergraph (H:=⊤) le_top _ (complete_prescribed x y ne)
  intro a b hab missing
  have inA : a∈L := by by_contra h; exact missing (Or.inr ⟨hab.ne,Or.inl h⟩)
  have inB : b∈L := by by_contra h; exact missing (Or.inr ⟨hab.ne,Or.inr h⟩)
  have near (v : V) (inside : v∈L) : (Lᶜ : Finset V).card ≤ K.degree v := by
    apply card_le_card
    intro z hz
    have out := mem_compl.mp hz
    exact (K.mem_neighborFinset _ _).mpr (Or.inr ⟨fun h => out (h ▸ inside),Or.inr out⟩)
  have x1 := near a inA
  have x2 := near b inB
  rw [card_compl] at x1 x2
  omega
end Graph189TerminalLeafClosure
end

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
theorem adjacent_of_odd_equality (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (longest : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    {a b c : V} (ha : a∉p.support) (hb : b∉p.support) (hc : c∉p.support)
    (ab : G.Adj a b) (ac : G.Adj a c) (diff : b≠c) {d : ℕ}
    (degreeA : 2*d+1 ≤ G.degree a) (degreeB : 2*d+1 ≤ G.degree b)
    (size : (G.neighborFinset a \ p.support.toFinset).card=d)
    (quota : (univ.filter (fun w => G.dist a w=2)).card≤2*d+1) : G.Adj b c := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a \ P
  let C := (G.neighborFinset b \ P) ∩ G.neighborFinset a
  have bound := protected_exterior_contact_degree p hp t longest ha hb ab quota
  change (G.neighborFinset a ∩ P).card + G.degree b ≤ 2*d+1+2+C.card at bound
  have parts := card_sdiff_add_card_inter (G.neighborFinset a) P
  rw [G.card_neighborFinset_eq_degree] at parts
  change A.card+(G.neighborFinset a ∩ P).card=G.degree a at parts
  change A.card=d at size
  have memB : b∈A := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,fun h => hb (List.mem_toFinset.mp h)⟩
  have memC : c∈A := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ac,fun h => hc (List.mem_toFinset.mp h)⟩
  have incl : C ⊆ A.erase b := by
    intro z hz
    obtain ⟨hzB,hzA⟩ := mem_inter.mp hz
    obtain ⟨bz,off⟩ := mem_sdiff.mp hzB
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp bz).ne.symm,mem_sdiff.mpr ⟨hzA,off⟩⟩
  have erased := card_erase_add_one memB
  have eq : C=A.erase b := eq_of_subset_of_card_le incl (by omega)
  have common : c∈C := eq ▸ mem_erase.mpr ⟨diff.symm,memC⟩
  exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp common).1).1
end Graph189ExteriorGap
end

section
open SimpleGraph Finset Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
theorem extreme_two_routes (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : EvenBoundRight G)
    (large : 7 ≤ G.secondSmallestDegree) (order : Fintype.card V ≤ 3*G.secondSmallestDegree+1)
    (size : (p.support.toFinsetᶜ : Finset V).card+1=G.secondSmallestDegree) :
    let E := (p.support.toFinsetᶜ : Finset V)
    ∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian := by
  classical
  let P := p.support.toFinset
  let E := (Pᶜ : Finset V)
  let F := G.induce (E : Set V)
  let k := G.secondSmallestDegree
  let d := k/2
  change E.card+1=k at size
  change 7 ≤ k at large
  change Fintype.card V ≤ 3*k+1 at order
  change ∀ x y : E, x≠y → ∃ q : F.Walk x y, q.IsHamiltonian
  have half (a : E) : d ≤ F.degree a := protected_exterior_minimum p hp t mx low cap a
  have nE : Fintype.card E=E.card := Fintype.card_coe E
  by_cases enough : E.card+1 ≤ 2*d
  · intro x y ne
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (H:=⊤) le_top _ (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro a b _ _
    have h := half a
    have h' := half b
    change Fintype.card E+1 ≤ F.degree a+F.degree b
    omega
  have odd : k=2*d+1 := by dsimp [d] at *; omega
  have count : Fintype.card E=2*d := by omega
  have out (a : V) (h : a∈E) : a∉p.support := by simpa [E,P] using h
  have high (a : V) (h : a∈E) : k ≤ G.degree a :=
    (degree_pair (G:=G) a p.support[t.val] (fun e => out a h (e ▸ List.getElem_mem _))).resolve_right (not_le.mpr low)
  have internal (a : E) : F.degree a=(G.neighborFinset a.val \ P).card := by
    rw [show F.degree a = _ from degree_induce_filter (E : Set V) a]
    congr 1
    ext b
    simp [E]
  let W := E.filter (fun a => (G.neighborFinset a \ P).card=d)
  let incl : W ↪ E := ⟨fun a => ⟨a.val,(mem_filter.mp a.property).1⟩,
    fun a b h => Subtype.ext (congrArg (fun i : E => i.val) h)⟩
  let L : Finset E := univ.map incl
  by_cases many : 3 ≤ W.card
  · exfalso
    have rows (a : V) (h : a∈W) : 3 ≤ ((univ : Finset (Fin p.support.length)).filter
        (fun i => G.Adj p.support[i.val] a)).card := by
      let A := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] a)
      have sub : G.neighborFinset a ∩ P ⊆ A.image (fun i => p.support[i.val]) := by
        intro b hb
        obtain ⟨ab,mem⟩ := mem_inter.mp hb
        obtain ⟨j,hj,val⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp mem)
        exact mem_image.mpr ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,by simpa [val] using ((G.mem_neighborFinset _ _).mp ab).symm⟩,val⟩
      have enough := (card_le_card sub).trans card_image_le
      have degree := high a (mem_filter.mp h).1
      have eq := (mem_filter.mp h).2
      have parts := card_sdiff_add_card_inter (G.neighborFinset a) P
      rw [G.card_neighborFinset_eq_degree] at parts
      change 3 ≤ A.card
      omega
    have route (a b : W) (diff : a≠b) : ExteriorRoute p a.val b.val E.card := by
      have clique (c e : E) (ac : F.Adj (incl a) c) (ae : F.Adj (incl a) e) (ne : c≠e) : F.Adj c e := by
        have exactQ : (univ.filter (fun w => G.dist a.val w=2)).card ≤ 2*d+1 := by
          let T := univ.filter (fun w => G.dist a.val w=2)
          have short : a.val ∉ T := by simp [T]
          have sub : insert a.val T ⊆ univ.filter (fun w => Even (G.dist a.val w)) := by
            intro w hw
            rcases mem_insert.mp hw with rfl | h
            · simp
            · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
          have h := (card_le_card sub).trans (cap a.val)
          rw [card_insert_of_notMem short] at h
          change T.card+1 ≤ k+1 at h
          change T.card ≤ 2*d+1
          omega
        exact adjacent_of_odd_equality p hp t mx (out _ (incl a).property) (out _ c.property) (out _ e.property)
          ac ae (fun eq => ne (Subtype.ext eq)) (odd ▸ high _ (incl a).property) (odd ▸ high _ c.property)
          (mem_filter.mp a.property).2 exactQ
      obtain ⟨q,hq⟩ := Graph189TerminalLeafClosure.prescribed_of_simplicial (G:=F) (incl a) (incl b)
        (incl.injective.ne diff) (fun v => by
          change Fintype.card E ≤ 2*F.degree v
          rw [count]
          exact Nat.mul_le_mul_left 2 (half v)) clique
      exact route_of_induced_hamilton p E out hq
    have bound := order_of_three_selected p hp t mx E W out many rows route
    omega
  · have few : L.card≤2 := by simp [L]; omega
    have better (a : E) (notin : a∉L) : d < F.degree a := by
      have h := half a
      by_contra! no
      apply notin
      have eq := internal a
      let v : W := ⟨a.val,mem_filter.mpr ⟨a.property,by omega⟩⟩
      exact mem_map.mpr ⟨v,mem_univ _,Subtype.ext rfl⟩
    exact Graph189TerminalLeafClosure.prescribed_of_two_exceptions count (by omega) half L few better
end Graph189ExteriorGap
end
