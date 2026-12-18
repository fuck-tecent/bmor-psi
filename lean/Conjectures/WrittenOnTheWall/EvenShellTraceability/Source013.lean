import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source012

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
structure Saturated {a b : V} (p : G.Walk a b) (C : Finset V) (k : ℕ) : Prop where
  small : C.card+2 ≤ k
  spare : p.support.toFinsetᶜ.card ≤ C.card+1
  clique : G.IsClique (C:Set V)
  marks : ∃A : Finset (Fin p.support.length), A.card=k+1-C.card ∧
    (∀v∈C,k ≤ G.degree v → ∀i : Fin p.support.length,G.Adj p.support[i.val] v ↔ i∈A) ∧
    ∀v∈C,∀i : Fin p.support.length,G.Adj p.support[i.val] v → i∈A
theorem dense_clique_of_size {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (dense : ∀v∈C,k ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5) (small : C.card+2 ≤ k)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) : Saturated p C k := by
  classical
  obtain ⟨r⟩ := dense_component_routes h lo quota minimum uniqueLow dense
  obtain ⟨many,_,low,_,upperM⟩ := dense_exterior_census h r small lo upper quota minimum uniqueLow gap
  let H := C.filter (fun v => k ≤ G.degree v)
  let E := p.support.toFinsetᶜ
  let s := k+1-C.card
  have subE : C⊆E := fun v vc => mem_compl.mpr (fun on => h.outside _ vc (List.mem_toFinset.mp on))
  have spare : (E \ C).card≤1 := card_le_one_iff.mpr (by
    intro u v hu hv
    exact uniqueLow _ _ (low u (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2) (low v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2))
  have total := card_sdiff_add_card_eq_card subE
  have rows (v : V) (vh : v∈H) : s≤((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] v)).card := by
    have bound := Graph189DenseExteriorOrder.neighbors_on_path p C
      (fun u uc y e out => by by_contra miss; exact out (h.closed u uc y e miss)) (mem_filter.mp vh).1
    have high := (mem_filter.mp vh).2
    dsimp [s]; omega
  obtain ⟨A,count,links,cover⟩ := common_contacts h r (s:=s) (by dsimp [s]; omega) H
    (filter_subset _ _) many rows upperM
  refine ⟨small,by change E.card ≤ C.card+1; omega,?_,
    ⟨A,count,fun v vc high => links v (mem_filter.mpr ⟨vc,high⟩),cover⟩⟩
  let B := A.image (fun i : Fin p.support.length => p.support[i.val])
  have bsize : B.card ≤ s := card_image_le.trans count.le
  have universal (u : V) (uc : u∈C) (high : k ≤ G.degree u) (v : V) (vc : v∈C) (ne : u≠v) : G.Adj u v := by
    let W := C.erase u ∪ B
    have sub : G.neighborFinset u⊆W := by
      intro z hz
      have edge := (G.mem_neighborFinset _ _).mp hz
      by_cases zc : z∈C
      · exact mem_union_left _ (mem_erase.mpr ⟨edge.ne.symm,zc⟩)
      have on : z∈p.support := by by_contra miss; exact zc (h.closed u uc z edge miss)
      obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp on
      let j : Fin p.support.length := ⟨i,valid⟩
      have marked := cover u uc j (by simpa [j,eq] using edge.symm)
      exact mem_union_right _ (mem_image.mpr ⟨j,marked,eq⟩)
    have union := card_union_le (C.erase u) B
    have er := card_erase_add_one uc
    have du := G.card_neighborFinset_eq_degree u
    have size : W.card ≤ G.degree u := by
      change W.card ≤ _ at union
      dsimp [s] at bsize
      omega
    have eq := eq_of_subset_of_card_le sub (size.trans_eq du.symm)
    exact (G.mem_neighborFinset _ _).mp (eq ▸ mem_union_left _ (mem_erase.mpr ⟨ne.symm,vc⟩))
  intro u uc v vc ne
  by_cases hu : k ≤ G.degree u
  · exact universal u uc hu v vc ne
  have hv : k ≤ G.degree v := by by_contra! miss; exact ne (uniqueLow _ _ (by omega) miss)
  exact (universal v vc hv u uc ne.symm).symm
theorem dense_clique {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (h : Chosen p C k)
    (dense : ∀v∈C,k ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5) (conn : 3 ≤ G.vertexConnectivity)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) : Saturated p C k := by
  obtain ⟨x,xc,xh⟩ := h.high
  have half := xh.trans (internal_half h xc xh (quota _) minimum uniqueLow)
  have deg := card_le_card (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=C))
  obtain ⟨r⟩ := dense_component_routes h lo quota minimum uniqueLow dense
  have small := dense_component_size h r (by omega) upper lo (fun cut lt =>
    Graph189CutSides.connected_after_smaller_deletion cut (by omega))
  exact dense_clique_of_size h dense lo upper small quota minimum uniqueLow gap
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem max_parts (U : Finset V) : ∃F : V→Finset V,Partition G U F ∧
    ∀K : V→Finset V,Partition G U K → score K ≤ score F := by
  classical
  let good := (univ : Finset (V→Finset V)).filter (Partition G U)
  let first (i : V) : Finset V := if i∈U then {i} else ∅
  have singleton : Partition G U first := by
    constructor
    · intro v
      constructor
      · intro vu; exact ⟨v,by simp [first,vu]⟩
      rintro ⟨i,hi⟩
      by_cases mem : i∈U <;> simp_all [first]
    · intro i j ne
      dsimp [first]; split_ifs <;> simp_all
    · intro i u v
      have left := u.property
      have right := v.property
      have eq : u=v := by
        apply Subtype.ext
        by_cases mem : i∈U <;> simp_all [first]
      subst v; exact Reachable.refl _
  obtain ⟨F,hF,maximal⟩ := good.exists_max_image score ⟨first,mem_filter.mpr ⟨mem_univ _,singleton⟩⟩
  exact ⟨F,(mem_filter.mp hF).2,fun K hk => maximal K (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
theorem chosen_of_small_exterior {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (mx : ∀{i j},∀q : G.Walk i j,q.IsPath → q.length ≤ p.length) {k : ℕ}
    (size : p.support.toFinsetᶜ.card+1 ≤ k) (wo : w∉p.support) (wh : k ≤ G.degree w)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v) :
    ∃D : Finset V,Chosen p D k ∧ w∈D ∧ ∀v,v∉p.support → k ≤ G.degree v → v∈D := by
  classical
  let E := p.support.toFinsetᶜ
  obtain ⟨F,part,best⟩ := max_parts (G:=G) E
  have off (i v : V) (vi : v∈F i) : v∉p.support :=
    fun on => mem_compl.mp ((part.cover _).mpr ⟨i,vi⟩) (List.mem_toFinset.mpr on)
  have covered (v : V) (vo : v∉p.support) : ∃i,v∈F i := (part.cover _).mp
    (mem_compl.mpr (fun mem => vo (List.mem_toFinset.mp mem)))
  have closed (i x : V) (xi : x∈F i) (y : V) (e : G.Adj x y) (yo : y∉p.support) : y∈F i := by
    obtain ⟨j,yj⟩ := covered y yo
    exact (same_part part best xi yj e).symm ▸ yj
  have large (i v : V) (vi : v∈F i) (high : k ≤ G.degree v) : k≤2*(F i).card := by
    have half := (high_exterior_half p hp mx (off i v vi) (quota _) high minimum uniqueLow).2
    have sub : G.neighborFinset v \ p.support.toFinset ⊆ F i := by
      intro z hz
      exact closed i v vi z ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1)
        (fun on => (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr on))
    have := card_le_card sub
    omega
  obtain ⟨i,wi⟩ := covered w wo
  have unique (v : V) (vo : v∉p.support) (high : k ≤ G.degree v) : v∈F i := by
    obtain ⟨j,vj⟩ := covered v vo
    by_cases eq : i=j
    · exact eq.symm ▸ vj
    have sub : F i∪F j⊆E := by
      intro z hz
      exact (part.cover _).mpr ((mem_union.mp hz).elim (fun m => ⟨i,m⟩) (fun m => ⟨j,m⟩))
    have both := card_le_card sub
    rw [card_union_of_disjoint (part.separate _ _ eq)] at both
    have left := large i w wi wh
    have right := large j v vj high
    change E.card+1 ≤ k at size
    omega
  refine ⟨F i,⟨hp,mx,part.connected i,off i,closed i,⟨w,wi,wh⟩,?_⟩,wi,unique⟩
  intro x xi _ t lt rt
  obtain ⟨valid,right⟩ := (mem_contactPositions p x _).mp rt
  have left := ((mem_contactPositions p x _).mp lt).2
  let y := p.getVert (t+1)
  change G.degree y < k
  by_contra! high
  obtain ⟨u,v,q,hq,len,swap⟩ := swap_contact_midpoint p hp (off i x xi) t valid left right
  have yon : y∈p.support.toFinset := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have ne : x≠y := fun eq => off i x xi (eq ▸ List.mem_toFinset.mp yon)
  have newE : q.support.toFinsetᶜ=insert y (E.erase x) := by
    ext z
    rw [swap]
    simp only [E,mem_compl,mem_insert,mem_erase]
    change (¬(z=x ∨ z≠y ∧ z∈p.support.toFinset)) ↔ z=y ∨ z≠x ∧ z∉p.support.toFinset
    grind
  have yo : y∉q.support := fun on => mem_compl.mp (newE ▸ mem_insert_self _ _) (List.mem_toFinset.mpr on)
  obtain ⟨⟨z,zo,edge,zh⟩,_⟩ := high_exterior_half q hq
    (fun r hr => (mx r hr).trans_eq len.symm) yo (quota _) high minimum uniqueLow
  have ze : z∈q.support.toFinsetᶜ := mem_compl.mpr (fun on => zo (List.mem_toFinset.mp on))
  rw [newE] at ze
  have old := (mem_erase.mp ((mem_insert.mp ze).resolve_left edge.ne.symm)).2
  have zi := unique z (fun on => mem_compl.mp old (List.mem_toFinset.mpr on)) zh
  exact no_next_contact p hp mx part xi zi (by omega) left edge.symm
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem Saturated.transfer {a b : V} {p : G.Walk a b} {C : Finset V} {k : ℕ} (sat : Saturated p C k)
    {u v x : V} (uc : u∈C) (vc : v∈C) (vh : k ≤ G.degree v) (on : x∈p.support)
    (edge : G.Adj x u) : G.Adj x v := by
  obtain ⟨A,_,rows,cover⟩ := sat.marks
  obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp on
  let j : Fin p.support.length := ⟨i,valid⟩
  have mem := cover _ uc j (by simpa [j,eq] using edge)
  have hit := (rows v vc vh j).mpr mem
  simpa [j,eq] using hit
theorem small_exterior_transfer {a b u v x : V} {p : G.Walk a b} (hp : p.IsPath)
    (mx : ∀{i j},∀q : G.Walk i j,q.IsPath → q.length ≤ p.length) {k : ℕ}
    (size : p.support.toFinsetᶜ.card+1 ≤ k) (uo : u∉p.support) (vo : v∉p.support) (vh : k ≤ G.degree v)
    (joined : ∃y,y∉p.support ∧ G.Adj u y) (on : x∈p.support) (edge : G.Adj x u)
    (lo : 7 ≤ k) (upper : Fintype.card V≤5*k-5) (conn : 3 ≤ G.vertexConnectivity ∨ p.support.toFinsetᶜ.card+2 ≤ k)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ k)
    (minimum : ∀v,3 ≤ G.degree v) (uniqueLow : ∀u v,G.degree u < k → G.degree v < k → u=v)
    (gap : p.support.length+(k+1)/2+1 < Fintype.card V) : G.Adj x v := by
  obtain ⟨C,h,vc,all⟩ := chosen_of_small_exterior hp mx size vo vh quota minimum uniqueLow
  have sub : C⊆p.support.toFinsetᶜ := fun z zc => mem_compl.mpr
    (fun on => h.outside _ zc (List.mem_toFinset.mp on))
  have small := card_le_card sub
  have dense (z : V) (zc : z∈C) (high : k ≤ G.degree z) : C.card+1≤2*(G.neighborFinset z∩C).card := by
    have half := internal_half h zc high (quota _) minimum uniqueLow
    omega
  have sat : Saturated p C k := by
    rcases conn with conn|order
    · exact dense_clique h dense lo upper conn quota minimum uniqueLow gap
    exact dense_clique_of_size h dense lo upper (by omega) quota minimum uniqueLow gap
  apply sat.transfer (u:=u) ?_ vc vh on edge
  by_cases high : k ≤ G.degree u
  · exact all u uo high
  obtain ⟨y,yo,uy⟩ := joined
  have yh : k ≤ G.degree y := by by_contra! low; exact uy.ne (uniqueLow _ _ (by omega) low)
  exact h.closed y (all y yo yh) u uy.symm uo
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap Graph189OrdinaryPathGap Graph189RootedSplice
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_dense_component {a b : V} {p : G.Walk a b} {C : Finset V}
    (h : Chosen p C G.secondSmallestDegree)
    (dense : ∀v∈C,G.secondSmallestDegree ≤ G.degree v → C.card+1≤2*(G.neighborFinset v∩C).card)
    (lo : 7 ≤ G.secondSmallestDegree) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (conn : 3 ≤ G.vertexConnectivity ∨ p.support.toFinsetᶜ.card+2 ≤ G.secondSmallestDegree)
    (quota : ∀v,(univ.filter (fun z => G.dist v z=2)).card ≤ G.secondSmallestDegree)
    (minimum : ∀v,3 ≤ G.degree v)
    (uniqueLow : ∀u v,G.degree u < G.secondSmallestDegree → G.degree v < G.secondSmallestDegree → u=v)
    (gap : p.support.length+(G.secondSmallestDegree+1)/2+1 < Fintype.card V) : False := by
  classical
  let k := G.secondSmallestDegree
  let m := C.card
  let s := k+1-m
  have subE : C⊆p.support.toFinsetᶜ := fun z zc => mem_compl.mpr
    (fun on => h.outside _ zc (List.mem_toFinset.mp on))
  have sat : Saturated p C k := by
    rcases conn with conn|order
    · exact dense_clique h dense lo upper conn quota minimum uniqueLow gap
    have sc := card_le_card subE
    exact dense_clique_of_size h dense lo upper (by omega) quota minimum uniqueLow gap
  have small := sat.small
  change m+2 ≤ k at small
  have sum : m+s=k+1 := by dsimp [s]; omega
  have three : 3 ≤ s := by omega
  obtain ⟨x,xc,xh⟩ := h.high
  have capx := xh.trans (internal_half h xc xh (quota _) minimum uniqueLow)
  have qsmall := card_le_card (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=C))
  change _ ≤ m at qsmall
  change 7 ≤ k at lo
  have wideM : 4 ≤ m := by change k ≤ _ at capx; omega
  obtain ⟨⟨y,yo,xy,yh⟩,_⟩ := high_exterior_half p h.path h.longest (h.outside _ xc) (quota _) xh minimum uniqueLow
  have yc := h.closed _ xc _ xy yo
  let u : C := ⟨x,xc⟩
  let v : C := ⟨y,yc⟩
  have ne : u≠v := fun eq => xy.ne (congrArg Subtype.val eq)
  have routes (i j : C) (diff : i≠j) : ∃q : (G.induce (C : Set V)).Walk i j,q.IsHamiltonian := by
    have full : G.induce (C : Set V) = ⊤ := by
      ext w z
      change G.Adj w.val z.val ↔ w≠z
      exact ⟨fun e eq => e.ne (congrArg Subtype.val eq), fun miss => sat.clique w.property z.property
        (fun eq => miss (Subtype.ext eq))⟩
    rw [full]; exact Graph189TerminalLeafClosure.complete_prescribed i j diff
  have uniform (z : V) (on : z∈p.support) (edge : G.Adj z u.val) : G.Adj z v.val :=
    sat.transfer xc yc yh on edge
  obtain ⟨A,count,rows,_⟩ := sat.marks
  have equality : contactPositions p x=A.map Fin.valEmbedding := by
    ext i
    constructor
    · intro hit
      obtain ⟨valid,e⟩ := (mem_contactPositions p x i).mp hit
      let j : Fin p.support.length := ⟨i,valid⟩
      exact mem_map.mpr ⟨j,(rows _ xc xh j).mp (by simpa only [get_at] using e),rfl⟩
    intro hit
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hit
    apply (mem_contactPositions p x _).mpr
    refine ⟨j.isLt,?_⟩
    change G.Adj (p.getVert j.val) x
    simpa only [get_at] using (rows _ xc xh j).mpr hj
  have marks : (contactPositions p u.val).card=s := by change (contactPositions p x).card=s; rw [equality,card_map]; exact count
  have Ptotal := card_outside_add_path p h.path C h.outside
  have room : p.support.length≤(s+1)*m+2*s := by
    change m+p.support.length ≤ Fintype.card V at Ptotal
    change Fintype.card V≤5*k-5 at upper
    have prod := Int.mul_nonneg (show 0≤(s:ℤ)-3 by omega) (show 0≤(m:ℤ)-3 by omega)
    zify at sum Ptotal ⊢
    have ub : (Fintype.card V:ℤ)≤5*(k:ℤ)-5 := by omega
    nlinarith only [prod,Ptotal,sum,ub]
  obtain ⟨l,t,width,bound,g,coords⟩ := find_tight_interval p h.path h.longest C m s rfl
    (by omega) (by omega) h.outside u v ne routes uniform marks room
  obtain ⟨root,rb,fromX,i,ig,edge⟩ := g.boundary
  have rootOn : root∈p.support := by rw [g.split]; simp only [List.mem_append] at rb ⊢; tauto
  have nd := h.path.support_nodup
  rw [g.split] at nd
  have rootOut : root∉g.block := by
    intro hit
    rcases List.mem_append.mp rb with left|right
    · exact List.disjoint_left.mp nd.of_append_left.disjoint left hit
    · exact List.disjoint_left.mp nd.disjoint (List.mem_append_right _ hit) right
  obtain ⟨c,d,Q,hQ,_,lengthQ,omits,stays⟩ := full_exterior_splice p h.path root rootOn C m rfl h.outside
    u v ne routes uniform g.left g.block g.right g.split rootOut g.before g.after
  have same : Q.support.length=p.support.length := by have := g.size; omega
  have lengths : Q.length=p.length := by have := Q.length_support; have := p.length_support; omega
  have longestQ : ∀{i j},∀q : G.Walk i j,q.IsPath → q.length ≤ Q.length :=
    fun q hq => (h.longest q hq).trans_eq lengths.symm
  have sameOmissions : Q.support.toFinsetᶜ.card=p.support.toFinsetᶜ.card := by
    have first := card_add_card_compl p.support.toFinset
    have next := card_add_card_compl Q.support.toFinset
    rw [List.toFinset_card_of_nodup h.path.support_nodup] at first
    rw [List.toFinset_card_of_nodup hQ.support_nodup,same] at next
    omega
  have smallQ : Q.support.toFinsetᶜ.card+1 ≤ k := by
    rw [sameOmissions]
    have spare := sat.spare
    change _ ≤ m+1 at spare
    omega
  have linked : ∃z,z∉Q.support ∧ G.Adj i z := by
    obtain ⟨j,lower,upper,eq⟩ := (segment_member p bound i).mp (coords ▸ ig)
    have pl := p.length_support
    have mem (q : ℕ) (low : l ≤ q) (high : q < t) : p.getVert q∈g.block :=
      coords.symm ▸ (segment_member p bound _).mpr ⟨q,low,high,rfl⟩
    by_cases start : j=l
    · exact ⟨p.getVert (j+1),omits _ (mem _ (by omega) (by omega)),eq ▸ p.adj_getVert_succ (i:=j) (by omega)⟩
    have adj := (p.adj_getVert_succ (i:=j-1) (by omega)).symm
    rw [show j-1+1=j by omega] at adj
    exact ⟨p.getVert (j-1),omits _ (mem _ (by omega) (by omega)),eq ▸ adj⟩
  have hits (w : V) (hw : w∈g.block) (high : G.secondSmallestDegree ≤ G.degree w) : G.dist u.val w=2 := by
    have on : w∈p.support := by simp [g.split,hw]
    have diff : u.val≠w := fun e => h.outside _ u.property (e ▸ on)
    have e := small_exterior_transfer hQ longestQ smallQ (omits _ ig) (omits _ hw) high linked
      (stays _ rb) edge lo upper (sameOmissions.symm ▸ conn) quota minimum uniqueLow (same ▸ gap)
    exact two_step_metric diff (g.unmarked w hw) fromX e.symm
  have wide (i) (ii : i∈contactPositions p u.val) (j) (jj : j∈contactPositions p u.val) (lt : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions p _ _).mp ii
    obtain ⟨jr,jc⟩ := (mem_contactPositions p _ _).mp jj
    have right := uniform (p.getVert j) (p.getVert_mem_support _) jc
    exact adjacent_omitted_contact_spacing p h.path h.longest (h.outside _ xc) (h.outside _ yc) xy
      ⟨i,ir⟩ ⟨j,jr⟩ lt (by simpa [get_at] using ic) (by simpa [get_at] using right)
  have debit := tight_gap_debit p h.path h.longest (h.outside _ u.property) (by omega : 3 ≤ m)
    width bound marks wide g coords hits (quota _)
  change 2*s+m ≤ k+3 at debit
  omega
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_near_degree (hc : G.Connected)
    (cap : MaxEvenBound G)
    (lo : 7 ≤ G.secondSmallestDegree) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (minimum : 3 ≤ G.minDegree) {x y : V} (r : G.Walk x y) (hr : r.IsPath)
    (near : Fintype.card V+2 ≤ r.support.length+G.secondSmallestDegree) :
    ∃a b,∃Q : G.Walk a b,Q.IsHamiltonian := by
  classical
  by_contra bad
  obtain ⟨a,b,p,C,h⟩ := choose hc cap (by omega) minimum bad
  have mx := h.longest r hr
  have lp := p.length_support
  have lr := r.length_support
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup h.path.support_nodup] at total
  have small : p.support.toFinsetᶜ.card+2 ≤ G.secondSmallestDegree := by omega
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have quota := Graph189OrdinaryPathGap.second_layer_budget point
  have unique (u v : V) (hu : G.degree u < G.secondSmallestDegree) (hv : G.degree v < G.secondSmallestDegree) : u=v := by
    by_contra ne
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne).elim
      (Nat.not_le_of_gt hu) (Nat.not_le_of_gt hv)
  have min (v : V) := minimum.trans (G.minDegree_le_degree v)
  have sub : C⊆p.support.toFinsetᶜ := fun v vc => mem_compl.mpr (fun on => h.outside _ vc (List.mem_toFinset.mp on))
  have lim := card_le_card sub
  apply no_dense_component h _ lo upper (Or.inr small) quota min unique
  · by_contra! short
    exact bad (Graph189OrdinaryPathGap.traceable_of_near_unrestricted hc point (by omega) minimum p h.path short)
  · intro v vc high
    have hf := (internal_half h vc high (quota _) min unique)
    omega
end Graph189ExteriorLeaf
end

section
open SimpleGraph Finset Graph189SoleNearestSides Graph189DenseSideRoute
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoSoleNearest
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem join_routes (sides : Graph189CutSides.CutSides G A B S) {i : V} (is_ : i∈S)
    {a b : ℕ} (la : Route G A i a) (rb : Route G B i b) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ Fintype.card V+1 ≤ q.support.length+S.card+a+b := by
  obtain ⟨x,y,p,hp,ix,insideA,lc⟩ := la
  obtain ⟨x',y',r,hr,ix',insideB,rc⟩ := rb
  let tail := r.cons ix'
  have missing : i∉r.support := fun h => Finset.disjoint_left.mp sides.right_cut (insideB i h) is_
  have path := (Walk.cons_isPath_iff ix' r).mpr ⟨hr,missing⟩
  have ds : List.Disjoint p.reverse.support tail.support := by
    apply List.disjoint_left.mpr
    intro c hl ht
    have ca := insideA c (by simpa using hl)
    rcases List.mem_cons.mp (show c∈i::r.support from ht) with rfl|cr
    · exact Finset.disjoint_left.mp sides.left_cut ca is_
    · exact Finset.disjoint_left.mp sides.apart ca (insideB c cr)
  obtain ⟨q,hq,qs⟩ := Graph189TwoCutSingleton.joined p.reverse hp.reverse tail path ix.symm ds
  refine ⟨_,_,q,hq,?_⟩
  have cover : univ⊆(A∪B)∪S := by
    intro v _
    rcases sides.cover v with aa|bb|ss
    · exact mem_union_left _ (mem_union_left _ aa)
    · exact mem_union_left _ (mem_union_right _ bb)
    · exact mem_union_right _ ss
  have n := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at n
  have ab := card_union_le A B
  rw [qs,List.length_append]
  have pl : p.reverse.support.length=p.support.length := by simp
  have tl : tail.support.length=r.support.length+1 := rfl
  omega
end Graph189TwoSoleNearest
end

section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
def ports (G : SimpleGraph V) [DecidableRel G.Adj] (W S : Finset V) := W.filter (fun x => ∃i∈S,G.Adj i x)
theorem mixed_sharp (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (choose : (B.card+1≤2*G.secondSmallestDegree ∧ A.card<2*(G.secondSmallestDegree-1)+(ports G A S).card) ∨
      (A.card+1≤2*G.secondSmallestDegree ∧ B.card<2*(G.secondSmallestDegree-1)+(ports G B S).card))
    (loss : min (max 1 (A.card-(2*G.secondSmallestDegree-4))) (max 2 (A.card-(2*G.secondSmallestDegree-3)))+(B.card-(2*G.secondSmallestDegree-2))+3 ≤ G.secondSmallestDegree) :
    ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  let a := min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))
  let b := B.card-(2*k-2)
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have sz : S.card=2 := by simp [pair,ne]
  have rev := pair.trans (Finset.pair_comm _ _)
  have ps : p∈S := by simp [pair]
  have marks {C D : Finset V} (cut : Graph189CutSides.CutSides G C D S) (i : V) (si : i∈S) :
      2≤(C.filter (G.Adj i)).card := by
    rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
    · exact Graph189BalancedPair.two_contacts hc point cut sc pair nonadj big
    · exact Graph189BalancedPair.two_contacts hc point cut sc rev (fun e => nonadj e.symm) big
  have many {C D : Finset V} (cut : Graph189CutSides.CutSides G C D S) : 2≤(ports G C S).card :=
    (marks cut p ps).trans (card_le_card (by
      intro x hit
      exact mem_filter.mpr ⟨(mem_filter.mp hit).1,p,ps,(mem_filter.mp hit).2⟩))
  have finish {i : V} (si : i∈S) (left : Route G A i a) (right : Route G B i b) : ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
    obtain ⟨u,v,Q,hQ,len⟩ := Graph189TwoSoleNearest.join_routes sides si left right
    rw [sz] at len
    apply Graph189ExteriorLeaf.traceable_of_near_degree hc cap large upper minimum Q hQ
    change a+b+3 ≤ G.secondSmallestDegree at loss
    omega
  rcases choose with ⟨small,room⟩|⟨small,room⟩
  · obtain ⟨x,xP,y,Q,hQ,ins,len⟩ := Graph189SmallPrivatePair.common_from_marks_sharp sides pair ne conA large minimum
      (ports G A S) (filter_subset _ _) (many sides) (fun v va e => mem_filter.mpr ⟨va,p,ps,e⟩) room
    obtain ⟨_,i,si,ix⟩ := mem_filter.mp xP
    have two := marks sides.swap i si
    obtain ⟨u,up,v,r,hr,inB,size⟩ := Graph189SmallPrivatePair.from_marks sides.swap pair free conB minimum
      (B.filter (G.Adj i)) (filter_subset _ _) (card_pos.mp (by omega)) (by omega)
    exact finish si ⟨x,y,Q,hQ,ix,ins,len⟩ ⟨u,v,r,hr,(mem_filter.mp up).2,inB,size⟩
  obtain ⟨x,xP,y,Q,hQ,ins,len⟩ := Graph189SmallPrivatePair.from_marks sides.swap pair free conB minimum
    (ports G B S) (filter_subset _ _) (card_pos.mp (by have := many sides.swap; omega)) room
  obtain ⟨_,i,si,ix⟩ := mem_filter.mp xP
  have right : Route G B i b := ⟨x,y,Q,hQ,ix,ins,len⟩
  have fixed (j : V) (eq : S={i,j}) (diff : i≠j) : Route G A i a := by
    have two := marks sides i si
    obtain ⟨u,up,v,r,hr,inA,size⟩ := Graph189SmallPrivatePair.common_from_marks_sharp sides eq diff conA large minimum
      (A.filter (G.Adj i)) (filter_subset _ _) two (fun _ va e => mem_filter.mpr ⟨va,e⟩) (by omega)
    exact ⟨u,v,r,hr,(mem_filter.mp up).2,inA,size⟩
  rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
  · exact finish si (fixed q pair ne) right
  · exact finish si (fixed p rev ne.symm) right
theorem mixed (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (choose : (B.card+1≤2*G.secondSmallestDegree ∧ A.card<2*(G.secondSmallestDegree-1)+(ports G A S).card) ∨
      (A.card+1≤2*G.secondSmallestDegree ∧ B.card<2*(G.secondSmallestDegree-1)+(ports G B S).card))
    (loss : max 1 (A.card-(2*G.secondSmallestDegree-4))+(B.card-(2*G.secondSmallestDegree-2))+3 ≤ G.secondSmallestDegree) :
    ∃u v, ∃r : G.Walk u v,r.IsHamiltonian :=
  mixed_sharp hc cap large minimum big upper sides pair ne sc nonadj free conA conB choose (by omega)
end Graph189SmallMixedPair
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PrivateSideSize
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem far_low_of_size (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (bigA : G.secondSmallestDegree ≤ A.card)
    {y : V} (yb : y∈B) (yp : 3 ≤ G.dist p y) (yq : 3 ≤ G.dist q y) :
    G.degree y < G.secondSmallestDegree := by
  classical
  let H := A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)
  let L := univ.filter (fun x => G.degree x < G.secondSmallestDegree)
  have few : L.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra diff
    rcases degree_pair (G:=G) x y diff with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp hx).2
    · exact (not_lt_of_ge h) (mem_filter.mp hy).2
  have size : S.card=2 := by simp [pair,ne]
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  by_contra! high
  have all : H.filter (fun w => Even (G.dist y w))=H := filter_eq_self.mpr (by
    intro x hx
    obtain ⟨xa,xh⟩ := mem_filter.mp hx
    have pos (i : V) (si : i∈S) : G.dist x i≠0 := fun e =>
      Finset.disjoint_left.mp sides.left_cut xa ((hc.dist_eq_zero_iff.mp e).symm ▸ si)
    have eq := Graph189PrivateRepresentativeBound.cross_dist hc sides pair xa yb
    have diameter := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
      (diameter_le_five hc (fun w => by simpa only [Nat.add_comm] using cap w))
    have nonfive : G.dist x y≠5 := fun e =>
      (five_endpoints hc cap x y e).elim (Nat.not_lt.mpr xh) (Nat.not_lt.mpr high)
    have xp := pos p ps
    have xq := pos q qs
    rw [G.dist_comm (u:=y) (v:=x),show G.dist x y=4 by omega]
    decide)
  have support : Graph189PortLabels.support G S y=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,e⟩ := mem_filter.mp hi
    have d := dist_eq_one_iff_adj.mpr e.symm
    rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl <;> omega
  have bd := Graph189BoundaryDebit.even_quota hc sides.swap (fun T ht =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (ht.trans_le sc)) cap
    (show H⊆A from filter_subset _ _) yb
  rw [all,support,size,card_empty,Nat.add_zero] at bd
  have lowA : A\H⊆L := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))⟩
  have fewA := (card_le_card lowA).trans few
  have tot := card_sdiff_add_card_eq_card (show H⊆A from filter_subset _ _)
  omega
end Graph189PrivateSideSize
end

section
open Finset SimpleGraph
namespace Graph189PrivateContactProfile
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem ports (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u : V} (ua : u∈A) (up : G.Adj u p) (uq : ¬G.Adj u q) :
    (B.filter (G.Adj p)).card+1 ≤ G.secondSmallestDegree := by
  classical
  let X := B.filter (G.Adj p)
  have sz : S.card=2 := by simp [pair,ne]
  have supp : Graph189PortLabels.support G S u={p} := by
    ext i
    simp only [Graph189PortLabels.support,pair,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,e⟩
      rcases h with h|h
      · exact h
      · subst i
        exact False.elim (uq e)
    · rintro rfl
      exact ⟨Or.inl rfl,up⟩
  have h := Graph189BoundaryDebit.even_quota hc sides (fun T lt =>
    Graph189CutSides.connected_after_smaller_deletion T (lt.trans_le sc)) cap
    (show X⊆B from filter_subset _ _) ua
  have yes : X.filter (fun v => Even (G.dist u v))=X := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨yb,py⟩ := mem_filter.mp hy
    rw [Graph189PortDifference.cross_two hc sides ua yb up py]
    decide)
  rw [yes,supp,sz,card_singleton] at h
  change X.card+1 ≤ G.secondSmallestDegree
  omega
theorem population (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (free : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) :
    let r := (B.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card
    (B.filter (fun x => ¬G.Adj p x)).card ≤ G.secondSmallestDegree-1+r ∧
      B.card≤2*G.secondSmallestDegree-2+r := by
  classical
  let R := B.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)
  have contact (i : V) (si : i∈S) := (sides.contacts_of_minimum (fun T lt =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_le sc)) si).1
  obtain ⟨u,ua,up⟩ := contact p (by simp [pair])
  obtain ⟨v,va,vq⟩ := contact q (by simp [pair])
  have P := ports hc sides pair ne sc cap ua up (fun uq => free u ua ⟨up,uq⟩)
  have Q := ports hc sides (p:=q) (q:=p) (by simpa [Finset.pair_comm] using pair) ne.symm sc cap va vq
    (fun vp => free v va ⟨vp,vq⟩)
  have sub : B.filter (fun x => ¬G.Adj p x) ⊆ B.filter (G.Adj q)∪R := by
    intro x hx
    obtain ⟨xb,np⟩ := mem_filter.mp hx
    by_cases e : G.Adj q x
    · exact mem_union_left _ (mem_filter.mpr ⟨xb,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨xb,fun h => np (dist_eq_one_iff_adj.mp h),fun h => e (dist_eq_one_iff_adj.mp h)⟩)
  have remote := (card_le_card sub).trans (card_union_le _ _)
  have total := card_filter_add_card_filter_not (s:=B) (p:=G.Adj p)
  change _ ≤ G.secondSmallestDegree-1+R.card ∧ B.card≤2*G.secondSmallestDegree-2+R.card
  constructor <;> omega
end Graph189PrivateContactProfile
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FarPrivatePort
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem second_layer (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (con : (G.induce (A:Set V)).Connected) {i : V} (si : i∈S)
    {x y : V} (xa : x∈A) (ya : y∈A) (ix : G.Adj i x) (iy : ¬G.Adj i y) :
    ∃w∈A, G.dist i w=2 := by
  obtain ⟨r⟩ := con (⟨x,xa⟩ : A) (⟨y,ya⟩ : A)
  obtain ⟨u,v,iu,iv,uv,_⟩ := Graph189CutSides.walk_exits (fun a : A => G.Adj i a.val) r ix iy
  have ne : i≠v.val := fun e => Finset.disjoint_left.mp sides.left_cut v.property (e ▸ si)
  have d1 := dist_eq_one_iff_adj.mpr iu
  have d2 := dist_eq_one_iff_adj.mpr (show G.Adj u.val v.val from uv)
  have lower := (hc i v.val).one_lt_dist_of_ne_of_not_adj ne iv
  have upper := hc.dist_triangle (u:=i) (v:=u.val) (w:=v.val)
  exact ⟨v.val,v.property,by omega⟩
theorem order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (con : (G.induce (A:Set V)).Connected) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (cap : ∀w,G.distEven w ≤ G.secondSmallestDegree+1)
    {x : V} (xa : x∈A) (xp : G.Adj x p) (far : 3 ≤ G.dist x q)
    (high : G.secondSmallestDegree ≤ G.degree x) (deep : ∃w∈A,¬G.Adj p w) :
    B.card+1≤2*G.secondSmallestDegree := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have sz : S.card=2 := by simp [pair,ne]
  have xq : ¬G.Adj x q := fun h => by have e := dist_eq_one_iff_adj.mpr h; omega
  obtain ⟨z,za,no⟩ := deep
  obtain ⟨w,wa,dw⟩ := second_layer hc sides con ps xa za xp.symm no
  let T := B.filter (fun y => G.dist p y=2)
  have evT (v : V) (h : v∈insert w T) : Even (G.dist p v) := by
    rcases mem_insert.mp h with rfl|h
    · simp [dw]
    · rw [(mem_filter.mp h).2]
      decide
  have pw : p∉insert w T := by
    intro h
    rcases mem_insert.mp h with rfl|pt
    · exact Finset.disjoint_left.mp sides.left_cut wa ps
    · exact Finset.disjoint_left.mp sides.right_cut (mem_filter.mp pt).1 ps
  have wt : w∉T := fun h => Finset.disjoint_left.mp sides.apart wa (mem_filter.mp h).1
  have shell := Graph189TwofoldCover.outside_quota cap (insert w T) pw
  rw [filter_eq_self.mpr evT,card_insert_of_notMem wt] at shell
  let E := B.filter (fun y => Even (G.dist x y))
  have support : Graph189PortLabels.support G S x={p} := by
    ext v
    simp only [Graph189PortLabels.support,pair,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,e⟩
      rcases h with h|h
      · exact h
      · subst v
        exact False.elim (xq e)
    · rintro rfl
      exact ⟨Or.inl rfl,xp⟩
  have second := Graph189BoundaryDebit.even_quota hc sides (fun D n =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) D (n.trans_le sc)) cap (Subset.rfl : B⊆B) xa
  rw [support,card_singleton,sz] at second
  change E.card+2 ≤ G.secondSmallestDegree+1 at second
  let L := B.filter (fun y => G.degree y < G.secondSmallestDegree)
  have lowCount : L.card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra diff
    exact (degree_pair (G:=G) a b diff).elim
      (fun h => (not_lt_of_ge h) (mem_filter.mp ha).2) (fun h => (not_lt_of_ge h) (mem_filter.mp hb).2)
  have covers : B⊆(T∪E)∪L := by
    intro y yb
    by_cases h : G.degree y < G.secondSmallestDegree
    · exact mem_union_right _ (mem_filter.mpr ⟨yb,h⟩)
    apply mem_union_left
    by_cases two : G.dist p y=2
    · exact mem_union_left _ (mem_filter.mpr ⟨yb,two⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨yb,?_⟩
    have pos (a : V) (sa : a∈S) : G.dist a y≠0 := fun e =>
      Finset.disjoint_left.mp sides.right_cut yb ((hc.dist_eq_zero_iff.mp e) ▸ sa)
    by_cases one : G.dist p y=1
    · rw [Graph189PortDifference.cross_two hc sides xa yb xp (dist_eq_one_iff_adj.mp one)]
      decide
    have eq := Graph189PrivateRepresentativeBound.cross_dist hc sides pair xa yb
    rw [dist_eq_one_iff_adj.mpr xp] at eq
    have pp := pos p ps
    have qq := pos q qs
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
      (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
    have notFive : G.dist x y≠5 := fun e => (five_endpoints hc cap x y e).elim (Nat.not_lt.mpr high) h
    rw [show G.dist x y=4 by omega]
    decide
  have total := (card_le_card covers).trans (card_union_le _ _)
  have inner := card_union_le T E
  omega
end Graph189FarPrivatePort
end

section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ShallowMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem side_floor (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) {x : V} (xa : x∈A) (miss : ¬G.Adj x q) : G.degree x ≤ A.card := by
  classical
  have inc : insert x (G.neighborFinset x)⊆insert p A := by
    intro y hy
    rcases mem_insert.mp hy with eq|yn
    · exact mem_insert_of_mem (eq.symm ▸ xa)
    have e := (G.mem_neighborFinset _ _).mp yn
    rcases sides.cover y with ya|yb|ys
    · exact mem_insert_of_mem ya
    · exact (sides.no_cross x xa y yb e).elim
    · rcases (show y=p ∨ y=q by simpa [pair] using ys) with h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact (miss (h ▸ e)).elim
  have count := (card_le_card inc).trans (card_insert_le p A)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at count
  omega
theorem representatives (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity) (con : (G.induce (A:Set V)).Connected)
    (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (largeB : 2*G.secondSmallestDegree ≤ B.card)
    (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) (privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p) :
    (∃u∈A,G.dist u p=1 ∧ G.dist u q=2) ∧
    (∀x∈A,G.secondSmallestDegree ≤ G.degree x → G.Adj x p → ¬G.Adj x q → G.dist q x=2) := by
  classical
  let k := G.secondSmallestDegree
  have qs : q∈S := by simp [pair]
  obtain ⟨v,va,vq,vp⟩ := privateQ
  have atTwo (x : V) (xa : x∈A) (xh : k ≤ G.degree x) (xp : G.Adj x p) (xq : ¬G.Adj x q) : G.dist x q=2 := by
    have d := (hc x q).one_lt_dist_of_ne_of_not_adj
      (fun e => disjoint_left.mp sides.left_cut xa (e.symm ▸ qs)) xq
    by_contra! no
    have bad := Graph189FarPrivatePort.order hc sides con pair ne sc point xa xp (by omega) xh
      ⟨v,va,fun e => vp e.symm⟩
    omega
  refine ⟨?_,fun x xa xh xp xq => (G.dist_comm (u:=q) (v:=x)).trans (atTwo x xa xh xp xq)⟩
  by_cases choice : ∃x∈A,k ≤ G.degree x ∧ G.Adj x p ∧ ¬G.Adj x q
  · obtain ⟨x,xa,xh,xp,xq⟩ := choice
    exact ⟨x,xa,dist_eq_one_iff_adj.mpr xp,atTwo x xa xh xp xq⟩
  obtain ⟨x,xa,xp,xq⟩ := privateP
  have low : G.degree x < k := lt_of_not_ge (fun h => choice ⟨x,xa,h,xp,xq⟩)
  have xv : x≠v := fun e => xq (e.symm ▸ vq)
  obtain ⟨w⟩ := con (⟨x,xa⟩ : A) (⟨v,va⟩ : A)
  have live : 0 < w.length := Nat.pos_of_ne_zero (fun h => xv (congrArg Subtype.val (Walk.length_eq_zero_iff.mp h).eq))
  let y := w.getVert 1
  have xy : G.Adj x y.val := by
    have h := w.adj_getVert_succ (i:=0) live
    simpa [y] using h
  have high := (degree_pair (G:=G) y.val x xy.ne.symm).resolve_right (not_le.mpr low)
  have yq : G.Adj y.val q := by
    by_contra no
    obtain ⟨i,si,iy⟩ := shallow y.val y.property high
    rcases (show i=p ∨ i=q by simpa [pair] using si) with eq|eq
    · exact choice ⟨y.val,y.property,high,(eq ▸ iy).symm,no⟩
    · exact no ((eq ▸ iy).symm)
  exact ⟨x,xa,dist_eq_one_iff_adj.mpr xp,Graph189LowDegreeTwo.two_edges xy yq
    (fun e => disjoint_left.mp sides.left_cut xa (e.symm ▸ qs)) xq⟩
theorem census_with_ports (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S={p,q}) (ne : p≠q) (nonadj : ¬G.Adj p q) (sc : S.card ≤ G.vertexConnectivity)
    (con : (G.induce (A:Set V)).Connected) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (largeB : 2*G.secondSmallestDegree ≤ B.card) (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x)
    (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q)) (common : ∃x∈A,∀i∈S,G.Adj x i)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) (privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p) :
    G.secondSmallestDegree ≤ A.card ∧
      2*Fintype.card V≤6*G.secondSmallestDegree+(B.filter (fun y => ∃i∈S,G.Adj i y)).card ∧
      (B.filter (fun y => ∃i∈S,G.Adj i y)).card ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let AP := A.filter (G.Adj p)
  let AQ := A.filter (G.Adj q)
  let C := AP∩AQ
  let P := B.filter (fun y => ∃i∈S,G.Adj i y)
  let E (i : V) := univ.filter (fun y => Even (G.dist i y))
  let W := B.filter (fun y => G.dist p y=2 ∧ G.dist q y=2)
  let T := B.filter (fun y => 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y)
  let L := univ.filter (fun x => G.degree x < k)
  let LA := A∩L
  have reversePair := pair.trans (Finset.pair_comm _ _)
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have sz : S.card=2 := by simp [pair,ne]
  have flip (x : V) (xb : x∈B) (both : G.Adj x q ∧ G.Adj x p) : False := free x xb both.symm
  have contact (i : V) (si : i∈S) := (sides.contacts_of_minimum (fun X h =>
    Graph189CutSides.connected_after_smaller_deletion X (h.trans_le sc)) si).2
  obtain ⟨u,ub,up⟩ := contact p ps
  obtain ⟨v,vb,vq⟩ := contact q qs
  have cp := Graph189PrivateContactProfile.ports hc sides.swap pair ne sc point ub up
    (fun uq => free u ub ⟨up,uq⟩)
  have cq := Graph189PrivateContactProfile.ports hc sides.swap reversePair ne.symm sc point vb vq
    (fun vp => flip v vb ⟨vq,vp⟩)
  change AP.card+1 ≤ k at cp
  change AQ.card+1 ≤ k at cq
  have low : L.card≤1 := card_le_one.mpr (by
    intro x hx y hy
    by_contra d
    rcases degree_pair (G:=G) x y d with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp hx).2
    · exact (not_lt_of_ge h) (mem_filter.mp hy).2)
  have leftSub : A⊆(AP∪AQ)∪LA := by
    intro x xa
    by_cases high : k ≤ G.degree x
    · obtain ⟨i,si,ix⟩ := shallow x xa high
      apply mem_union_left
      rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨xa,ix⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨xa,ix⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨xa,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge high⟩⟩)
  have sumA := (card_le_card leftSub).trans (card_union_le _ _)
  have interA := card_union_add_card_inter AP AQ
  change (AP∪AQ).card+C.card=AP.card+AQ.card at interA
  have aBound : A.card+C.card+2≤2*k+LA.card := by omega
  obtain ⟨u,ua,iu,notU⟩ := privateP
  obtain ⟨v,va,iv,notV⟩ := privateQ
  have uv : u≠v := fun h => notU (h.symm ▸ iv)
  have bigA : k ≤ A.card := by
    rcases degree_pair (G:=G) u v uv with h|h
    · exact h.trans (side_floor sides pair ua notU)
    · exact h.trans (side_floor sides reversePair va notV)
  have smallT : T⊆L := by
    intro y yh
    obtain ⟨yb,yp,yq⟩ := mem_filter.mp yh
    exact mem_filter.mpr ⟨mem_univ _,Graph189PrivateSideSize.far_low_of_size hc point sides pair ne sc bigA yb yp yq⟩
  have apart : Disjoint LA T := sides.apart.mono inter_subset_left (filter_subset _ _)
  have lowUnion : LA ∪ T ⊆ L := union_subset inter_subset_right smallT
  have singleLow := (card_le_card lowUnion).trans low
  rw [card_union_of_disjoint apart] at singleLow
  obtain ⟨⟨e,ea,ep,eq⟩,pNear⟩ := representatives hc sides pair ne sc con point largeB shallow
    ⟨u,ua,iu,notU⟩ ⟨v,va,iv,notV⟩
  obtain ⟨⟨f,fa,fq,fp⟩,qNear⟩ := representatives hc sides reversePair ne.symm sc con point largeB shallow
    ⟨v,va,iv,notV⟩ ⟨u,ua,iu,notU⟩
  have privateBound := Graph189PrivateRepresentativeBound.order hc sides pair point ea ep eq fa fp fq
  change B.card+_+2≤2*k+W.card+T.card at privateBound
  have unionAll : (univ:Finset V)⊆(A∪B)∪S := by
    intro x _
    rcases sides.cover x with a|b|s
    · exact mem_union_left _ (mem_union_left _ a)
    · exact mem_union_left _ (mem_union_right _ b)
    · exact mem_union_right _ s
  have real := (card_le_card unionAll).trans (card_union_le _ _)
  rw [card_univ,sz] at real
  have ab := card_union_le A B
  have first : Fintype.card V+C.card+1≤4*k+W.card := by omega
  obtain ⟨g,ga,cg⟩ := common
  have dist := Graph189LowDegreeTwo.two_edges (cg p ps).symm (cg q qs) ne nonadj
  have rev := (G.dist_comm (u:=q) (v:=p)).trans dist
  have ports : P.card ≤ k := port_bound hc sides point ga cg
  have doubles : insert p (insert q W) ⊆ E p∩E q := by
    intro x hx
    rcases mem_insert.mp hx with same|h
    · subst x
      exact mem_inter.mpr ⟨by simp [E],by simp [E,rev]⟩
    rcases mem_insert.mp h with same|h
    · subst x
      exact mem_inter.mpr ⟨by simp [E,dist],by simp [E]⟩
    obtain ⟨_,px,qx⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨by simp [E,px],by simp [E,qx]⟩
  have pOut : p∉insert q W := fun h => (mem_insert.mp h).elim ne (fun h =>
    disjoint_left.mp sides.right_cut (mem_filter.mp h).1 ps)
  have qOut : q∉W := fun h => disjoint_left.mp sides.right_cut (mem_filter.mp h).1 qs
  have overlap := card_le_card doubles
  rw [card_insert_of_notMem pOut,card_insert_of_notMem qOut] at overlap
  have cover : univ⊆(((E p∪E q)∪C)∪P)∪L := by
    intro x _
    by_cases high : k ≤ G.degree x
    swap
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge high⟩)
    apply mem_union_left
    rcases sides.cover x with xa|xb|xs
    · apply mem_union_left
      by_cases px : G.Adj p x
      · by_cases qx : G.Adj q x
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨xa,px⟩,mem_filter.mpr ⟨xa,qx⟩⟩)
        · have d := pNear x xa high px.symm (fun h => qx h.symm)
          exact mem_union_left _ (mem_union_right _ (by simp [E,d]))
      · obtain ⟨i,si,ix⟩ := shallow x xa high
        have qx : G.Adj q x := by
          rcases (show i=p ∨ i=q by simpa [pair] using si) with h|h
          · exact (px (h ▸ ix)).elim
          · exact h ▸ ix
        have d := qNear x xa high qx.symm (fun h => px h.symm)
        exact mem_union_left _ (mem_union_left _ (by simp [E,d]))
    · by_cases port : ∃i∈S,G.Adj i x
      · exact mem_union_right _ (mem_filter.mpr ⟨xb,port⟩)
      have notFar : x∉T := fun h => (not_lt_of_ge high) (mem_filter.mp (smallT h)).2
      have depth (i : V) (si : i∈S) : 1 < G.dist i x := (hc i x).one_lt_dist_of_ne_of_not_adj
        (fun h => disjoint_left.mp sides.right_cut xb (h ▸ si)) (fun e => port ⟨i,si,e⟩)
      have hP := depth p ps
      have hQ := depth q qs
      have both : ¬(3 ≤ G.dist p x ∧ 3 ≤ G.dist q x) := fun h => notFar (mem_filter.mpr ⟨xb,h⟩)
      apply mem_union_left
      apply mem_union_left
      rcases (show G.dist p x=2 ∨ G.dist q x=2 by omega) with h|h
      · exact mem_union_left _ (by simp [E,h])
      · exact mem_union_right _ (by simp [E,h])
    · apply mem_union_left
      apply mem_union_left
      rcases (show x=p ∨ x=q by simpa [pair] using xs) with rfl|rfl
      · exact mem_union_left _ (by simp [E])
      · exact mem_union_right _ (by simp [E])
  have c1 := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at c1
  have c2 := card_union_le ((E p∪E q)∪C) P
  have c3 := card_union_le (E p∪E q) C
  have add := card_union_add_card_inter (E p) (E q)
  have ep' : (E p).card ≤ k+1 := point p
  have eq' : (E q).card ≤ k+1 := point q
  refine ⟨bigA,?_,ports⟩
  change 2*Fintype.card V≤6*k+P.card
  omega
end Graph189ShallowMixedPair
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CleanPairOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem nonport_order (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (clean : Graph189CleanSideCounts.Clean G A p q)
    :
    Fintype.card V + (A.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card+
      (B.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card+
      (B.filter (fun x => G.dist p x=1 ∧ G.dist q x=1)).card ≤ 4*G.secondSmallestDegree+2 := by
  classical
  have size : S.card=2 := by simp [pair,ne]
  obtain ⟨⟨u,ua,up,uq⟩,⟨v,va,vp,vq⟩⟩ := Graph189CleanSideCounts.representatives hc sides pair ne sc cap big clean
  have rep := Graph189PrivateRepresentativeBound.order hc sides pair cap ua up uq va vp vq
  have anc := Graph189CleanSideCounts.anchors hc sides pair cap clean
  let H := A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)
  let F := B.filter (fun y => 3 ≤ G.dist p y ∧ 3 ≤ G.dist q y)
  let L := univ.filter (fun x => G.degree x < G.secondSmallestDegree)
  have few : L.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra diff
    rcases degree_pair (G:=G) x y diff with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp hx).2
    · exact (not_lt_of_ge h) (mem_filter.mp hy).2
  have sideSize (x : V) (ax : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) :
      G.secondSmallestDegree ≤ A.card := by
    have priv : ¬G.Adj x p ∨ ¬G.Adj x q := by
      by_cases xp : G.Adj x p
      · exact Or.inr (fun xq => clean.private_ports x ax ⟨xp,xq⟩)
      · exact Or.inl xp
    have cutBound (i j : V) (members : ∀w∈S,w=i ∨ w=j) (miss : ¬G.Adj x j) :
        G.degree x ≤ A.card := by
      have inc : G.neighborFinset x⊆insert i (A.erase x) := by
        intro w hw
        have e := (G.mem_neighborFinset _ _).mp hw
        rcases sides.cover w with aw|bw|sw
        · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,aw⟩)
        · exact (sides.no_cross x ax w bw e).elim
        · rcases members w sw with rfl|rfl
          · exact mem_insert_self _ _
          · exact (miss e).elim
      have h := (card_le_card inc).trans (card_insert_le i _)
      rw [G.card_neighborFinset_eq_degree] at h
      have er := card_erase_add_one ax
      omega
    have members (w : V) (sw : w∈S) : w=p ∨ w=q := by simpa [pair] using sw
    rcases priv with l|r
    · exact high.trans (cutBound q p (fun w sw => (members w sw).symm) l)
    · exact high.trans (cutBound p q members r)
  have distinct : u≠v := by rintro rfl; omega
  have bigA : G.secondSmallestDegree ≤ A.card := (degree_pair (G:=G) u v distinct).elim
    (sideSize u ua) (sideSize v va)
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have far : F⊆L := by
    intro y hy
    obtain ⟨yb,yp,yq⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! high
    have all : H.filter (fun w => Even (G.dist y w))=H := filter_eq_self.mpr (by
      intro x hx
      obtain ⟨xa,xh⟩ := mem_filter.mp hx
      have pos (i : V) (si : i∈S) : G.dist x i≠0 := fun e =>
        Finset.disjoint_left.mp sides.left_cut xa ((hc.dist_eq_zero_iff.mp e).symm ▸ si)
      have eq := Graph189PrivateRepresentativeBound.cross_dist hc sides pair xa yb
      have diameter := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
        (diameter_le_five hc (fun w => by simpa only [Nat.add_comm] using cap w))
      have nonfive : G.dist x y≠5 := fun e =>
        (five_endpoints hc cap x y e).elim (Nat.not_lt.mpr xh) (Nat.not_lt.mpr high)
      have xp := pos p ps
      have xq := pos q qs
      rw [G.dist_comm (u:=y) (v:=x),show G.dist x y=4 by omega]
      decide)
    have support : Graph189PortLabels.support G S y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨si,e⟩ := mem_filter.mp hi
      have d := dist_eq_one_iff_adj.mpr e.symm
      rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl <;> omega
    have bd := Graph189BoundaryDebit.even_quota hc sides.swap (fun T ht =>
      Graph189CutSides.connected_after_smaller_deletion (G:=G) T (ht.trans_le sc)) cap
      (show H⊆A from filter_subset _ _) yb
    rw [all,support,size,card_empty,Nat.add_zero] at bd
    have lowA : A\H⊆L := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))⟩
    have fewA := (card_le_card lowA).trans few
    have tot := card_sdiff_add_card_eq_card (show H⊆A from filter_subset _ _)
    omega
  have cut : A\H⊆L := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))⟩
  have dis : Disjoint (A\H) F := sides.apart.mono sdiff_subset (filter_subset _ _)
  have lowSum := (card_le_card (union_subset cut far)).trans few
  rw [card_union_of_disjoint dis] at lowSum
  have sumA := card_sdiff_add_card_eq_card (show H⊆A from filter_subset _ _)
  have all : (univ : Finset V) ⊆ (A∪B)∪S := by
    intro a _
    rcases sides.cover a with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have total := (card_le_card all).trans (card_union_le _ _)
  rw [card_univ,size] at total
  have VAB := card_union_le A B
  let R := A.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)
  let D := A.filter (fun x => G.secondSmallestDegree ≤ G.degree x ∧ G.dist p x≠1 ∧ G.dist q x≠1)
  have incl : R⊆D∪(A\H) := by
    intro w hw
    obtain ⟨wa,a,b⟩ := mem_filter.mp hw
    by_cases hi : G.secondSmallestDegree ≤ G.degree w
    · exact mem_union_left _ (mem_filter.mpr ⟨wa,hi,a,b⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨wa,fun h => hi (mem_filter.mp h).2⟩)
  have r := (card_le_card incl).trans (card_union_le _ _)
  dsimp only [R,D,H,F] at r lowSum sumA
  omega
end Graph189CleanPairOrder
end

section
open Finset SimpleGraph
namespace Graph189PrivateContactProfile
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V} {p q : V}
theorem order_of_common (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (pair : S = {p, q}) (ne : p ≠ q) (sc : S.card ≤ G.vertexConnectivity)
    (point : EvenBoundRight G)
    (free : ∀ x ∈ B, ¬ (G.Adj x p ∧ G.Adj x q))
    (common : ∃ x ∈ A, ∀ i ∈ S, G.Adj x i) :
    A.card + 3 ≤ 2 * G.secondSmallestDegree +
      (A.filter (fun x => G.dist p x ≠ 1 ∧ G.dist q x ≠ 1)).card := by
  classical
  let P := A.filter (G.Adj p)
  let Q := A.filter (G.Adj q)
  let R := A.filter (fun x => G.dist p x ≠ 1 ∧ G.dist q x ≠ 1)
  have ps : p ∈ S := by simp [pair]
  have qs : q ∈ S := by simp [pair]
  have contact (i : V) (si : i ∈ S) := (sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion T (h.trans_le sc)) si).2
  obtain ⟨x, xb, xp⟩ := contact p ps
  obtain ⟨y, yb, yq⟩ := contact q qs
  have pbound : P.card + 1 ≤ G.secondSmallestDegree :=
    ports hc sides.swap pair ne sc point xb xp (fun xq => free x xb ⟨xp, xq⟩)
  have qbound : Q.card + 1 ≤ G.secondSmallestDegree :=
    ports hc sides.swap (pair.trans (Finset.pair_comm _ _)) ne.symm sc point
      yb yq (fun yp => free y yb ⟨yp, yq⟩)
  obtain ⟨z, za, both⟩ := common
  have overlap : 1 ≤ (P ∩ Q).card := card_pos.mpr ⟨z, mem_inter.mpr
    ⟨mem_filter.mpr ⟨za, (both p ps).symm⟩, mem_filter.mpr ⟨za, (both q qs).symm⟩⟩⟩
  have cover : A ⊆ (P ∪ Q) ∪ R := by
    intro b ba
    by_cases bp : G.Adj p b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ba, bp⟩))
    by_cases bq : G.Adj q b
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ba, bq⟩))
    exact mem_union_right _ (mem_filter.mpr
      ⟨ba, fun h => bp (dist_eq_one_iff_adj.mp h), fun h => bq (dist_eq_one_iff_adj.mp h)⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  have union := card_union_add_card_inter P Q
  change A.card + 3 ≤ 2 * G.secondSmallestDegree + R.card
  omega
end Graph189PrivateContactProfile
end

section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem total (sides : Graph189CutSides.CutSides G A B S) (size : S.card=2) :
    A.card+B.card+2=Fintype.card V := by
  have all : A∪B∪S=univ := eq_univ_of_forall (by
    intro u
    rcases sides.cover u with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h)
  have count := congrArg Finset.card all
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
    card_union_of_disjoint sides.apart,size,card_univ] at count
theorem port_sum (W : Finset V) (pair : S={p,q}) :
    (ports G W S).card+(W.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card=W.card := by
  classical
  have eq : W.filter (fun v => ¬∃i∈S,G.Adj i v)=W.filter (fun v => G.dist p v≠1 ∧ G.dist q v≠1) := by
    ext v
    simp [pair,dist_eq_one_iff_adj,not_or]
  simpa only [ports,←eq] using (card_filter_add_card_filter_not (s:=W) (p:=fun v => ∃i∈S,G.Adj i v))
theorem balanced (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (ordA : A.card+1≤2*G.secondSmallestDegree) (ordB : B.card+1≤2*G.secondSmallestDegree) :
    ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
  classical
  have n := total sides (by simp [pair,ne])
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have many := Graph189BalancedPair.two_contacts hc point sides sc pair nonadj big
  have sub : A.filter (G.Adj p)⊆ports G A S := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,p,by simp [pair],(mem_filter.mp hx).2⟩
  have sz := card_le_card sub
  exact mixed hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inl ⟨ordB,by omega⟩) (by omega)
theorem large_shallow (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (small : G.secondSmallestDegree≤10) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x) (wide : 2*G.secondSmallestDegree ≤ B.card)
    (common : ∃x∈A,∀i∈S,G.Adj x i)
    (privateP : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q) (privateQ : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p) :
    ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
  classical
  have n := total sides (by simp [pair,ne])
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  obtain ⟨a,count,limit⟩ := Graph189ShallowMixedPair.census_with_ports hc sides pair ne nonadj sc conA point wide
    shallow free common privateP privateQ
  change 2*Fintype.card V≤6*G.secondSmallestDegree+(ports G B S).card at count
  change (ports G B S).card ≤ G.secondSmallestDegree at limit
  exact mixed hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inr ⟨by omega,by omega⟩) (by omega)
theorem clean_from_seven (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (nonadj : ¬G.Adj p q) (cleanB : Graph189CleanSideCounts.Clean G B p q)
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (common : ∃x∈A,∀i∈S,G.Adj x i) : ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  let R (W : Finset V) := (W.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card
  let T := A.filter (fun v => G.dist p v=1 ∧ G.dist q v=1)
  have n := total sides (by simp [pair,ne])
  have lo : 7 ≤ k := large
  change 4*k ≤ Fintype.card V+5 at floor
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have row := Graph189CleanPairOrder.nonport_order hc point sides.swap pair ne sc big cleanB
  change Fintype.card V+R B+R A+T.card≤4*k+2 at row
  have col := Graph189PrivateContactProfile.order_of_common hc sides pair ne sc point cleanB.private_ports common
  change A.card+3≤2*k+R A at col
  obtain ⟨z,za,both⟩ := common
  have share : 1 ≤ T.card := card_pos.mpr ⟨z,mem_filter.mpr ⟨za,dist_eq_one_iff_adj.mpr (both p (by simp [pair])).symm,
    dist_eq_one_iff_adj.mpr (both q (by simp [pair])).symm⟩⟩
  have marks : (ports G B S).card ≤ k := port_bound hc sides point za both
  have sumB : (ports G B S).card+R B=B.card := port_sum _ pair
  have sumA : (ports G A S).card+R A=A.card := port_sum _ pair
  have two := Graph189DirtyRoutes.contacts hc point sides.swap pair sc big cleanB.private_ports
  obtain ⟨x,xp,y,yp,xy⟩ := one_lt_card.mp two
  have reg (v : V) (vc : v∈B) (h : k ≤ G.degree v) : k ≤ B.card := by
    let t : B := ⟨v,vc⟩
    have drop := Graph189CleanSideRoute.loss sides.swap pair cleanB.private_ports t
    have room := (G.induce (B:Set V)).degree_lt_card_verts t
    change _ < Fintype.card B at room
    rw [Fintype.card_coe] at room
    change G.degree v ≤ _+1 at drop
    omega
  have bmin := (degree_pair (G:=G) x y xy).elim (reg x (mem_filter.mp xp).1) (reg y (mem_filter.mp yp).1)
  by_cases bal : A.card+1≤2*k ∧ B.card+1≤2*k
  · exact balanced hc cap large minimum big sides pair ne sc nonadj cleanB.private_ports conA conB bal.1 bal.2
  apply mixed_sharp hc cap (by omega) minimum big (by change Fintype.card V≤5*k-5; omega) sides pair ne sc nonadj cleanB.private_ports conA conB
  · left; change B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A S).card
    constructor <;> omega
  · change min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3 ≤ k
    omega
end Graph189SmallMixedPair
end

section
open SimpleGraph Finset
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem least_two_marks (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (two : 2 ≤ A.card)
    (least : ∀ C D T,Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) :
    2≤(A.filter (G.Adj p)).card := by
  classical
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  obtain ⟨⟨x,xa,xp⟩,_⟩ := sides.contacts_of_minimum (fun T h => Graph189CutSides.connected_after_smaller_deletion T (h.trans_le sc)) ps
  by_contra! few
  have only : ∀v∈A,G.Adj p v → v=x := by
    intro v va pv
    exact card_le_one.mp (by omega : (A.filter (G.Adj p)).card≤1) v (mem_filter.mpr ⟨va,pv⟩) x (mem_filter.mpr ⟨xa,xp.symm⟩)
  have xq : x≠q := fun eq => disjoint_left.mp sides.left_cut xa (eq ▸ qs)
  have xnp : x≠p := fun eq => disjoint_left.mp sides.left_cut xa (eq ▸ ps)
  have cnt := card_erase_add_one xa
  have cut : Graph189CutSides.CutSides G (A.erase x) (insert p B) {x,q} := by
    refine ⟨card_pos.mp (by omega),⟨p,mem_insert_self _ _⟩,?_,?_,?_,?_,?_⟩
    · refine disjoint_left.mpr (fun v hv hi => ?_)
      rcases mem_insert.mp hi with rfl|h
      · exact disjoint_left.mp sides.left_cut (mem_erase.mp hv).2 ps
      · exact disjoint_left.mp sides.apart (mem_erase.mp hv).2 h
    · refine disjoint_left.mpr (fun v hv hi => ?_)
      rcases (show v=x ∨ v=q by simpa using hi) with h|rfl
      · exact (mem_erase.mp hv).1 h
      · exact disjoint_left.mp sides.left_cut (mem_erase.mp hv).2 qs
    · refine disjoint_left.mpr (fun v hv hi => ?_)
      rcases (show v=x ∨ v=q by simpa using hi) with rfl|rfl
      · exact (mem_insert.mp hv).elim xnp (fun h => disjoint_left.mp sides.apart xa h)
      · exact (mem_insert.mp hv).elim ne.symm (fun h => disjoint_left.mp sides.right_cut h qs)
    · intro v
      rcases sides.cover v with h|h|h
      · by_cases eq : v=x
        · exact Or.inr (Or.inr (by simp [eq]))
        · exact Or.inl (mem_erase.mpr ⟨eq,h⟩)
      · exact Or.inr (Or.inl (mem_insert_of_mem h))
      · rcases (show v=p ∨ v=q by simpa [pair] using h) with rfl|rfl <;> simp
    · intro u hu v hv e
      rcases mem_insert.mp hv with rfl|vb
      · exact (mem_erase.mp hu).1 (only _ (mem_erase.mp hu).2 e.symm)
      · exact sides.no_cross _ (mem_erase.mp hu).2 _ vb e
  have no := least _ _ _ cut (by simp [xq])
  omega
theorem two_side_ports (sides : Graph189CutSides.CutSides G A B S) (sz : S.card=2)
    (sc : S.card ≤ G.vertexConnectivity) (two : 2 ≤ A.card) : 2≤(ports G A S).card := by
  classical
  obtain ⟨T,ts,tm,f,edges⟩ := Graph189ExteriorGap.matching_at_component_boundary S A sides.left_cut.symm
    (fun x xa y ya e => by
      rcases sides.cover y with h|h|h
      · exact (ya h).elim
      · exact (sides.no_cross _ xa _ h e).elim
      · exact h) sz.ge two (fun cut lt => Graph189CutSides.connected_after_smaller_deletion cut (by omega))
  let embed : T ↪ (ports G A S) := ⟨fun i => ⟨(f i).val,mem_filter.mpr ⟨(f i).property,i.val,ts i.property,edges i⟩⟩,
    fun i j e => f.injective (Subtype.ext (congrArg (fun w : (ports G A S) => w.val) e))⟩
  have h := Fintype.card_le_of_embedding embed
  rw [Fintype.card_coe,Fintype.card_coe] at h
  omega
end Graph189SmallMixedPair
end

section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ShallowCommonOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem radius (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (two : 2 ≤ G.vertexConnectivity) {x : V} (xa : x∈A) (common : ∀i∈S,G.Adj x i)
    (few : (A.filter (fun v => G.dist x v=2)).card≤1) (v : V) (va : v∈A) :
    G.dist x v≤2 := by
  classical
  by_contra! far
  let T := A.filter (fun w => G.dist x w=2)
  let H := G.induce {w : V | w∉T}
  have small : T.card < G.vertexConnectivity := by
    change T.card≤1 at few
    omega
  have con : H.Connected := Graph189CutSides.connected_after_smaller_deletion T small
  have vx : v∉T := fun h => (Nat.ne_of_gt far) (mem_filter.mp h).2
  have xx : x∉T := by simp [T]
  obtain ⟨p⟩ := con ⟨v,vx⟩ ⟨x,xx⟩
  obtain ⟨a,b,⟨aa,fa⟩,nb,e,_⟩ := Graph189CutSides.walk_exits
    (fun w : {w : V | w∉T} => w.val∈A ∧ 2 < G.dist x w.val) p ⟨va,far⟩ (by simp)
  have near := hc.dist_triangle (u:=x) (v:=b.val) (w:=a.val)
  rw [dist_eq_one_iff_adj.mpr (show G.Adj b.val a.val from e.symm)] at near
  rcases sides.cover b.val with ba|bb|bs
  · have dist : G.dist x b.val≤2 := by by_contra! h; exact nb ⟨ba,h⟩
    exact b.property (mem_filter.mpr ⟨ba,by omega⟩)
  · exact sides.no_cross a.val aa b.val bb e
  · rw [dist_eq_one_iff_adj.mpr (common b.val bs)] at near
    omega
theorem nonport_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (two : 2 ≤ G.vertexConnectivity) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u : V} (ua : u∈A) (common : ∀i∈S,G.Adj u i)
    (many : G.secondSmallestDegree≤(B.filter (fun v => ∃i∈S,G.Adj i v)).card+1) :
    ∃T : Finset V,T.card≤1 ∧ ∀w∈A,w∉T → (¬∃j∈S,G.Adj j w) → ∀i∈S,G.dist i w=2 := by
  classical
  let T := A.filter (fun w => G.dist u w=2)
  let P := B.filter (fun w => ∃i∈S,G.Adj i w)
  have small : T.card≤1 := by
    have dis : Disjoint T P := sides.apart.mono (filter_subset _ _) (filter_subset _ _)
    have no : u∉T∪P := by
      intro hu
      rcases mem_union.mp hu with ut|up
      · have := (mem_filter.mp ut).2
        simp at this
      · exact Finset.disjoint_left.mp sides.apart ua (mem_filter.mp up).1
    have q := Graph189TwofoldCover.outside_quota point (T∪P) no
    rw [filter_eq_self.mpr (by
      intro w hw
      rcases mem_union.mp hw with wt|wp
      · simp [(mem_filter.mp wt).2]
      · obtain ⟨wb,i,si,iw⟩ := mem_filter.mp wp
        rw [Graph189PortDifference.cross_two hc sides ua wb (common i si) iw]
        decide),card_union_of_disjoint dis] at q
    change G.secondSmallestDegree ≤ P.card+1 at many
    omega
  refine ⟨T,small,?_⟩
  intro w wa wt nonport i si
  have wi : w≠i := fun eq => Finset.disjoint_left.mp sides.left_cut wa (eq.symm ▸ si)
  have uw : G.Adj u w := by
    by_contra fail
    have neq : u≠w := fun eq => nonport ⟨i,si,eq ▸ (common i si).symm⟩
    have near := radius hc sides two ua common small w wa
    have far := (hc u w).one_lt_dist_of_ne_of_not_adj neq fail
    exact wt (mem_filter.mpr ⟨wa,by omega⟩)
  exact Graph189LowDegreeTwo.two_edges (common i si).symm uw wi.symm (fun h => nonport ⟨i,si,h⟩)
theorem rich_order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (two : 2 ≤ G.vertexConnectivity) (sz : S.card=2)
    (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u v : V} (ua : u∈A) (cu : ∀i∈S,G.Adj u i) (vb : v∈B) (cv : ∀i∈S,G.Adj v i)
    (manyA : G.secondSmallestDegree≤(A.filter (fun v => ∃i∈S,G.Adj i v)).card+1)
    (manyB : G.secondSmallestDegree≤(B.filter (fun v => ∃i∈S,G.Adj i v)).card+1) :
    Fintype.card V≤3*G.secondSmallestDegree+4 := by
  classical
  let P (R : Finset V) := R.filter (fun w => ∃i∈S,G.Adj i w)
  obtain ⟨ta,sa,atA⟩ := nonport_quota hc sides two point ua cu manyB
  obtain ⟨tb,sb,atB⟩ := nonport_quota hc sides.swap two point vb cv manyA
  obtain ⟨i,si⟩ := card_pos.mp (show 0 < S.card by omega)
  let E := (univ.filter (fun w => Even (G.dist i w))).erase i
  have me : i∈univ.filter (fun w => Even (G.dist i w)) := by simp
  have ecard := card_erase_add_one me
  have ec : E.card ≤ G.secondSmallestDegree := by
    have b := point i
    change (univ.filter (fun w => Even (G.dist i w))).card ≤ _ at b
    change ((univ.filter _).erase i).card ≤ _
    omega
  have one {R T : Finset V} (apart : Disjoint R S)
      (atR : ∀w∈R,w∉T → (¬∃j∈S,G.Adj j w) → ∀i∈S,G.dist i w=2) (w : V) (wr : w∈R) :
      w∈P R ∨ w∈T ∨ w∈E := by
    by_cases port : ∃j∈S,G.Adj j w
    · exact Or.inl (mem_filter.mpr ⟨wr,port⟩)
    by_cases wt : w∈T
    · exact Or.inr (Or.inl wt)
    have ne : w≠i := fun eq => Finset.disjoint_left.mp apart wr (eq.symm ▸ si)
    exact Or.inr (Or.inr (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by simp [atR w wr wt port i si]⟩⟩))
  have cover : univ⊆(S∪(P A∪P B))∪((ta∪tb)∪E) := by
    intro w _
    rcases sides.cover w with wa|wb|ws
    · rcases one sides.left_cut atA w wa with p|t|e
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _ p))
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ t))
      · exact mem_union_right _ (mem_union_right _ e)
    · rcases one sides.right_cut atB w wb with p|t|e
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _ p))
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ t))
      · exact mem_union_right _ (mem_union_right _ e)
    · exact mem_union_left _ (mem_union_left _ ws)
  have n := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at n
  have aa := card_union_le S (P A∪P B)
  have ab := card_union_le (P A) (P B)
  have ba := card_union_le (ta∪tb) E
  have bb := card_union_le ta tb
  have pA : (P A).card ≤ G.secondSmallestDegree := port_bound hc sides.swap point vb cv
  have pB : (P B).card ≤ G.secondSmallestDegree := port_bound hc sides point ua cu
  omega
end Graph189ShallowCommonOrder
end

section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ShallowCommonOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem offset (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {z c : V} (za : z∈A) (ca : c∈A) (zc : G.Adj z c)
    (no : ∀ i∈S,¬G.Adj z i) (hit : ∀i∈S,G.Adj c i) (v : V) (vb : v∈B) :
    G.dist z v=G.dist c v+1 := by
  obtain ⟨w,len⟩ := (hc z v).exists_walk_length_eq_dist
  obtain ⟨a,sa,atA⟩ := sides.meets za vb w
  have wt := congrArg Walk.length (Walk.take_spec w atA)
  rw [Walk.length_append] at wt
  have l := G.dist_le (w.takeUntil a atA)
  have r := G.dist_le (w.dropUntil a atA)
  have ne : z≠a := fun eq => Finset.disjoint_left.mp sides.left_cut za (eq.symm ▸ sa)
  have lo := (hc z a).one_lt_dist_of_ne_of_not_adj ne (no a sa)
  have cv := hc.dist_triangle (u:=c) (v:=a) (w:=v)
  rw [dist_eq_one_iff_adj.mpr (hit a sa)] at cv
  have zv := hc.dist_triangle (u:=z) (v:=c) (w:=v)
  rw [dist_eq_one_iff_adj.mpr zc] at zv
  omega
theorem no_high (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (sz : S.card=2) (high : ¬ ∃x∈A,G.secondSmallestDegree ≤ G.degree x) :
    ∃x∈A, G.degree x=2 := by
  classical
  push_neg at high
  obtain ⟨x,xa⟩ := sides.left_nonempty
  have ns : G.neighborFinset x⊆S := by
    intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    rcases sides.cover y with ya|yb|ys
    · rcases degree_pair (G:=G) x y e.ne with h|h
      · exact ((not_lt_of_ge h) (high x xa)).elim
      · exact ((not_lt_of_ge h) (high y ya)).elim
    · exact (sides.no_cross x xa y yb e).elim
    · exact ys
  have bound := card_le_card ns
  rw [G.card_neighborFinset_eq_degree] at bound
  have low := Graph189CutSides.connectivity_le_degree (G:=G) x
  exact ⟨x,xa,by omega⟩
theorem few_ports (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sz : S.card=2) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (shallow : ∀v∈A,G.secondSmallestDegree ≤ G.degree v → ∃i∈S,G.Adj i v)
    (highA : ∃x∈A,G.secondSmallestDegree ≤ G.degree x)
    (few : (A.filter (fun v => ∃i∈S,G.Adj i v)).card+2 ≤ G.secondSmallestDegree) :
    Fintype.card V≤3*G.secondSmallestDegree+1 := by
  classical
  let k := G.secondSmallestDegree
  let P (R : Finset V) := R.filter (fun v => ∃i∈S,G.Adj i v)
  change (P A).card+2 ≤ k at few
  obtain ⟨x,xa,xh⟩ := highA
  have offA : (A\P A).card≤1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra ne
    rcases degree_pair (G:=G) a b ne with h|h
    · exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,shallow a (mem_sdiff.mp ha).1 h⟩)
    · exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,shallow b (mem_sdiff.mp hb).1 h⟩))
  have sizeA := card_sdiff_add_card_eq_card (show P A⊆A from filter_subset _ _)
  have cover : univ⊆(A∪B)∪S := by
    intro y _
    rcases sides.cover y with a|b|s
    · exact mem_union_left _ (mem_union_left _ a)
    · exact mem_union_left _ (mem_union_right _ b)
    · exact mem_union_right _ s
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at total
  have split := card_union_le A B
  have incl {a : V} (aa : a∈A) : insert a (G.neighborFinset a)⊆A∪S := by
    intro w hw
    rcases mem_insert.mp hw with same|wn
    · exact mem_union_left _ (same.symm ▸ aa)
    rcases sides.cover w with wa|wb|ws
    · exact mem_union_left _ wa
    · exact (sides.no_cross a aa w wb ((G.mem_neighborFinset _ _).mp wn)).elim
    · exact mem_union_right _ ws
  have nAS := card_union_of_disjoint sides.left_cut
  have xdeg := card_le_card (incl xa)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,nAS] at xdeg
  change k ≤ G.degree x at xh
  have nonempty : (A\P A).Nonempty := card_pos.mp (by omega)
  obtain ⟨z,az⟩ := nonempty
  obtain ⟨za,np⟩ := mem_sdiff.mp az
  have nonport (i : V) (si : i∈S) : ¬G.Adj z i := fun e => np (mem_filter.mpr ⟨za,i,si,e.symm⟩)
  have xp : x∈P A := mem_filter.mpr ⟨xa,shallow x xa xh⟩
  have neq : x≠z := fun eq => np (eq ▸ xp)
  have equality : insert x (G.neighborFinset x)=A∪S := by
    apply eq_of_subset_of_card_le (incl xa)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,nAS]
    omega
  have touch (w : V) (wa : w∈A∪S) (ne : w≠x) : G.Adj x w := by
    rw [←equality] at wa
    exact (G.mem_neighborFinset _ _).mp ((mem_insert.mp wa).resolve_left ne)
  have all (i : V) (si : i∈S) : G.Adj x i := touch i (mem_union_right _ si)
    (fun eq => Finset.disjoint_left.mp sides.left_cut xa (eq ▸ si))
  have xz := touch z (mem_union_left _ za) neq.symm
  have dis : Disjoint ({x,z}:Finset V) B := Finset.disjoint_left.mpr (fun a ha ab => by
    rcases (show a=x ∨ a=z by simpa using ha) with rfl|rfl
    · exact Finset.disjoint_left.mp sides.apart xa ab
    · exact Finset.disjoint_left.mp sides.apart za ab)
  have small := Graph189PortDifference.even_cover ({x,z}:Finset V) B k dis point (by
    intro w wb
    have eq := offset hc sides za xa xz.symm nonport all w wb
    by_cases he : Even (G.dist x w)
    · exact ⟨x,by simp,he⟩
    · exact ⟨z,by simp,by rw [Nat.even_iff] at he ⊢; omega⟩)
  rw [show ({x,z}:Finset V).card=2 by simp [neq]] at small
  change Fintype.card V≤3*k+1
  omega
theorem profile (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sc : S.card ≤ G.vertexConnectivity) (sz : S.card=2) (point : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (shallow : ∀v∈A,G.secondSmallestDegree ≤ G.degree v → ∃i∈S,G.Adj i v)
    (highA : ∃x∈A,G.secondSmallestDegree ≤ G.degree x)
    (commonA : ∃u∈A,∀i∈S,G.Adj u i) (commonB : ∃v∈B,∀i∈S,G.Adj v i) :
    Fintype.card V≤3*G.secondSmallestDegree+1 ∨
      (A.card ≤ G.secondSmallestDegree+1 ∧
        B.card ≤ G.secondSmallestDegree+1+(B.filter (fun v => ∃i∈S,G.Adj i v)).card ∧
        (B.filter (fun v => ∃i∈S,G.Adj i v)).card ≤ G.secondSmallestDegree) := by
  classical
  let k := G.secondSmallestDegree
  let P (R : Finset V) := R.filter (fun v => ∃i∈S,G.Adj i v)
  obtain ⟨u,ua,cu⟩ := commonA
  obtain ⟨v,vb,cv⟩ := commonB
  obtain ⟨x,xa,xh⟩ := highA
  have pA : (P A).card ≤ k := port_bound hc sides.swap point vb cv
  have pB : (P B).card ≤ k := port_bound hc sides point ua cu
  have offA : (A\P A).card≤1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra ne
    rcases degree_pair (G:=G) a b ne with h|h
    · exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,shallow a (mem_sdiff.mp ha).1 h⟩)
    · exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,shallow b (mem_sdiff.mp hb).1 h⟩))
  have sizeA := card_sdiff_add_card_eq_card (show P A⊆A from filter_subset _ _)
  have cover : univ⊆(A∪B)∪S := by
    intro y _
    rcases sides.cover y with a|b|s
    · exact mem_union_left _ (mem_union_left _ a)
    · exact mem_union_left _ (mem_union_right _ b)
    · exact mem_union_right _ s
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at total
  have split := card_union_le A B
  by_cases many : k≤(P A).card+1
  · obtain ⟨T,Tsmall,nearPort⟩ := nonport_quota hc sides.swap (by omega) point vb cv many
    obtain ⟨i,si⟩ := card_pos.mp (show 0 < S.card by omega)
    let E := (univ.filter (fun w => Even (G.dist i w))).erase i
    have ie : i∈univ.filter (fun w => Even (G.dist i w)) := by simp
    have quota := point i
    have ecard := card_erase_add_one ie
    change (univ.filter (fun w => Even (G.dist i w))).card ≤ k+1 at quota
    have emax : E.card ≤ k := by change ((univ.filter _).erase i).card ≤ k; omega
    have coverB : B⊆(P B∪E)∪T := by
      intro w wb
      by_cases port : ∃j∈S,G.Adj j w
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨wb,port⟩))
      by_cases wt : w∈T
      · exact mem_union_right _ wt
      have wi : w≠i := fun eq => Finset.disjoint_left.mp sides.right_cut wb (eq.symm ▸ si)
      exact mem_union_left _ (mem_union_right _ (mem_erase.mpr
        ⟨wi,mem_filter.mpr ⟨mem_univ _,by simp [nearPort w wb wt port i si]⟩⟩))
    have bsize := (card_le_card coverB).trans (card_union_le _ _)
    have bc := card_union_le (P B) E
    right
    change A.card ≤ k+1 ∧ B.card ≤ k+1+(P B).card ∧ (P B).card ≤ k
    exact ⟨by omega,by omega,pB⟩
  have bound := few_ports hc sides sz point shallow ⟨x,xa,xh⟩ (by
    change (P A).card+2 ≤ k
    omega)
  exact Or.inl bound
end Graph189ShallowCommonOrder
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189DirtySideOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem order (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q)
    (sc : S.card ≤ G.vertexConnectivity) (con : (G.induce (A:Set V)).Connected)
    (privateA : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q))
    (dirty : ¬Graph189CleanSideCounts.Clean G A p q) : B.card+1≤2*G.secondSmallestDegree := by
  classical
  by_contra tooMany
  apply dirty
  have ps : p∈S := by simp [pair]
  have qs : q∈S := by simp [pair]
  have sz : S.card=2 := by simp [pair,ne]
  have contact (i : V) (si : i∈S) := (sides.contacts_of_minimum (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) si).1
  have farPort {i j : V} (pair' : S={i,j}) (ij : i≠j)
      (free : ∀x∈A,¬(G.Adj x i ∧ G.Adj x j))
      {x : V} (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) (xi : G.Adj x i) :
      G.dist j x=2 := by
    have js : j∈S := by simp [pair']
    have noZero : G.dist j x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut xa
      ((hc.dist_eq_zero_iff.mp h) ▸ js)
    have noOne : G.dist j x≠1 := fun h => free x xa ⟨xi,(dist_eq_one_iff_adj.mp h).symm⟩
    by_contra nt
    obtain ⟨v,va,vj⟩ := contact j js
    exact tooMany (Graph189FarPrivatePort.order hc sides con pair' ij sc cap xa xi (by
      rw [G.dist_comm (u:=x) (v:=j)]; omega) high ⟨v,va,fun iv => free v va ⟨iv.symm,vj⟩⟩)
  have nonport {x : V} (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x)
      (xp : G.dist p x≠1) (xq : G.dist q x≠1) : G.dist p x=2 ∧ G.dist q x=2 := by
    have pos (i : V) (si : i∈S) : G.dist i x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut xa
      ((hc.dist_eq_zero_iff.mp h) ▸ si)
    have dp := pos p ps
    have dq := pos q qs
    have meet : G.dist p x=2 ∨ G.dist q x=2 := by
      by_contra! miss
      have low := Graph189PrivateSideSize.far_low_of_size hc cap sides.swap pair ne sc (by omega) xa (by omega) (by omega)
      omega
    have sole {i : V} (w : Graph189SoleNearestSides.Witness G A S x i) : False := by
      obtain ⟨ports,remote⟩ := Graph189SoleNearestSides.debit hc sides sc cap w
      rw [sz] at ports remote
      let H := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
      have pop := card_filter_add_card_filter_not (s:=H) (p:=G.Adj i)
      have marked := card_le_card (filter_subset_filter (G.Adj i) (show H⊆B from filter_subset _ _))
      have lowCount : (B\H).card≤1 := by
        apply card_le_one.mpr
        intro u hu v hv
        by_contra diff
        exact (degree_pair (G:=G) u v diff).elim
          (fun uh => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,uh⟩))
          (fun vh => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,vh⟩))
      have total := card_sdiff_add_card_eq_card (show H⊆B from filter_subset _ _)
      change (H.filter (fun t => ¬G.Adj i t)).card+2 ≤ G.secondSmallestDegree at remote
      omega
    have noport (i : V) (si : i∈S) (e : G.Adj i x) : False := by
      have h := dist_eq_one_iff_adj.mpr e
      rcases (show i=p ∨ i=q by simpa [pair] using si) with ip|iq
      · exact xp (ip ▸ h)
      · exact xq (iq ▸ h)
    by_contra fail
    rcases meet with hp|hq
    · apply sole (i:=p) ⟨xa,ps,high,noport,hp,?_⟩
      intro j js metric
      rcases (show j=p ∨ j=q by simpa [pair] using js) with e|e
      · exact e.symm
      · exact (fail ⟨hp,e ▸ metric⟩).elim
    · apply sole (i:=q) ⟨xa,qs,high,noport,hq,?_⟩
      intro j js metric
      rcases (show j=p ∨ j=q by simpa [pair] using js) with e|e
      · exact (fail ⟨e ▸ metric,hq⟩).elim
      · exact e.symm
  refine ⟨privateA,?_,fun x xa hi xp xq => nonport xa hi xp xq⟩
  intro x xa hi
  by_cases xp : G.Adj p x
  · exact Or.inr (farPort pair ne privateA xa hi xp.symm)
  by_cases xq : G.Adj q x
  · exact Or.inl (farPort (i:=q) (j:=p) (by simpa [Finset.pair_comm] using pair) ne.symm
      (fun y ya h => privateA y ya h.symm) xa hi xq.symm)
  exact Or.inl (nonport xa hi (fun e => xp (dist_eq_one_iff_adj.mp e))
    (fun e => xq (dist_eq_one_iff_adj.mp e))).1
end Graph189DirtySideOrder
end

section
open Finset SimpleGraph Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MixedDeepCounts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
def ports (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) :=
  X.filter (fun y => ∃i∈S,G.Adj i y)
theorem nonports (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    {x : V} (deep : Deep G A S x) : (B\ports G B S).card+S.card ≤ G.secondSmallestDegree+1 := by
  classical
  let R := B\ports G B S
  let H := R.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have support : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,xi⟩ := mem_filter.mp hi
    exact deep.2.2 i si xi.symm
  have cover : H.filter (fun y => Even (G.dist x y))=H := filter_eq_self.mpr (by
    intro y hh
    obtain ⟨yr,hy⟩ := mem_filter.mp hh
    have low : Deep G B S y := ⟨(mem_sdiff.mp yr).1,hy,fun i si iy =>
      (mem_sdiff.mp yr).2 (mem_filter.mpr ⟨(mem_sdiff.mp yr).1,i,si,iy⟩)⟩
    obtain ⟨_,_,_,_,four⟩ := nearest hc sides cap deep low
    rw [four]; decide)
  have bd := Graph189BoundaryDebit.even_quota hc sides (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) cap
    (show H⊆B from (filter_subset _ _).trans sdiff_subset) deep.1
  rw [cover,support,card_empty,Nat.add_zero] at bd
  have few : (R\H).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra diff
    exact (degree_pair (G:=G) u v diff).elim
      (fun high => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩))
      (fun high => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩))
  have pop := card_sdiff_add_card_eq_card (show H⊆R from filter_subset _ _)
  change R.card+S.card ≤ G.secondSmallestDegree+1
  omega
theorem opposite (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (sz : S.card=2) {y z : V} (deep : Deep G B S y) (zb : z∈B) (common : ∀i∈S,G.Adj z i) :
    A.card+1≤2*G.secondSmallestDegree := by
  classical
  have debit := nonports hc cap sides.swap sc deep
  rw [sz] at debit
  have quota := port_bound hc sides.swap cap zb common
  change (ports G A S).card ≤ G.secondSmallestDegree at quota
  have total := card_sdiff_add_card_eq_card (show ports G A S⊆A from filter_subset _ _)
  omega
end Graph189MixedDeepCounts
end

section
open SimpleGraph Finset Graph189DenseSideRoute Graph189DeepCommonPair
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem join_common (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (upper : Fintype.card V≤5*G.secondSmallestDegree-5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (conB : (G.induce (B:Set V)).Connected) (two : 2 ≤ B.card)
    (room : B.card<2*(G.secondSmallestDegree-1)+(ports G B S).card) (loss : ℕ)
    (left : ∀i∈S,Route G A i loss)
    (enough : loss+min (max 1 (B.card-(2*G.secondSmallestDegree-4))) (max 2 (B.card-(2*G.secondSmallestDegree-3)))+3 ≤ G.secondSmallestDegree) :
    ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  have sz : S.card=2 := by simp [pair,ne]
  have many := two_side_ports sides.swap sz sc two
  obtain ⟨x,xP,y,Q,hQ,inB,lB⟩ := Graph189SmallPrivatePair.common_from_marks_sharp sides.swap pair ne conB large minimum
    (ports G B S) (filter_subset _ _) many (fun v vb e => mem_filter.mpr ⟨vb,p,by simp [pair],e⟩) room
  obtain ⟨_,i,si,ix⟩ := mem_filter.mp xP
  obtain ⟨a,b,r,hr,len⟩ := Graph189TwoSoleNearest.join_routes sides si (left i si)
    (show Route G B i (min (max 1 (B.card-(2*G.secondSmallestDegree-4))) (max 2 (B.card-(2*G.secondSmallestDegree-3)))) from ⟨x,y,Q,hQ,ix,inB,lB⟩)
  rw [sz] at len
  exact Graph189ExteriorLeaf.traceable_of_near_degree hc cap large upper minimum r hr (by omega)
theorem both_shallow (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected) (twoB : 2 ≤ B.card)
    (cA : ∃u∈A,∀i∈S,G.Adj u i) (cB : ∃u∈B,∀i∈S,G.Adj u i) (absent : ¬∃x,Deep G A S x) :
    ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  have sz : S.card=2 := by simp [pair,ne]
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have shallow (x : V) (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) : ∃i∈S,G.Adj i x := by
    by_contra! miss
    exact absent ⟨x,xa,high,miss⟩
  by_cases high : ∃x∈A,G.secondSmallestDegree ≤ G.degree x
  swap
  · obtain ⟨x,_,d⟩ := Graph189ShallowCommonOrder.no_high sides sc sz high
    have h := minimum.trans (G.minDegree_le_degree x)
    omega
  rcases Graph189ShallowCommonOrder.profile hc sides sc sz point shallow high cA cB with impossible|⟨left,right,count⟩
  · omega
  change B.card ≤ G.secondSmallestDegree+1+(ports G B S).card at right
  change (ports G B S).card ≤ G.secondSmallestDegree at count
  have n := total sides sz
  apply join_common hc cap large minimum (by omega) sides pair ne sc conB twoB (by omega) 0 _ (by omega)
  intro i si
  obtain ⟨⟨x,xa,xi⟩,_⟩ := sides.contacts_of_minimum (fun T lt => Graph189CutSides.connected_after_smaller_deletion T (lt.trans_le sc)) si
  have mark : (A.filter (G.Adj i)).Nonempty := ⟨x,mem_filter.mpr ⟨xa,xi.symm⟩⟩
  rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
  · exact Graph189SmallPrivatePair.short_common sides pair ne conA large minimum mark (by omega)
  · exact Graph189SmallPrivatePair.short_common sides (pair.trans (Finset.pair_comm _ _)) ne.symm conA large minimum mark (by omega)
theorem both (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected) (twoA : 2 ≤ A.card) (twoB : 2 ≤ B.card)
    (least : ∀ C D T,Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card)
    (cA : ∃u∈A,∀i∈S,G.Adj u i) (cB : ∃u∈B,∀i∈S,G.Adj u i) :
    ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  have sz : S.card=2 := by simp [pair,ne]
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases dA : ∃x,Deep G A S x
  swap
  · exact both_shallow hc cap large minimum big sides pair ne sc conA conB twoB cA cB dA
  by_cases dB : ∃x,Deep G B S x
  swap
  · exact both_shallow hc cap large minimum big sides.swap pair ne sc conB conA twoA cB cA dB
  obtain ⟨x,dx⟩ := dA
  obtain ⟨y,dy⟩ := dB
  obtain ⟨u,ua,cu⟩ := cA
  obtain ⟨v,vb,cv⟩ := cB
  let k := G.secondSmallestDegree
  have lo : 7 ≤ k := large
  have b := Graph189MixedDeepCounts.opposite hc point sides.swap sc sz dx ua cu
  have a := Graph189MixedDeepCounts.opposite hc point sides sc sz dy vb cv
  have remA := Graph189MixedDeepCounts.nonports hc point sides.swap sc dy
  have remB := Graph189MixedDeepCounts.nonports hc point sides sc dx
  rw [sz] at remA remB
  change (A\ports G A S).card+2 ≤ k+1 at remA
  change (B\ports G B S).card+2 ≤ k+1 at remB
  have sumA := card_sdiff_add_card_eq_card (show ports G A S⊆A from filter_subset _ _)
  have sumB := card_sdiff_add_card_eq_card (show ports G B S⊆B from filter_subset _ _)
  change A.card+1≤2*k at a
  change B.card+1≤2*k at b
  have n := total sides sz
  have order := least B A S sides.swap sz
  have short : A.card+3≤2*k := by
    by_contra! long
    have rich := Graph189ShallowCommonOrder.rich_order hc sides (by omega) sz point ua cu vb cv
      (by change k≤(ports G A S).card+1; omega) (by change k≤(ports G B S).card+1; omega)
    change Fintype.card V≤3*k+4 at rich
    omega
  apply join_common hc cap large minimum (by change Fintype.card V≤5*k-5; omega) sides pair ne sc conB twoB
    (by change B.card<2*(k-1)+(ports G B S).card; omega) 1 _ (by
      change 1+min (max 1 (B.card-(2*k-4))) (max 2 (B.card-(2*k-3)))+3 ≤ k
      omega)
  intro i si
  have run (j : V) (eq : S={i,j}) (diff : i≠j) : Route G A i 1 := by
    have two := least_two_marks sides eq diff sc twoA least
    obtain ⟨a,am,b,Q,hQ,inside,len⟩ := Graph189SmallPrivatePair.common_from_marks sides eq diff conA large minimum
      (A.filter (G.Adj i)) (filter_subset _ _) two (fun _ va e => mem_filter.mpr ⟨va,e⟩) (by change A.card<2*(k-1)+_; omega)
    refine ⟨a,b,Q,hQ,(mem_filter.mp am).2,inside,?_⟩
    change A.card ≤ Q.support.length+max 1 (A.card-(2*k-4)) at len
    omega
  rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
  · exact run q pair ne
  · exact run p (pair.trans (Finset.pair_comm _ _)) ne.symm
end Graph189SmallMixedPair
end

section
open SimpleGraph Finset Graph189DenseSideRoute
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallPrivatePair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem balanced (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (freeA : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) (freeB : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected)
    (ordA : A.card+1≤2*G.secondSmallestDegree) (ordB : B.card+1≤2*G.secondSmallestDegree) :
    ∃x y, ∃r : G.Walk x y,r.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  have lower : 7 ≤ k := large
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have size : S.card=2 := by simp [pair,ne]
  have reversePair : S={q,p} := pair.trans (Finset.pair_comm _ _)
  have join {C D : Finset V} (part : Graph189CutSides.CutSides G C D S)
      (highC : ∀x∈C,k ≤ G.degree x) (freeC : ∀x∈C,¬(G.Adj x p ∧ G.Adj x q))
      (freeD : ∀x∈D,¬(G.Adj x p ∧ G.Adj x q)) (conD : (G.induce (D:Set V)).Connected)
      (nC : C.card+1≤2*k) (nD : D.card+1≤2*k) (z : V) (zD : z∈D)
      (other : ∀x∈D,x≠z → k ≤ G.degree x) : ∃x y, ∃r : G.Walk x y,r.IsHamiltonian := by
    have revC (x : V) (h : x∈C) (both : G.Adj x q ∧ G.Adj x p) : False := freeC x h both.symm
    have revD (x : V) (h : x∈D) (both : G.Adj x q ∧ G.Adj x p) : False := freeD x h both.symm
    have cp := Graph189DirtyRoutes.contacts hc point part pair sc big freeC
    have cq := Graph189DirtyRoutes.contacts hc point part reversePair sc big revC
    have dp := Graph189DirtyRoutes.contacts hc point part.swap pair sc big freeD
    have dq := Graph189DirtyRoutes.contacts hc point part.swap reversePair sc big revD
    have finish {a : V} (sa : a∈S) (one : Route G C a 1) (three : Route G D a 3) :
        ∃x y, ∃r : G.Walk x y,r.IsHamiltonian := by
      obtain ⟨x,y,r,hr,near⟩ := Graph189TwoSoleNearest.join_routes part sa one three
      rw [size] at near
      apply Graph189OrdinaryPathGap.traceable_of_near_unrestricted hc
        (fun v => by simpa only [Nat.add_comm 1] using point v) (by omega) minimum r hr
      change Fintype.card V ≤ r.support.length+(k+1)/2+1
      omega
    rcases Graph189DirtyRoutes.exceptional_of_five (by omega : 5 ≤ k) part.swap pair freeD conD zD other nD dp dq with pRoute|qRoute
    · exact finish (by simp [pair] : p∈S)
        (Graph189DirtyRoutes.high_of_five (by omega : 5 ≤ k) part pair freeC highC nC cp) pRoute
    · exact finish (by simp [pair] : q∈S)
        (Graph189DirtyRoutes.high_of_five (by omega : 5 ≤ k) part reversePair revC highC nC cq) qRoute
  by_cases highA : ∀x∈A,k ≤ G.degree x
  · by_cases highB : ∀x∈B,k ≤ G.degree x
    · obtain ⟨z,zB⟩ := sides.right_nonempty
      exact join sides highA freeA freeB conB ordA ordB z zB (fun x xB _ => highB x xB)
    push_neg at highB
    obtain ⟨z,zB,low⟩ := highB
    exact join sides highA freeA freeB conB ordA ordB z zB (fun x _ diff =>
      (degree_pair (G:=G) x z diff).resolve_right (not_le.mpr low))
  push_neg at highA
  obtain ⟨z,zA,low⟩ := highA
  have highB (x : V) (xB : x∈B) : k ≤ G.degree x := (degree_pair (G:=G) x z (fun e =>
    Finset.disjoint_left.mp sides.apart zA (e ▸ xB))).resolve_right (not_le.mpr low)
  exact join sides.swap highB freeB freeA conA ordB ordA z zA (fun x _ diff =>
    (degree_pair (G:=G) x z diff).resolve_right (not_le.mpr low))
end Graph189SmallPrivatePair
end

section
open SimpleGraph Finset Graph189DenseSideRoute
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallPrivatePair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem clean_from_seven (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (clean : Graph189CleanSideCounts.Clean G A p q) (freeB : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected) :
    ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  let R (W : Finset V) := (W.filter (fun x => G.dist p x≠1 ∧ G.dist q x≠1)).card
  have lo : 7 ≤ k := large
  change 4*k ≤ Fintype.card V+5 at floor
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have size : S.card=2 := by simp [pair,ne]
  have pop := Graph189CleanPairOrder.nonport_order hc point sides pair ne sc big clean
  change Fintype.card V+R A+R B+_≤4*k+2 at pop
  have ordA := (Graph189PrivateContactProfile.population hc sides.swap pair ne sc point freeB).2
  have ordB := (Graph189PrivateContactProfile.population hc sides pair ne sc point clean.private_ports).2
  change A.card≤2*k-2+R A at ordA
  change B.card≤2*k-2+R B at ordB
  have total : A.card+B.card+2=Fintype.card V := by
    have all : A∪B∪S=univ := eq_univ_of_forall (by
      intro u
      rcases sides.cover u with h|h|h
      · exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h)
    have count := congrArg Finset.card all
    rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
      card_union_of_disjoint sides.apart,size,card_univ] at count
  have oneAnchor {C D : Finset V} (cut : Graph189CutSides.CutSides G C D S)
      (free : ∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) (i : V) (si : i∈S) : 2≤(C.filter (G.Adj i)).card := by
    rcases (show i=p ∨ i=q by simpa [pair] using si) with rfl|rfl
    · exact Graph189DirtyRoutes.contacts hc point cut pair sc big free
    · exact Graph189DirtyRoutes.contacts hc point cut (pair.trans (Finset.pair_comm _ _)) sc big (fun _ hx e => free _ hx e.symm)
  have lower {C D : Finset V} (cut : Graph189CutSides.CutSides G C D S)
      (free : ∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) : k ≤ C.card := by
    have two := oneAnchor cut free p (by simp [pair])
    obtain ⟨x,xp,y,yp,xy⟩ := one_lt_card.mp two
    have reg (v : V) (vc : v∈C) (h : k ≤ G.degree v) : k ≤ C.card := by
      let t : C := ⟨v,vc⟩
      have drop := Graph189CleanSideRoute.loss cut pair free t
      have room := (G.induce (C:Set V)).degree_lt_card_verts t
      change _ < Fintype.card C at room
      rw [Fintype.card_coe] at room
      change G.degree v ≤ _+1 at drop
      omega
    exact (degree_pair (G:=G) x y xy).elim (reg x (mem_filter.mp xp).1) (reg y (mem_filter.mp yp).1)
  have finish {C D : Finset V} (cut : Graph189CutSides.CutSides G C D S)
      (fc : ∀x∈C,¬(G.Adj x p ∧ G.Adj x q)) (fd : ∀x∈D,¬(G.Adj x p ∧ G.Adj x q))
      (cc : (G.induce (C:Set V)).Connected) (cd : (G.induce (D:Set V)).Connected)
      (sort : C.card ≤ D.card) (toc : C.card+D.card+2=Fintype.card V)
      (budget : Fintype.card V+R C+R D≤4*k+2) (boundC : C.card≤2*k-2+R C) (boundD : D.card≤2*k-2+R D) :
      ∃u v, ∃r : G.Walk u v,r.IsHamiltonian := by
    let P := D.filter (fun v => ∃i∈S,G.Adj i v)
    have sums := card_filter_add_card_filter_not (s:=D) (p:=fun v => ∃i∈S,G.Adj i v)
    have eq : D.filter (fun v => ¬∃i∈S,G.Adj i v)=D.filter (fun v => G.dist p v≠1 ∧ G.dist q v≠1) := by
      ext v
      simp [pair,dist_eq_one_iff_adj,not_or]
    rw [eq] at sums
    change P.card+R D=D.card at sums
    have dc := lower cut.swap fd
    have ccnt := lower cut fc
    obtain ⟨x,xP,y,r,hr,inD,lenD⟩ := from_marks cut.swap pair fd cd minimum P (filter_subset _ _)
      (card_pos.mp (by omega)) (by change D.card<2*(k-1)+P.card; omega)
    obtain ⟨_,i,si,ix⟩ := mem_filter.mp xP
    have two := oneAnchor cut fc i si
    obtain ⟨a,ap,b,t,ht,inC,lenC⟩ := from_marks cut pair fc cc minimum (C.filter (G.Adj i)) (filter_subset _ _)
      (card_pos.mp (by omega)) (by change C.card<2*(k-1)+_; omega)
    have first : Route G C i (C.card-(2*k-2)) := ⟨a,b,t,ht,(mem_filter.mp ap).2,inC,lenC⟩
    have last : Route G D i (D.card-(2*k-2)) := ⟨x,y,r,hr,ix,inD,lenD⟩
    obtain ⟨u,v,Q,hQ,len⟩ := Graph189TwoSoleNearest.join_routes cut si first last
    rw [size] at len
    apply Graph189ExteriorLeaf.traceable_of_near_degree hc cap large (by change Fintype.card V≤5*k-5; omega) minimum Q hQ
    change Fintype.card V+2 ≤ Q.support.length+k
    omega
  by_cases sort : A.card ≤ B.card
  · exact finish sides clean.private_ports freeB conA conB sort total (by omega) ordA ordB
  exact finish sides.swap freeB clean.private_ports conB conA (by omega) (by omega) (by omega) ordB ordA
theorem private_from_seven (hc : G.Connected) (cap : MaxEvenBound G)
    (large : 7 ≤ G.secondSmallestDegree) (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (minimum : 3 ≤ G.minDegree)
    (floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (pair : S={p,q}) (ne : p≠q) (sc : S.card ≤ G.vertexConnectivity)
    (freeA : ∀x∈A,¬(G.Adj x p ∧ G.Adj x q)) (freeB : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (conA : (G.induce (A:Set V)).Connected) (conB : (G.induce (B:Set V)).Connected) :
    ∃x y, ∃r : G.Walk x y,r.IsHamiltonian := by
  classical
  by_cases cleanA : Graph189CleanSideCounts.Clean G A p q
  · exact clean_from_seven hc cap large minimum big floor sides pair ne sc cleanA freeB conA conB
  by_cases cleanB : Graph189CleanSideCounts.Clean G B p q
  · exact clean_from_seven hc cap large minimum big floor sides.swap pair ne sc cleanB freeA conB conA
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  exact balanced hc cap (by omega) minimum (by omega) sides pair ne sc freeA freeB conA conB
    (Graph189DirtySideOrder.order hc point sides.swap pair ne sc conB freeB cleanB)
    (Graph189DirtySideOrder.order hc point sides pair ne sc conA freeA cleanA)
end Graph189SmallPrivatePair
end

section
open Finset SimpleGraph
namespace Graph189ProtectedExchange
open Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
theorem overlap (A : Finset ℕ) (lo hi : ℕ)
    (unmarked : ∀ i ∈ Ico lo hi, i ∉ A)
    (internal : ∀ i ∈ A, 0 < i) :
    ((crossIndices A A) ∩ Ico lo hi).card ≤ 2 := by
  have subset : (crossIndices A A) ∩ Ico lo hi ⊆ {lo,hi-1} := by
    intro v hv
    obtain ⟨w,hv⟩ := mem_inter.mp hv
    obtain ⟨vlow,vhigh⟩ := mem_Ico.mp hv
    have shifts : v ∈ A.image (fun i => i-1) ∪ A.image (fun i => i+1) := by
      rcases mem_union.mp w with h | h
      · simpa only [inter_self] using h
      · exact False.elim ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1)
    apply mem_insert.mpr
    rcases mem_union.mp shifts with left | right
    · obtain ⟨i,hiA,eq⟩ := mem_image.mp left
      have := internal i hiA
      have notInside : ¬(lo ≤ i ∧ i < hi) := fun h => unmarked i (mem_Ico.mpr h) hiA
      exact Or.inr (mem_singleton.mpr (by omega))
    · obtain ⟨i,hiA,eq⟩ := mem_image.mp right
      have notInside : ¬(lo ≤ i ∧ i < hi) := fun h => unmarked i (mem_Ico.mpr h) hiA
      exact Or.inl (by omega)
  exact (card_le_card subset).trans card_le_two
theorem terminal_contradiction (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {x y : V} (outx : x ∉ p.support) (outy : y ∉ p.support) (edge : G.Adj x y)
    (shared : contactPositions p y = contactPositions p x)
    {lo hi k : ℕ} (bound : hi ≤ p.support.length)
    (unmarked : ∀ i ∈ Ico lo hi, i ∉ contactPositions p x)
    (via : ∀ i ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert i) w)
    (tight : hi-lo+(contactPositions p x).card = k+1)
    (three : 3 ≤ (contactPositions p x).card)
    (cap : G.distEven x ≤ k+1) : False := by
  classical
  let A := contactPositions p x
  let W := crossIndices A A
  let J := Ico lo hi
  obtain ⟨count,witness⟩ := protected_cross_indices p hp t longest outx outy edge
  rw [shared] at count witness
  change A.card+A.card ≤ W.card+1 at count
  have internal (i : ℕ) (h : i ∈ A) : 0 < i := by
    obtain ⟨hi,adj⟩ := (mem_contactPositions p x i).mp h
    exact (protected_contact_internal p hp t longest outx ⟨i,hi⟩ (by simpa [get_at] using adj)).1
  have lose : (W ∩ J).card ≤ 2 := overlap A lo hi unmarked internal
  have good (i : ℕ) (mem : i ∈ W ∪ J) : i < p.support.length ∧ G.dist x (p.getVert i)=2 := by
    rcases mem_union.mp mem with h|h
    · exact witness i h
    · obtain ⟨_,lt⟩ := mem_Ico.mp h
      have ri := lt.trans_le bound
      obtain ⟨w,hx,hw⟩ := via i h
      have different : x ≠ p.getVert i := fun e => outx (e ▸ p.getVert_mem_support i)
      have missing : ¬G.Adj x (p.getVert i) := fun adj =>
        unmarked i h ((mem_contactPositions p x i).mpr ⟨ri,adj.symm⟩)
      exact ⟨ri,two_step_metric different missing hx hw⟩
  let T := (W ∪ J).image p.getVert
  have inj : Set.InjOn p.getVert ((W ∪ J : Finset ℕ) : Set ℕ) := by
    intro i hi j hj eq
    have := (good _ hi).1
    have := (good _ hj).1
    have := p.length_support
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) eq
  have absent : x ∉ T := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact outx (eq ▸ p.getVert_mem_support i)
  have sub : insert x T ⊆ univ.filter (fun v => Even (G.dist x v)) := by
    intro v h
    rcases mem_insert.mp h with rfl|mem
    · simp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      exact mem_filter.mpr ⟨mem_univ _,by rw [(good _ hi).2]; decide⟩
  have total := card_le_card sub
  change (insert x T).card ≤ G.distEven x at total
  rw [card_insert_of_notMem absent,show T.card=(W∪J).card from card_image_of_injOn inj] at total
  have union := card_union_add_card_inter W J
  have size : J.card=hi-lo := Nat.card_Ico _ _
  change hi-lo+A.card=k+1 at tight
  change 3 ≤ A.card at three
  omega
theorem contradiction_of_uniform_marks (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {x y : V} (outx : x ∉ p.support) (outy : y ∉ p.support) (edge : G.Adj x y)
    (marks : Finset (Fin p.support.length))
    (mx : ∀ i : Fin p.support.length, G.Adj p.support[i.val] x ↔ i ∈ marks)
    (my : ∀ i : Fin p.support.length, G.Adj p.support[i.val] y ↔ i ∈ marks)
    {lo hi k : ℕ} (bound : hi ≤ p.support.length)
    (unmarked : ∀ i : Fin p.support.length, lo ≤ i.val → i.val < hi → i ∉ marks)
    (via : ∀ i : Fin p.support.length, lo ≤ i.val → i.val < hi →
      ∃ w, G.Adj x w ∧ G.Adj p.support[i.val] w)
    (tight : hi-lo+marks.card = k+1) (three : 3 ≤ marks.card)
    (cap : G.distEven x ≤ k+1) : False := by
  classical
  have eq {v : V} (mark : ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i ∈ marks) :
      contactPositions p v=marks.image Fin.val := by
    ext i
    constructor
    · intro h
      obtain ⟨ri,edge⟩ := (mem_contactPositions p v i).mp h
      exact mem_image.mpr ⟨⟨i,ri⟩,(mark ⟨i,ri⟩).mp (by simpa [get_at] using edge),rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_contactPositions p v j.val).mpr ⟨j.isLt,by simpa [get_at] using (mark j).mpr hj⟩
  have size : (contactPositions p x).card=marks.card := by
    rw [eq mx,card_image_of_injective _ Fin.val_injective]
  apply terminal_contradiction (lo:=lo) (hi:=hi) (k:=k) p hp t longest outx outy edge ((eq my).trans (eq mx).symm) bound _ _
    (by simpa [size] using tight) (by simpa [size] using three) cap
  · intro i hiA h
    obtain ⟨ri,edge⟩ := (mem_contactPositions p x i).mp h
    obtain ⟨left,right⟩ := mem_Ico.mp hiA
    exact (unmarked ⟨i,ri⟩ left right) ((mx ⟨i,ri⟩).mp (by simpa [get_at] using edge))
  · intro i hiA
    obtain ⟨left,right⟩ := mem_Ico.mp hiA
    let j : Fin p.support.length := ⟨i,right.trans_le bound⟩
    obtain ⟨w,hx,edge⟩ := via j left right
    exact ⟨w,hx,by simpa only [get_at] using edge⟩
end Graph189ProtectedExchange
end
