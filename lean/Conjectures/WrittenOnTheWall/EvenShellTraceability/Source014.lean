import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source013

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_low_deletion (hc : G.Connected) (z : V)
    (cap : EvenBoundRight G)
    {c d : {v : V | v ≠ z}} (P : (G.induce {v : V | v ≠ z}).Walk c d) (hp : P.IsHamiltonian)
    (pos : 3 ≤ G.degree z) (ratio : 3*G.degree z < G.secondSmallestDegree) :
    Traceable G := by
  classical
  by_contra nontrace
  obtain ⟨a,b,p,path,t,eq,longest⟩ := exists_longest_through G z
  let k := G.secondSmallestDegree
  let s := G.degree z
  let E := (p.support.toFinsetᶜ : Finset V)
  let m := E.card
  change 3 ≤ s at pos
  change 3*s < k at ratio
  obtain ⟨count,enough,_,_⟩ := protected_saturation_data hc z cap nontrace P hp p path t eq longest pos ratio
  change m=k+1-s at count
  change s < m at enough
  have sum : m+s=k+1 := by rw [count,Nat.sub_add_cancel (show s ≤ k+1 by omega)]
  obtain ⟨M,sz,contacts,clique⟩ := protected_uniform_clique hc z cap nontrace P hp p path t eq longest pos ratio
  change M.card=s at sz
  have mx : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length :=
    fun r hr h => longest r hr (eq ▸ h)
  have uniform {i j} (r : G.Walk i j) (hr : r.IsPath) (retained : p.support[t.val] ∈ r.support)
      (same : r.length=p.length) (v : V) (hv : v∈r.support) (u : V) (hu : u∉r.support)
      (w : V) (hw : w∉r.support) (vu : G.Adj v u) : G.Adj v w := by
    obtain ⟨l,hl,el⟩ := List.mem_iff_getElem.mp (show z∈r.support from eq ▸ retained)
    obtain ⟨N,_,common,_⟩ := protected_uniform_clique hc z cap nontrace P hp r hr ⟨l,hl⟩ el
      (fun q hq h => by rw [same]; exact longest q hq h) pos ratio
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hv
    let mark : Fin r.support.length := ⟨j,hj⟩
    have hu' : u ∈ (r.support.toFinsetᶜ : Finset V) := by simpa using hu
    have hw' : w ∈ (r.support.toFinsetᶜ : Finset V) := by simpa using hw
    rw [←ej] at vu ⊢
    exact (common w hw' mark).mpr ((common u hu' mark).mp vu)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by change 1 < m; omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have out {v : V} (h : v∈E) : v∉p.support := by simpa [E] using h
  have low : G.degree p.support[t.val] < k := by rw [eq]; change s < k; omega
  obtain ⟨w,hw⟩ := protected_exterior_hamilton_connected p path t mx low cap
    (by change m+2 ≤ k; omega) X Y (fun h => ne (congrArg Subtype.val h))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact out u.property
  have qlen : q.support.length=m := by
    change (w.map inc).support.length=E.card
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=E.card
    exact Fintype.card_coe E
  have touch (i : Fin p.support.length) (hi : i∈M) : G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y :=
    ⟨(contacts x hx i).mpr hi,(contacts y hy i).mpr hi⟩
  obtain ⟨j,hj⟩ : ∃ j, M.card=j+1 := ⟨s-1,by omega⟩
  let A := M.orderEmbOfFin hj
  have adj (i : Fin (j+1)) := touch (A i) (M.orderEmbOfFin_mem hj i)
  have bound := Graph189LayerCutoff.order_of_small_degree G hc z k cap (by change 2*s ≤ k+1; omega)
  change Fintype.card V ≤ 1+s+k+s*(k+1-s) at bound
  rw [←count] at bound
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup path.support_nodup] at total
  change p.support.length+m=Fintype.card V at total
  have close : p.support.length ≤ (j+1)*m+2*(j+1) := by
    rw [←hj,sz]
    have plus : m+s=k+1 := by omega
    omega
  obtain ⟨lo,hi,nonempty,le,size,safe,left,right,one,unmarked⟩ :=
    locate_tight_protected_gap t M hj (by omega : 0 < m)
      (protected_contact_internal p path t mx (out hx) _ (adj 0).1).1
      (protected_contact_internal p path t mx (out hx) _ (adj (Fin.last j)).1).2
      (fun i => protected_contact_spacing p path t mx (out hx) _ _ (A.strictMono i.castSucc_lt_succ)
        (adj i.castSucc).1 (adj i.succ).1)
      (fun h => qlen ▸ protected_prefix_of_detour p path t mx _ h q hq dis (adj 0).2.symm)
      (fun h => qlen ▸ protected_suffix_of_detour p path t mx _ h q hq dis (adj _).1)
      (fun i h => qlen ▸ protected_interval_of_detour p path t mx _ _ (A.strictMono i.castSucc_lt_succ)
        h q hq dis (adj i.castSucc).1 (adj i.succ).2.symm) close
  have via := interval_exchange_witnesses p path t M q hq dis touch uniform nonempty le
    (size.trans qlen.symm) safe left right one
  apply Graph189ProtectedExchange.contradiction_of_uniform_marks (lo:=lo) (hi:=hi) (k:=k) p path t mx (out hx) (out hy)
    (clique hx hy ne) M (contacts _ hx) (contacts _ hy) le _ _
    (by rw [size,sz]; exact sum) (by rwa [sz]) (cap x)
  · intro i lo' hi' mem
    exact (unmarked i mem).elim (Nat.not_lt.mpr lo') (Nat.not_le.mpr hi')
  · intro i lo' hi'
    obtain ⟨c,xc,ic⟩ := via i.val (mem_Ico.mpr ⟨lo',hi'⟩)
    exact ⟨c,xc,(get_at p i.isLt).symm ▸ ic⟩
end Graph189ExteriorGap
end

section
open SimpleGraph Finset Graph189UniversalCycle
namespace Graph189EqualMinimumConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : MaxEvenBound G)
    (two : 2 ≤ G.vertexConnectivity) (equal : G.minDegree=G.vertexConnectivity)
    (large : 3*G.vertexConnectivity < G.secondSmallestDegree) :
    Traceable G := by
  classical
  let s := G.vertexConnectivity
  let k := G.secondSmallestDegree
  change 2 ≤ s at two
  change 3*s < k at large
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have minimum := hz.symm
  have degree : G.degree z=s := minimum.trans equal
  by_cases three : 3 ≤ s
  case neg => exact Graph189DegreeTwoOriginal.traceable hc cap two z (by omega) (by omega)
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ k+1 := by simpa only [Nat.add_comm] using upper v
  by_cases H : ∃ x y, ∃ q : (G.induce {v : V | v≠z}).Walk x y, q.IsHamiltonian
  · obtain ⟨x,y,q,hq⟩ := H
    exact Graph189ExteriorGap.traceable_of_low_deletion hc z point q hq (by omega) (by omega)
  by_contra bad
  have maxk := (secondDegree_le_completeAt_minDegree (G:=G) z minimum).trans
    ((completeAt G z).minDegree_le_degree z)
  rw [completeAt_degree_self] at maxk
  change k ≤ Fintype.card V-1 at maxk
  have room : s < Fintype.card V-1 := by omega
  have free (T : Finset V) (sz : T.card=G.vertexConnectivity) (inside : z∈T) :
      (G.induce {u : V | u∉T}).Connected := by
    by_contra cut
    have rem : ∃ v, v∉T := by
      by_contra! full
      have eq := eq_univ_iff_forall.mpr full
      rw [eq,card_univ] at sz
      change Fintype.card V=s at sz
      omega
    obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected T rem cut
    have bound := sides.anchor_degree (fun U h => Graph189CutSides.connected_after_smaller_deletion
      (G:=G) U (h.trans_eq sz)) upper inside
    change k+1 ≤ G.degree z+T.card at bound
    change T.card=s at sz
    omega
  have conn := completeAt_connectivity_add_one z room free
  have lb := Graph189RotationLinked.minimum_order z minimum bad H point (l:=s+1) (by omega)
    conn (by change 2*(s+1)+1 ≤ k; omega)
  have ub := Graph189LayerCutoff.order_of_small_degree G hc z k point (by omega)
  rw [degree] at ub
  change (s+1+1)*(k-(s+1)+2)-1 ≤ Fintype.card V at lb
  have pos : 1≤(s+1+1)*(k-(s+1)+2) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  zify [show s+1 ≤ k by omega,show s ≤ k+1 by omega,pos] at lb ub large
  nlinarith only [lb,ub,large]
end Graph189EqualMinimumConnectivity
end

section
open SimpleGraph Finset Graph189UniversalCycle
namespace Graph189OnePortCover
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem additional_index_of_exclusion (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (two : 2 ≤ G.vertexConnectivity)
    (wide : 4*G.vertexConnectivity+1 ≤ G.secondSmallestDegree)
    (exclude : ∀ (T : Finset V), T.card=G.vertexConnectivity →
      ¬(G.induce {v : V | v∉T}).Connected → ∀ z∈T, G.degree z < G.secondSmallestDegree →
        ∃a b, ∃p : G.Walk a b,p.IsHamiltonian)
    (bad : ¬∃a b, ∃p : G.Walk a b,p.IsHamiltonian) :
    (G.vertexConnectivity+2)*(G.secondSmallestDegree-(G.vertexConnectivity+1)+2) ≤ Fintype.card V+1 := by
  classical
  let s := G.vertexConnectivity
  let k := G.secondSmallestDegree
  change 2 ≤ s at two
  change 4*s+1 ≤ k at wide
  have point (v : V) : G.distEven v ≤ k+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have up := (secondDegree_le_completeAt_minDegree (G:=G) z hz.symm).trans ((completeAt G z).minDegree_le_degree z)
  rw [completeAt_degree_self] at up
  change k ≤ Fintype.card V-1 at up
  have room : G.vertexConnectivity < Fintype.card V-1 := by change s < _; omega
  by_cases low : G.degree z < k
  · have free (T : Finset V) (sz : T.card=G.vertexConnectivity) (inside : z∈T) :
        (G.induce {v : V | v∉T}).Connected := by
      by_contra cut
      exact bad (exclude T sz cut z inside low)
    have conn := completeAt_connectivity_add_one z room free
    by_cases del : ∃a b, ∃p : (G.induce {x : V | x≠z}).Walk a b,p.IsHamiltonian
    · obtain ⟨a,b,p,hp⟩ := del
      have sep := Graph189CutSides.connectivity_le_degree (G:=G) z
      have gt : G.vertexConnectivity+1 ≤ G.degree z := by
        by_contra! fail
        have equal : G.minDegree=G.vertexConnectivity := hz.trans (by omega)
        exact bad (Graph189EqualMinimumConnectivity.traceable hc cap two equal (by change 3*s < k; omega))
      exact Graph189ExteriorGap.order_of_traceable_low_deletion z low point bad p hp (s:=s+1) (by omega)
        (by change 2*(s+1) ≤ k; omega) gt
    have lo := Graph189RotationLinked.minimum_order z hz.symm bad del point (l:=s+1) (by omega)
      conn (by change 2*(s+1)+1 ≤ k; omega)
    change (s+2)*(k-(s+1)+2) ≤ Fintype.card V+1
    change (s+2)*(k-(s+1)+2)-1 ≤ Fintype.card V at lo
    omega
  have min : k ≤ G.minDegree := by rw [hz]; omega
  have lower := Graph189ArbitraryHalfExterior.critical_bondy_order bad point two wide room
    (by change k+2*s+2≤2*G.minDegree; omega)
  have size : k-(s+1)+2 ≤ G.minDegree-(s+1)+2 := by omega
  have h := Nat.mul_le_mul_left (s+2) size
  change (s+2)*(G.minDegree-(s+1)+2)-1 ≤ Fintype.card V at lower
  change (s+2)*(k-(s+1)+2) ≤ Fintype.card V+1
  omega
end Graph189OnePortCover
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189AdjacentPrivateCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sep : S={p,q}) (edge : G.Adj p q) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    {u : V} (ua : u∈A) (up : G.Adj u p) (uq : ¬G.Adj u q)
    (few : ∀x∈A, G.dist p x=G.dist q x → ¬Even (G.dist p x) → G.degree x < G.secondSmallestDegree) :
    Fintype.card V≤3*G.secondSmallestDegree+2 := by
  classical
  let k := G.secondSmallestDegree
  let T := B.filter (fun x => G.dist p x=G.dist q x ∧ ¬Even (G.dist p x))
  let L := univ.filter (fun x => G.degree x < k)
  let E (r : V) := univ.filter (fun x => Even (G.dist r x))
  have ps : p∈S := by simp [sep]
  have qs : q∈S := by simp [sep]
  have eq (a : V) (sa : a∈S) : a=p ∨ a=q := by simpa [sep] using sa
  have inT {x : V} (xh : x∈T) : Even (G.dist u x) := by
    obtain ⟨xb,depth,odd⟩ := mem_filter.mp xh
    obtain ⟨w,len⟩ := (hc u x).exists_walk_length_eq_dist
    obtain ⟨a,sa,hit⟩ := sides.meets ua xb w
    have wt := congrArg Walk.length (Walk.take_spec w hit)
    rw [Walk.length_append] at wt
    have lower := G.dist_le (w.takeUntil a hit)
    have last := G.dist_le (w.dropUntil a hit)
    have positive : G.dist u a≠0 := fun h => Finset.disjoint_left.mp sides.left_cut ua ((hc.dist_eq_zero_iff.mp h).symm ▸ sa)
    have same : G.dist a x=G.dist p x := (eq a sa).elim (by rintro rfl; rfl) (by rintro rfl; exact depth.symm)
    have hi := hc.dist_triangle (u:=u) (v:=p) (w:=x)
    rw [dist_eq_one_iff_adj.mpr up] at hi
    rw [Nat.even_iff] at odd ⊢
    omega
  have nq : q∉T := fun h => Finset.disjoint_left.mp sides.right_cut (mem_filter.mp h).1 qs
  have nu : u∉insert q T := by
    intro h
    rcases mem_insert.mp h with rfl|hu
    · exact Finset.disjoint_left.mp sides.left_cut ua qs
    · exact Finset.disjoint_left.mp sides.apart ua (mem_filter.mp hu).1
  have quota := Graph189TwofoldCover.outside_quota cap (insert q T) nu
  rw [filter_eq_self.mpr (by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x
      have ne : u≠q := fun e => Finset.disjoint_left.mp sides.left_cut ua (e.symm ▸ qs)
      rw [Graph189LowDegreeTwo.two_edges up edge ne uq]
      decide
    · exact inT h),card_insert_of_notMem nq] at quota
  have low : L.card≤1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra ne
    rcases degree_pair (G:=G) a b ne with h|h
    · exact (not_lt_of_ge h) (mem_filter.mp ha).2
    · exact (not_lt_of_ge h) (mem_filter.mp hb).2)
  have covers : univ ⊆ ((E p∪E q)∪T)∪L := by
    intro x _
    by_cases pe : Even (G.dist p x)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,pe⟩)))
    by_cases qe : Even (G.dist q x)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,qe⟩)))
    have h1 := hc.dist_triangle (u:=p) (v:=q) (w:=x)
    have h2 := hc.dist_triangle (u:=q) (v:=p) (w:=x)
    rw [dist_eq_one_iff_adj.mpr edge] at h1
    rw [dist_eq_one_iff_adj.mpr edge.symm] at h2
    have same : G.dist p x=G.dist q x := by
      rw [Nat.even_iff] at pe qe
      omega
    rcases sides.cover x with a|b|s
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,few x a same pe⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨b,same,pe⟩))
    · rcases eq x s with rfl|rfl
      · simp at pe
      · simp at qe
  have total := (card_le_card covers).trans (card_union_le _ _)
  rw [card_univ] at total
  have h1 := card_union_le (E p∪E q) T
  have h2 := card_union_le (E p) (E q)
  have ep : (E p).card ≤ k+1 := cap p
  have eq' : (E q).card ≤ k+1 := cap q
  change T.card+1 ≤ k at quota
  change Fintype.card V≤3*k+2
  omega
end Graph189AdjacentPrivateCut
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189AdjacentPrivateCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem tied_to_port (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x y i : V} (xa : x∈A) (yb : y∈B) (iy : G.Adj i y)
    (same : ∀j∈S, G.dist x j=G.dist x i) : G.dist x y=G.dist x i+1 := by
  obtain ⟨w,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,sj,hj⟩ := sides.meets xa yb w
  have wt := congrArg Walk.length (Walk.take_spec w hj)
  rw [Walk.length_append] at wt
  have l := G.dist_le (w.takeUntil j hj)
  have r := G.dist_le (w.dropUntil j hj)
  have pos : G.dist j y≠0 := fun h => disjoint_left.mp sides.right_cut yb ((hc.dist_eq_zero_iff.mp h) ▸ sj)
  have upper := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  rw [same j sj] at l
  rw [dist_eq_one_iff_adj.mpr iy] at upper
  omega
theorem above_moderate (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (sep : S={p,q}) (edge : G.Adj p q) (large : 7 ≤ G.secondSmallestDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V)
    (noCommon : ∀a∈A, ¬(G.Adj a p ∧ G.Adj a q)) :
    ∃a b, ∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  have sz : S.card=2 := by simp [sep,edge.ne]
  have conn : 2 ≤ G.vertexConnectivity := by omega
  have point (v : V) : G.distEven v ≤ k+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have smaller (T : Finset V) (ht : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (ht.trans_le sc)
  have ps : p∈S := by simp [sep]
  have eq (i : V) (si : i∈S) : i=p ∨ i=q := by simpa [sep] using si
  by_cases every : ∀x∈A, G.dist p x=G.dist q x → ¬Even (G.dist p x) → G.degree x < k
  · obtain ⟨u,ua,up⟩ := (sides.contacts_of_minimum smaller ps).1
    have upper := order hc sides sep edge point ua up (fun uq => noCommon u ua ⟨up,uq⟩) every
    exact False.elim (by omega)
  push Not at every
  obtain ⟨x,xa,depth,oddParity,high⟩ := every
  have odd : ¬Even (G.dist p x) := Nat.not_even_iff_odd.mpr oddParity
  have uniform (i : V) (si : i∈S) : G.dist x i=G.dist p x := by
    rw [G.dist_comm (u:=x) (v:=i)]
    exact (eq i si).elim (by rintro rfl; rfl) (by rintro rfl; exact depth.symm)
  have np (i : V) (si : i∈S) : ¬G.Adj i x := by
    intro e
    have one := (uniform i si).symm.trans (dist_eq_one_iff_adj.mpr e.symm)
    exact noCommon x xa ⟨(dist_eq_one_iff_adj.mp one).symm,
      (dist_eq_one_iff_adj.mp (depth.symm.trans one)).symm⟩
  let P := B.filter (fun y => ∃i∈S,G.Adj i y)
  have counted : P.filter (fun y => Even (G.dist x y))=P := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨yb,i,si,iy⟩ := mem_filter.mp hy
    rw [tied_to_port hc sides xa yb iy (fun j sj => (uniform j sj).trans (uniform i si).symm),uniform i si]
    rw [Nat.even_iff] at odd ⊢
    omega)
  have support : Graph189PortLabels.support G S x=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro i hi
    obtain ⟨si,xi⟩ := mem_filter.mp hi
    exact np i si xi.symm)
  have budget := Graph189BoundaryDebit.even_quota hc sides smaller point (Y:=P) (filter_subset _ _) xa
  rw [counted,support,card_empty,Nat.add_zero,sz] at budget
  have shallow (b : V) (bb : b∈B) (bh : k ≤ G.degree b) : ∃i∈S,G.Adj i b := by
    by_contra! bn
    obtain ⟨i,si,ix,_⟩ := Graph189DeepCommonPair.nearest hc sides point
      (x:=x) (y:=b) ⟨xa,high,np⟩ ⟨bb,bh,bn⟩
    have d := uniform i si
    rw [G.dist_comm (u:=x) (v:=i),ix] at d
    exact odd (by rw [←d]; decide)
  by_cases highB : ∃b∈B,k ≤ G.degree b
  · have upper := Graph189ShallowCommonOrder.few_ports hc sides.swap sz point shallow highB budget
    exact False.elim (by omega)
  obtain ⟨b,_,degree⟩ := Graph189ShallowCommonOrder.no_high sides.swap sc sz highB
  exact Graph189DegreeTwoOriginal.traceable hc cap conn b degree (by omega)
end Graph189AdjacentPrivateCut
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PositiveEvenCut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable def evenOthers (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact (univ.filter (fun y => Even (G.dist x y))).erase x
theorem mem_even_others {x y : V} (ne : y≠x) (parity : Even (G.dist x y)) :
    y∈evenOthers G x := by
  classical
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,parity⟩⟩
theorem even_others_card {x : V} {k : ℕ} (cap : G.distEven x ≤ k+1) : (evenOthers G x).card ≤ k := by
  classical
  have self : x∈univ.filter (fun y => Even (G.dist x y)) := by simp
  change ((univ.filter (fun y => Even (G.dist x y))).erase x).card ≤ k
  rw [card_erase_of_mem self]
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at cap
  omega
theorem high_distance_four [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree) {x y : V}
    (hx : G.secondSmallestDegree ≤ G.degree x) (hy : G.secondSmallestDegree ≤ G.degree y) :
    G.dist x y≤4 := by
  have bd := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc cap)
  by_contra! far
  have eq : G.dist x y=5 := by omega
  rcases five_endpoints hc (fun v => by simpa only [Nat.add_comm 1] using cap v) x y eq with l|l <;> omega
omit [Fintype V] in
theorem separator_distance (hc : G.Connected) {A B S : Finset V}
    (sides : Graph189CutSides.CutSides G A B S) {x y : V} (xa : x∈A) (yb : y∈B) :
    ∃i∈S,G.dist x y=G.dist x i+G.dist i y := by
  obtain ⟨w,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨i,si,hit⟩ := sides.meets xa yb w
  have both := congrArg Walk.length (Walk.take_spec w hit)
  rw [Walk.length_append,len] at both
  have l := G.dist_le (w.takeUntil i hit)
  have r := G.dist_le (w.dropUntil i hit)
  have h := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  exact ⟨i,si,by omega⟩
end Graph189PositiveEvenCut
end

section
namespace Graph189TwoCutRecut
open Finset SimpleGraph Graph189PositiveEvenCut
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
theorem two (hc : G.Connected) {x a y : V} (ne : x≠y)
    (no : ¬G.Adj x y) (xa : G.Adj x a) (ay : G.Adj a y) : G.dist x y=2 := by
  have lo := (hc x y).one_lt_dist_of_ne_of_not_adj ne no
  have hi := G.dist_le (Walk.cons xa (.cons ay .nil))
  change G.dist x y≤2 at hi
  omega
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem two_mem (hc : G.Connected) {x a y : V} (ne : x≠y)
    (no : ¬G.Adj x y) (xa : G.Adj x a) (ay : G.Adj a y) : y∈evenOthers G x :=
  mem_even_others ne.symm (by rw [two hc ne no xa ay]; exact ⟨1,rfl⟩)
variable {A B U W : Finset V} {p q g : V}
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem opposite_arm_distances (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (split : B=insert g (U∪W)) (ud : Disjoint U W) (gU : g∉U)
    (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w)
    (uq : ∀ u∈U, ¬G.Adj u q) (wp : ∀ w∈W, ¬G.Adj w p) (pq : ¬G.Adj p q)
    {f x : V} (fw : f∈W) (xu : x∈U) (gx : ¬G.Adj g x) :
    3 ≤ G.dist f x ∧ (G.dist f x=3 → G.dist g x=2) := by
  classical
  have Ub : U⊆B := by intro u hu; rw [split]; exact mem_insert_of_mem (mem_union_left W hu)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  have xd : ∀ {t}, G.Adj t x → t∈U ∨ t=p := by
    intro t edge
    rcases sides.cover t with ta|tb|ts
    · exact (sides.no_cross t ta x (Ub xu) edge).elim
    · rw [split] at tb
      rcases mem_insert.mp tb with rfl|tm
      · exact (gx edge).elim
      rcases mem_union.mp tm with tu|tw
      · exact Or.inl tu
      · exact (noCross x xu t tw edge.symm).elim
    · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
      · exact Or.inr rfl
      · exact (uq x xu edge.symm).elim
  have fd : ∀ {t}, G.Adj f t → t=g ∨ t∈W ∨ t=q := by
    intro t edge
    rcases sides.cover t with ta|tb|ts
    · exact (sides.no_cross t ta f (Wb fw) edge.symm).elim
    · rw [split] at tb
      rcases mem_insert.mp tb with rfl|tm
      · exact Or.inl rfl
      rcases mem_union.mp tm with tu|tw
      · exact (noCross t tu f fw edge.symm).elim
      · exact Or.inr (Or.inl tw)
    · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
      · exact (wp f fw edge).elim
      · exact Or.inr (Or.inr rfl)
  have ne : f≠x := fun eq => disjoint_left.mp ud xu (eq ▸ fw)
  have non : ¬G.Adj f x := fun e => noCross x xu f fw e.symm
  have twoLower := (hc f x).one_lt_dist_of_ne_of_not_adj ne non
  have wlen : ∃ P : G.Walk f x, P.length=G.dist f x := (hc f x).exists_walk_length_eq_dist
  constructor
  · by_contra! short
    obtain ⟨P,lp⟩ := wlen
    have len : P.length=2 := by omega
    have first : G.Adj f (P.getVert 1) := by
      simpa using P.adj_getVert_succ (show 0 < P.length by omega)
    have tail : G.Adj (P.getVert 1) x := by
      have eq : P.getVert 2=x := by rw [←len,P.getVert_length]
      simpa only [eq] using P.adj_getVert_succ (show 1 < P.length by omega)
    rcases xd tail with hu|hp
    · exact noCross _ hu f fw first.symm
    · exact wp f fw (hp ▸ first)
  · intro exactThree
    obtain ⟨P,lp⟩ := wlen
    have len : P.length=3 := lp.trans exactThree
    have first : G.Adj f (P.getVert 1) := by
      simpa using P.adj_getVert_succ (show 0 < P.length by omega)
    have mid : G.Adj (P.getVert 1) (P.getVert 2) := by
      exact P.adj_getVert_succ (show 1 < P.length by omega)
    have tail : G.Adj (P.getVert 2) x := by
      have eq : P.getVert 3=x := by rw [←len,P.getVert_length]
      simpa only [eq] using P.adj_getVert_succ (show 2 < P.length by omega)
    have hit : P.getVert 1=g := by
      rcases fd first with ha|hw|hq
      · exact ha
      · rcases xd tail with hu|hp
        · exact (noCross _ hu _ hw mid.symm).elim
        · exact (wp _ hw (hp ▸ mid)).elim
      · rcases xd tail with hu|hp
        · exact (uq _ hu (hq ▸ mid.symm)).elim
        · exact (pq (by simpa only [hq,hp] using mid.symm)).elim
    exact two hc (fun eq => gU (eq.symm ▸ xu)) gx (hit ▸ mid) tail
theorem final_bound (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (split : B=insert g (U∪W))
    (ud : Disjoint U W) (gU : g∉U)
    (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w)
    (uq : ∀ u∈U, ¬G.Adj u q) (wp : ∀ w∈W, ¬G.Adj w p) (pq : ¬G.Adj p q)
    (aCommon : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a q)
    {f : V} (fw : f∈W) (fq : G.Adj f q) (fg : G.Adj f g)
    (highf : G.secondSmallestDegree ≤ G.degree f)
    (wbound : (W.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card +
      (if G.Adj g q then 1 else 0) + 1 ≤ G.secondSmallestDegree) :
    Fintype.card V≤3*G.secondSmallestDegree+2 := by
  classical
  let k := G.secondSmallestDegree
  let Ah := A.filter (fun x => k ≤ G.degree x)
  let Uh := U.filter (fun x => k ≤ G.degree x)
  let Wh := W.filter (fun x => k ≤ G.degree x)
  let L := univ.filter (fun x => G.degree x < k)
  let T := Uh.filter (fun x => G.Adj g x ∨ G.dist f x=4)
  let R := Uh \ T
  have Ub : U⊆B := by intro u hu; rw [split]; exact mem_insert_of_mem (mem_union_left W hu)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  have gb : g∈B := by rw [split]; exact mem_insert_self _ _
  have qs : q∈({p,q}:Finset V) := by simp
  have qB : q∉B := fun h => disjoint_left.mp sides.right_cut h qs
  have fA : Ah⊆evenOthers G f := by
    intro a ha
    obtain ⟨aa,ah⟩ := mem_filter.mp ha
    exact two_mem hc (fun eq => disjoint_left.mp sides.apart (eq.symm ▸ aa) (Wb fw))
      (fun e => sides.no_cross a aa f (Wb fw) e.symm) fq (aCommon a aa ah).symm
  have fT : T⊆evenOthers G f := by
    intro x hx
    obtain ⟨hu,edge|far⟩ := mem_filter.mp hx
    · have xu := (mem_filter.mp hu).1
      exact two_mem hc (fun eq => disjoint_left.mp ud (eq.symm ▸ xu) fw)
        (fun e => noCross x xu f fw e.symm) fg edge
    · exact mem_even_others (by rintro rfl; simp at far) (by rw [far]; exact ⟨2,rfl⟩)
  have dis : Disjoint Ah T := by
    apply Finset.disjoint_left.mpr
    intro x ha ht
    exact disjoint_left.mp sides.apart (mem_filter.mp ha).1
      (Ub (mem_filter.mp (mem_filter.mp ht).1).1)
  have fbound := (card_le_card (union_subset fA fT)).trans
    (even_others_card (by simpa only [Nat.add_comm 1] using cap f))
  rw [card_union_of_disjoint dis] at fbound
  have gR : R⊆evenOthers G g := by
    intro x hx
    obtain ⟨hu,nt⟩ := mem_sdiff.mp hx
    obtain ⟨xu,xh⟩ := mem_filter.mp hu
    have gx : ¬G.Adj g x := fun e => nt (mem_filter.mpr ⟨hu,Or.inl e⟩)
    have noFour : G.dist f x≠4 := fun e => nt (mem_filter.mpr ⟨hu,Or.inr e⟩)
    obtain ⟨lo,lift⟩ := opposite_arm_distances hc sides split ud gU noCross uq wp pq fw xu gx
    have hi := high_distance_four hc cap highf xh
    have eq := lift (by omega)
    exact mem_even_others (by rintro rfl; simp at eq) (by rw [eq]; exact ⟨1,rfl⟩)
  have gRow : (evenOthers G g).card ≤ k :=
    even_others_card (by simpa only [Nat.add_comm 1] using cap g)
  have gbound : R.card + (if G.Adj g q then 0 else 1) ≤ k := by
    split
    · exact (by simpa using (card_le_card gR).trans gRow)
    · rename_i non
      have gqne : g≠q := fun eq => qB (eq ▸ gb)
      have qEven := two_mem hc gqne non fg.symm fq
      have outside : q∉R := fun h => qB (Ub (mem_filter.mp (mem_sdiff.mp h).1).1)
      have sub : insert q R⊆evenOthers G g := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hr
        · exact qEven
        · exact gR hr
      have le := (card_le_card sub).trans gRow
      rw [card_insert_of_notMem outside] at le
      exact le
  have part : R.card+T.card=Uh.card := by
    have sub : T⊆Uh := filter_subset _ _
    simpa only [inter_eq_right.mpr sub] using card_sdiff_add_card_inter Uh T
  have sum : Ah.card+Uh.card+Wh.card≤3*k-2 := by
    change Ah.card+T.card ≤ k at fbound
    change Wh.card+(if G.Adj g q then 1 else 0)+1 ≤ k at wbound
    by_cases edge : G.Adj g q <;> simp only [edge,if_true,if_false] at gbound wbound <;> omega
  have low : L.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain high|high := degree_pair (G:=G) x y ne
    · exact (not_lt_of_ge high) (mem_filter.mp hx).2
    · exact (not_lt_of_ge high) (mem_filter.mp hy).2
  have cover : (univ : Finset V)⊆((((Ah∪Uh)∪Wh)∪{p,q})∪{g})∪L := by
    intro v _
    by_cases ht : k ≤ G.degree v
    · apply mem_union_left
      rcases sides.cover v with va|vb|vs
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨va,ht⟩))))
      · rw [split] at vb
        rcases mem_insert.mp vb with rfl|vm
        · exact mem_union_right _ (mem_singleton_self _)
        rcases mem_union.mp vm with vu|vw
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vu,ht⟩))))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vw,ht⟩)))
      · exact mem_union_left _ (mem_union_right _ vs)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge ht⟩)
  have bound := card_le_card cover
  rw [card_univ] at bound
  have pA := card_union_le Ah Uh
  have pB := card_union_le (Ah∪Uh) Wh
  have pS := card_union_le ((Ah∪Uh)∪Wh) ({p,q}:Finset V)
  have pG := card_union_le (((Ah∪Uh)∪Wh)∪({p,q}:Finset V)) ({g}:Finset V)
  have pL := card_union_le ((((Ah∪Uh)∪Wh)∪({p,q}:Finset V))∪({g}:Finset V)) L
  have ps : ({p,q}:Finset V).card≤2 := (card_insert_le p {q}).trans (by simp)
  have gs : ({g}:Finset V).card=1 := by simp
  change Fintype.card V≤3*k+2
  omega
omit [Nontrivial V] in
theorem gate_arm_row (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (split : B=insert g (U∪W))
    (different : p≠q) (ud : Disjoint U W) (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w)
    (uq : ∀ u∈U, ¬G.Adj u q)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (many : 2≤(W.filter (G.Adj g)).card)
    {y u : V} (yu : G.Adj y u) (uc : u∈U) (yp : G.Adj y p) (ug : G.Adj u g) :
    (W.filter (G.Adj g)).card+(if G.Adj g q then 1 else 0)+1 ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let D := W.filter (G.Adj g)
  let P := A.filter (G.Adj p)
  have Ub : U⊆B := by intro u hu; rw [split]; exact mem_insert_of_mem (mem_union_left W hu)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  have ps : p∈({p,q}:Finset V) := by simp
  have qs : q∈({p,q}:Finset V) := by simp
  have pB : p∉B := fun hp => disjoint_left.mp sides.right_cut hp ps
  have qB : q∉B := fun hq => disjoint_left.mp sides.right_cut hq qs
  have cap' : (evenOthers G u).card ≤ k :=
    even_others_card (by simpa only [Nat.add_comm 1] using cap u)
  have row : D⊆evenOthers G u := by
    intro w dw
    obtain ⟨ww,gw⟩ := mem_filter.mp dw
    exact two_mem hc (fun eq => disjoint_left.mp ud uc (eq.symm ▸ ww))
      (noCross u uc w ww) ug gw
  have up : ¬G.Adj u p := by
    intro edge
    have other : P⊆evenOthers G u := by
      intro a ap
      obtain ⟨aa,ha⟩ := mem_filter.mp ap
      exact two_mem hc (fun eq => disjoint_left.mp sides.apart aa (eq ▸ Ub uc))
        (fun e => sides.no_cross a aa u (Ub uc) e.symm) edge ha
    have separate : Disjoint P D := by
      apply Finset.disjoint_left.mpr
      intro v hv hd
      exact disjoint_left.mp sides.apart (mem_filter.mp hv).1 (Wb (mem_filter.mp hd).1)
    have count := (card_le_card (union_subset other row)).trans cap'
    rw [card_union_of_disjoint separate] at count
    change P.card+1=k at contacts
    change 2 ≤ D.card at many
    omega
  have pe : p∈evenOthers G u :=
    two_mem hc (fun eq => pB (eq ▸ Ub uc)) up yu.symm yp
  have addP : insert p D⊆evenOthers G u := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hd
    · exact pe
    · exact row hd
  have np : p∉D := fun h => pB (Wb (mem_filter.mp h).1)
  change D.card+(if G.Adj g q then 1 else 0)+1 ≤ k
  by_cases gq : G.Adj g q
  · have qe : q∈evenOthers G u :=
      two_mem hc (fun eq => qB (eq ▸ Ub uc)) (uq u uc) ug gq
    have more : insert q (insert p D)⊆evenOthers G u := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hp
      · exact qe
      · exact addP hp
    have nq : q∉insert p D := by
      intro h
      rcases mem_insert.mp h with eq|hd
      · exact different eq.symm
      · exact qB (Wb (mem_filter.mp hd).1)
    have count := (card_le_card more).trans cap'
    rw [card_insert_of_notMem nq,card_insert_of_notMem np] at count
    simpa only [if_pos gq] using count
  · have count := (card_le_card addP).trans cap'
    rw [card_insert_of_notMem np] at count
    simpa only [if_neg gq,add_zero] using count
theorem exists_high_q_contact (sides : Graph189CutSides.CutSides G A B {p,q})
    (split : B=insert g (U∪W))
    (noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w) (wp : ∀ w∈W, ¬G.Adj w p)
    (hasTriangle : ∀ u v, G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t)
    (highGate : ∀ w∈W, G.secondSmallestDegree ≤ G.degree w → G.Adj g w)
    (many : G.secondSmallestDegree≤(W.filter (fun w => G.secondSmallestDegree ≤ G.degree w)).card+2)
    (wbound : (W.filter (G.Adj g)).card+(if G.Adj g q then 1 else 0)+1 ≤ G.secondSmallestDegree)
    (contact : ∃ w∈W, G.Adj w q) :
    ∃ f∈W, G.Adj f q ∧ G.secondSmallestDegree ≤ G.degree f := by
  classical
  let k := G.secondSmallestDegree
  let H := W.filter (fun w => k ≤ G.degree w)
  let D := W.filter (G.Adj g)
  have Wb : W⊆B := by intro w hw; rw [split]; exact mem_insert_of_mem (mem_union_right U hw)
  obtain ⟨z,zw,zq⟩ := contact
  by_cases high : k ≤ G.degree z
  · exact ⟨z,zw,zq,high⟩
  obtain ⟨t,qt,zt⟩ := hasTriangle q z zq.symm
  have gateImpossible (gq : G.Adj g q) (gz : G.Adj g z) : False := by
    have absent : z∉H := fun h => high (mem_filter.mp h).2
    have sub : insert z H⊆D := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hh
      · exact mem_filter.mpr ⟨zw,gz⟩
      · obtain ⟨vw,vh⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨vw,highGate v vw vh⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem absent] at count
    change D.card + (if G.Adj g q then 1 else 0) + 1 ≤ k at wbound
    rw [if_pos gq] at wbound
    change k ≤ H.card+2 at many
    omega
  rcases sides.cover t with ta|tb|ts
  · exact (sides.no_cross t ta z (Wb zw) zt.symm).elim
  · rw [split] at tb
    rcases mem_insert.mp tb with rfl|tm
    · exact (gateImpossible qt.symm zt.symm).elim
    rcases mem_union.mp tm with tu|tw
    · exact (noCross t tu z zw zt.symm).elim
    · exact ⟨t,tw,qt.symm,(degree_pair (G:=G) z t zt.ne).resolve_left high⟩
  · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
    · exact (wp z zw zt).elim
    · exact (G.loopless.irrefl _ qt).elim
end Graph189TwoCutRecut
end

section
namespace Graph189TwoCutLayout
open Finset SimpleGraph Graph189PositiveEvenCut
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q y : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem two_mem (hc : G.Connected) {x a z : V} (ne : x≠z)
    (no : ¬G.Adj x z) (xa : G.Adj x a) (az : G.Adj a z) : z∈evenOthers G x := by
  have lo := (hc x z).one_lt_dist_of_ne_of_not_adj ne no
  have hi := G.dist_le (Walk.cons xa (.cons az .nil))
  change G.dist x z≤2 at hi
  exact mem_even_others ne.symm (by rw [show G.dist x z=2 by omega]; exact ⟨1,rfl⟩)
structure Layout (G : SimpleGraph V) (A B : Finset V) (p y : V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] where
  U : Finset V
  W : Finset V
  gate : V
  near : V
  split : B=insert gate (U∪W)
  apart : Disjoint U W
  gateU : gate∉U
  gateW : gate∉W
  wNonempty : W.Nonempty
  yU : y∈U
  nearU : near∈U
  yNear : G.Adj y near
  nearGate : G.Adj near gate
  noCross : ∀ u∈U, ∀ w∈W, ¬G.Adj u w
  noP : ∀ w∈W, ¬G.Adj w p
  center : ∀ u∈U, u=y ∨ G.Adj y u
  row : evenOthers G y=insert gate (A.filter (G.Adj p))
omit [Nontrivial V] in
theorem contact_bound (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ya : y∈A) (yp : G.Adj y p) :
    (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree := by
  apply (card_le_card ?_).trans (even_others_card (by simpa only [Nat.add_comm 1] using cap y))
  intro v hv
  obtain ⟨vb,vp⟩ := mem_filter.mp hv
  exact two_mem hc (fun eq => disjoint_left.mp sides.apart (eq ▸ ya) vb)
    (sides.no_cross y ya v vb) yp vp
omit [Nontrivial V] in
theorem closed_bound (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (yp : G.Adj y p)
    (bPorts : (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree)
    (g : V) (cover : ∀ v∈B, v=g ∨ v=y ∨ G.Adj y v) :
    B.card≤2*G.secondSmallestDegree+1 := by
  classical
  let K := B.filter (G.Adj p)
  let L := evenOthers G p
  have ps : p∈({p,q}:Finset V) := by simp
  have cnt : B⊆insert g (K∪L) := by
    intro v vb
    by_cases pv : G.Adj p v
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨vb,pv⟩))
    rcases cover v vb with rfl|rfl|yv
    · exact mem_insert_self _ _
    · exact (pv yp.symm).elim
    · have pvne : p≠v := fun h => disjoint_left.mp sides.right_cut vb (h ▸ ps)
      exact mem_insert_of_mem (mem_union_right _ (two_mem hc pvne pv yp.symm yv))
  have first := (card_le_card cnt).trans (card_insert_le _ _)
  have pair := card_union_le K L
  have even : L.card ≤ G.secondSmallestDegree :=
    even_others_card (by simpa only [Nat.add_comm 1] using cap p)
  change K.card ≤ G.secondSmallestDegree at bPorts
  omega
omit [Nontrivial V] in
theorem build (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q})
    (connected : (G.induce (B:Set V)).Connected)
    (yb : y∈B) (yp : G.Adj y p)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (bPorts : (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree)
    (large : 2*G.secondSmallestDegree+1 < B.card) :
    Nonempty (Layout G A B p y) := by
  classical
  let U := B.filter (fun v => v=y ∨ G.Adj y v)
  let P := A.filter (G.Adj p)
  obtain ⟨x,xb,notY,notAdj⟩ : ∃ x∈B, x≠y ∧ ¬G.Adj y x := by
    by_contra none
    exact (not_le_of_gt large) (closed_bound hc cap sides yp bPorts y
      (fun v vb => Or.inr (by
        by_cases eq : v=y
        · exact Or.inl eq
        by_cases edge : G.Adj y v
        · exact Or.inr edge
        · exact (none ⟨v,vb,eq,edge⟩).elim)))
  obtain ⟨path⟩ := connected (⟨y,yb⟩ : (B : Set V)) ⟨x,xb⟩
  obtain ⟨u,w,uNear,wFar,uw,_⟩ := Graph189CutSides.walk_exits
    (G:=G.induce (B:Set V)) (fun v => v.val=y ∨ G.Adj y v.val) path
    (Or.inl rfl) (not_or.mpr ⟨notY,notAdj⟩)
  let g := w.val
  have gb : g∈B := w.property
  have ug : G.Adj u.val g := uw
  have yg : ¬G.Adj y g := (not_or.mp wFar).2
  have gne : y≠g := fun eq => (not_or.mp wFar).1 eq.symm
  have yu : G.Adj y u.val := uNear.elim (fun eq => False.elim (yg (eq ▸ ug))) id
  have gU : g∉U := fun h => wFar (mem_filter.mp h).2
  let W := B \ insert g U
  have gW : g∉W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have split : B=insert g (U∪W) := by
    ext v
    constructor
    · intro vb
      by_cases eq : v=g
      · exact mem_insert.mpr (Or.inl eq)
      by_cases hu : v∈U
      · exact mem_insert_of_mem (mem_union_left _ hu)
      · exact mem_insert_of_mem (mem_union_right _
          (mem_sdiff.mpr ⟨vb,fun h => (mem_insert.mp h).elim eq hu⟩))
    · intro hv
      rcases mem_insert.mp hv with rfl|hv
      · exact gb
      rcases mem_union.mp hv with hu|hw
      · exact (mem_filter.mp hu).1
      · exact (mem_sdiff.mp hw).1
  have nonempty : W.Nonempty := by
    by_contra bad
    have empty := not_nonempty_iff_eq_empty.mp bad
    have bound := closed_bound hc cap sides yp bPorts g (by
      intro v vb
      have vg : v∈insert g U := by simpa only [split,empty,union_empty] using vb
      rcases mem_insert.mp vg with eq|hu
      · exact Or.inl eq
      · exact Or.inr (mem_filter.mp hu).2)
    exact (not_le_of_gt large) bound
  have ga : g∉P := fun h => disjoint_left.mp sides.apart (mem_filter.mp h).1 gb
  have row : evenOthers G y=insert g P := by
    have sub : insert g P⊆evenOthers G y := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hp
      · exact two_mem hc gne yg yu ug
      obtain ⟨va,vp⟩ := mem_filter.mp hp
      exact two_mem hc (fun eq => disjoint_left.mp sides.apart va (eq ▸ yb))
        (fun e => sides.no_cross v va y yb e.symm) yp vp
    have size := even_others_card (by simpa only [Nat.add_comm 1] using cap y)
    have count := card_insert_of_notMem ga
    change P.card+1=G.secondSmallestDegree at contacts
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  have noW (v : V) (vw : v∈W) : v∉evenOthers G y := by
    rw [row]
    intro h
    rcases mem_insert.mp h with vg|vp
    · exact gW (vg ▸ vw)
    · exact disjoint_left.mp sides.apart (mem_filter.mp vp).1 (mem_sdiff.mp vw).1
  have miss (v : V) (vw : v∈W) : y≠v ∧ ¬G.Adj y v := by
    have noU : v∉U := fun h => (mem_sdiff.mp vw).2 (mem_insert_of_mem h)
    have out : ¬(v=y ∨ G.Adj y v) :=
      fun h => noU (mem_filter.mpr ⟨(mem_sdiff.mp vw).1,h⟩)
    exact ⟨fun eq => (not_or.mp out).1 eq.symm,(not_or.mp out).2⟩
  refine ⟨⟨U,W,g,u.val,split,?_,gU,gW,nonempty,mem_filter.mpr ⟨yb,Or.inl rfl⟩,
    mem_filter.mpr ⟨u.property,uNear⟩,yu,ug,?_,?_,?_,row⟩⟩
  · apply Finset.disjoint_left.mpr
    intro a hu hw
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem hu)
  · intro a au b bw ab
    rcases (mem_filter.mp au).2 with rfl|ya
    · exact (miss b bw).2 ab
    · exact noW b bw (two_mem hc (miss b bw).1 (miss b bw).2 ya ab)
  · intro b bw bp
    exact noW b bw (two_mem hc (miss b bw).1 (miss b bw).2 yp bp.symm)
  · exact fun v hv => (mem_filter.mp hv).2
namespace Layout
variable (L : Layout G A B p y)
omit [Nontrivial V] in
theorem uSub : L.U⊆B := by
  intro u hu
  rw [L.split]
  exact mem_insert_of_mem (mem_union_left _ hu)
omit [Nontrivial V] in
theorem wSub : L.W⊆B := by
  intro w hw
  rw [L.split]
  exact mem_insert_of_mem (mem_union_right _ hw)
omit [Nontrivial V] in
theorem gate_mem : L.gate∈B :=
  (congrArg (fun D : Finset V => L.gate∈D) L.split).mpr (mem_insert_self _ _)
omit [Nontrivial V] in
theorem recut (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q) :
    Graph189CutSides.CutSides G L.W (insert p (A∪L.U)) {q,L.gate} := by
  classical
  have ps : p∈({p,q}:Finset V) := by simp
  have qs : q∈({p,q}:Finset V) := by simp
  have pb : p∉B := fun hp => disjoint_left.mp sides.right_cut hp ps
  have qb : q∉B := fun hq => disjoint_left.mp sides.right_cut hq qs
  refine ⟨L.wNonempty,⟨p,mem_insert_self _ _⟩,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hw hr
    rcases mem_insert.mp hr with rfl|hr
    · exact pb (L.wSub hw)
    rcases mem_union.mp hr with ha|hu
    · exact disjoint_left.mp sides.apart ha (L.wSub hw)
    · exact disjoint_left.mp L.apart hu hw
  · apply Finset.disjoint_left.mpr
    intro v hw ht
    rcases (show v=q ∨ v=L.gate by simpa using ht) with rfl|rfl
    · exact qb (L.wSub hw)
    · exact L.gateW hw
  · apply Finset.disjoint_left.mpr
    intro v hr ht
    rcases (show v=q ∨ v=L.gate by simpa using ht) with hq|hg
    · subst v
      rcases mem_insert.mp hr with eq|hr
      · exact diff eq.symm
      rcases mem_union.mp hr with ha|hu
      · exact disjoint_left.mp sides.left_cut ha qs
      · exact qb (L.uSub hu)
    · subst v
      rcases mem_insert.mp hr with eq|hr
      · exact pb (eq ▸ L.gate_mem)
      rcases mem_union.mp hr with ha|hu
      · exact disjoint_left.mp sides.apart ha L.gate_mem
      · exact L.gateU hu
  · intro v
    rcases sides.cover v with va|vb|vs
    · exact Or.inr (Or.inl (mem_insert_of_mem (mem_union_left _ va)))
    · rw [L.split] at vb
      rcases mem_insert.mp vb with rfl|vb
      · exact Or.inr (Or.inr (by simp))
      rcases mem_union.mp vb with vu|vw
      · exact Or.inr (Or.inl (mem_insert_of_mem (mem_union_right _ vu)))
      · exact Or.inl vw
    · rcases (show v=p ∨ v=q by simpa using vs) with rfl|rfl
      · exact Or.inr (Or.inl (mem_insert_self _ _))
      · exact Or.inr (Or.inr (by simp))
  · intro w hw v hv edge
    rcases mem_insert.mp hv with rfl|hv
    · exact L.noP w hw edge
    rcases mem_union.mp hv with va|vu
    · exact sides.no_cross v va w (L.wSub hw) edge.symm
    · exact L.noCross v vu w hw edge.symm
include L
omit [Nontrivial V] in
theorem qOut (sides : Graph189CutSides.CutSides G A B {p,q}) : q∉evenOthers G y := by
  classical
  have qs : q∈({p,q}:Finset V) := by simp
  rw [L.row]
  intro h
  rcases mem_insert.mp h with eq|qa
  · exact disjoint_left.mp sides.right_cut (eq.symm ▸ L.gate_mem) qs
  · exact disjoint_left.mp sides.left_cut (mem_filter.mp qa).1 qs
omit [Nontrivial V] in
theorem wOut (sides : Graph189CutSides.CutSides G A B {p,q}) {w : V} (hw : w∈L.W) :
    w∉evenOthers G y := by
  rw [L.row]
  intro h
  rcases mem_insert.mp h with eq|ha
  · exact L.gateW (eq ▸ hw)
  · exact disjoint_left.mp sides.apart (mem_filter.mp ha).1 (L.wSub hw)
omit [Nontrivial V] in
theorem q_contact (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected) :
    ∃ f∈L.W, G.Adj f q := by
  have qs : q∈({p,q}:Finset V) := by simp
  have ng : q≠L.gate := fun e =>
    disjoint_left.mp sides.right_cut (e.symm ▸ L.gate_mem) qs
  have size : ({q,L.gate}:Finset V).card=2 := by simp [ng]
  have small : ∀ T : Finset V, T.card<({q,L.gate}:Finset V).card →
      (G.induce {v : V | v∉T}).Connected := by simpa only [size] using smaller
  exact ((L.recut sides diff).contacts_of_minimum small (by simp)).1
omit [Nontrivial V] in
theorem private_y (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (diff : p≠q) (yp : G.Adj y p)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected) :
    ¬G.Adj y q := by
  intro yq
  obtain ⟨f,fw,fq⟩ := L.q_contact sides diff smaller
  have fy : y≠f := by
    intro e
    exact L.noP f fw (e ▸ yp)
  have no := L.noCross y L.yU f fw
  exact L.wOut sides fw (two_mem hc fy no yq fq.symm)
end Layout
end Graph189TwoCutLayout
end

section
namespace Graph189TwoCutShallow
open Finset SimpleGraph Graph189PositiveEvenCut Graph189TwoCutLayout
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q y : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem two_mem (hc : G.Connected) {x a z : V} (ne : x≠z)
    (no : ¬G.Adj x z) (xa : G.Adj x a) (az : G.Adj a z) : z∈evenOthers G x := by
  have lo := (hc x z).one_lt_dist_of_ne_of_not_adj ne no
  have hi := G.dist_le (Walk.cons xa (.cons az .nil))
  change G.dist x z≤2 at hi
  exact mem_even_others ne.symm (by rw [show G.dist x z=2 by omega]; exact ⟨1,rfl⟩)
omit [Nontrivial V] in
theorem boundary (L : Layout G A B p y) (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (yp : G.Adj y p) (yq : ¬G.Adj y q) :
    (¬G.Adj p q) ∧ (∀ u∈L.U, ¬G.Adj u q) := by
  have nq : y≠q := fun eq =>
    disjoint_left.mp sides.right_cut (eq ▸ L.uSub L.yU) (by simp)
  have qOut := L.qOut sides
  refine ⟨fun h => qOut (two_mem hc nq yq yp h),?_⟩
  intro u uu uq
  rcases L.center u uu with rfl|yu
  · exact yq uq
  · exact qOut (two_mem hc nq yq yu uq)
theorem high_gate (L : Layout G A B p y) (hc : G.Connected)
    (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q})
    (highY : G.secondSmallestDegree ≤ G.degree y) :
    ∀ w∈L.W, G.secondSmallestDegree ≤ G.degree w → G.Adj L.gate w := by
  intro w hw highW
  have ne : y≠w := fun eq => disjoint_left.mp L.apart L.yU (eq.symm ▸ hw)
  have no := L.noCross y L.yU w hw
  have low := (hc y w).one_lt_dist_of_ne_of_not_adj ne no
  have upper := high_distance_four hc cap highY highW
  have odd : ¬Even (G.dist y w) := fun even => L.wOut sides hw (mem_even_others ne.symm even)
  rw [Nat.even_iff] at odd
  have three : G.dist y w=3 := by omega
  obtain ⟨P,lp⟩ := (hc y w).exists_walk_length_eq_dist
  have len : P.length=3 := lp.trans three
  let v := P.getVert 2
  have ends : P.getVert 3=w := by rw [←len,P.getVert_length]
  have vw : G.Adj v w := by
    simpa only [v,ends] using P.adj_getVert_succ (show 2 < P.length by omega)
  have first : G.Adj y (P.getVert 1) := by
    simpa using P.adj_getVert_succ (show 0 < P.length by omega)
  have mid : G.Adj (P.getVert 1) v := P.adj_getVert_succ (show 1 < P.length by omega)
  have dh := G.dist_le (Walk.cons first (.cons mid .nil))
  change G.dist y v≤2 at dh
  have dt := hc.dist_triangle (u:=y) (v:=v) (w:=w)
  rw [three,dist_eq_one_iff_adj.mpr vw] at dt
  have two : G.dist y v=2 := by omega
  have vne : v≠y := by
    intro eq
    have h := two
    rw [eq,SimpleGraph.dist_self] at h
    omega
  have ev : v∈evenOthers G y :=
    mem_even_others vne (by rw [two]; exact ⟨1,rfl⟩)
  rw [L.row] at ev
  rcases mem_insert.mp ev with eq|inA
  · exact eq ▸ vw
  · exact (sides.no_cross v (mem_filter.mp inA).1 w (L.wSub hw) vw).elim
omit [Nontrivial V] in
theorem private_degree (sides : Graph189CutSides.CutSides G A B {p,q})
    {a : V} (aa : a∈A) (aq : ¬G.Adj a q) : G.degree a ≤ A.card := by
  classical
  have sub : G.neighborFinset a⊆insert p (A.erase a) := by
    intro v hv
    have edge := (G.mem_neighborFinset _ _).mp hv
    rcases sides.cover v with va|vb|vs
    · exact mem_insert_of_mem (mem_erase.mpr ⟨edge.ne.symm,va⟩)
    · exact (sides.no_cross a aa v vb edge).elim
    · rcases (show v=p ∨ v=q by simpa using vs) with rfl|rfl
      · exact mem_insert_self _ _
      · exact (aq edge).elim
  have count := (card_le_card sub).trans (card_insert_le _ _)
  rw [G.card_neighborFinset_eq_degree] at count
  exact count.trans_eq (card_erase_add_one aa)
theorem few_low (U : Finset V) :
    (U.filter (fun u => ¬G.secondSmallestDegree ≤ G.degree u)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain h|h := degree_pair (G:=G) x y ne
  · exact (mem_filter.mp hx).2 h
  · exact (mem_filter.mp hy).2 h
theorem high_contact (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (connected : (G.induce (B:Set V)).Connected)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (bPorts : (B.filter (G.Adj p)).card ≤ G.secondSmallestDegree)
    (large : 2*G.secondSmallestDegree+1 < B.card)
    (triangle : ∀ x y, G.Adj x y → ∃ t, G.Adj x t ∧ G.Adj y t) :
    ∃ y∈B, G.Adj y p ∧ G.secondSmallestDegree ≤ G.degree y := by
  classical
  have size : ({p,q}:Finset V).card=2 := by simp [diff]
  have small : ∀ T : Finset V, T.card<({p,q}:Finset V).card →
      (G.induce {v : V | v∉T}).Connected := by simpa only [size] using smaller
  obtain ⟨x,xb,xp⟩ := (sides.contacts_of_minimum small (by simp : p∈({p,q}:Finset V))).2
  by_cases high : G.secondSmallestDegree ≤ G.degree x
  · exact ⟨x,xb,xp,high⟩
  obtain ⟨t,pt,xt⟩ := triangle p x xp.symm
  rcases sides.cover t with ta|tb|ts
  · exact (sides.no_cross t ta x xb xt.symm).elim
  · exact ⟨t,tb,pt.symm,(degree_pair (G:=G) x t xt.ne).resolve_left high⟩
  · rcases (show t=p ∨ t=q by simpa using ts) with rfl|rfl
    · exact (G.loopless.irrefl _ pt).elim
    · obtain ⟨L⟩ := build hc cap sides connected xb xp contacts bPorts large
      exact (L.private_y hc sides diff xp smaller xt).elim
theorem common_of_gate (sides : Graph189CutSides.CutSides G A B {p,q})
    (L : Layout G A B p y)
    (allP : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a p)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (least : A.card ≤ L.W.card)
    (highGate : ∀ w∈L.W, G.secondSmallestDegree ≤ G.degree w → G.Adj L.gate w)
    (wbound : (L.W.filter (G.Adj L.gate)).card+1 ≤ G.secondSmallestDegree) :
    ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a q := by
  classical
  intro a aa high
  by_contra privateA
  have large := high.trans (private_degree sides aa privateA)
  obtain ⟨z,za,low⟩ : ∃ z∈A, ¬G.secondSmallestDegree ≤ G.degree z := by
    by_contra! all
    have sub : A⊆A.filter (G.Adj p) := fun u hu =>
      mem_filter.mpr ⟨hu,(allP u hu (all u hu)).symm⟩
    have h := card_le_card sub
    omega
  have highW (w : V) (hw : w∈L.W) : G.secondSmallestDegree ≤ G.degree w := by
    have ne : z≠w := fun eq => disjoint_left.mp sides.apart (eq ▸ za) (L.wSub hw)
    exact (degree_pair (G:=G) z w ne).resolve_left low
  have h := card_le_card (show L.W⊆L.W.filter (G.Adj L.gate) from
    fun w hw => mem_filter.mpr ⟨hw,highGate w hw (highW w hw)⟩)
  omega
theorem order_bound (hc : G.Connected) (cap : EvenBound G)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (diff : p≠q)
    (smaller : ∀ T : Finset V, T.card<2 → (G.induce {v : V | v∉T}).Connected)
    (connected : (G.induce (B:Set V)).Connected)
    (triangle : ∀ x y, G.Adj x y → ∃ t, G.Adj x t ∧ G.Adj y t)
    (degree : 4 ≤ G.secondSmallestDegree) (aSize : G.secondSmallestDegree ≤ A.card+1)
    (bSize : 2*G.secondSmallestDegree+1 < B.card)
    (contacts : (A.filter (G.Adj p)).card+1=G.secondSmallestDegree)
    (allP : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a p)
    (minimumSide : ∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) :
    Fintype.card V≤3*G.secondSmallestDegree+2 := by
  classical
  let k := G.secondSmallestDegree
  have aPorts : (A.filter (G.Adj p)).Nonempty := by
    apply card_pos.mp
    omega
  obtain ⟨a,aPort⟩ := aPorts
  obtain ⟨aa,pa⟩ := mem_filter.mp aPort
  have bPorts := contact_bound hc cap sides aa pa.symm
  obtain ⟨y,yb,yp,hy⟩ := high_contact hc cap sides diff smaller connected contacts bPorts bSize triangle
  obtain ⟨L⟩ := build hc cap sides connected yb yp contacts bPorts bSize
  have privateY := L.private_y hc sides diff yp smaller
  obtain ⟨pq,uq⟩ := boundary L hc sides yp privateY
  have highGate := high_gate L hc cap sides hy
  have qs : q∈({p,q}:Finset V) := by simp
  have qg : q≠L.gate := fun e => disjoint_left.mp sides.right_cut (e.symm ▸ L.gate_mem) qs
  have size : ({q,L.gate}:Finset V).card=2 := by simp [qg]
  have least := minimumSide L.W (insert p (A∪L.U)) {q,L.gate} (L.recut sides diff) size
  let H := L.W.filter (fun w => k ≤ G.degree w)
  let D := L.W.filter (G.Adj L.gate)
  have part := card_filter_add_card_filter_not (s:=L.W) (fun w => k ≤ G.degree w)
  have low := few_low (G:=G) L.W
  change (L.W.filter (fun w => ¬k ≤ G.degree w)).card≤1 at low
  have enough : k ≤ H.card+2 := by
    change H.card+(L.W.filter (fun w => ¬k ≤ G.degree w)).card=L.W.card at part
    change k ≤ A.card+1 at aSize
    omega
  have hD : H⊆D := by
    intro w hw
    obtain ⟨ww,wh⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ww,highGate w ww wh⟩
  have dH := card_le_card hD
  have two : 2 ≤ D.card := by change 4 ≤ k at degree; omega
  have dBound := Graph189TwoCutRecut.gate_arm_row hc cap sides L.split diff L.apart
    L.noCross uq contacts two L.yNear L.nearU yp L.nearGate
  have aCommon := common_of_gate sides L allP contacts least highGate (by omega)
  obtain ⟨f,fw,fq,fh⟩ := Graph189TwoCutRecut.exists_high_q_contact sides L.split L.noCross
    L.noP triangle highGate enough dBound (L.q_contact sides diff smaller)
  have wBudget : H.card+(if G.Adj L.gate q then 1 else 0)+1 ≤ k := by
    change D.card+(if G.Adj L.gate q then 1 else 0)+1 ≤ k at dBound
    omega
  exact Graph189TwoCutRecut.final_bound hc cap sides L.split L.apart L.gateU
    L.noCross uq L.noP pq aCommon fw fq (highGate f fw fh).symm fh wBudget
end Graph189TwoCutShallow
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MissingPrivateMixed
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem sizes_above_moderate (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (nBig : 3*G.secondSmallestDegree+2 < Fintype.card V) (sides : Graph189CutSides.CutSides G A B S)
    (sc : S.card ≤ G.vertexConnectivity) (pair : S={p,q}) (ne : p≠q)
    (connectedB : (G.induce (B:Set V)).Connected)
    (shallow : ∀x∈A,G.secondSmallestDegree ≤ G.degree x → ∃i∈S,G.Adj i x)
    (freeB : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (missing : ∀x∈A,G.Adj x q → G.Adj x p)
    (chosen : (∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) ∨ B.card ≤ A.card) :
    A.card ≤ G.secondSmallestDegree ∧ B.card≤2*G.secondSmallestDegree+1 := by
  classical
  let k := G.secondSmallestDegree
  have sz : S.card=2 := by simp [pair,ne]
  have two : 2 ≤ G.vertexConnectivity := by omega
  have ps : p∈S := by simp [pair]
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have smaller (T : Finset V) (ht : T.card<2) : (G.induce {x : V | x∉T}).Connected :=
    Graph189CutSides.connected_after_smaller_deletion T (ht.trans_le two)
  obtain ⟨_,⟨y,yb,yp⟩⟩ := sides.contacts_of_minimum (fun T h => smaller T (h.trans_eq sz)) ps
  have bound := Graph189PrivateContactProfile.ports hc sides.swap pair ne sc point yb yp
    (fun yq => freeB y yb ⟨yp,yq⟩)
  let P := A.filter (G.Adj p)
  change P.card+1 ≤ k at bound
  have all (x : V) (xa : x∈A) (port : ∃i∈S,G.Adj i x) : G.Adj x p := by
    obtain ⟨i,si,ix⟩ := port
    rcases (show i=p ∨ i=q by simpa [pair] using si) with h|h
    · exact (h ▸ ix).symm
    · exact missing x xa (h ▸ ix).symm
  have allHigh (x : V) (xa : x∈A) (high : k ≤ G.degree x) := all x xa (shallow x xa high)
  by_cases highA : ∃x∈A,k ≤ G.degree x
  swap
  · obtain ⟨z,_,degree⟩ := Graph189ShallowCommonOrder.no_high sides sc sz highA
    have h := minimum.trans (G.minDegree_le_degree z)
    omega
  have equivalent : A.filter (fun x => ∃i∈S,G.Adj i x)=P := by
    ext x
    constructor
    · intro h
      obtain ⟨xa,port⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨xa,(all x xa port).symm⟩
    · intro h
      obtain ⟨xa,px⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨xa,p,ps,px⟩
  by_cases few : P.card+2 ≤ k
  · have h := Graph189ShallowCommonOrder.few_ports hc sides sz point shallow highA (by rwa [equivalent])
    omega
  have exactP : P.card+1=k := by omega
  have one : (A\P).card≤1 := card_le_one.mpr (by
    intro x hx y hy
    by_contra ne
    have low (v : V) (h : v∈A\P) (hi : k ≤ G.degree v) : False := by
      obtain ⟨va,out⟩ := mem_sdiff.mp h
      exact out (mem_filter.mpr ⟨va,(allHigh v va hi).symm⟩)
    exact (degree_pair (G:=G) x y ne).elim (low x hx) (low y hy))
  have count := card_sdiff_add_card_eq_card (show P⊆A from filter_subset _ _)
  have upperA : A.card ≤ k := by omega
  have lowerA : k ≤ A.card+1 := by
    have inA := card_le_card (show P⊆A from filter_subset _ _)
    omega
  by_cases bBig : 2*k+1 < B.card
  swap
  · exact ⟨upperA,by omega⟩
  have minimal := chosen.resolve_right (show ¬B.card ≤ A.card by omega)
  have cut : Graph189CutSides.CutSides G A B {p,q} := pair ▸ sides
  have short := Graph189TwoCutShallow.order_bound hc (fun v => by simpa only [Nat.add_comm] using point v)
    cut ne smaller connectedB (fun x y e => Graph189CleanSideCounts.edge_triangle hc point nBig e)
    (by change 4 ≤ k; omega) lowerA bBig exactP allHigh minimal
  change Fintype.card V≤3*k+2 at short
  omega
end Graph189MissingPrivateMixed
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoCutSelect
open Finset SimpleGraph Graph189CutSides
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
theorem exists_least_cut (conn : G.vertexConnectivity=2)
    (room : G.vertexConnectivity < Fintype.card V-1) :
    ∃ A B : Finset V, ∃ p q : V, p≠q ∧ CutSides G A B {p,q} ∧
      ∀ C D T, CutSides G C D T → T.card=2 → A.card ≤ C.card := by
  classical
  obtain ⟨C,D,T,ts,cd⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  let Sizes (n : ℕ) := ∃ C D T : Finset V, CutSides G C D T ∧ T.card=2 ∧ C.card=n
  have sizes : ∃ n, Sizes n := ⟨C.card,C,D,T,cd,ts.trans conn,rfl⟩
  obtain ⟨A,B,S,cut,sc,least⟩ := Nat.find_spec sizes
  obtain ⟨p,q,diff,form⟩ := Finset.card_eq_two.mp sc
  refine ⟨A,B,p,q,diff,form ▸ cut,?_⟩
  intro C D T sides two
  rw [least]
  exact Nat.find_min' sizes ⟨C,D,T,sides,two,rfl⟩
omit [Nontrivial V] in
theorem sector_size (S X : Finset V) (sc : S.card=2) (hx : X.Nonempty)
    (closed : ∀ x∈X, ∀ y, G.Adj x y → y∉X → y∈S)
    (minimum : 3 ≤ G.minDegree) : 2 ≤ X.card := by
  classical
  obtain ⟨x,xx⟩ := hx
  have sub : G.neighborFinset x⊆S∪X.erase x := by
    intro y yn
    have adj := (G.mem_neighborFinset _ _).mp yn
    by_cases yx : y∈X
    · exact mem_union_right _ (mem_erase.mpr ⟨adj.ne.symm,yx⟩)
    · exact mem_union_left _ (closed x xx y adj yx)
  have size := (card_le_card sub).trans (card_union_le S (X.erase x))
  rw [G.card_neighborFinset_eq_degree] at size
  have degree := minimum.trans (G.minDegree_le_degree x)
  have erase := card_erase_add_one xx
  omega
theorem connected_side {A B S : Finset V} (sides : CutSides G A B S)
    (size : S.card=2) (minimumCut : S.card=G.vertexConnectivity)
    (minimum : 3 ≤ G.minDegree) (large : 7 ≤ G.secondSmallestDegree)
    (cap : EvenBoundRight G) :
    (G.induce (A : Set V)).Connected := by
  classical
  by_contra bad
  let H := G.induce (A : Set V)
  obtain ⟨a,aa⟩ := sides.left_nonempty
  let x : (A : Set V) := ⟨a,aa⟩
  obtain ⟨y,far⟩ : ∃ y : (A : Set V), ¬H.Reachable x y := by
    by_contra! all
    exact bad (H.connected_iff_exists_forall_reachable.mpr ⟨x,all⟩)
  let X := A.filter (fun v => ∃ hv : v∈(A:Set V), H.Reachable x ⟨v,hv⟩)
  let Y := A.filter (fun v => v∉X)
  have nx : X.Nonempty := ⟨a,mem_filter.mpr ⟨aa,⟨aa,Reachable.refl x⟩⟩⟩
  have ny : Y.Nonempty := ⟨y.val,mem_filter.mpr ⟨y.property,fun h =>
    far (mem_filter.mp h).2.choose_spec⟩⟩
  have noXY : ∀ u∈X, ∀ v∈Y, ¬G.Adj u v := by
    intro u hu v hv e
    obtain ⟨_,uh,conn⟩ := mem_filter.mp hu
    obtain ⟨va,vx⟩ := mem_filter.mp hv
    have adj : H.Adj ⟨u,uh⟩ ⟨v,va⟩ := e
    exact vx (mem_filter.mpr ⟨va,va,conn.trans adj.reachable⟩)
  have xA : X⊆A := filter_subset _ _
  have yA : Y⊆A := filter_subset _ _
  have xy : Disjoint X Y := Finset.disjoint_left.mpr (fun _ hx hy => (mem_filter.mp hy).2 hx)
  have closedX : ∀ u∈X, ∀ v, G.Adj u v → v∉X → v∈S := by
    intro u hu v e nv
    rcases sides.cover v with va|vb|vs
    · exact (noXY u hu v (mem_filter.mpr ⟨va,nv⟩) e).elim
    · exact (sides.no_cross u (xA hu) v vb e).elim
    · exact vs
  have closedY : ∀ u∈Y, ∀ v, G.Adj u v → v∉Y → v∈S := by
    intro u hu v e nv
    rcases sides.cover v with va|vb|vs
    · by_cases vx : v∈X
      · exact (noXY v vx u hu e.symm).elim
      · exact (nv (mem_filter.mpr ⟨va,vx⟩)).elim
    · exact (sides.no_cross u (yA hu) v vb e).elim
    · exact vs
  have closedB : ∀ u∈B, ∀ v, G.Adj u v → v∉B → v∈S := by
    intro u hu v e nv
    rcases sides.cover v with va|vb|vs
    · exact (sides.no_cross v va u hu e.symm).elim
    · exact (nv vb).elim
    · exact vs
  let W (i : Fin 3) := if i=0 then X else if i=1 then Y else B
  have wb : ∀ i, S.card≤(W i).card := by
    intro i
    rw [size]
    fin_cases i
    · exact sector_size S X size nx closedX minimum
    · exact sector_size S Y size ny closedY minimum
    · exact sector_size S B size sides.right_nonempty closedB minimum
  have apart : ∀ i, Disjoint S (W i) := by
    intro i
    fin_cases i
    · exact sides.left_cut.symm.mono_right xA
    · exact sides.left_cut.symm.mono_right yA
    · exact sides.right_cut.symm
  have xb : Disjoint X B := sides.apart.mono_left xA
  have yb : Disjoint Y B := sides.apart.mono_left yA
  have disj : ∀ i j, i≠j → Disjoint (W i) (W j) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp [W,xy,xy.symm,xb,xb.symm,yb,yb.symm] at ne ⊢
  have closed : ∀ i, ∀ u∈W i, ∀ v, G.Adj u v → v∉W i → v∈S := by
    intro i
    fin_cases i
    · exact closedX
    · exact closedY
    · exact closedB
  have bound := Graph189ThreeLargeComponents.three_sides S W (by omega) minimumCut.le
    wb disj apart closed cap
  omega
theorem exists_connected_least_cut (conn : G.vertexConnectivity=2)
    (room : G.vertexConnectivity < Fintype.card V-1) (minimum : 3 ≤ G.minDegree)
    (large : 7 ≤ G.secondSmallestDegree) (cap : EvenBoundRight G) :
    ∃ A B : Finset V, ∃ p q : V, p≠q ∧ CutSides G A B {p,q} ∧
      (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧
      ∀ C D T, CutSides G C D T → T.card=2 → A.card ≤ C.card := by
  obtain ⟨A,B,p,q,pq,sides,least⟩ := exists_least_cut (G:=G) conn room
  have size : ({p,q}:Finset V).card=2 := by simp [pq]
  have border {C D : Finset V} (cut : CutSides G C D {p,q}) :
      ∀ x∈C, ∀ y, G.Adj x y → y∉C → y∈({p,q}:Finset V) := by
    intro x hx y adj hn
    rcases cut.cover y with hy|hy|hy
    · exact (hn hy).elim
    · exact (cut.no_cross x hx y hy adj).elim
    · exact hy
  exact ⟨A,B,p,q,pq,sides,
    connected_side sides size (size.trans conn.symm) minimum large cap,
    connected_side sides.swap size (size.trans conn.symm) minimum large cap,
    sector_size _ A size sides.left_nonempty (border sides) minimum,
    sector_size _ B size sides.right_nonempty (border sides.swap) minimum,least⟩
end Graph189TwoCutSelect
end

section
open SimpleGraph Finset Graph189DeepCommonPair
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem nonadjacent_no_upper (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (large : 7 ≤ G.secondSmallestDegree) (minimum : 3 ≤ G.minDegree)
    (big : 3*G.secondSmallestDegree+2 < Fintype.card V) (floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    (pair : S={p,q}) (ne : p≠q) (nonadj : ¬G.Adj p q) (conA : (G.induce (A:Set V)).Connected)
    (conB : (G.induce (B:Set V)).Connected)
    (common : ∃u∈A,∀i∈S,G.Adj u i) (free : ∀x∈B,¬(G.Adj x p ∧ G.Adj x q))
    (chosen : (∀ C D T, Graph189CutSides.CutSides G C D T → T.card=2 → A.card ≤ C.card) ∨ B.card ≤ A.card) :
    ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
  classical
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have sz : S.card=2 := by simp [pair,ne]
  by_cases cleanB : Graph189CleanSideCounts.Clean G B p q
  · exact clean_from_seven hc cap large minimum big floor sides pair ne sc nonadj cleanB conA conB common
  have aSize := Graph189DirtySideOrder.order hc point sides.swap pair ne sc conB free cleanB
  by_cases hasDeep : ∃y,Deep G A S y
  · obtain ⟨y,deep⟩ := hasDeep
    obtain ⟨z,za,com⟩ := common
    exact balanced hc cap (by omega) minimum big sides pair ne sc nonadj free conA conB aSize
      (Graph189MixedDeepCounts.opposite hc point sides.swap sc sz deep za com)
  have shallow (x : V) (xa : x∈A) (high : G.secondSmallestDegree ≤ G.degree x) : ∃i∈S,G.Adj i x := by
    by_contra! miss
    exact hasDeep ⟨x,xa,high,miss⟩
  by_cases wide : 2*G.secondSmallestDegree ≤ B.card
  swap
  · exact balanced hc cap (by omega) minimum big sides pair ne sc nonadj free conA conB aSize (by omega)
  have missingCase {i j : V} (eq : S={i,j}) (diff : i≠j)
      (absent : ∀x∈A,G.Adj x j → G.Adj x i) (fb : ∀x∈B,¬(G.Adj x i ∧ G.Adj x j)) :
      ∃a b,∃r : G.Walk a b,r.IsHamiltonian := by
    obtain ⟨aSize,bSize⟩ := Graph189MissingPrivateMixed.sizes_above_moderate hc cap large minimum big sides sc eq diff
      conB shallow fb absent chosen
    have mp := Graph189DirtyRoutes.contacts hc point sides.swap pair sc big free
    have mq := Graph189DirtyRoutes.contacts hc point sides.swap (pair.trans (Finset.pair_comm _ _)) sc big (fun _ hx e => free _ hx e.symm)
    have dis : Disjoint (B.filter (G.Adj p)) (B.filter (G.Adj q)) := disjoint_left.mpr (by
      intro v vp vq
      exact free v (mem_filter.mp vp).1 ⟨(mem_filter.mp vp).2.symm,(mem_filter.mp vq).2.symm⟩)
    have inc : B.filter (G.Adj p)∪B.filter (G.Adj q)⊆ports G B S := by
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,p,by simp [pair],(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,q,by simp [pair],(mem_filter.mp h).2⟩
    have four := card_le_card inc
    rw [card_union_of_disjoint dis] at four
    have n := total sides sz
    have small : G.secondSmallestDegree ≤ 10 := by omega
    exact mixed hc cap large minimum big (by omega) sides pair ne sc nonadj free conA conB (Or.inr ⟨by omega,by omega⟩) (by omega)
  by_cases qOnly : ∃x∈A,G.Adj x q ∧ ¬G.Adj x p
  swap
  · exact missingCase pair ne (fun x xa xq => by by_contra xp; exact qOnly ⟨x,xa,xq,xp⟩) free
  by_cases pOnly : ∃x∈A,G.Adj x p ∧ ¬G.Adj x q
  · obtain ⟨_, count, limit⟩ := Graph189ShallowMixedPair.census_with_ports hc sides pair ne nonadj sc conA point wide
      shallow free common pOnly qOnly
    change 2*Fintype.card V ≤ 6*G.secondSmallestDegree + (ports G B S).card at count
    change (ports G B S).card ≤ G.secondSmallestDegree at limit
    have small : G.secondSmallestDegree ≤ 10 := by omega
    exact large_shallow hc cap (by omega) small minimum big sides pair ne sc nonadj free conA conB shallow wide common pOnly qOnly
  exact missingCase (pair.trans (Finset.pair_comm _ _)) ne.symm
    (fun x xa xp => by by_contra xq; exact pOnly ⟨x,xa,xp,xq⟩) (fun x xb h => free x xb h.symm)
end Graph189SmallMixedPair
end

section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem crossing_cycle {l : List V} (hl : l ≠ []) (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (S T : Finset ℕ) (sMark : ∀ j ∈ S, j+1 < l.length ∧ G.Adj (l.head hl) (l.getD (j+1) (l.head hl)))
    (tMark : ∀ i ∈ T, i+1 < l.length ∧ G.Adj (l.getD i (l.head hl)) (l.getLast hl))
    (apart : Disjoint S T) (cross : ∃ i ∈ T, ∃ j ∈ S, i < j) (size : 3 ≤ S.card+T.card) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsCycle ∧ S.card + T.card ≤ Q.length := by
  classical
  let Good := fun d => ∃ i ∈ T, ∃ j ∈ S, i < j ∧ j-i = d
  obtain ⟨i₀,iT₀,j₀,jS₀,lt₀⟩ := cross
  have yes : ∃ d, Good d := ⟨_,i₀,iT₀,j₀,jS₀,lt₀,rfl⟩
  obtain ⟨i,iT,j,jS,ij,gap⟩ := Nat.find_spec yes
  have least (a : ℕ) (aT : a ∈ T) (b : ℕ) (bS : b ∈ S) (ab : a < b) : j-i ≤ b-a := by
    rw [gap]; exact Nat.find_min' yes (show Good (b-a) from ⟨a,aT,b,bS,ab,rfl⟩)
  obtain ⟨jl,xj⟩ := sMark j jS
  obtain ⟨il,iy⟩ := tMark i iT
  have covered : S ∪ T ⊆ range (i+1) ∪ Ico j (l.length-1) := by
    intro a ha
    by_cases ai : a ≤ i
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    rcases mem_union.mp ha with aS|aT
    · have lower := least i iT a aS (by omega)
      have upper := (sMark a aS).1
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · have upper := (tMark a aT).1
      have ja : j ≤ a := by
        by_contra! aj
        have lower := least a aT j jS aj
        omega
      exact mem_Ico.mpr ⟨ja,by omega⟩
  have cnt := (card_le_card covered).trans (card_union_le _ _)
  rw [card_union_of_disjoint apart,card_range,Nat.card_Ico] at cnt
  let A := l.take (i+1)
  let B := l.drop (j+1)
  let c := A ++ B.reverse
  have len : c.length = i+1+(l.length-(j+1)) := by simp [c,A,B,List.length_take_of_le (by omega : i+1 ≤ l.length)]
  have dis : A.Disjoint B.reverse := by
    have nd' : (A ++ l.drop (i+1)).Nodup := by simpa [A] using nd
    intro a ha hb
    exact nd'.disjoint ha ((List.drop_sublist_drop_left l (by omega : i+1 ≤ j+1)).subset (List.mem_reverse.mp hb))
  have ndc : c.Nodup := (nd.sublist (List.take_sublist _ _)).append
    (List.nodup_reverse.mpr (nd.sublist (List.drop_sublist _ _))) dis
  have e1 : A.getLast? = some (l.getD i (l.head hl)) := by
    rw [show A = l.take (i+1) from rfl,List.getLast?_take,List.getD_eq_getElem _ _ (by omega)]
    simp [List.getElem?_eq_getElem (by omega : i < l.length)]
  have e2 : B.reverse.head? = some (l.getLast hl) := by
    rw [List.head?_reverse,show B = l.drop (j+1) from rfl,List.getLast?_drop,if_neg (by omega),List.getLast?_eq_some_getLast hl]
  have e3 : c.getLast? = some (l.getD (j+1) (l.head hl)) := by
    rw [show c = A ++ B.reverse from rfl,List.getLast?_append,List.getLast?_reverse,show B = l.drop (j+1) from rfl,List.head?_drop,
      List.getElem?_eq_getElem jl,List.getD_eq_getElem _ _ jl]
    rfl
  have e4 : c.head? = some (l.head hl) := by simp [c,A,List.head?_append,List.head?_take,List.head?_eq_some_head hl]
  have cyc : OMA.BondyK.CL G c := by
    refine ⟨List.isChain_append.mpr ⟨ch.take _,List.isChain_reverse.mpr ((ch.drop _).imp fun _ _ h => h.symm),?_⟩,?_⟩
    · intro a ha b hb
      exact (Option.some.inj (e1.symm.trans ha)) ▸ (Option.some.inj (e2.symm.trans hb)) ▸ iy
    · intro a ha b hb
      exact (Option.some.inj (e3.symm.trans ha)) ▸ (Option.some.inj (e4.symm.trans hb)) ▸ xj.symm
  have bound : S.card+T.card ≤ c.length := by omega
  obtain ⟨a,Q,hQ,eq⟩ := OMA.BondyK.cycle_of_CL c ndc cyc (size.trans bound)
  exact ⟨a,Q,hQ,bound.trans_eq eq.symm⟩
end Graph189FanCycle
end

section
open SimpleGraph
namespace Graph189FanLinkage
variable {V : Type*} {G : SimpleGraph V} {A B : Set V}
structure Link (G : SimpleGraph V) (A B : Set V) (L : List V) : Prop where
  nodup : L.Nodup
  chain : L.IsChain G.Adj
  fromA : ∃ a ∈ A, L.head? = some a
  toB : ∃ b ∈ B, L.getLast? = some b
  onlyA : ∀ x ∈ L, x ∈ A → L.head? = some x
  onlyB : ∀ x ∈ L, x ∈ B → L.getLast? = some x
theorem Link.reverse {L : List V} (h : Link G A B L) : Link G B A L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.nodup,List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm),?_,?_,?_,?_⟩
  · simpa using h.toB
  · simpa using h.fromA
  · intro x hx b
    simpa using h.onlyB x (List.mem_reverse.mp hx) b
  · intro x hx a
    simpa using h.onlyA x (List.mem_reverse.mp hx) a
theorem splice {I J U T : List V} {z : V}
    (hm : Link G A B (I ++ z :: J)) (hp : Link G A B (U ++ z :: T))
    (fresh : I.Disjoint (U ++ z :: T)) :
    Link G A B (I ++ z :: T) ∧ (I ++ z :: T).head? = (I ++ z :: J).head? ∧
      (I ++ z :: T).getLast? = (U ++ z :: T).getLast? := by
  have head : (I ++ z :: T).head? = (I ++ z :: J).head? := by simp [List.head?_append]
  have last : (I ++ z :: T).getLast? = (U ++ z :: T).getLast? := by simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z T)]
  refine ⟨⟨hm.nodup.of_append_left.append hp.nodup.of_append_right (fun a ha h => fresh ha (List.mem_append_right _ h)),
    List.isChain_append.mpr ⟨hm.chain.left_of_append,hp.chain.right_of_append,
      (List.isChain_append.mp hm.chain).2.2⟩,?_,?_,?_,?_⟩,head,last⟩
  · rw [head]; exact hm.fromA
  · rw [last]; exact hp.toB
  · intro v hv a
    rw [head]
    rcases List.mem_append.mp hv with hi|hz
    · exact hm.onlyA v (List.mem_append_left _ hi) a
    rcases List.mem_cons.mp hz with rfl|ht
    · exact hm.onlyA v (by simp) a
    have he := hp.onlyA v (by simp [ht]) a
    let W := U ++ [z]
    have eq : W ++ T = U ++ z :: T := by simp [W]
    have wn : W ≠ [] := by simp [W]
    rw [←eq,List.head?_append_of_ne_nil _ wn] at he
    have nd : (W ++ T).Nodup := eq ▸ hp.nodup
    exact (nd.disjoint (List.mem_of_mem_head? he) ht).elim
  · intro v hv b
    rw [last]
    rcases List.mem_append.mp hv with hi|ht
    · have he := hm.onlyB v (List.mem_append_left _ hi) b
      have vj : v ∈ z :: J := List.mem_of_getLast? (by simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z J)] using he)
      exact (hm.nodup.disjoint hi vj).elim
    exact hp.onlyB v (List.mem_append_right _ ht) b
theorem force_hit [Fintype V] [DecidableEq V] {M P Q : List V} (hm : Link G A B M) (hp : Link G A B P)
    (hq : Link G A B Q) (dis : P.Disjoint Q) (hit : ∃ z ∈ M, z ∈ P ∨ z ∈ Q) :
    ∃ U W : List V, Link G A B U ∧ Link G A B W ∧ U.Disjoint W ∧
      (U.head? = M.head? ∨ W.head? = M.head?) ∧ U.getLast? = P.getLast? ∧ W.getLast? = Q.getLast? := by
  obtain ⟨I,z,J,rfl,meets,first⟩ := OMA.BondyK.exists_first _ M hit
  have freshP : I.Disjoint P := fun a ai ap => first a ai (Or.inl ap)
  have freshQ : I.Disjoint Q := fun a ai aq => first a ai (Or.inr aq)
  rcases meets with zp|zq
  · obtain ⟨U,T,rfl⟩ := List.append_of_mem zp
    obtain ⟨path,head,last⟩ := splice hm hp freshP
    refine ⟨_,_,path,hq,?_,Or.inl head,last,rfl⟩
    intro a ha aq
    exact (List.mem_append.mp ha).elim (fun ai => freshQ ai aq) (fun at_ => dis (List.mem_append_right _ at_) aq)
  · obtain ⟨U,T,rfl⟩ := List.append_of_mem zq
    obtain ⟨path,head,last⟩ := splice hm hq freshQ
    refine ⟨_,_,hp,path,?_,Or.inr head,rfl,last⟩
    intro a ap ha
    exact (List.mem_append.mp ha).elim (fun ai => freshP ai ap) (fun at_ => dis ap (List.mem_append_right _ at_))
theorem force_ends [Fintype V] [DecidableEq V] {M P Q : List V} (hm : Link G A B M) (hp : Link G A B P)
    (hq : Link G A B Q) (dis : P.Disjoint Q) :
    ∃ U W : List V, Link G A B U ∧ Link G A B W ∧ U.Disjoint W ∧
      (U.head? = M.head? ∨ W.head? = M.head?) ∧ (U.getLast? = M.getLast? ∨ W.getLast? = M.getLast?) := by
  classical
  by_cases hit : ∃ z ∈ M, z ∈ P ∨ z ∈ Q
  · obtain ⟨U,W,hu,hw,uw,heads,_,_⟩ := force_hit hm hp hq dis hit
    obtain ⟨a,_,ma⟩ := hm.fromA
    have again : ∃ z ∈ M.reverse, z ∈ U.reverse ∨ z ∈ W.reverse := by
      refine ⟨a,List.mem_reverse.mpr (List.mem_of_mem_head? ma),?_⟩
      exact heads.imp (fun e => List.mem_reverse.mpr (List.mem_of_mem_head? (e.trans ma)))
        (fun e => List.mem_reverse.mpr (List.mem_of_mem_head? (e.trans ma)))
    have revDis : U.reverse.Disjoint W.reverse := fun a hu hw => uw (List.mem_reverse.mp hu) (List.mem_reverse.mp hw)
    obtain ⟨X,Y,hx,hy,xy,starts,lastX,lastY⟩ := force_hit hm.reverse hu.reverse hw.reverse revDis again
    refine ⟨X.reverse,Y.reverse,hx.reverse,hy.reverse,fun _ h k => xy (List.mem_reverse.mp h) (List.mem_reverse.mp k),?_,?_⟩
    · simpa only [List.head?_reverse,lastX,lastY,List.getLast?_reverse] using heads
    · simpa using starts
  · exact ⟨M,Q,hm,hq,fun z hz hq => hit ⟨z,hz,Or.inr hq⟩,Or.inl rfl,Or.inl rfl⟩
theorem of_trimmed [DecidableEq V] {A B : Finset V} {L : List V}
    (p : OMA.BondyK.ABP G A B L) (apartA : ∀ x ∈ L.tail, x ∉ A)
    (apartB : ∀ x ∈ L.dropLast, x ∉ B) : Link G (A : Set V) B L := by
  obtain ⟨nd,ch,start,stop⟩ := p
  refine ⟨nd,ch,start,stop,?_,?_⟩
  · intro x hx xa
    cases L with
    | nil => simp at hx
    | cons a T =>
      rcases List.mem_cons.mp hx with rfl|h
      · rfl
      exact (apartA x h xa).elim
  · intro x hx xb
    obtain ⟨z,_,ze⟩ := stop
    have nn : L ≠ [] := List.ne_nil_of_mem hx
    have last : L.getLast nn = z := Option.some.inj ((List.getLast?_eq_some_getLast nn).symm.trans ze)
    have all := L.dropLast_append_getLast nn
    have pos : x ∈ L.dropLast ++ [L.getLast nn] := by rw [all]; exact hx
    rcases List.mem_append.mp pos with hd|hl
    · exact (apartB x hd xb).elim
    have xz : x = z := (List.mem_singleton.mp hl).trans last
    exact xz ▸ ze
theorem two_anchored_links [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (two : G.IsKConnected 2) (A B : Finset V) (wideA : 2 ≤ A.card) (wideB : 2 ≤ B.card)
    {M : List V} (middle : Link G (A : Set V) B M) :
    ∃ U W : List V, Link G (A : Set V) B U ∧ Link G (A : Set V) B W ∧ U.Disjoint W ∧
      (U.head? = M.head? ∨ W.head? = M.head?) ∧ (U.getLast? = M.getLast? ∨ W.getLast? = M.getLast?) := by
  classical
  obtain ⟨P,links,apart⟩ := OMA.BondyK.menger_trim (G:=G) A B 2 (by
    intro S barrier
    by_contra! small
    obtain ⟨a,aA,offA⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_le wideA)
    obtain ⟨b,bB,offB⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_le wideB)
    obtain ⟨q,hq⟩ := (two.2 S small).exists_isPath (⟨a,offA⟩ : {v : V | v ∉ S}) ⟨b,offB⟩
    obtain ⟨z,hz,zS⟩ := barrier (q.support.map Subtype.val) ⟨hq.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr q.isChain_adj_support,
      ⟨a,aA,by rw [←q.cons_tail_support,List.map_cons,List.head?_cons]⟩,
      ⟨b,bB,by rw [List.getLast?_map,List.getLast?_eq_some_getLast q.support_ne_nil,q.getLast_support]; rfl⟩⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact v.property zS)
  have link (i : Fin 2) := of_trimmed (links i).1 (links i).2.1 (links i).2.2
  exact force_ends middle (link 0) (link 1) (fun v hv other => apart 0 1 (by decide) v hv other)
end Graph189FanLinkage
end

section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
structure Regions (G : SimpleGraph V) (x y : V) where
  r : V
  s : V
  L : List V
  R : List V
  M : List V
  leftNodup : L.Nodup
  leftChain : L.IsChain G.Adj
  leftHead : L.head? = some x
  leftLast : L.getLast? = some r
  leftEdge : G.Adj x r
  leftNeighbors : ∀ v, G.Adj x v → v ∈ L
  rightNodup : R.Nodup
  rightChain : R.IsChain G.Adj
  rightHead : R.head? = some y
  rightLast : R.getLast? = some s
  rightEdge : G.Adj y s
  rightNeighbors : ∀ v, G.Adj y v → v ∈ R
  middle : Graph189FanLinkage.Link G (L.toFinset : Set V) R.toFinset M
  middleHead : M.head? = some r
  middleLast : M.getLast? = some s
  meet : ∀ v ∈ L, v ∈ R → v = r
def seg (l : List V) (i j : ℕ) := (l.drop i).take (j+1-i)
omit [Fintype V] [DecidableEq V] in
theorem mem_seg {l : List V} (x : V) {i j : ℕ} (ij : i ≤ j) (jl : j < l.length) {v : V} :
    v ∈ seg l i j ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ l.getD t x = v := by
  unfold seg
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨u,ub,eq⟩
    have top := lt_of_lt_of_le ub (min_le_left _ _)
    refine ⟨i+u,by omega,by omega,?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa only [List.getElem_drop] using eq
  · rintro ⟨t,ti,tj,eq⟩
    have pos : t-i < min (j+1-i) (l.drop i).length := by rw [List.length_drop]; omega
    refine ⟨t-i,pos,?_⟩
    rw [List.getElem_drop]
    simpa only [show i+(t-i)=t by omega,List.getD_eq_getElem _ _ (by omega : t < l.length)] using eq
omit [Fintype V] [DecidableEq V] in
theorem seg_ends {l : List V} (x : V) {i j : ℕ} (ij : i ≤ j) (jl : j < l.length) :
    (seg l i j).head? = some (l.getD i x) ∧ (seg l i j).getLast? = some (l.getD j x) := by
  constructor
  · simp only [seg,List.head?_take,if_neg (by omega : j+1-i ≠ 0),List.head?_drop,
      List.getElem?_eq_getElem (by omega : i < l.length),List.getD_eq_getElem _ _ (by omega : i < l.length)]
  · rw [seg,List.getLast?_take,if_neg (by omega),List.getElem?_drop]
    have sum : i+(j+1-i-1)=j := by omega
    rw [sum,List.getElem?_eq_getElem jl,List.getD_eq_getElem _ _ jl]
    rfl
theorem regions_of_indices {l : List V} (nd : l.Nodup) (ch : l.IsChain G.Adj) (hn : l ≠ [])
    {x y : V} (start : l.head hn=x) (stop : l.getLast hn=y)
    {r s : ℕ} (rs : r ≤ s) (sl : s < l.length)
    (left : G.Adj x (l.getD r x)) (right : G.Adj y (l.getD s x))
    (before : ∀v, G.Adj x v → ∃i,i ≤ r ∧ l.getD i x=v)
    (after : ∀v, G.Adj y v → ∃ (t : ℕ), (s ≤ t) ∧ (t < l.length) ∧ l.getD t x = v) :
    Nonempty (Regions G x y) := by
  classical
  let last := l.length-1
  let A := seg l 0 r
  let B := (seg l s last).reverse
  let M := seg l r s
  have last_lt : last < l.length := by dsimp [last]; omega
  have slast : s ≤ last := by dsimp [last]; omega
  have ax := seg_ends x (Nat.zero_le r) (rs.trans_lt sl)
  have by' := seg_ends x slast last_lt
  have mids := seg_ends x rs sl
  have first : l.getD 0 x=x := by cases l with | nil => contradiction | cons a t => exact start
  have final : l.getD last x=y := by rw [List.getD_eq_getElem _ _ last_lt,←List.getLast_eq_getElem]; exact stop
  have inj (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (eq : l.getD i x=l.getD j x) : i=j := by
    simp only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at eq
    exact nd.getElem_inj_iff.mp eq
  have sub (i j : ℕ) : (seg l i j).Sublist l := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have chain (i j : ℕ) : (seg l i j).IsChain G.Adj := (ch.drop _).take _
  have am {v : V} : v∈A ↔ ∃ (t : ℕ), (0 ≤ t) ∧ (t ≤ r) ∧ l.getD t x = v := mem_seg x (Nat.zero_le _) (rs.trans_lt sl)
  have bm {v : V} : v∈B ↔ ∃ (t : ℕ), (s ≤ t) ∧ (t ≤ last) ∧ l.getD t x = v := by
    rw [show B=(seg l s last).reverse from rfl,List.mem_reverse,mem_seg x slast last_lt]
  have mm {v : V} : v∈M ↔ ∃ (t : ℕ), (r ≤ t) ∧ (t ≤ s) ∧ l.getD t x = v := mem_seg x rs sl
  have ra : l.getD r x ∈ A := am.mpr ⟨r,by omega,by omega,rfl⟩
  have sb : l.getD s x ∈ B := bm.mpr ⟨s,by omega,slast,rfl⟩
  have middle : Graph189FanLinkage.Link G (A.toFinset : Set V) B.toFinset M := by
    refine ⟨nd.sublist (sub _ _),chain _ _,⟨_,List.mem_toFinset.mpr ra,mids.1⟩,⟨_,List.mem_toFinset.mpr sb,mids.2⟩,?_,?_⟩
    · intro v vm va
      obtain ⟨i,ri,is,iv⟩ := mm.mp vm
      obtain ⟨j,_,jr,jv⟩ := am.mp (List.mem_toFinset.mp va)
      have eq := inj i j (by omega) (by omega) (iv.trans jv.symm)
      exact mids.1.trans (congrArg some ((show r=i by omega) ▸ iv))
    · intro v vm vb
      obtain ⟨i,ri,is,iv⟩ := mm.mp vm
      obtain ⟨j,sj,jl,jv⟩ := bm.mp (List.mem_toFinset.mp vb)
      have eq := inj i j (by omega) (by omega) (iv.trans jv.symm)
      exact mids.2.trans (congrArg some ((show s=i by omega) ▸ iv))
  refine ⟨⟨_,_,A,B,M,nd.sublist (sub _ _),chain _ _,ax.1.trans (congrArg some first),ax.2,left,?_,
    List.nodup_reverse.mpr (nd.sublist (sub _ _)),OMA.BondyK.chain_rev (chain _ _),?_,?_,right,?_,
    middle,mids.1,mids.2,?_⟩⟩
  · intro v e
    obtain ⟨i,ir,iv⟩ := before v e
    exact am.mpr ⟨i,by omega,ir,iv⟩
  · exact List.head?_reverse.trans (by'.2.trans (congrArg some final))
  · exact List.getLast?_reverse.trans by'.1
  · intro v e
    obtain ⟨i,si,il,iv⟩ := after v e
    exact bm.mpr ⟨i,si,by dsimp [last]; omega,iv⟩
  · intro v va vb
    obtain ⟨i,_,ir,iv⟩ := am.mp va
    obtain ⟨j,sj,jl,jv⟩ := bm.mp vb
    have eq := inj i j (by omega) (by omega) (iv.trans jv.symm)
    exact (show r=i by omega) ▸ iv.symm
end Graph189FanCycle
end

section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cycle_or_regions (low : V) {q : ℕ} (dq : 2 ≤ q) (dz : 2 ≤ G.degree low)
    (conn : G.Preconnected) (high : ∀ u, u≠low → q ≤ G.degree u) :
    (∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ min (Fintype.card V) (2*q) ≤ C.length) ∨
    ∃ x y, q ≤ G.degree x ∧ q ≤ G.degree y ∧ Nonempty (Regions G x y) := by
  classical
  obtain ⟨l,nd,ch,three,h0,h1,mx⟩ := longest_high_ends low dz
  have ne : l≠[] := by rintro rfl; simp at three
  let x := l.head ne
  let y := l.getLast ne
  have lh : l.head?=some x := List.head?_eq_some_head ne
  have lt : l.getLast?=some y := List.getLast?_eq_some_getLast ne
  have dx := high x (fun e => h0 (lh.trans (congrArg some e)))
  have dy := high y (fun e => h1 (lt.trans (congrArg some e)))
  let S := leftMarks (G:=G) l x
  let T := rightMarks (G:=G) l x y
  obtain ⟨cs,ct⟩ := endpoint_marks ne nd ch mx
  change G.degree x ≤ S.card at cs
  change G.degree y ≤ T.card at ct
  have sm (i : ℕ) (h : i∈S) : i+1 < l.length ∧ G.Adj x (l.getD (i+1) x) := by
    obtain ⟨hr,e⟩ := mem_filter.mp h
    have := mem_range.mp hr
    exact ⟨by omega,e⟩
  have tm (i : ℕ) (h : i∈T) : i+1 < l.length ∧ G.Adj (l.getD i x) y := by
    obtain ⟨hr,e⟩ := mem_filter.mp h
    have := mem_range.mp hr
    exact ⟨by omega,e⟩
  by_cases meet : ∃ j∈S,j∈T
  · obtain ⟨j,js,jt⟩ := meet
    obtain ⟨a,C,hC⟩ := spanning_of_common_mark ne nd ch three mx conn js jt
    exact Or.inl ⟨a,C,hC.isCycle,(min_le_left _ _).trans_eq hC.length_eq.symm⟩
  have dis : Disjoint S T := disjoint_left.mpr (fun j js jt => meet ⟨j,js,jt⟩)
  by_cases cross : ∃i∈T,∃j∈S,i < j
  · obtain ⟨a,C,hC,c⟩ := crossing_cycle ne nd ch S T sm tm dis cross (by omega)
    exact Or.inl ⟨a,C,hC,(min_le_right _ _).trans (by omega)⟩
  right
  have sn : S.Nonempty := card_pos.mp (by omega)
  have tn : T.Nonempty := card_pos.mp (by omega)
  let r := S.max' sn+1
  let s := T.min' tn
  have rm : S.max' sn∈S := max'_mem _ _
  have sm' : s∈T := min'_mem _ _
  have rs : r ≤ s := by
    by_contra! lt
    have n : s ≤ S.max' sn := by dsimp [r] at lt; omega
    rcases n.eq_or_lt with eq|strict
    · exact meet ⟨_,rm,eq ▸ sm'⟩
    exact cross ⟨_,sm',_,rm,strict⟩
  have first : l.getD 0 x=x := by cases l with | nil => contradiction | cons a b => rfl
  have last : l.getD (l.length-1) x=y := by rw [List.getD_eq_getElem _ _ (by omega),←List.getLast_eq_getElem]
  have startOn (v : V) (e : G.Adj x v) : v∈l := by
    by_contra outside
    have ext := mx (v::l) (List.nodup_cons.mpr ⟨outside,nd⟩) (List.IsChain.cons_of_ne_nil ne ch e.symm)
    simp at ext
  have stopOn (v : V) (e : G.Adj y v) : v∈l := by
    by_contra outside
    have nd' : (l++[v]).Nodup := by
      refine List.nodup_append.mpr ⟨nd,List.nodup_singleton _,?_⟩
      intro a ha b hb
      simp at hb
      subst b
      rintro rfl
      exact outside ha
    have ch' : (l++[v]).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨ch,List.isChain_singleton _,?_⟩
      intro a ha b hb
      rw [lt] at ha
      simp at ha hb
      subst a b
      exact e
    have ext := mx _ nd' ch'
    simp at ext
  refine ⟨x,y,dx,dy,regions_of_indices nd ch ne rfl rfl rs (by have := (tm _ sm').1; omega)
    (sm _ rm).2 (tm _ sm').2.symm ?_ ?_⟩
  · intro v e
    obtain ⟨i,il,iv⟩ := List.getElem_of_mem (startOn v e)
    have val : l.getD i x=v := (List.getD_eq_getElem _ _ il).trans iv
    have pos : i≠0 := by rintro rfl; exact e.ne (first.symm.trans val)
    have mark : i-1∈S := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega),by rwa [show i-1+1=i by omega,val]⟩
    have bound := le_max' S _ mark
    exact ⟨i,by dsimp [r]; omega,val⟩
  · intro v e
    obtain ⟨i,il,iv⟩ := List.getElem_of_mem (stopOn v e)
    have val : l.getD i x=v := (List.getD_eq_getElem _ _ il).trans iv
    have room : i≠l.length-1 := by rintro rfl; exact e.ne (last.symm.trans val)
    have mark : i∈T := mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [val]; exact e.symm⟩
    exact ⟨i,min'_le T _ mark,il,val⟩
end Graph189FanCycle
end

section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem induced_two_connected (S : Finset V) (three : 3 ≤ S.card)
    (noncut : ∀ u∈S, (G.induce (S.erase u : Set V)).Preconnected) :
    (G.induce (S : Set V)).IsKConnected 2 := by
  classical
  let H := G.induce (S : Set V)
  have conn : H.Connected := by
    have pos : S.Nonempty := Finset.card_pos.mp (by omega)
    refine { preconnected := ?_, nonempty := ⟨⟨pos.choose,pos.choose_spec⟩⟩ }
    intro a b
    have few : ({a.val,b.val} : Finset V).card < S.card := (card_insert_le _ _).trans_lt (by simp; omega)
    obtain ⟨x,xS,sep⟩ := exists_mem_notMem_of_card_lt_card few
    have ae : a.val ∈ S.erase x := mem_erase.mpr ⟨fun eq => sep (by simp [eq]),a.property⟩
    have be : b.val ∈ S.erase x := mem_erase.mpr ⟨fun eq => sep (by simp [eq]),b.property⟩
    let f := (G.induceHomOfLE (show (S.erase x : Set V) ⊆ S from fun _ h => (mem_erase.mp h).2)).toHom
    exact ((noncut x xS) ⟨_,ae⟩ ⟨_,be⟩).map f
  refine ⟨by change 2 < Fintype.card S; rw [Fintype.card_coe]; omega,?_⟩
  intro D small
  by_cases empty : D=∅
  · subst D
    change (H.induce ((↑(∅ : Finset S) : Set S)ᶜ)).Connected
    rw [coe_empty,Set.compl_empty]
    exact H.induceUnivIso.connected_iff.mpr conn
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp (show D.card=1 from by
    have e := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty); omega)
  let A := S.erase z.val
  let T : Set S := (({z} : Finset S) : Set S)ᶜ
  let f : (G.induce (A:Set V)) →g H.induce T := {
    toFun := fun v => ⟨⟨v.val,(mem_erase.mp v.property).2⟩,by
      change ¬ _ ∈ ({z}:Finset S)
      intro h
      have eq := congrArg (fun q : S => q.val) (mem_singleton.mp h)
      exact (mem_erase.mp v.property).1 eq⟩
    map_rel' := fun e => e }
  have up (v : T) : v.val.val ∈ A := mem_erase.mpr ⟨fun eq => v.property
    (show v.val∈({z}:Finset S) from mem_singleton.mpr (Subtype.ext eq)),v.val.property⟩
  obtain ⟨u,uS,uz⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) z.val
  refine { preconnected := ?_, nonempty := ⟨f ⟨u,mem_erase.mpr ⟨uz,uS⟩⟩⟩ }
  intro a b
  exact ((noncut z.val z.property) ⟨_,up a⟩ ⟨_,up b⟩).map f
theorem degree_two_of_connected (two : G.IsKConnected 2) (z : V) : 2 ≤ G.degree z := by
  classical
  by_contra! small
  let D := G.neighborFinset z
  have size : D.card < 2 := by simpa [D] using small
  have width := two.1
  have room : (insert z D).card < (univ : Finset V).card := by
    have le := card_insert_le z D
    rw [card_univ]; omega
  obtain ⟨b,_,outside⟩ := exists_mem_notMem_of_card_lt_card room
  have off : b∉D := fun h => outside (mem_insert_of_mem h)
  let Z : {v : V | v∉D} := ⟨z,by simp [D]⟩
  let B : {v : V | v∉D} := ⟨b,off⟩
  let _ : Nontrivial {v : V | v∉D} := ⟨⟨B,Z,fun eq => outside (mem_insert.mpr
    (Or.inl (congrArg (fun v : {v : V | v∉D} => v.val) eq)))⟩⟩
  obtain ⟨w,e⟩ := (two.2 D size).preconnected.exists_adj_of_nontrivial Z
  exact w.property ((G.mem_neighborFinset _ _).mpr e)
end Graph189FanCycle
end

section
open SimpleGraph
namespace Graph189FanLinkage
variable {V : Type*} {G : SimpleGraph V} {A B : Set V}
theorem walk_of_chain {S : List V} {x y : V} (chain : S.IsChain G.Adj)
    (first : S.head? = some x) (last : S.getLast? = some y) :
    ∃ w : G.Walk x y, w.support = S := by
  have ne : S ≠ [] := by
    intro e
    simp [e] at first
  have hx : S.head ne = x := Option.some.inj ((List.head?_eq_some_head ne).symm.trans first)
  have hy : S.getLast ne = y := Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans last)
  exact ⟨(Walk.ofSupport S ne chain).copy hx hy, by
    rw [Walk.support_copy, Walk.support_ofSupport]⟩
theorem head_not_mem_tail {S : List V} {a : V} (nd : S.Nodup)
    (head : S.head? = some a) : a ∉ S.tail := by
  cases S with
  | nil => simp
  | cons x T =>
    have xa : x = a := Option.some.inj head
    subst x
    exact (List.nodup_cons.mp nd).1
theorem join_routes {a b c d : V} (L R U W : List V)
    (left : L.Nodup) (leftChain : L.IsChain G.Adj)
    (leftStart : L.head? = some a) (leftEnd : L.getLast? = some c)
    (leftIn : ∀ x ∈ L, x ∈ A)
    (right : R.Nodup) (rightChain : R.IsChain G.Adj)
    (rightStart : R.head? = some b) (rightEnd : R.getLast? = some d)
    (rightIn : ∀ x ∈ R, x ∈ B)
    (meet : ∀ x ∈ L, x ∈ R → x = d)
    (first : Link G A B U) (second : Link G A B W) (apart : U.Disjoint W)
    (firstStart : U.head? = some a) (firstEnd : U.getLast? = some b)
    (secondStart : W.head? = some c) (secondEnd : W.getLast? = some d)
    (long : 3 ≤ (L.length - 1) + (R.length - 1) + (U.length - 1) + (W.length - 1)) :
    ∃ cycle : G.Walk a a, cycle.IsCycle ∧
      (∀ x, x ∈ L ∨ x ∈ R → x ∈ cycle.support) ∧
      cycle.length + 4 = L.length + R.length + U.length + W.length := by
  obtain ⟨l, hl⟩ := walk_of_chain leftChain leftStart leftEnd
  obtain ⟨r, hr⟩ := walk_of_chain rightChain rightStart rightEnd
  obtain ⟨u, hu⟩ := walk_of_chain first.chain firstStart firstEnd
  obtain ⟨w, hw⟩ := walk_of_chain second.chain secondStart secondEnd
  let cycle := l.append (w.append (r.reverse.append u.reverse))
  have length : cycle.length = l.length + w.length + r.length + u.length := by
    simp only [cycle, Walk.length_append, Walk.length_reverse]
    omega
  have ll := l.length_support
  have lr := r.length_support
  have lu := u.length_support
  have lw := w.length_support
  rw [hl] at ll
  rw [hr] at lr
  rw [hu] at lu
  rw [hw] at lw
  have enough : 3 ≤ cycle.length := by omega
  have revRight := List.nodup_reverse.mpr right
  have revFirst := List.nodup_reverse.mpr first.nodup
  have dOff : d ∉ R.reverse.tail := head_not_mem_tail revRight (by simpa using rightEnd)
  have bOff : b ∉ U.reverse.tail := head_not_mem_tail revFirst (by simpa using firstEnd)
  have aOff : a ∉ L.tail := head_not_mem_tail left leftStart
  have cOff : c ∉ W.tail := head_not_mem_tail second.nodup secondStart
  have lwDis : L.tail.Disjoint W.tail := by
    intro x xl xw
    have only := second.onlyA x (List.mem_of_mem_tail xw) (leftIn x (List.mem_of_mem_tail xl))
    have eq : x = c := Option.some.inj (only.symm.trans secondStart)
    exact cOff (eq ▸ xw)
  have lrDis : L.tail.Disjoint R.reverse.tail := by
    intro x xl xr
    have eq := meet x (List.mem_of_mem_tail xl) (List.mem_reverse.mp (List.mem_of_mem_tail xr))
    exact dOff (eq ▸ xr)
  have luDis : L.tail.Disjoint U.reverse.tail := by
    intro x xl xu
    have only := first.onlyA x (List.mem_reverse.mp (List.mem_of_mem_tail xu))
      (leftIn x (List.mem_of_mem_tail xl))
    have eq : x = a := Option.some.inj (only.symm.trans firstStart)
    exact aOff (eq ▸ xl)
  have wrDis : W.tail.Disjoint R.reverse.tail := by
    intro x xw xr
    have only := second.onlyB x (List.mem_of_mem_tail xw)
      (rightIn x (List.mem_reverse.mp (List.mem_of_mem_tail xr)))
    have eq : x = d := Option.some.inj (only.symm.trans secondEnd)
    exact dOff (eq ▸ xr)
  have wuDis : W.tail.Disjoint U.reverse.tail := by
    intro x xw xu
    exact apart (List.mem_reverse.mp (List.mem_of_mem_tail xu)) (List.mem_of_mem_tail xw)
  have ruDis : R.reverse.tail.Disjoint U.reverse.tail := by
    intro x xr xu
    have only := first.onlyB x (List.mem_reverse.mp (List.mem_of_mem_tail xu))
      (rightIn x (List.mem_reverse.mp (List.mem_of_mem_tail xr)))
    have eq : x = b := Option.some.inj (only.symm.trans firstEnd)
    exact bOff (eq ▸ xu)
  have isCycle : cycle.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_, enough⟩
    rw [cycle.support_tail_of_not_nil (fun h => by have := h.length_eq_zero; omega)]
    simp only [cycle, Walk.tail_support_append, Walk.support_reverse, hl, hr, hu, hw]
    refine left.tail.append (second.nodup.tail.append (revRight.tail.append revFirst.tail ruDis) ?_) ?_
    · intro x inW inRest
      exact (List.mem_append.mp inRest).elim (wrDis inW) (wuDis inW)
    · intro x inL inRest
      rcases List.mem_append.mp inRest with inW | inRest
      · exact lwDis inL inW
      exact (List.mem_append.mp inRest).elim (lrDis inL) (luDis inL)
  refine ⟨cycle, isCycle, ?_, by omega⟩
  intro x hx
  rw [show cycle = l.append (w.append (r.reverse.append u.reverse)) from rfl]
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, hl, hr]
  exact hx.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))
end Graph189FanLinkage
end

section
open SimpleGraph
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem prefix_route {L : List V} {x r a : V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (start : L.head? = some x) (stop : L.getLast? = some r) (edge : G.Adj x r)
    (on : a ∈ L) (distinct : a ≠ r) :
    ∃ W : List V, W.Nodup ∧ W.IsChain G.Adj ∧ W.head? = some a ∧ W.getLast? = some r ∧
      (∀ v ∈ W, v ∈ L) ∧ x ∈ W ∧ ∀ v ∈ L, G.Adj x v → v ∈ W := by
  classical
  obtain ⟨I,T,rfl⟩ := List.append_of_mem on
  let P := I ++ [a]
  have split : P ++ T = I ++ a :: T := by simp [P]
  have pn : P ≠ [] := by simp [P]
  have tn : T ≠ [] := by
    rintro rfl
    exact distinct (by simpa using stop)
  have last : T.getLast? = some r := by simpa only [←split,List.getLast?_append_of_ne_nil P tn] using stop
  have first : P.head? = some x := by simpa only [←split,List.head?_append_of_ne_nil _ pn] using start
  obtain ⟨A,b,B,eq,xb,no⟩ := OMA.BondyK.exists_first (G.Adj x) T ⟨r,List.mem_of_getLast? last,edge⟩
  subst T
  let Q := b :: B
  have newLast : Q.getLast? = some r := by simpa only [List.getLast?_append_cons] using last
  have nd' : (P ++ (A ++ Q)).Nodup := split ▸ nd
  have ch' : (P ++ (A ++ Q)).IsChain G.Adj := split ▸ ch
  have dis : P.reverse.Disjoint Q := fun _ vp vq => nd'.disjoint (List.mem_reverse.mp vp) (List.mem_append_right _ vq)
  have newChain : (P.reverse ++ Q).IsChain G.Adj := by
    apply (OMA.BondyK.chain_rev ch'.left_of_append).append ch'.right_of_append.right_of_append
    intro v hv u hu
    have ev : x = v := Option.some.inj (first.symm.trans (by simpa only [List.getLast?_reverse] using (show P.reverse.getLast? = some v from hv)))
    have eu : b = u := Option.some.inj hu
    exact ev ▸ eu ▸ xb
  refine ⟨P.reverse ++ Q,(List.nodup_reverse.mpr nd'.of_append_left).append nd'.of_append_right.of_append_right dis,
    newChain,?_,?_,?_,?_,?_⟩
  · simp [P]
  · rw [List.getLast?_append_of_ne_nil _ (show Q ≠ [] by simp [Q])]
    exact newLast
  · intro v hv
    rw [←split]
    rcases List.mem_append.mp hv with hp|hq
    · exact List.mem_append_left _ (List.mem_reverse.mp hp)
    exact List.mem_append_right _ (List.mem_append_right _ hq)
  · exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_of_mem_head? first))
  · intro v hv e
    rw [←split] at hv
    rcases List.mem_append.mp hv with hp|h
    · exact List.mem_append_left _ (List.mem_reverse.mpr hp)
    rcases List.mem_append.mp h with ha|hq
    · exact (no v ha e).elim
    exact List.mem_append_right _ hq
end Graph189FanCycle
end

section
open SimpleGraph
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem neighbor_route_length {x : V} {T : List V} (nd : T.Nodup)
    (root : x ∈ T) (neighbors : ∀ v, G.Adj x v → v ∈ T) : G.degree x + 1 ≤ T.length := by
  have contained : insert x (G.neighborFinset x) ⊆ T.toFinset := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact List.mem_toFinset.mpr root
    exact List.mem_toFinset.mpr (neighbors v ((G.mem_neighborFinset _ _).mp h))
  have count := Finset.card_le_card contained
  rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
    List.toFinset_card_of_nodup nd] at count
  exact count
theorem separated_routes (two : G.IsKConnected 2) {x y r s : V} (L R M : List V)
    (left : L.Nodup) (leftChain : L.IsChain G.Adj)
    (leftStart : L.head? = some x) (leftEnd : L.getLast? = some r) (leftChord : G.Adj x r)
    (leftNeighbors : ∀ v, G.Adj x v → v ∈ L)
    (right : R.Nodup) (rightChain : R.IsChain G.Adj)
    (rightStart : R.head? = some y) (rightEnd : R.getLast? = some s) (rightChord : G.Adj y s)
    (rightNeighbors : ∀ v, G.Adj y v → v ∈ R)
    (middle : Graph189FanLinkage.Link G (L.toFinset : Set V) (R.toFinset : Set V) M)
    (middleStart : M.head? = some r) (middleEnd : M.getLast? = some s)
    (meet : ∀ v ∈ L, v ∈ R → v = r) (degreeSum : 3 ≤ G.degree x + G.degree y) :
    ∃ a, ∃ cycle : G.Walk a a, cycle.IsCycle ∧ G.degree x + G.degree y ≤ cycle.length := by
  classical
  let A := L.toFinset
  let B := R.toFinset
  have wideA : 2 ≤ A.card := Finset.one_lt_card.mpr
    ⟨x,List.mem_toFinset.mpr (List.mem_of_mem_head? leftStart),
      r,List.mem_toFinset.mpr (List.mem_of_getLast? leftEnd),leftChord.ne⟩
  have wideB : 2 ≤ B.card := Finset.one_lt_card.mpr
    ⟨y,List.mem_toFinset.mpr (List.mem_of_mem_head? rightStart),
      s,List.mem_toFinset.mpr (List.mem_of_getLast? rightEnd),rightChord.ne⟩
  obtain ⟨P,Q,pLink,qLink,pq,starts,ends⟩ := Graph189FanLinkage.two_anchored_links two A B wideA wideB middle
  have assemble {U W : List V} (first : Graph189FanLinkage.Link G (A : Set V) (B : Set V) U)
      (second : Graph189FanLinkage.Link G (A : Set V) (B : Set V) W)
      (apart : U.Disjoint W) (secondStart : W.head? = some r)
      (finish : U.getLast? = some s ∨ W.getLast? = some s) :
      ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ G.degree x + G.degree y ≤ C.length := by
    obtain ⟨a,aA,firstStart⟩ := first.fromA
    obtain ⟨b,bB,firstEnd⟩ := first.toB
    obtain ⟨d,dB,secondEnd⟩ := second.toB
    have ar : a ≠ r := by
      intro eq
      subst a
      exact apart (List.mem_of_mem_head? firstStart) (List.mem_of_mem_head? secondStart)
    have bd : b ≠ d := by
      intro eq
      subst b
      exact apart (List.mem_of_getLast? firstEnd) (List.mem_of_getLast? secondEnd)
    obtain ⟨I,iNd,iCh,iStart,iEnd,iMem,xi,iNeighbors⟩ :=
      prefix_route left leftChain leftStart leftEnd leftChord (List.mem_toFinset.mp aA) ar
    obtain ⟨J,jNd,jCh,jStart,jEnd,jMem,yj,jNeighbors⟩ : ∃ J : List V,
        J.Nodup ∧ J.IsChain G.Adj ∧ J.head? = some b ∧ J.getLast? = some d ∧
        (∀ v ∈ J, v ∈ R) ∧ y ∈ J ∧ (∀ v, G.Adj y v → v ∈ J) := by
      rcases finish with bs | ds
      · have e : b = s := Option.some.inj (firstEnd.symm.trans bs)
        have ds : d ≠ s := fun h => bd (e.trans h.symm)
        obtain ⟨K,kNd,kCh,kStart,kEnd,kMem,yk,kNeighbors⟩ :=
          prefix_route right rightChain rightStart rightEnd rightChord (List.mem_toFinset.mp dB) ds
        refine ⟨K.reverse,List.nodup_reverse.mpr kNd,
          List.isChain_reverse.mpr (kCh.imp fun _ _ edge => edge.symm),?_,?_,?_,
          List.mem_reverse.mpr yk,?_⟩
        · simpa only [List.head?_reverse,← e] using kEnd
        · simpa only [List.getLast?_reverse] using kStart
        · exact fun v h => kMem v (List.mem_reverse.mp h)
        · exact fun v h => List.mem_reverse.mpr (kNeighbors v (rightNeighbors v h) h)
      · have e : d = s := Option.some.inj (secondEnd.symm.trans ds)
        have bs : b ≠ s := fun h => bd (h.trans e.symm)
        obtain ⟨K,kNd,kCh,kStart,kEnd,kMem,yk,kNeighbors⟩ :=
          prefix_route right rightChain rightStart rightEnd rightChord (List.mem_toFinset.mp bB) bs
        exact ⟨K,kNd,kCh,kStart,e.symm ▸ kEnd,kMem,yk,fun v h => kNeighbors v (rightNeighbors v h) h⟩
    have iIn : ∀ v ∈ I, v ∈ (A : Set V) := fun v h => List.mem_toFinset.mpr (iMem v h)
    have jIn : ∀ v ∈ J, v ∈ (B : Set V) := fun v h => List.mem_toFinset.mpr (jMem v h)
    have inter : ∀ v ∈ I, v ∈ J → v = d := by
      intro v vi vj
      have vr := meet v (iMem v vi) (jMem v vj)
      have vw : v ∈ W := vr.symm ▸ List.mem_of_mem_head? secondStart
      exact Option.some.inj ((second.onlyB v vw (jIn v vj)).symm.trans secondEnd)
    have iLen := neighbor_route_length iNd xi (fun v h => iNeighbors v (leftNeighbors v h) h)
    have jLen := neighbor_route_length jNd yj jNeighbors
    have uLen := List.length_pos_of_mem (List.mem_of_mem_head? firstStart)
    have wLen := List.length_pos_of_mem (List.mem_of_mem_head? secondStart)
    have long : 3 ≤ (I.length - 1) + (J.length - 1) + (U.length - 1) + (W.length - 1) := by omega
    obtain ⟨C,hC,_,len⟩ := Graph189FanLinkage.join_routes I J U W
      iNd iCh iStart iEnd iIn jNd jCh jStart jEnd jIn inter
      first second apart firstStart firstEnd secondStart secondEnd long
    exact ⟨a,C,hC,by omega⟩
  rw [middleStart] at starts
  rw [middleEnd] at ends
  rcases starts with pStarts | qStarts
  · exact assemble qLink pLink pq.symm pStarts (ends.elim Or.inr Or.inl)
  · exact assemble pLink qLink pq qStarts ends
end Graph189FanCycle
end

section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem one_exception_cycle (two : G.IsKConnected 2) (z : V) (q : ℕ)
    (degree : ∀ v, v≠z → q ≤ G.degree v) :
    ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ min (Fintype.card V) (2*q) ≤ C.length := by
  classical
  let d := max 2 q
  have dq : q ≤ d := le_max_right _ _
  have dt : 2 ≤ d := le_max_left _ _
  have every (v : V) := degree_two_of_connected two v
  have high (v : V) (vz : v≠z) : d ≤ G.degree v := max_le (every v) (degree v vz)
  have connected : G.Connected := by
    apply G.induceUnivIso.connected_iff.mp
    have h := two.2 (∅ : Finset V) (by simp)
    change (G.induce ((↑(∅ : Finset V) : Set V)ᶜ)).Connected at h
    rwa [coe_empty,Set.compl_empty] at h
  rcases cycle_or_regions z dt (every z) connected.preconnected high with ⟨a,C,hC,len⟩|⟨x,y,dx,dy,⟨D⟩⟩
  · exact ⟨a,C,hC,(min_le_min_left _ (Nat.mul_le_mul_left 2 dq)).trans len⟩
  obtain ⟨a,C,hC,len⟩ := separated_routes two D.L D.R D.M D.leftNodup D.leftChain D.leftHead D.leftLast
    D.leftEdge D.leftNeighbors D.rightNodup D.rightChain D.rightHead D.rightLast D.rightEdge
    D.rightNeighbors D.middle D.middleHead D.middleLast D.meet (by omega)
  exact ⟨a,C,hC,(min_le_right _ _).trans (by omega)⟩
theorem induced_long_cycles (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : V)
    (zs : z∈S) (q : ℕ) (three : 3 ≤ S.card) (large : 2*q < S.card)
    (noncut : ∀ u∈S, (G.induce (S.erase u : Set V)).Preconnected)
    (deg : ∀ u∈S, u≠z → q≤(G.neighborFinset u∩S).card) :
    ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ (∀ v∈C.support, v∈S) ∧ 2*q ≤ C.length := by
  classical
  let H := G.induce (S : Set V)
  let Z : S := ⟨z,zs⟩
  have high (v : S) (vz : v≠Z) : q ≤ H.degree v := by
    rw [internal_degree S v]; exact deg v.val v.property (fun eq => vz (Subtype.ext eq))
  obtain ⟨a,C,hC,len⟩ := one_exception_cycle (induced_two_connected S three noncut) Z q high
  change min (Fintype.card S) (2*q) ≤ C.length at len
  rw [Fintype.card_coe,min_eq_right large.le] at len
  let f := (Embedding.induce (G:=G) (S:Set V)).toHom
  refine ⟨f a,C.map f,hC.map Subtype.val_injective,?_,len.trans_eq (Walk.length_map f C).symm⟩
  intro v hv
  rw [Walk.support_map f C] at hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact u.property
end Graph189FanCycle
end
