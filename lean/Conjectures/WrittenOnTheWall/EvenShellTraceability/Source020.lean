import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source019

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FiveFourExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}
theorem triple (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (maximal : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (E W : Finset V) (outside : ∀ a∈E, a∉p.support)
    (M : Finset (Fin p.support.length)) (sz : M.card=3) (f : M ↪ W)
    (attached : ∀ i : M, G.Adj p.support[i.val.val] (f i).val)
    (paths : ∀ a b : W, a≠b → ExteriorRoute p a.val b.val E.card) :
    4*E.card+3 ≤ Fintype.card V := by
  classical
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
theorem paths (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (k5 : G.secondSmallestDegree=5) (order : Fintype.card V≤16)
    (size : (p.support.toFinsetᶜ : Finset V).card=4) :
    let E := (p.support.toFinsetᶜ : Finset V)
    ∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian := by
  classical
  let P := p.support.toFinset
  let E := (Pᶜ : Finset V)
  let H := G.induce (E : Set V)
  let N (x : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] x)
  change E.card=4 at size
  have out (a : V) (mem : a∈E) : a∉p.support := by simpa [E,P] using mem
  have high (x : E) : 5 ≤ G.degree x.val := k5 ▸
    (degree_pair (G:=G) x.val p.support[t.val] (fun h => out _ x.property
      (h ▸ List.getElem_mem _))).resolve_right (not_le.mpr low)
  have half (x : E) : 2 ≤ H.degree x := by
    simpa only [k5] using protected_exterior_minimum p hp t mx low cap x
  have internal (a : E) : H.degree a=(G.neighborFinset a.val \ P).card := by
    rw [show H.degree a=_ from degree_induce_filter (E : Set V) a]
    congr 1
    ext b
    simp [E]
  have count (x : E) : G.degree x.val ≤ H.degree x+(N x.val).card := by
    have inc : G.neighborFinset x.val ∩ P ⊆ (N x.val).image (fun i => p.support[i.val]) := by
      intro w h
      obtain ⟨e,mem⟩ := mem_inter.mp h
      obtain ⟨j,hj,val⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp mem)
      exact mem_image.mpr ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,by simpa [val] using
        ((G.mem_neighborFinset _ _).mp e).symm⟩,val⟩
    have le := (card_le_card inc).trans card_image_le
    have parts := card_sdiff_add_card_inter (G.neighborFinset x.val) P
    rw [G.card_neighborFinset_eq_degree,←internal x] at parts
    omega
  have endpoint (x y : E) (ne : x≠y) (deg : H.degree x=2) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_simplicial (G:=H) x y ne
    · intro a
      change Fintype.card E≤2*H.degree a
      rw [Fintype.card_coe,size]
      have := half a
      omega
    intro c e xc xe ce
    have quota : (univ.filter (fun w => G.dist x.val w=2)).card≤5 := by
      let T := univ.filter (fun w => G.dist x.val w=2)
      have no : x.val∉T := by simp [T]
      have sub : insert x.val T⊆univ.filter (fun w => Even (G.dist x.val w)) := by
        intro w hw
        rcases mem_insert.mp hw with rfl|h
        · simp
        · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
      have bound := (card_le_card sub).trans (cap x.val)
      rw [card_insert_of_notMem no,k5] at bound
      change T.card≤5
      omega
    exact adjacent_of_odd_equality p hp t mx (out _ x.property) (out _ c.property) (out _ e.property)
      xc xe (fun h => ce (Subtype.ext h)) (d:=2) (high x) (high c) ((internal x).symm.trans deg) quota
  change ∀ x y : E, x ≠ y → ∃ q : H.Walk x y, q.IsHamiltonian
  intro x y ne
  apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
    (Graph189TerminalLeafClosure.complete_prescribed x y ne)
  intro a b different _
  change Fintype.card E+1 ≤ H.degree a+H.degree b
  rw [Fintype.card_coe,size]
  by_contra! fail
  have da : H.degree a=2 := by have := half a; have := half b; omega
  have db : H.degree b=2 := by have := half a; have := half b; omega
  have ab : a.val≠b.val := fun h => different.ne (Subtype.ext h)
  obtain ⟨c,hc,notPair⟩ := exists_mem_notMem_of_card_lt_card (s:={a.val,b.val}) (t:=E)
    (by rw [card_pair ab,size]; decide)
  let C : E := ⟨c,hc⟩
  let W : Finset V := insert c {a.val,b.val}
  have three : W.card=3 := by simp [W,card_insert_of_notMem notPair,card_pair ab]
  have inc : W⊆E := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact hc
    rcases mem_insert.mp h with rfl|h
    · exact a.property
    · exact (mem_singleton.mp h).symm ▸ b.property
  let f : W ↪ E := ⟨fun u => ⟨u.val,inc u.property⟩,fun _ _ h => Subtype.ext (congrArg (fun w : E => w.val) h)⟩
  let root : W := ⟨c,mem_insert_self _ _⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(N c).card by
    have max := H.degree_lt_card_verts C
    change H.degree C < Fintype.card E at max
    rw [Fintype.card_coe,size] at max
    have cc := count C
    have hh := high C
    change G.degree c ≤ H.degree C+(N c).card at cc
    change 5 ≤ G.degree c at hh
    omega)
  have routeChoices {u : W} (ne : u≠root) : (f u)=a ∨ (f u)=b := by
    have uc : u.val≠c := fun e => ne (Subtype.ext e)
    have mem := (mem_insert.mp u.property).resolve_left uc
    rcases mem_insert.mp mem with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (mem_singleton.mp h))
  obtain ⟨M,sz,_,attach,edges⟩ := Graph189FiveTripleMatching.forced p W three root i (mem_filter.mp hi).2 (by
    intro w ne
    have c1 := count (f w)
    have d1 := high (f w)
    have d2 : H.degree (f w)=2 := (routeChoices ne).elim (fun e => e ▸ da) (fun e => e ▸ db)
    change G.degree w.val ≤ H.degree (f w)+(N w.val).card at c1
    change 5 ≤ G.degree w.val at d1
    change 3≤(N w.val).card
    omega)
  have order' := triple p hp t mx E W out M sz attach edges (by
    intro u v uv
    have ne := f.injective.ne uv
    have low {w : W} (h : w≠root) : H.degree (f w)=2 :=
      (routeChoices h).elim (fun e => e ▸ da) (fun e => e ▸ db)
    by_cases r : u=root
    · have other : v≠root := fun eq => uv (r.trans eq.symm)
      obtain ⟨q,hq⟩ := endpoint (f v) (f u) ne.symm (low other)
      have reverse : q.reverse.IsHamiltonian := by
        intro w
        simpa only [Walk.support_reverse, List.count_reverse] using hq w
      exact route_of_induced_hamilton p E out reverse
    · obtain ⟨q,hq⟩ := endpoint (f u) (f v) ne (low r)
      exact route_of_induced_hamilton p E out hq)
  omega
end Graph189FiveFourExterior
end

section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FiveTwoDeletion
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exterior_data {u v : V} (p : G.Walk u v) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (low : G.degree p.support[t.val] < G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (k5 : G.secondSmallestDegree=5) (order : Fintype.card V≤16)
    (size : (p.support.toFinsetᶜ : Finset V).card+1=G.secondSmallestDegree) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
      ∃ M : Finset (Fin p.support.length), M.card=2 ∧
        ∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  change E.card+1=G.secondSmallestDegree at size
  have out (w : V) (hw : w∈E) : w∉p.support := by simpa [E] using hw
  have routes := Graph189FiveFourExterior.paths p hp t mx low cap k5 order (by change E.card = 4; omega)
  refine ⟨routes,uniform_contacts_of_order p hp t mx E out (by omega) routes 2 (by omega) (by omega) ?_⟩
  intro w hw
  have high := (degree_pair (G:=G) w p.support[t.val] (fun e => out w hw (e ▸ List.getElem_mem _))).resolve_right (not_le.mpr low)
  have bound := Graph189DenseExteriorOrder.neighbors_on_path p E
    (fun _ _ x _ nx => by simpa [E] using nx) hw
  omega
theorem traceable (hc : G.Connected) (z : V) (degree : G.degree z=2)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) (k5 : G.secondSmallestDegree=5)
    {a b : {v : V | v≠z}} (P : (G.induce {v : V | v≠z}).Walk a b) (hP : P.IsHamiltonian) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  by_contra nontrace
  let k := G.secondSmallestDegree
  change k=5 at k5
  have order : Fintype.card V ≤ 3*k+1 := by
    have h := Graph189LayerCutoff.order_of_small_degree G hc z k cap (by rw [degree]; omega)
    rw [degree] at h
    omega
  obtain ⟨u,v,p,hp,t,eq,longest⟩ := exists_longest_through G z
  let E := (p.support.toFinsetᶜ : Finset V)
  have mx : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length :=
    fun q hq h => longest q hq (eq ▸ h)
  have low : G.degree p.support[t.val] < k := by rw [eq,degree]; omega
  have gap := protected_size_of_traceable_deletion z (by omega) P hP p hp longest
  rw [degree] at gap
  change 1+2+(2+1)*E.card ≤ Fintype.card V at gap
  have present : E.Nonempty := by
    by_contra empty
    apply nontrace
    refine ⟨u,v,p,hp.isHamiltonian_of_mem (fun w => ?_)⟩
    by_contra missing
    exact empty ⟨w,by simpa [E] using missing⟩
  obtain ⟨w,hw⟩ := present
  let witness : E := ⟨w,hw⟩
  have minimum := protected_exterior_minimum p hp t mx low cap witness
  change k/2 ≤ (G.induce (E : Set V)).degree witness at minimum
  have room := (G.induce (E : Set V)).degree_lt_card_verts witness
  change (G.induce (E : Set V)).degree witness < Fintype.card E at room
  rw [Fintype.card_coe] at room
  by_cases triangle : E.card=3
  · exact Graph189FiveTriangleExchange.exclude p hp t mx low cap k5 (by omega) triangle
  have size : E.card+1=k := by omega
  obtain ⟨routes,M,sz,links⟩ := exterior_data p hp t mx low cap k5 (by omega) size
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  have common {i j} (r : G.Walk i j) (hr : r.IsPath) (retained : p.support[t.val]∈r.support)
      (same : r.length=p.length) (w : V) (hw : w∈r.support) (x : V) (hx : x∉r.support)
      (y : V) (hy : y∉r.support) (wx : G.Adj w x) : G.Adj w y := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    obtain ⟨j,hj,atZ⟩ := List.mem_iff_getElem.mp (show z∈r.support from eq ▸ retained)
    let T : Fin r.support.length := ⟨j,hj⟩
    have lo : G.degree r.support[T.val] < k := by change G.degree r.support[j] < k; rw [atZ,degree]; omega
    have mx' : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → r.support[T.val]∈q.support → q.length ≤ r.length := by
      intro _ _ q hq ht
      rw [same]
      apply longest q hq
      simpa only [T,atZ] using ht
    obtain ⟨_,_,_,both⟩ := exterior_data r hr T mx' lo cap k5 (by omega)
      (by change (r.support.toFinsetᶜ : Finset V).card+1=k; omega)
    obtain ⟨l,hl,ev⟩ := List.mem_iff_getElem.mp hw
    rw [←ev] at wx ⊢
    exact (both y (by simpa using hy) ⟨l,hl⟩).mpr ((both x (by simpa using hx) ⟨l,hl⟩).mp wx)
  apply two_mark_exchange p hp t mx E (by omega) (fun {v} h => by simpa [E] using h)
    routes M sz links common (by omega)
  intro x _
  have h := cap x
  change G.distEven x ≤ k+1 at h
  omega
end Graph189FiveTwoDeletion
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189FiveOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_five (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree)
    (k5 : G.secondSmallestDegree=5) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases minimum : 3 ≤ G.minDegree
  · exact Graph189FiveHighMinimum.traceable hc cap k5 minimum
  have localCap (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using localCap v
  by_cases short : Fintype.card V ≤ 2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc localCap short
  by_cases uncut : ∀ z : V, (G.induce {v : V | v≠z}).Connected
  · obtain ⟨z,e⟩ := G.exists_minimal_degree_vertex
    have lb := Graph189CutBounds.two_le_degree hc localCap (by omega) z
    have degree : G.degree z=2 := by omega
    have high (w : V) (ne : w≠z) : 5 ≤ G.degree w := by
      have pair := degree_pair (G:=G) w z ne
      omega
    have cuts (U : Finset V) (small : U.card < 2) : (G.induce {v : V | v∉U}).Connected := by
      by_cases empty : U=∅
      · subst U
        rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
        exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      rw [show {t : V | t∉({v} : Finset V)}={t : V | t≠v} by ext; simp]
      exact uncut v
    have limit : Fintype.card V ≤ 16 := by
      have bound := Graph189LayerCutoff.order_of_small_degree G hc z 5
        (fun v => by simpa only [k5] using point v) (by rw [degree]; decide)
      rw [degree] at bound
      exact bound
    have quota (v : V) : (univ.filter (fun t => G.dist v t=2)).card ≤ 5 := by
      let T := univ.filter (fun t => G.dist v t=2)
      have self : v∉T := by simp [T]
      have sub : insert v T ⊆ univ.filter (fun t => Even (G.dist v t)) := by
        intro t ht
        rcases mem_insert.mp ht with rfl|h
        · simp
        · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
      have bd := card_le_card sub
      rw [card_insert_of_notMem self] at bd
      change T.card+1 ≤ G.distEven v at bd
      have := localCap v
      change T.card ≤ 5
      omega
    rcases Graph189FiveTwoOrdinary.traceable_or_deletion cuts z degree high quota limit with path|⟨a,b,q,hq⟩
    · exact path
    · exact Graph189FiveTwoDeletion.traceable hc z degree point k5 q hq
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc localCap (by omega) uncut
end Graph189FiveOriginal
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189EndpointPivotCount
variable {V : Type*} {G : SimpleGraph V} {a b : V}
theorem gap [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (i j : ℕ) (ij : i < j) (valid : j ≤ p.length) (chord : G.Adj a (p.getVert j))
    {r s : V} (q : G.Walk r s) (hq : q.IsPath) (outside : List.Disjoint q.support p.support)
    (contact : G.Adj (p.getVert i) r) : i+1+q.support.length ≤ j := by
  let l := (p.take i).reverse
  let t := p.drop j
  have left {v : V} (h : v∈l.support) : v∈p.support.take (i+1) := by
    simpa [l,Walk.support_take] using h
  have right {v : V} (h : v∈t.support) : v∈p.support.drop j := by
    simpa [t,Walk.drop_support_eq_support_drop_min,Nat.min_eq_left valid] using h
  have dis : List.Disjoint l.support t.support := by
    have nd : (p.support.take (i+1)++p.support.drop (i+1)).Nodup := by simpa using hp.support_nodup
    apply List.disjoint_left.mpr
    intro v hv ht
    exact List.disjoint_left.mp nd.disjoint (left hv) ((List.drop_sublist_drop_left _ ij).subset (right ht))
  obtain ⟨core,pc,sc⟩ := Graph189TwoCutSingleton.joined l (hp.take i).reverse t (hp.drop j) chord dis
  have apart : List.Disjoint q.reverse.support core.support := by
    rw [Walk.support_reverse,sc,List.disjoint_left]
    intro v hv hc
    apply List.disjoint_left.mp outside (List.mem_reverse.mp hv)
    exact (List.mem_append.mp hc).elim (fun h => (List.take_subset _ _) (left h))
      (fun h => (List.drop_subset _ _) (right h))
  obtain ⟨full,pf,sf⟩ := Graph189TwoCutSingleton.joined q.reverse hq.reverse core pc contact.symm apart
  have bound := mx full pf
  have n := full.length_support
  rw [sf,sc,List.length_append,List.length_append,Walk.support_reverse,List.length_reverse] at n
  have ll : l.support.length=i+1 := by
    simp [l,Walk.length_support,Walk.take_length,Nat.min_eq_left (show i ≤ p.length by omega)]
  have rr : t.support.length=p.length-j+1 := by
    simp [t,Walk.length_support,Nat.min_eq_left valid]
    omega
  omega
theorem degree [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (i j k : ℕ) (ipos : 0 < i) (mid : i+5 ≤ j) (jk : j+5 ≤ k)
    (room : k+5 ≤ p.support.length) (short : p.support.length≤21)
    (miss : ∀ t, t∈({i,j,k} : Finset ℕ) → ¬G.Adj a (p.getVert t))
    (tail : ∀ t, t∈({i,j,k} : Finset ℕ) →
      ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ List.Disjoint q.support p.support ∧
        G.Adj (p.getVert t) u ∧ 4 ≤ q.support.length) :
    G.degree a≤5 := by
  classical
  let A := Ico i (i+5)
  let B := Ico j (j+5)
  let C := Ico k (k+5)
  let D := insert 0 (A∪B∪C)
  let N := (range p.support.length).filter (fun t => G.Adj a (p.getVert t))
  have avoid (t : ℕ) (ht : t∈({i,j,k} : Finset ℕ)) (z : ℕ) (hz : z∈Ico t (t+5)) (zr : z∈N) : False := by
    have edge := (mem_filter.mp zr).2
    have pos := mem_Ico.mp hz
    by_cases eq : t=z
    · exact miss t ht (eq ▸ edge)
    obtain ⟨u,v,q,hq,out,contact,len⟩ := tail t ht
    have valid := mem_range.mp (mem_filter.mp zr).1
    have pl := p.length_support
    have h := gap p hp mx t z (by omega) (by omega) edge q hq out contact
    omega
  have dis : Disjoint D N := by
    apply Finset.disjoint_left.mpr
    intro z dz nz
    rcases mem_insert.mp dz with rfl|d
    · simpa using (mem_filter.mp nz).2
    rcases mem_union.mp d with ab|c
    · rcases mem_union.mp ab with a|b
      · exact avoid i (by simp) z a nz
      · exact avoid j (by simp) z b nz
    · exact avoid k (by simp) z c nz
  have distinct (u v : ℕ) (uv : u+5 ≤ v) : Disjoint (Ico u (u+5)) (Ico v (v+5)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have l := mem_Ico.mp hx
    have r := mem_Ico.mp hy
    omega
  have sz : D.card=16 := by
    have ab : Disjoint A B := distinct i j mid
    have ac : Disjoint A C := distinct i k (by omega)
    have bc : Disjoint B C := distinct j k jk
    have zero : 0∉A∪B∪C := by simp [A,B,C,show i≠0 by omega,show j≠0 by omega,show k≠0 by omega]
    rw [show D=insert 0 (A∪B∪C) from rfl,card_insert_of_notMem zero,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
    simp [A,B,C]
  have cover : D∪N⊆range p.support.length := by
    intro v hv
    rcases mem_union.mp hv with d|n
    · apply mem_range.mpr
      rcases mem_insert.mp d with rfl|e
      · omega
      rcases mem_union.mp e with ab|c
      · rcases mem_union.mp ab with a|b
        · have := (mem_Ico.mp a).2; omega
        · have := (mem_Ico.mp b).2; omega
      · have := (mem_Ico.mp c).2; omega
    · exact (mem_filter.mp n).1
  have count := card_le_card cover
  rw [card_union_of_disjoint dis,sz,card_range] at count
  have all : G.neighborFinset a⊆N.image p.getVert := by
    intro v hv
    have e := (G.mem_neighborFinset _ _).mp hv
    have on : v∈p.support := by
      by_contra absent
      have h := mx (p.cons e.symm) (Walk.IsPath.mk' (by simp [absent,hp.support_nodup]))
      simp at h
    obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp on
    have eq' : p.getVert t=v := (get_at p ht).symm.trans eq
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,by rwa [eq']⟩,eq'⟩
  have upper := (card_le_card all).trans (card_image_le (f:=p.getVert))
  rw [G.card_neighborFinset_eq_degree] at upper
  omega
end Graph189EndpointPivotCount
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189EndpointShell
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
theorem no_mark (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {u v : V} (uo : u∉p.support) (vo : v∉p.support) (edge : G.Adj u v)
    (quota : (univ.filter (fun x => G.dist u x=2)).card≤
        (contactPositions p u).card+(contactPositions p v).card)
    (early : ∀ t, t∈contactPositions p u ∨ t∈contactPositions p v → 2 ≤ t)
    {i : ℕ} (mi : i∈contactPositions p u) : ¬G.Adj a (p.getVert i) := by
  classical
  let A := contactPositions p u
  let B := contactPositions p v
  let T := crossIndices A B
  obtain ⟨count,shell⟩ := cross_position_witnesses p hp mx uo vo edge
  change T.card=A.card+B.card at count
  have positive (i : ℕ) (hi : i∈T) : 0 < i := by
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
        have := early s (Or.inl hs)
        omega
      · obtain ⟨s,_,rfl⟩ := mem_image.mp h
        omega
    · have := early i (Or.inr (mem_sdiff.mp h).1)
      omega
  have inj : Set.InjOn p.getVert (T : Set ℕ) := by
    intro i hi j hj e
    have left := (shell i hi).1
    have right := (shell j hj).1
    have len := p.length_support
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) e
  have no : a∉T.image p.getVert := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have pos := positive i hi
    have valid := (shell i hi).1
    have len := p.length_support
    have eq : p.getVert i=p.getVert 0 := by simpa using e
    have zero := hp.getVert_injOn (by change i ≤ p.length; omega) (by change 0 ≤ p.length; omega) eq
    omega
  intro hit
  have du : u≠a := fun eq => uo (eq ▸ p.start_mem_support)
  have missing : ¬G.Adj u a := by
    intro adj
    have h := mx (p.cons adj) (Walk.IsPath.mk' (by simp [uo,hp.support_nodup]))
    simp at h
  have dist := two_step_metric du missing ((mem_contactPositions p u i).mp mi).2.symm hit
  have subset : insert a (T.image p.getVert)⊆univ.filter (fun x => G.dist u x=2) := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hx with rfl|t
    · exact dist
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact (shell i hi).2
  have bound := (card_le_card subset).trans quota
  rw [card_insert_of_notMem no,card_image_of_injOn inj,count] at bound
  change A.card+B.card+1 ≤ A.card+B.card at bound
  omega
end Graph189EndpointShell
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SixFullPorts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem initial {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (W D : Finset V) (size : W.card=4) (rank : 3 ≤ D.card) (sub : D⊆W)
    (off : ∀ w∈W,w∉p.support) (clique : G.IsClique (W : Set V))
    (bound : ∀ u∈D, ∀ v, G.Adj u v → v∉W → v∈p.support)
    (high : ∀ u∈D, 6 ≤ G.degree u) (quota : ∀ v, (univ.filter (fun z => G.dist v z=2)).card≤6)
    (order : Fintype.card V≤25) : G.degree a≤5 := by
  classical
  let H := G.induce (W : Set V)
  have top : H=⊤ := by
    ext u v
    constructor
    · intro e
      exact e.ne
    · intro e
      exact clique u.property v.property (fun eq => e (Subtype.ext eq))
  have path {u v : V} (uw : u∈W) (vw : v∈W) (ne : u≠v) : ExteriorRoute p u v 4 := by
    let X : W := ⟨u,uw⟩
    let Y : W := ⟨v,vw⟩
    obtain ⟨q,hq⟩ : ∃ q : H.Walk X Y, q.IsHamiltonian := by
      rw [top]
      exact Graph189TerminalLeafClosure.complete_prescribed _ _ (fun h => ne (congrArg Subtype.val h))
    simpa only [size] using route_of_induced_hamilton p W off hq
  have tail {u : V} (uw : u∈W) : ∃ v, ExteriorRoute p u v 4 := by
    obtain ⟨v,vw,ne⟩ := exists_mem_ne (show 1 < W.card by omega) u
    exact ⟨v,path uw vw ne.symm⟩
  let row (u : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] u)
  have rows (u : V) (du : u∈D) : 3≤(row u).card := by
    let P := (row u).image (fun i => p.support[i.val])
    have inc : insert u (G.neighborFinset u)⊆W∪P := by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union_left _ (sub du)
      by_cases vw : v∈W
      · exact mem_union_left _ vw
      have e := (G.mem_neighborFinset _ _).mp h
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (bound u du v e vw)
      exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using e.symm⟩,eq⟩)
    have h := (card_le_card inc).trans (card_union_le W P)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,size] at h
    have pc : P.card≤(row u).card := card_image_le
    have d := high u du
    omega
  have counts (u : V) (hu : u∈D) : 3≤(contactPositions p u).card := by
    have inc : (row u).image Fin.val⊆contactPositions p u := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact (mem_contactPositions p u _).mpr ⟨t.isLt,by simpa only [get_at] using (mem_filter.mp ht).2⟩
    have n := card_le_card inc
    rw [card_image_of_injective _ Fin.val_injective] at n
    exact (rows u hu).trans n
  have margins {u : V} (uw : u∈W) {i : ℕ} (iu : i∈contactPositions p u) :
      4≤ i ∧ i+5 ≤ p.support.length := by
    obtain ⟨ir,edge⟩ := (mem_contactPositions p u i).mp iu
    obtain ⟨v,q,hq,out,len⟩ := tail uw
    have e : G.Adj p.support[i] u := by simpa only [get_at] using edge
    have l := prefix_of_detour p hp mx ⟨i,ir⟩ q.reverse hq.reverse
      (by simpa [Walk.support_reverse] using out) e.symm
    have r := suffix_of_detour p hp mx ⟨i,ir⟩ q hq out e
    rw [Walk.support_reverse,List.length_reverse] at l
    change q.support.length≤ i at l
    change i+1+q.support.length ≤ p.support.length at r
    omega
  have miss {u : V} (ud : u∈D) {i : ℕ} (iu : i∈contactPositions p u) : ¬G.Adj a (p.getVert i) := by
    obtain ⟨v,vd,ne⟩ := exists_mem_ne (show 1 < D.card by omega) u
    apply Graph189EndpointShell.no_mark p hp mx (off u (sub ud)) (off v (sub vd))
      (clique (sub ud) (sub vd) ne.symm) _ _ iu
    · have h := quota u
      have := counts u ud
      have := counts v vd
      omega
    · intro j mem
      rcases mem with h|h
      · have m := (margins (sub ud) h).1; omega
      · have m := (margins (sub vd) h).1; omega
  obtain ⟨M,sz,f,edges⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p D 3 rank rows
  let pos := M.orderEmbOfFin sz
  let mem (i : Fin 3) : M := ⟨pos i,M.orderEmbOfFin_mem sz i⟩
  let leaf (i : Fin 3) := (f (mem i)).val
  have hd (i : Fin 3) : leaf i∈D := (f (mem i)).property
  have contact (i : Fin 3) : G.Adj p.support[(pos i).val] (leaf i) := edges (mem i)
  have mark (i : Fin 3) : (pos i).val∈contactPositions p (leaf i) :=
    (mem_contactPositions _ _ _).mpr ⟨(pos i).isLt,by simpa only [get_at] using contact i⟩
  have spread (i j : Fin 3) (ij : i < j) : (pos i).val+5≤(pos j).val := by
    have diff : leaf i≠leaf j := by
      intro e
      have eq : f (mem i)=f (mem j) := Subtype.ext e
      exact ij.ne (pos.injective (congrArg Subtype.val (f.injective eq)))
    obtain ⟨q,hq,out,len⟩ := path (sub (hd i)) (sub (hd j)) diff
    have w := interval_of_detour p hp mx _ _ (pos.strictMono ij) q hq out (contact i) (contact j).symm
    omega
  have total := card_outside_add_path p hp W off
  have resolve {t : ℕ} (h : t∈({(pos 0).val,(pos 1).val,(pos 2).val} : Finset ℕ)) :
      ∃ i : Fin 3, (pos i).val=t := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  apply Graph189EndpointPivotCount.degree p hp mx (pos 0).val (pos 1).val (pos 2).val
    (by have := (margins (sub (hd 0)) (mark 0)).1; omega)
    (spread 0 1 (by decide)) (spread 1 2 (by decide)) (margins (sub (hd 2)) (mark 2)).2 (by omega)
  · intro t h
    obtain ⟨i,rfl⟩ := resolve h
    exact miss (hd i) (mark i)
  · intro t h
    obtain ⟨i,rfl⟩ := resolve h
    obtain ⟨v,q,hq,out,len⟩ := tail (sub (hd i))
    exact ⟨leaf i,v,q,hq,out,by simpa only [get_at] using contact i,len⟩
end Graph189SixFullPorts
end

section
open SimpleGraph Finset Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189SixWideRotation
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_high_of_cycle_cap {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (limit : ∀ {r : V}, ∀ C : G.Walk r r, C.IsCycle → (∀ v∈C.support,v∉p.support) → C.length≤4) (order : Fintype.card V≤25)
    (six : G.secondSmallestDegree=6) (minimum : ∀ v, 3 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card≤6)
    {highVertex : V} (omitted : highVertex∉p.support) (large : 6 ≤ G.degree highVertex) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let J := G.induce (E : Set V)
  let f : E ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have off (a : E) : a.val∉p.support := fun hit => (mem_compl.mp a.property) (List.mem_toFinset.mpr hit)
  have unique {a b : E} (la : G.degree a.val<6) (lb : G.degree b.val<6) : a=b := by
    apply Subtype.ext
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) _ _ ne
    omega
  obtain ⟨degree,B,R,rank,sub,width,trapped⟩ := Graph189OrdinaryRotationWindow.of_cycle_cap p hp mx
    (d:=3) (L:=4) six (by decide) (by decide) (by decide) (fun C hc out => limit C hc out) minimum quota omitted large
  let H := fun a : E => 6 ≤ G.degree a.val
  let D := B.filter (fun a => H a ∧ J.neighborFinset a⊆B)
  have good {a : E} (ar : a∈R) (hi : H a) : a∈D := mem_filter.mpr ⟨sub ar,hi,trapped a ar⟩
  have few : (R\D).card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    apply unique
    · by_contra! hi
      exact (mem_sdiff.mp ha).2 (good (mem_sdiff.mp ha).1 hi)
    · by_contra! hi
      exact (mem_sdiff.mp hb).2 (good (mem_sdiff.mp hb).1 hi)
  have split := card_sdiff_add_card_inter R D
  have common : (R∩D).card ≤ D.card := card_le_card inter_subset_right
  have two : 2 ≤ D.card := by omega
  have full {a : E} (ha : a∈D) : J.neighborFinset a=B.erase a ∧ B.card=4 := by
    obtain ⟨ab,hi,trap⟩ := mem_filter.mp ha
    have deg : 3 ≤ J.degree a := degree a hi
    have inc : J.neighborFinset a⊆B.erase a := by
      intro v hv
      exact mem_erase.mpr ⟨((J.mem_neighborFinset _ _).mp hv).ne.symm,trap hv⟩
    have h := card_le_card inc
    rw [J.card_neighborFinset_eq_degree,card_erase_of_mem ab] at h
    exact ⟨eq_of_subset_of_card_le inc (by
      rw [J.card_neighborFinset_eq_degree,card_erase_of_mem ab]
      omega),by omega⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have size := (full ha).2
  have edge {u v : E} (hu : u∈D) (hv : v∈B) (diff : u≠v) : J.Adj u v := by
    apply (J.mem_neighborFinset _ _).mp
    rw [(full hu).1]
    exact mem_erase.mpr ⟨diff.symm,hv⟩
  by_cases three : 3 ≤ D.card
  · have incl : D.map f⊆B.map f := map_subset_map.mpr (filter_subset _ _)
    have outside (v : V) (hv : v∈B.map f) : v∉p.support := by
      obtain ⟨u,_,rfl⟩ := mem_map.mp hv
      exact off u
    have boundary (v : V) (hv : v∈D.map f) (w : V) (vw : G.Adj v w) (no : w∉B.map f) : w∈p.support := by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      by_contra miss
      let j : E := ⟨w,mem_compl.mpr fun h => miss (List.mem_toFinset.mp h)⟩
      have step : J.Adj u j := vw
      exact no (mem_map.mpr ⟨j,(mem_filter.mp hu).2.2 ((J.mem_neighborFinset _ _).mpr step),rfl⟩)
    have high (v : V) (hv : v∈D.map f) : 6 ≤ G.degree v := by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hu).2.1
    have clique : G.IsClique ((B.map f) : Set V) := by
      intro v hv w hw ne
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
      have distinct : u≠v := fun e => ne (congrArg f e)
      by_cases ud : u∈D
      · exact edge ud hv distinct
      by_cases vd : v∈D
      · exact (edge vd hu distinct.symm).symm
      have count := card_sdiff_add_card_eq_card (show D⊆B from filter_subset _ _)
      have one : (B\D).card≤1 := by omega
      exact False.elim (distinct (card_le_one.mp one u (mem_sdiff.mpr ⟨hu,ud⟩) v (mem_sdiff.mpr ⟨hv,vd⟩)))
    have l := Graph189SixFullPorts.initial p hp mx (B.map f) (D.map f) (by rwa [card_map])
      (by rwa [card_map]) incl outside clique boundary high quota order
    have r := Graph189SixFullPorts.initial p.reverse hp.reverse (fun q hq => by simpa using mx q hq)
      (B.map f) (D.map f) (by rwa [card_map]) (by rwa [card_map]) incl
      (fun v hv => by simpa using outside v hv) clique
      (fun u hu v e skip => by simpa using boundary u hu v e skip) high quota order
    have xy : x≠y := by
      intro eq
      subst y
      have zero := (Walk.isPath_iff_nil.mp hp).length_eq_zero
      have adj : G.Adj a.val b.val := edge ha (mem_filter.mp hb).1 ab
      have atLeast := mx adj.toWalk adj.isPath_toWalk
      rw [adj.length_toWalk] at atLeast
      omega
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y xy
    omega
  obtain ⟨z,zr,low⟩ : ∃ z∈R, ¬H z := by
    by_contra! all
    have inc : R⊆D := fun u hu => good hu (all u hu)
    have := card_le_card inc
    omega
  have wc : ∃ c∈B, c∉R := by
    by_contra! inc
    have same : B=R := Subset.antisymm inc sub
    have bad : (B\D).card≤1 := by simpa only [same] using few
    have h := card_sdiff_add_card_eq_card (show D⊆B from filter_subset _ _)
    omega
  obtain ⟨c,cb,cr⟩ := wc
  have rest : B.erase c=R := by
    apply (eq_of_subset_of_card_le (show R⊆B.erase c from fun v vr =>
      mem_erase.mpr ⟨fun eq => cr (eq ▸ vr),sub vr⟩) ?_).symm
    rw [card_erase_of_mem cb,size]
    omega
  have others {u : E} (ub : u∈B) (diff : u≠c) : u∈R := by
    rw [←rest]
    exact mem_erase.mpr ⟨diff,ub⟩
  have cz : c≠z := fun h => cr (h ▸ zr)
  have hi_c : H c := by
    by_contra lo
    exact cz (unique (Nat.lt_of_not_ge lo) (Nat.lt_of_not_ge low))
  have cd : c∉D := by
    intro hc
    have inc : insert c (R∩D)⊆D := insert_subset hc inter_subset_right
    have h := card_le_card inc
    rw [card_insert_of_notMem (fun e => cr (mem_inter.mp e).1)] at h
    omega
  obtain ⟨w,neighbor,wb⟩ : ∃ w∈J.neighborFinset c,w∉B := by
    by_contra! confined
    exact cd (mem_filter.mpr ⟨cb,hi_c,confined⟩)
  have cw := (J.mem_neighborFinset _ _).mp neighbor
  have hi_w : H w := by
    by_contra lo
    have wz := unique (Nat.lt_of_not_ge lo) (Nat.lt_of_not_ge low)
    exact wb (wz ▸ sub zr)
  have outside : insert w ((J.neighborFinset w).erase c)⊆Bᶜ := by
    intro v hv
    apply mem_compl.mpr
    rcases mem_insert.mp hv with rfl|h
    · exact wb
    intro vb
    obtain ⟨ne,nv⟩ := mem_erase.mp h
    have vr := others vb ne
    exact wb (trapped v vr ((J.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp nv).symm))
  have lower := card_le_card outside
  have self : w∉(J.neighborFinset w).erase c := fun e => ((J.mem_neighborFinset _ _).mp (mem_erase.mp e).2).ne rfl
  rw [card_insert_of_notMem self,card_erase_of_mem ((J.mem_neighborFinset _ _).mpr cw.symm),
    J.card_neighborFinset_eq_degree] at lower
  have grow : 3 ≤ J.degree w := degree w hi_w
  have totalB := card_add_card_compl B
  have ambient := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at ambient
  change p.support.length+E.card=Fintype.card V at ambient
  change B.card+Bᶜ.card=Fintype.card E at totalB
  rw [Fintype.card_coe] at totalB
  have short : p.support.length≤18 := by omega
  have degreeBeyond {x : E} (xb : x∉B) : 3 ≤ J.degree x := by
    apply degree
    by_contra! lo
    have eq := unique lo (Nat.lt_of_not_ge low)
    exact xb (eq ▸ sub zr)
  have other {x : E} (xb : x∉B) : 2≤((J.neighborFinset x).erase c).card := by
    have de := degreeBeyond xb
    by_cases e : c∈J.neighborFinset x
    · rw [card_erase_of_mem e,J.card_neighborFinset_eq_degree]
      omega
    · rw [erase_eq_of_notMem e,J.card_neighborFinset_eq_degree]
      omega
  have away {x u : E} (xb : x∉B) (hu : u∈(J.neighborFinset x).erase c) : u∉B := by
    intro ub
    obtain ⟨uc,edge⟩ := mem_erase.mp hu
    exact xb (trapped u (others ub uc) ((J.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp edge).symm))
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<((J.neighborFinset w).erase c).card by have := other wb; omega)
  have ub := away wb hu
  obtain ⟨v,hv,vw⟩ := exists_mem_ne (show 1<((J.neighborFinset u).erase c).card by have := other ub; omega) w
  have vb := away ub hv
  have wu := (J.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have uv := (J.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have au : a≠u := fun e => ub (e ▸ (mem_filter.mp ha).1)
  have bu : b≠u := fun e => ub (e ▸ (mem_filter.mp hb).1)
  have av : a≠v := fun e => vb (e ▸ (mem_filter.mp ha).1)
  have bv : b≠v := fun e => vb (e ▸ (mem_filter.mp hb).1)
  have zu : z≠u := fun e => ub (e ▸ sub zr)
  have zv : z≠v := fun e => vb (e ▸ sub zr)
  have cu : c≠u := fun e => ub (e ▸ cb)
  have cv : c≠v := fun e => vb (e ▸ cb)
  have mark {u : E} (hu : u∈D) : 3≤(contactPositions p u.val).card := by
    have de := (full hu).1
    have int : J.degree u=3 := by
      rw [←J.card_neighborFinset_eq_degree,de,card_erase_of_mem (mem_filter.mp hu).1,size]
    have eq : J.degree u=(G.neighborFinset u.val\p.support.toFinset).card := by
      rw [degree_induce_filter]
      congr 1
      ext v
      simp [E]
    rw [contact_card_neighbors p hp]
    have cnt := card_sdiff_add_card_inter (G.neighborFinset u.val) p.support.toFinset
    have hi := (mem_filter.mp hu).2.1
    change 6 ≤ G.degree u.val at hi
    rw [G.card_neighborFinset_eq_degree] at cnt
    omega
  obtain ⟨i,mi⟩ := card_pos.mp (show 0<(contactPositions p a.val).card by have := mark ha; omega)
  obtain ⟨j,mj,ji⟩ := exists_mem_ne (show 1<(contactPositions p b.val).card by have := mark hb; omega) i
  have ti := (mem_contactPositions p a.val i).mp mi
  have tj := (mem_contactPositions p b.val j).mp mj
  let I : Fin p.support.length := ⟨i,ti.1⟩
  let K : Fin p.support.length := ⟨j,tj.1⟩
  have ia : G.Adj p.support[I.val] a.val := by simpa only [I,get_at] using ti.2
  have jb : G.Adj p.support[K.val] b.val := by simpa only [K,get_at] using tj.2
  have distinct {u : E} (hu : u∈D) : u≠z ∧ u≠c ∧ u≠w := by
    exact ⟨fun e => low (e ▸ (mem_filter.mp hu).2.1),fun e => cd (e ▸ hu),
      fun e => wb (e ▸ (mem_filter.mp hu).1)⟩
  have az := distinct ha
  have bz := distinct hb
  have zw : z≠w := fun e => wb (e ▸ sub zr)
  have eaz := edge ha (sub zr) az.1
  have ebz := edge hb (sub zr) bz.1
  have eac := edge ha cb az.2.1
  have ebc := edge hb cb bz.2.1
  let ta := Walk.cons eaz (Walk.cons ebz.symm (Walk.cons ebc (Walk.cons cw (Walk.cons wu (Walk.cons uv .nil)))))
  let tb := Walk.cons ebz (Walk.cons eaz.symm (Walk.cons eac (Walk.cons cw (Walk.cons wu (Walk.cons uv .nil)))))
  let middle := Walk.cons eaz (Walk.cons ebz.symm .nil)
  have pa : ta.IsPath := Walk.IsPath.mk' (by
    simp [ta,az.1,ab,az.2.1,az.2.2,bz.1.symm,cz.symm,zw,bz.2.1,bz.2.2,cw.ne,au,bu,av,bv,zu,zv,cu,cv,wu.ne,vw.symm,uv.ne])
  have pb : tb.IsPath := Walk.IsPath.mk' (by
    simp [tb,bz.1,ab.symm,bz.2.1,bz.2.2,az.1.symm,cz.symm,zw,az.2.1,az.2.2,cw.ne,au,bu,av,bv,zu,zv,cu,cv,wu.ne,vw.symm,uv.ne])
  have pm : middle.IsPath := Walk.IsPath.mk' (by simp [middle,az.1,ab,bz.1.symm])
  have out (v : V) (hv : v∈E) : v∉p.support := off ⟨v,hv⟩
  have diff : I≠K := fun e => ji (congrArg Fin.val e).symm
  rcases lt_or_gt_of_ne diff with forward|backward
  · have n := Graph189FivePortOrder.order p hp mx E out forward ia jb 7 7 3
      ⟨v,ta,pa,by simp [ta]⟩ ⟨v,tb,pb,by simp [tb]⟩ ⟨middle,pm,by simp [middle]⟩
    omega
  · have n := Graph189FivePortOrder.order p hp mx E out backward jb ia 7 7 3
      ⟨v,tb,pb,by simp [tb]⟩ ⟨v,ta,pa,by simp [ta]⟩ ⟨middle.reverse,pm.reverse,by simp [middle]⟩
    omega
end Graph189SixWideRotation
end

section
open SimpleGraph Finset Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189AllHighExterior
open Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem minimum (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (positive : 0 < G.secondSmallestDegree)
    (high : ∀ {v : V}, v∉p.support → G.secondSmallestDegree ≤ G.degree v)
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
    have pos : (contactPositions p x.val).Nonempty := card_pos.mp (by change 0 < k at positive; omega)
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
end Graph189AllHighExterior
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SaturatedExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem data {a b : V} (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (high : ∀ {v : V}, v∉p.support → G.secondSmallestDegree ≤ G.degree v)
    (cap : EvenBoundRight G)
    (m s : ℕ) (size : (p.support.toFinsetᶜ : Finset V).card=m)
    (sum : m+s=G.secondSmallestDegree+1) (three : 3 ≤ s) (less : s < m)
    (order : Fintype.card V<(s+2)*m+(s+1)) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
    ∃ M : Finset (Fin p.support.length), M.card=s ∧
      (∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M) ∧ G.IsClique (E : Set V) := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  change E.card=m at size
  have out (w : V) (hw : w∈E) : w∉p.support := by simpa [E] using hw
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro i j _ _
    have deg (w : E) : G.secondSmallestDegree/2 ≤ H.degree w :=
      Graph189AllHighExterior.minimum p hp t mx (by omega) high cap w
    have := deg i
    have := deg j
    change Fintype.card E+1 ≤ H.degree i+H.degree j
    rw [Fintype.card_coe,size]
    omega
  obtain ⟨M,sz,links⟩ := uniform_contacts_of_order p hp t mx E out (by omega) routes s
    (by omega) (by rwa [size]) (by
      intro w hw
      have reach := Graph189DenseExteriorOrder.neighbors_on_path p E
        (fun _ _ x _ nx => by simpa [E] using nx) hw
      have := high (out w hw)
      omega)
  exact ⟨routes,M,sz,links,exterior_clique_of_common_contacts p M G.secondSmallestDegree
    (by change E.card+M.card ≤ _; omega) (fun w hw => high (out w hw))
    (fun w hw i => (links w hw i).mp)⟩
theorem exclude {a b : V} (p : G.Walk a b) (path : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (high : ∀ v, v≠p.support[t.val] → G.secondSmallestDegree ≤ G.degree v)
    (cap : EvenBoundRight G)
    (m s : ℕ) (size : (p.support.toFinsetᶜ : Finset V).card=m)
    (sum : m+s=G.secondSmallestDegree+1) (three : 3 ≤ s) (less : s < m)
    (order : Fintype.card V<(s+2)*m+(s+1)) (room : p.support.length ≤ s*m+2*s) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let k := G.secondSmallestDegree
  change E.card=m at size
  have rootmem : p.support[t.val]∈p.support := List.getElem_mem _
  have outside : ∀ {w : V}, w∉p.support → G.secondSmallestDegree ≤ G.degree w :=
    fun {w} h => high w (fun eq => h (by simpa only [eq] using rootmem))
  obtain ⟨paths,M,sz,contacts,clique⟩ := data p path t mx outside cap m s size sum three less order
  have uniform {i j} (r : G.Walk i j) (hr : r.IsPath) (retain : p.support[t.val]∈r.support)
      (same : r.length=p.length) (w : V) (hw : w∈r.support) (u : V) (hu : u∉r.support)
      (v : V) (hv : v∉r.support) (wu : G.Adj w u) : G.Adj w v := by
    obtain ⟨l,hl,atZ⟩ := List.mem_iff_getElem.mp retain
    let T : Fin r.support.length := ⟨l,hl⟩
    have eq : r.support[T.val]=p.support[t.val] := atZ
    have mx' : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → r.support[T.val]∈q.support → q.length ≤ r.length :=
      fun q hq seen => by rw [same]; exact mx q hq (eq ▸ seen)
    have total := card_add_card_compl r.support.toFinset
    have orig := card_add_card_compl p.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup,r.length_support,same,←p.length_support] at total
    rw [List.toFinset_card_of_nodup path.support_nodup] at orig
    change p.support.length+E.card=Fintype.card V at orig
    obtain ⟨_,_,_,links,_⟩ := data r hr T mx'
      (fun {v} h => high v (fun e => h (by simpa only [e] using retain))) cap m s (by omega) sum three less order
    obtain ⟨j,hj,atW⟩ := List.mem_iff_getElem.mp hw
    rw [←atW] at wu ⊢
    exact (links v (by simpa using hv) ⟨j,hj⟩).mpr ((links u (by simpa using hu) ⟨j,hj⟩).mp wu)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have out {v : V} (h : v∈E) : v∉p.support := by simpa [E] using h
  obtain ⟨w,hw⟩ := paths X Y (fun h => ne (congrArg Subtype.val h))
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
    change (w.map inc).support.length=m
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=m
    exact (Fintype.card_coe E).trans size
  have touch (i : Fin p.support.length) (hi : i∈M) : G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y :=
    ⟨(contacts x hx i).mpr hi,(contacts y hy i).mpr hi⟩
  obtain ⟨j,hj⟩ : ∃ j, M.card=j+1 := ⟨s-1,by omega⟩
  let A := M.orderEmbOfFin hj
  have adj (i : Fin (j+1)) := touch (A i) (M.orderEmbOfFin_mem hj i)
  have close : p.support.length≤(j+1)*m+2*(j+1) := by rwa [←hj,sz]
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
    (by rw [size,sz]; exact sum) (by simpa only [sz] using three) (cap x)
  · intro i lo' hi' mem
    exact (unmarked i mem).elim (Nat.not_lt.mpr lo') (Nat.not_le.mpr hi')
  · intro i lo' hi'
    obtain ⟨c,xc,ic⟩ := via i.val (mem_Ico.mpr ⟨lo',hi'⟩)
    exact ⟨c,xc,(get_at p i.isLt).symm ▸ ic⟩
end Graph189SaturatedExterior
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SixProtected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (z : V) (three : 3 ≤ G.degree z) (six : G.secondSmallestDegree=6)
    (high : ∀ w, w≠z → G.secondSmallestDegree ≤ G.degree w)
    (cap : EvenBoundRight G) (order : Fintype.card V≤22)
    {a b : {w : V | w≠z}} (P : (G.induce {w : V | w≠z}).Walk a b) (hP : P.IsHamiltonian) :
    Traceable G := by
  classical
  obtain ⟨u,v,p,hp,t,atZ,longest⟩ := exists_longest_through G z
  let E := (p.support.toFinsetᶜ : Finset V)
  by_cases present : E.Nonempty
  swap
  · refine ⟨u,v,p,hp.isHamiltonian_of_mem (fun w => ?_)⟩
    by_contra absent
    exact present ⟨w,by simpa [E] using absent⟩
  exfalso
  have mx : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val]∈r.support → r.length ≤ p.length :=
    fun r hr h => longest r hr (atZ ▸ h)
  have exc (w : V) (diff : w≠p.support[t.val]) : G.secondSmallestDegree ≤ G.degree w :=
    high w (by simpa only [atZ] using diff)
  obtain ⟨x,hx⟩ := present
  let X : E := ⟨x,hx⟩
  let H := G.induce (E : Set V)
  have kernel := Graph189AllHighExterior.minimum p hp t mx (by omega)
    (fun {w} off => exc w (fun eq => off (by rw [eq]; exact List.getElem_mem _))) cap X
  change G.secondSmallestDegree/2 ≤ H.degree X at kernel
  have vertices := H.degree_lt_card_verts X
  change H.degree X < Fintype.card E at vertices
  rw [Fintype.card_coe] at vertices
  have gaps := protected_size_of_traceable_deletion z (by omega) P hP p hp longest
  change 1+G.degree z+(G.degree z+1)*E.card ≤ Fintype.card V at gaps
  have scale := Nat.mul_le_mul_right E.card (show 4 ≤ G.degree z+1 by omega)
  have size : E.card=4 := by omega
  have count := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at count
  change p.support.length+E.card=Fintype.card V at count
  exact Graph189SaturatedExterior.exclude p hp t mx exc cap 4 3 size (by omega) (by decide) (by decide) (by omega) (by omega)
end Graph189SixProtected
end

section
open SimpleGraph Finset
namespace Graph189SixThreeConnected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_four (hc : G.Connected)
    (cap : MaxEvenBound G)
    (six : G.secondSmallestDegree=6) (min : ∀ v, 3 ≤ G.degree v)
    {u v : V} (r : G.Walk u v) (hr : r.IsPath) (near : Fintype.card V ≤ r.support.length+4) :
    Traceable G := by
  classical
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have bound := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hc z 6 (fun v => by simpa only [six] using point v)
  rw [sz,six] at quad
  have order : Fintype.card V≤25 := by omega
  obtain ⟨a,b,p,hp,mx⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  let E := (p.support.toFinsetᶜ : Finset V)
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have lr := mx r hr
  have pl := p.length_support
  have rl := r.length_support
  have close : E.card≤4 := by omega
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let T := univ.filter (fun w => G.dist v w=2)
    have inc : insert v T⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [T])] at bound
    change T.card+1 ≤ G.distEven v at bound
    change T.card≤6
    have := point v
    omega
  by_cases size : E.card=4
  · let D := E.filter (fun v => 6 ≤ G.degree v)
    have sub : D⊆E := filter_subset _ _
    have many : 3 ≤ D.card := by
      have one : (E\D).card≤1 := by
        apply card_le_one.mpr
        intro u hu v hv
        by_contra ne
        have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
        rcases pair with lo|lo
        · exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,by omega⟩)
        · exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,by omega⟩)
      have cnt := card_sdiff_add_card_eq_card sub
      omega
    have off (v : V) (hv : v∈E) : v∉p.support := by simpa [E] using hv
    have hi (v : V) (hv : v∈D) : 6 ≤ G.degree v := (mem_filter.mp hv).2
    have all {u : V} (hu : u∈D) : (G.neighborFinset u\p.support.toFinset)=E.erase u := by
      have inc : (G.neighborFinset u\p.support.toFinset)⊆E.erase u := by
        intro w hw
        exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1).ne.symm,
          mem_compl.mpr (mem_sdiff.mp hw).2⟩
      have d := (Graph189ExteriorGap.high_exterior_half p hp mx (off u (sub hu)) (quota u) (hi u hu)
        min (fun x y lx ly => by
          by_contra ne
          have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y ne
          omega)).2
      apply eq_of_subset_of_card_le inc
      rw [card_erase_of_mem (sub hu),size]
      have := hi u hu
      omega
    have joined {u v : V} (hu : u∈D) (hv : v∈E) (ne : u≠v) : G.Adj u v := by
      have h : v∈G.neighborFinset u\p.support.toFinset := (all hu).symm ▸ mem_erase.mpr ⟨ne.symm,hv⟩
      exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1
    have clique : G.IsClique (E : Set V) := by
      intro u hu v hv ne
      by_cases ud : u∈D
      · exact joined ud hv ne
      by_cases vd : v∈D
      · exact (joined vd hu ne.symm).symm
      have n := card_sdiff_add_card_eq_card sub
      have one : (E\D).card≤1 := by omega
      exact False.elim (ne (card_le_one.mp one u (mem_sdiff.mpr ⟨hu,ud⟩) v (mem_sdiff.mpr ⟨hv,vd⟩)))
    have bound (u : V) (_ : u∈D) (v : V) (_ : G.Adj u v) (no : v∉E) : v∈p.support := by simpa [E] using no
    have left := Graph189SixFullPorts.initial p hp mx E D size many sub off clique bound hi quota order
    have right := Graph189SixFullPorts.initial p.reverse hp.reverse (fun q hq => by simpa using mx q hq)
      E D size many sub (fun v hv => by simpa using off v hv) clique
      (fun u hu v e skip => by simpa using bound u hu v e skip) hi quota order
    have ab : a≠b := by
      intro e
      subst b
      have zero := (Walk.isPath_iff_nil.mp hp).length_eq_zero
      obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      have edge := joined hu (sub hv) ne
      have len := mx edge.toWalk edge.isPath_toWalk
      rw [edge.length_toWalk] at len
      omega
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ab
    exfalso
    omega
  by_contra fail
  by_cases short : Fintype.card V≤22
  · obtain ⟨w,lw,_,_,r,hr⟩ := Graph189ExteriorDegreeCycle.near_longest_has_hamiltonian_low_deletion
      p hp mx (by omega) fail (by omega) point min
    have high (x : V) (ne : x≠w) : G.secondSmallestDegree ≤ G.degree x :=
      (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x w ne).resolve_right (not_le.mpr lw)
    exact fail (Graph189SixProtected.traceable w (min w) six high point short r hr)
  have high (v : V) : G.secondSmallestDegree<2*G.degree v := by
    have q := Graph189QuadraticOrder.rooted hc v 6 (fun u => by simpa only [six] using point u)
    omega
  have gap := Graph189ExteriorDegreeCycle.high_min_longest_gap p hp mx fail (by omega) point high
  omega
end Graph189SixThreeConnected
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189CycleEdgeMarks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem complementary {r a b : V} (C : G.Walk r r) (hc : C.IsCycle)
    (edge : s(a,b)∈C.edges) : ∃ q : G.Walk a b, q.IsPath ∧ q.support.length=C.length ∧
      ∀ v∈q.support,v∈C.support := by
  have ha := C.fst_mem_support_of_mem_edges edge
  have hb := C.snd_mem_support_of_mem_edges edge
  have diff := (C.adj_of_mem_edges edge).ne
  let R := C.rotate a ha
  have rc : R.IsCycle := hc.rotate _
  have bR : b∈R.support := (C.mem_support_rotate_iff a ha).mpr hb
  let L := R.takeUntil b bR
  let T := R.dropUntil b bR
  have split : L.append T=R := R.take_spec bR
  have lp : L.IsPath := rc.isPath_takeUntil bR
  have tp : T.IsPath := (show (L.append T).IsCycle from split ▸ rc).isPath_of_append_right
    (L.not_nil_of_ne diff)
  have lengths : L.length+T.length=C.length := by
    rw [← Walk.length_append,split]
    exact C.length_rotate a ha
  have edgeR : s(a,b)∈R.edges := (C.rotate_edges a ha).mem_iff.mpr edge
  rw [←split,Walk.edges_append,List.mem_append] at edgeR
  rcases edgeR with left|right
  · have one := lp.length_eq_one_of_mem_edges left
    refine ⟨T.reverse,tp.reverse,by rw [Walk.length_support,Walk.length_reverse]; omega,?_⟩
    intro v hv
    apply (C.mem_support_rotate_iff a ha).mp
    exact R.support_dropUntil_subset_support bR (by simpa using hv)
  · have e : s(b,a)∈T.edges := Sym2.eq_swap ▸ right
    have one := tp.length_eq_one_of_mem_edges e
    exact ⟨L,lp,by rw [Walk.length_support]; omega,fun v hv =>
      (C.mem_support_rotate_iff a ha).mp (R.support_takeUntil_subset_support bR hv)⟩
theorem positions {x y r a b : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support)
    (edge : s(a,b)∈C.edges) {i j : Fin p.support.length} (before : i < j)
    (left : G.Adj p.support[i.val] a) (right : G.Adj p.support[j.val] b) :
    C.length≤ i.val ∧ i.val+1+C.length ≤ j.val ∧ j.val+1+C.length ≤ p.support.length := by
  obtain ⟨q,hq,len,sub⟩ := complementary C hc edge
  have dis : List.Disjoint q.support p.support := List.disjoint_left.mpr
    (fun v hv => off v (sub v hv))
  have rev : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have lo := prefix_of_detour p hp mx i q.reverse hq.reverse rev left.symm
  have mid := interval_of_detour p hp mx i j before q hq dis left right.symm
  have hi := suffix_of_detour p hp mx j q.reverse hq.reverse rev right
  rw [Walk.support_reverse,List.length_reverse,len] at lo hi
  rw [len] at mid
  exact ⟨lo,mid,hi⟩
end Graph189CycleEdgeMarks
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SixCycleSpanning
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
omit [DecidableEq V] in
theorem constant {z : V} (C : G.Walk z z) (hc : C.IsCycle) {I : Type*} (marks : V→I→Prop)
    (many : ∀ v∈C.support, v≠z → ∃ i, marks v i)
    (succ : ∀ a b, s(a,b)∈C.edges → ∀ i j, marks a i → marks b j → i=j) :
    ∃ t, ∀ v∈C.support, ∀ i, marks v i → i=t := by
  have three := hc.three_le_length
  have yes (i : ℕ) (nz : 0 < i) (hi : i < C.length) : ∃ t, marks (C.getVert i) t := by
    apply many _ (C.getVert_mem_support i)
    intro e
    rcases (hc.getVert_endpoint_iff (by omega)).mp e with h|h <;> omega
  have edge (i : ℕ) (hi : i < C.length) : s(C.getVert i,C.getVert (i+1))∈C.edges :=
    C.mk_mem_edges_iff_exists.mpr ⟨i,hi,rfl⟩
  obtain ⟨t,ht⟩ := yes 1 (by decide) (by omega)
  obtain ⟨s,hs⟩ := yes 2 (by decide) (by omega)
  have ts := succ _ _ (edge 1 (by omega)) t s ht hs
  have chain (j : ℕ) (inside : j+1 < C.length) :
      marks (C.getVert (j+1)) t ∧ ∀ i, marks (C.getVert (j+1)) i → i=t := by
    induction j with
    | zero =>
      exact ⟨ht,fun i hi => (succ _ _ (edge 1 (by omega)) i s hi hs).trans ts.symm⟩
    | succ j ih =>
      obtain ⟨prev,_⟩ := ih (by omega)
      obtain ⟨w,hw⟩ := yes (j+1+1) (by omega) inside
      have tw := succ _ _ (edge (j+1) (by omega)) t w prev hw
      exact ⟨tw.symm ▸ hw,fun i hi => (succ _ _ (edge (j+1) (by omega)) t i prev hi).symm⟩
  have root (i : I) (hi : marks z i) : i=t := by
    have origin : marks (C.getVert 0) i := by simpa using hi
    exact succ _ _ (edge 0 (by omega)) i t origin ht
  refine ⟨t,?_⟩
  intro v hv i hi
  classical
  let n := C.support.idxOf v
  have idn : C.getVert n=v := C.getVert_support_idxOf hv
  have hn : n < C.support.length := List.idxOf_lt_length_iff.mpr hv
  have plen := C.length_support
  by_cases h0 : n=0
  · rw [h0,Walk.getVert_zero] at idn
    exact root i (idn.symm ▸ hi)
  by_cases hL : n=C.length
  · rw [hL,Walk.getVert_length] at idn
    exact root i (idn.symm ▸ hi)
  have add : n-1+1=n := by omega
  have atn := (chain (n-1) (by omega)).2
  rw [add,idn] at atn
  exact atn i hi
theorem path_lower [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    {x y z : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (C : G.Walk z z) (hc : C.IsCycle)
    (part : ∀ v, v∈C.support ↔ v∉p.support) (size : C.support.toFinset.card=C.length)
    (high : ∀ v∈C.support, v≠z → C.length ≤ G.degree v) :
    3*C.length+2 ≤ p.support.length := by
  classical
  by_contra! short
  let W := C.support.toFinset
  let marks (v : V) (i : Fin p.support.length) := G.Adj p.support[i.val] v
  have off (v : V) (hv : v∈C.support) : v∉p.support := (part v).mp hv
  have apart (v : V) (hv : v∈W) : v∉p.support := off v (List.mem_toFinset.mp hv)
  have ys (v : V) (hv : v∈C.support) (nz : v≠z) : ∃ i, marks v i := by
    by_contra! none
    have inc : G.neighborFinset v⊆W.erase v := by
      intro u h
      have e := (G.mem_neighborFinset _ _).mp h
      apply mem_erase.mpr
      refine ⟨e.ne.symm,List.mem_toFinset.mpr ((part u).mpr ?_)⟩
      intro up
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp up
      exact none ⟨j,hj⟩ (by change G.Adj p.support[j] v; rw [eq]; exact e.symm)
    have q := card_le_card inc
    rw [G.card_neighborFinset_eq_degree,card_erase_of_mem (List.mem_toFinset.mpr hv),size] at q
    have dg := high v hv nz
    have pos := hc.three_le_length
    omega
  have same (u v : V) (e : s(u,v)∈C.edges) (i j : Fin p.support.length)
      (ui : marks u i) (vj : marks v j) : i=j := by
    rcases lt_trichotomy i j with ij|eq|ji
    · obtain ⟨l,m,r⟩ := Graph189CycleEdgeMarks.positions p hp mx C hc off e ij ui vj
      omega
    · exact eq
    · have rev : s(v,u)∈C.edges := Sym2.eq_swap ▸ e
      obtain ⟨l,m,r⟩ := Graph189CycleEdgeMarks.positions p hp mx C hc off rev ji vj ui
      omega
  obtain ⟨t,uniform⟩ := constant C hc marks ys same
  obtain ⟨width,paths,_⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  obtain ⟨_,q,hq,len,_⟩ := paths z (List.mem_toFinset.mpr C.start_mem_support)
  have n := mx q hq
  have l := q.length_support
  have l' := p.length_support
  have three := hc.three_le_length
  obtain ⟨A,inj,_⟩ := Graph189TwoExteriorLinks.arms p hp W apart 2 conn (by change 2 ≤ C.support.toFinset.card; omega) (by omega)
  have endMark (i : Fin 2) : (A i).mark=t := by
    have ext := (A i).off _ (A i).route.end_mem_support
    exact uniform _ ((part _).mpr ext) _ (A i).contact.symm
  exact (show (0 : Fin 2)≠1 by decide) (inj ((endMark 0).trans (endMark 1).symm))
theorem excluded [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    {x y r : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (C : G.Walk r r) (hc : C.IsCycle) (six : C.length=6)
    (off : ∀ v∈C.support,v∉p.support) (small : p.support.toFinsetᶜ.card≤6)
    (degree : G.secondSmallestDegree=6) (order : Fintype.card V≤25) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have inside : W⊆E := fun v hv => mem_compl.mpr (fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h))
  have lower := (Graph189TwoExteriorLinks.cycle_routes C hc).1
  change C.length ≤ W.card at lower
  change E.card≤6 at small
  have eq : W=E := eq_of_subset_of_card_le inside (by omega)
  have sz : W.card=6 := by
    have n := card_le_card inside
    omega
  obtain ⟨z,zW,higher⟩ : ∃ z∈W, ∀ v∈W, v≠z → 6 ≤ G.degree v := by
    by_cases all : ∀ v∈W, 6 ≤ G.degree v
    · exact ⟨r,List.mem_toFinset.mpr C.start_mem_support,fun v hv _ => all v hv⟩
    push Not at all
    obtain ⟨z,hz,lo⟩ := all
    refine ⟨z,hz,?_⟩
    intro v _ ne
    have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v z ne
    omega
  let R := C.rotate z (List.mem_toFinset.mp zW)
  have rc : R.IsCycle := hc.rotate _
  have rotate (v : V) : v∈R.support ↔ v∈W := by
    simpa only [W,List.mem_toFinset] using (C.mem_support_rotate_iff z (List.mem_toFinset.mp zW) (w:=v))
  have support : R.support.toFinset=W := by ext v; exact List.mem_toFinset.trans (rotate v)
  have rl : R.length=6 := (C.length_rotate z _).trans six
  have part (v : V) : v∈R.support ↔ v∉p.support := by
    rw [rotate,eq]
    simp [E]
  have forced := path_lower p hp mx conn R rc part (by rw [support,rl,sz])
    (fun v hv ne => by rw [rl]; exact higher v ((rotate v).mp hv) ne)
  have n := card_outside_add_path p hp W (fun v hv => off v (List.mem_toFinset.mp hv))
  omega
end Graph189SixCycleSpanning
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SixCycleExtra
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem cycle_card {r : V} (C : G.Walk r r) (hc : C.IsCycle) : C.support.toFinset.card=C.length := by
  have endmem : r∈C.support.tail := by
    rw [←C.support_tail_of_not_nil hc.not_nil]
    exact C.tail.end_mem_support
  have same : C.support.toFinset=C.support.tail.toFinset := by
    ext v
    simp only [List.mem_toFinset]
    constructor
    · intro h
      rw [←C.cons_tail_support] at h
      exact (List.mem_cons.mp h).elim (fun e => e ▸ endmem) id
    · exact List.mem_of_mem_tail
  rw [same,List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,C.length_support]
  omega
theorem insert_on_edge {r a b w : V} (C : G.Walk r r) (hc : C.IsCycle) (edge : s(a,b)∈C.edges)
    (outside : w∉C.support) (wa : G.Adj w a) (wb : G.Adj w b) :
    ∃ T : G.Walk w w, T.IsCycle ∧ T.length=C.length+1 ∧ ∀ v∈T.support, v=w ∨ v∈C.support := by
  obtain ⟨q,hq,len,sub⟩ := Graph189CycleEdgeMarks.complementary C hc edge
  let T := Walk.cons wa (q.concat wb.symm)
  have notOn : w∉q.support := fun h => outside (sub _ h)
  have Q := hq.concat notOn wb.symm
  have csize := hc.three_le_length
  have qlen := q.length_support
  have lengthT : T.length=C.length+1 := by simp [T]; omega
  refine ⟨T,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩,lengthT,?_⟩
  · rw [show T=Walk.cons wa (q.concat wb.symm) from rfl, Walk.tail_cons]
    exact (Walk.isPath_copy _ _ _).mpr Q
  · intro v hv
    simp only [T,Walk.support_cons,Walk.support_concat,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
    exact hv.elim Or.inl (fun h => h.elim (fun hq => Or.inr (sub _ hq)) Or.inl)
variable [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
theorem seven {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (C : G.Walk r r) (hc : C.IsCycle) (six : C.length=6)
    (off : ∀ v∈C.support,v∉p.support) (size : p.support.toFinsetᶜ.card=7)
    (high : ∀ v, 6 ≤ G.degree v) (order : Fintype.card V≤25)
    (has : ∀ w, w∉p.support → ∃ v, v∉p.support ∧ G.Adj w v) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have inside : W⊆E := fun v hv => mem_compl.mpr fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have wc : W.card=6 := (cycle_card C hc).trans six
  change E.card=7 at size
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(E\W).card by rw [card_sdiff_of_subset inside,size,wc]; decide)
  obtain ⟨wE,wW⟩ := mem_sdiff.mp hw
  have outsideW : w∉C.support := fun h => wW (List.mem_toFinset.mpr h)
  have wp : w∉p.support := fun h => (mem_compl.mp wE) (List.mem_toFinset.mpr h)
  have covers : insert w W=E := eq_of_subset_of_card_le (insert_subset wE inside)
    (by rw [card_insert_of_notMem wW,size,wc])
  obtain ⟨u,uo,wu⟩ := has w wp
  have uE : u∈E := mem_compl.mpr fun h => uo (List.mem_toFinset.mp h)
  have uW : u∈C.support := by
    rw [←covers,mem_insert] at uE
    exact List.mem_toFinset.mp (uE.resolve_left wu.ne.symm)
  let R := C.rotate u uW
  have rc : R.IsCycle := hc.rotate _
  have rl : R.length=6 := (C.length_rotate u _).trans six
  have inR (v : V) : v∈R.support ↔ v∈C.support := C.mem_support_rotate_iff u _
  have es : s(u,R.snd)∈R.edges := R.mk_start_snd_mem_edges rc.not_nil
  have ep : s(u,R.penultimate)∈R.edges := Sym2.eq_swap ▸ R.mk_penultimate_end_mem_edges rc.not_nil
  have absent {v : V} (uv : s(u,v)∈R.edges) : ¬G.Adj w v := by
    intro wv
    obtain ⟨T,hT,len,vertices⟩ := insert_on_edge R rc uv (fun h => outsideW ((inR _).mp h)) wu wv
    have lower := Graph189TwoExteriorLinks.order_of_cycle p hp mx conn T hT (by
      intro z hz
      rcases vertices z hz with rfl|h
      · exact wp
      · exact off z ((inR _).mp h))
    omega
  have noS := absent es
  have noT := absent ep
  have sW := List.mem_toFinset.mpr ((inR _).mp (R.snd_mem_support_of_mem_edges es))
  have tW := List.mem_toFinset.mpr ((inR _).mp (R.snd_mem_support_of_mem_edges ep))
  have sE := inside sW
  have tE := inside tW
  have sw : R.snd≠w := fun e => wW (e ▸ sW)
  have tw : R.penultimate≠w := fun e => wW (e ▸ tW)
  have st := rc.snd_ne_penultimate
  have nbor {v u : V} (h : u∈G.neighborFinset v\p.support.toFinset) : u∈E :=
    mem_compl.mpr (mem_sdiff.mp h).2
  have wx : G.neighborFinset w\p.support.toFinset ⊆ ((E.erase w).erase R.snd).erase R.penultimate := by
    intro x hx
    have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1
    exact mem_erase.mpr ⟨fun eq => noT (eq ▸ e),mem_erase.mpr ⟨fun eq => noS (eq ▸ e),
      mem_erase.mpr ⟨e.ne.symm,nbor hx⟩⟩⟩
  have sx : G.neighborFinset R.snd\p.support.toFinset ⊆ (E.erase w).erase R.snd := by
    intro x hx
    have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1
    exact mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨fun eq => noS (eq ▸ e).symm,nbor hx⟩⟩
  have wbound := card_le_card wx
  have sbound := card_le_card sx
  rw [card_erase_of_mem (mem_erase.mpr ⟨st.symm,mem_erase.mpr ⟨tw,tE⟩⟩),
    card_erase_of_mem (mem_erase.mpr ⟨sw,sE⟩),card_erase_of_mem wE,size] at wbound
  rw [card_erase_of_mem (mem_erase.mpr ⟨sw,sE⟩),card_erase_of_mem wE,size] at sbound
  have marks (v : V) : (G.neighborFinset v\p.support.toFinset).card+(contactPositions p v).card=G.degree v := by
    rw [contact_card_neighbors p hp,←G.card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_inter _ _
  have swide := marks R.snd
  have wwide := marks w
  have ds := high R.snd
  have dw := high w
  obtain ⟨j,jm⟩ := card_pos.mp (show 0<(contactPositions p R.snd).card by omega)
  obtain ⟨i,im,diff⟩ := exists_mem_ne (show 1<(contactPositions p w).card by omega) j
  obtain ⟨li,ci⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨lj,cj⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,li⟩
  let K : Fin p.support.length := ⟨j,lj⟩
  have l : G.Adj p.support[I.val] w := by simpa only [I,get_at] using ci
  have r : G.Adj p.support[K.val] R.snd := by simpa only [K,get_at] using cj
  obtain ⟨q,hq,len,sub⟩ := Graph189CycleEdgeMarks.complementary R rc es
  let T := Walk.cons wu q
  have tp : T.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hq,fun h => outsideW ((inR _).mp (sub _ h))⟩
  have dis : List.Disjoint T.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact wp
    · exact off v ((inR _).mp (sub v h))
  have rev : List.Disjoint T.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have large : T.support.length=7 := by simp only [T,Walk.support_cons,List.length_cons,len,rl]
  have long {u v : V} (q : G.Walk u v) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
      (n : q.support.length=7) {f g : Fin p.support.length} (prior : f < g)
      (start : G.Adj p.support[f.val] u) (finish : G.Adj p.support[g.val] v) : 23 ≤ p.support.length := by
    have backwards : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using dis
    have left := prefix_of_detour p hp mx f q.reverse hq.reverse backwards start.symm
    have mid := interval_of_detour p hp mx f g prior q hq dis start finish.symm
    have right := suffix_of_detour p hp mx g q.reverse hq.reverse backwards finish
    rw [Walk.support_reverse,List.length_reverse,n] at left right
    rw [n] at mid
    omega
  have ij : I≠K := fun eq => diff (congrArg Fin.val eq)
  have lower : 23 ≤ p.support.length := by
    rcases lt_or_gt_of_ne ij with ik|ki
    · exact long T tp dis large ik l r
    · exact long T.reverse tp.reverse rev (by simpa using large) ki r l
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  omega
theorem five_bound (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support) : C.length≤5 := by
  classical
  have point (v : V) : G.distEven v≤6+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hcG z 6 point
  rw [sz,degree] at quad
  have order : Fintype.card V≤25 := by omega
  have pbound := Graph189TwoExteriorLinks.path_of_cycle p hp mx conn C hc off
  have nbound := Graph189TwoExteriorLinks.order_of_cycle p hp mx conn C hc off
  by_contra! more
  have six : C.length=6 := by omega
  let E := p.support.toFinsetᶜ
  by_cases small : E.card≤6
  · exact Graph189SixCycleSpanning.excluded p hp mx conn C hc six off small degree order
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have szE : E.card=7 := by omega
  have high (v : V) : 6 ≤ G.degree v := by
    have q := Graph189QuadraticOrder.rooted hcG v 6 point
    omega
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let D := univ.filter (fun w => G.dist v w=2)
    have inc : insert v D⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [D])] at bound
    change D.card+1 ≤ G.distEven v at bound
    exact Nat.le_of_succ_le_succ (bound.trans (point v))
  apply seven p hp mx conn C hc six off szE high order
  intro w wh
  obtain ⟨v,hv,edge,_⟩ := (high_exterior_half p hp mx wh (quota w) (high w)
    (fun u => by have := high u; omega) (fun u _ lo _ => False.elim (Nat.not_lt_of_ge (high u) lo))).1
  exact ⟨v,hv,edge⟩
end Graph189SixCycleExtra
end

section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FiveCycleRing
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem independent : ∀ S : Finset (Fin 5), (∀ i∈S, i+1∉S) →
    S.card≤2 ∧ ∃ i : Fin 5, i∉S ∧ i+1∉S := by decide
omit [DecidableEq V] in
def seq {r : V} (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) : Fin 5↪V where
  toFun := fun i => C.getVert i.val
  inj' := by
    intro i j eq
    apply Fin.ext
    exact hc.getVert_injOn' (by change i.val ≤ C.length-1; omega)
      (by change j.val ≤ C.length-1; omega) eq
omit [DecidableEq V] in
theorem edge {r : V} (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (i : Fin 5) :
    s(seq C hc five i, seq C hc five (i+1))∈C.edges := by
  apply C.mk_mem_edges_iff_exists.mpr
  refine ⟨i.val,by omega,?_⟩
  have mod : (i+1).val=(i.val+1) % 5 := rfl
  change s(C.getVert i.val,C.getVert (i.val+1))=s(C.getVert i.val,C.getVert (i+1).val)
  rw [mod]
  by_cases h : i.val+1<5
  · rw [Nat.mod_eq_of_lt h]
  · have eq : i.val+1=5 := by omega
    have last : C.getVert 5=r := five ▸ C.getVert_length
    rw [eq,Nat.mod_self,Walk.getVert_zero,last]
theorem covers {r : V} (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) :
    (univ : Finset (Fin 5)).map (seq C hc five)=C.support.toFinset := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact List.mem_toFinset.mpr (C.getVert_mem_support i.val)
  · rw [card_map,card_univ,Fintype.card_fin,Graph189SixCycleExtra.cycle_card C hc,five]
variable [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
theorem outside_neighbors (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    {w : V} (wp : w∉p.support) (wc : w∉C.support) :
    (G.neighborFinset w∩C.support.toFinset).card≤2 ∧
    ∃ u v, s(u,v)∈C.edges ∧ ¬G.Adj w u ∧ ¬G.Adj w v := by
  classical
  let f := seq C hc five
  let S := (univ : Finset (Fin 5)).filter (fun i => G.Adj w (f i))
  have safe (i : Fin 5) (hi : i∈S) : i+1∉S := by
    intro hj
    obtain ⟨T,hT,sz,inc⟩ := Graph189SixCycleExtra.insert_on_edge C hc (edge C hc five i) wc
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have lim := Graph189SixCycleExtra.five_bound hcG cap degree conn p hp mx T hT (by
      intro v hv
      rcases inc _ hv with rfl|h
      · exact wp
      · exact off _ h)
    omega
  obtain ⟨two,i,lo,hi⟩ := independent S safe
  have inside : G.neighborFinset w∩C.support.toFinset⊆S.map f := by
    intro v hv
    obtain ⟨dv,vc⟩ := mem_inter.mp hv
    rw [←covers C hc five] at vc
    obtain ⟨j,_,rfl⟩ := mem_map.mp vc
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp dv⟩,rfl⟩
  have bound := card_le_card inside
  rw [card_map] at bound
  exact ⟨bound.trans two,f i,f (i+1),edge C hc five i,
    fun h => lo (mem_filter.mpr ⟨mem_univ _,h⟩),fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
end Graph189FiveCycleRing
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleContacts
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
omit [DecidableRel G.Adj] in
theorem triple {r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (M : Finset (Fin p.support.length)) (sz : M.card=3) (f : M↪C.support.toFinset)
    (contact : ∀ i : M, G.Adj p.support[i.val.val] (f i).val) : 26 ≤ Fintype.card V := by
  classical
  let W := C.support.toFinset
  obtain ⟨_,start,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  let A := M.orderEmbOfFin sz
  let mark (i : Fin 3) : M := ⟨A i,M.orderEmbOfFin_mem sz i⟩
  let v (i : Fin 3) := (f (mark i)).val
  have has (i : Fin 3) : v i∈W := (f (mark i)).property
  have away {u v : V} {q : G.Walk u v} (stays : ∀ x∈q.support,x∈W) : List.Disjoint q.support p.support :=
    List.disjoint_left.mpr fun x hx => off x (List.mem_toFinset.mp (stays x hx))
  have tail (i : Fin 3) : ∃ z, ExteriorRoute p (v i) z (4+1) := by
    obtain ⟨w,q,hq,len,inc⟩ := start (v i) (has i)
    exact ⟨w,q,hq,away inc,by omega⟩
  have mid (i : Fin 2) : ExteriorRoute p (v i.castSucc) (v i.succ) 4 := by
    have ne : v i.castSucc≠v i.succ := by
      intro eq
      exact i.castSucc_lt_succ.ne (A.injective (congrArg Subtype.val (f.injective (Subtype.ext eq))))
    obtain ⟨q,hq,len,inc⟩ := join _ (has _) _ (has _) ne
    exact ⟨q,hq,away inc,by omega⟩
  obtain ⟨w,q,hq,dis,len⟩ := tail 0
  have pre : ∃ z, ExteriorRoute p z (v 0) (4+1) :=
    ⟨w,q.reverse,hq.reverse,by simpa [Walk.support_reverse] using dis,by simpa using len⟩
  have upper := exterior_order_with_tails p hp mx W (fun z hz => off z (List.mem_toFinset.mp hz))
    (j:=2) (N:=4) (A:=1) A v (fun i => contact (mark i)) mid pre (tail _)
  have size : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
  omega
omit [Fintype V] [DecidableEq V] in
theorem pair (p : G.Walk a b) (W D : Finset V) (sub : D⊆W) (many : 3 ≤ D.card)
    (rows : ∀ v∈D, 2≤((univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)).card)
    (bound : ∀ M : Finset (Fin p.support.length), M.card=3 → ∀ f : M↪W,
      (∀ i : M, G.Adj p.support[i.val.val] (f i).val) → False) :
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      (∀ v∈D, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M) ∧
      ∀ v∈W, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v → i∈M := by
  classical
  let N (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  let M := D.biUnion N
  have inc {v : V} (vd : v∈D) : N v⊆M := fun i hi => mem_biUnion.mpr ⟨v,vd,hi⟩
  have max : M.card≤2 := by
    by_contra! more
    obtain ⟨T,hT,f,edge⟩ := Graph189ExteriorAttachment.extra_port p D 2 (by omega) rows more
    let incl : D↪W := ⟨fun u => ⟨u.val,sub u.property⟩,fun _ _ e => Subtype.ext (congrArg (fun t : W => t.val) e)⟩
    exact bound T hT (f.trans incl) edge
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have same (z : V) (zd : z∈D) : N z=M := eq_of_subset_of_card_le (inc zd) (max.trans (rows z zd))
  have two : M.card=2 := le_antisymm max ((rows u hu).trans (card_le_card (inc hu)))
  have covers (z : V) (zd : z∈D) (i : Fin p.support.length) : G.Adj p.support[i.val] z ↔ i∈M := by
    rw [←same z zd]
    simp [N]
  refine ⟨M,two,covers,?_⟩
  intro z zw i iz
  by_contra out
  have zd : z∉D := fun h => out ((covers z h i).mp iz)
  obtain ⟨j,jM,k,kM,jk⟩ := one_lt_card.mp (show 1 < M.card by omega)
  have pair : M={j,k} := by
    symm
    apply eq_of_subset_of_card_le (by simpa [insert_subset_iff] using And.intro jM kM)
    rw [two,card_pair jk]
  let T := insert i M
  have count : T.card=3 := by rw [show T=insert i M by rfl,card_insert_of_notMem out,two]
  let port (h : T) : W := if h.val=i then ⟨z,zw⟩ else if h.val=j then ⟨u,sub hu⟩ else ⟨v,sub hv⟩
  have casesT (h : T) : h.val=i ∨ h.val=j ∨ h.val=k := by
    have mem := h.property
    change h.val∈insert i M at mem
    simpa only [pair,mem_insert,mem_singleton] using mem
  have ij : i≠j := fun e => out (e ▸ jM)
  have ik : i≠k := fun e => out (e ▸ kM)
  have zu : z≠u := fun e => zd (e ▸ hu)
  have zv : z≠v := fun e => zd (e ▸ hv)
  have inject : Function.Injective port := by
    intro h g eq
    apply Subtype.ext
    have values := congrArg Subtype.val eq
    rcases casesT h with hi|hi|hi <;> rcases casesT g with gi|gi|gi <;>
      simp only [port,hi,gi,if_neg ij.symm,if_neg ik.symm,if_neg jk.symm,Subtype.coe_mk] at values ⊢ <;>
      first | rfl | exact (zu values).elim | exact (zu.symm values).elim | exact (zv values).elim |
        exact (zv.symm values).elim | exact (uv values).elim | exact (uv.symm values).elim
  apply bound T count ⟨port,inject⟩
  intro h
  rcases casesT h with hi|hj|hk
  · simpa [port,hi] using iz
  · simpa [port,hj,ij.symm] using (covers u hu j).mpr jM
  · simpa [port,hk,ik.symm,jk.symm] using (covers v hv k).mpr kM
end Graph189FiveCycleContacts
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveExteriorData
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V}
theorem window (p : G.Walk a b) (E : Finset V)
    (boundary : ∀ u∈E, ∀ v, G.Adj u v → v∉E → v∈p.support) (hc : G.Connected) (six : G.secondSmallestDegree=6)
    (cap : ∀ v, G.distEven v≤7) (five : E.card=5)
    (limit : ∀ M : Finset (Fin p.support.length), M.card=3 → ∀ f : M↪E,
      (∀ i : M, G.Adj p.support[i.val.val] (f i).val) → False) :
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      (∀ v∈E, 6 ≤ G.degree v → ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M) ∧
      (∀ v∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v → i∈M) ∧
      G.IsClique (E : Set V) ∧ Fintype.card V≤23 := by
  classical
  let D := E.filter (fun v => 6 ≤ G.degree v)
  have sub : D⊆E := filter_subset _ _
  change E.card=5 at five
  have one : (E\D).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    rcases h with h|h
    · exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,by omega⟩)
    · exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,by omega⟩)
  have many : 3 ≤ D.card := by have n := card_sdiff_add_card_eq_card sub; omega
  let row (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  have supported (v : V) (vd : v∈D) :
      insert v (G.neighborFinset v)⊆E∪(row v).image (fun i => p.support[i.val]) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|eu
    · exact mem_union_left _ (sub vd)
    by_cases ue : u∈E
    · exact mem_union_left _ ue
    have on : u∈p.support := boundary v (sub vd) u ((G.mem_neighborFinset _ _).mp eu) ue
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp on
    exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,by
      change G.Adj p.support[i] v
      rw [value]
      exact ((G.mem_neighborFinset _ _).mp eu).symm⟩,value⟩)
  have rows (v : V) (vd : v∈D) : 2≤(row v).card := by
    have h := (card_le_card (supported v vd)).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,five] at h
    have bound : ((row v).image (fun i => p.support[i.val])).card≤(row v).card := card_image_le
    have hi := (mem_filter.mp vd).2
    omega
  obtain ⟨M,two,full,all⟩ := Graph189FiveCycleContacts.pair p E D sub many rows limit
  let P := M.image (fun i => p.support[i.val])
  have small : P.card≤2 := card_image_le.trans two.le
  have marked {u v : V} (ue : u∈E) (touch : G.Adj u v) (vp : v∈p.support) : v∈P := by
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp vp
    exact mem_image.mpr ⟨⟨i,hi⟩,all u ue ⟨i,hi⟩ (by change G.Adj p.support[i] u; rw [value]; exact touch.symm),value⟩
  have exactN {u : V} (ud : u∈D) : G.neighborFinset u=E.erase u∪P := by
    have inc : G.neighborFinset u⊆E.erase u∪P := by
      intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      by_cases ve : v∈E
      · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,ve⟩)
      exact mem_union_right _ (marked (sub ud) e (boundary u (sub ud) v e ve))
    apply eq_of_subset_of_card_le inc
    have h := card_union_le (E.erase u) P
    rw [card_erase_of_mem (sub ud),five] at h
    rw [G.card_neighborFinset_eq_degree]
    have high := (mem_filter.mp ud).2
    omega
  have sees {u v : V} (ud : u∈D) (ve : v∈E) (uv : u≠v) : G.Adj u v := by
    apply (G.mem_neighborFinset _ _).mp
    rw [exactN ud]
    exact mem_union_left _ (mem_erase.mpr ⟨uv.symm,ve⟩)
  have clique : G.IsClique (E : Set V) := by
    intro u ue v ve ne
    by_cases ud : u∈D
    · exact sees ud ve ne
    by_cases vd : v∈D
    · exact (sees vd ue ne.symm).symm
    exact False.elim (ne (card_le_one.mp one u (mem_sdiff.mpr ⟨ue,ud⟩) v (mem_sdiff.mpr ⟨ve,vd⟩)))
  obtain ⟨x,xd⟩ := card_pos.mp (show 0 < D.card by omega)
  have arms (v : V) (vp : v∈P) : G.Adj x v := by
    apply (G.mem_neighborFinset _ _).mp
    rw [exactN xd]
    exact mem_union_right _ vp
  have cover (v : V) (layer : v∈Graph189LayerCover.layer G x 2) : ∃ u∈P,G.Adj u v := by
    have d := Graph189LayerCover.in_layer.mp layer
    have ed : G.edist x v=2 := by rw [←(hc x v).coe_dist_eq_edist,d]; rfl
    obtain ⟨different,missing,u,adj⟩ := edist_eq_two_iff.mp ed
    obtain ⟨xu,vu⟩ := G.mem_commonNeighbors.mp adj
    have pos := (G.mem_neighborFinset _ _).mpr xu
    rw [exactN xd] at pos
    rcases mem_union.mp pos with ue|up
    · have ve : v∉E := fun h => missing (sees xd h different)
      have vp : v∈p.support := boundary u (mem_erase.mp ue).2 v vu.symm ve
      obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp vp
      have im := all u (mem_erase.mp ue).2 ⟨i,hi⟩ (by change G.Adj p.support[i] u; rw [value]; exact vu)
      exact False.elim (missing (arms v (mem_image.mpr ⟨⟨i,hi⟩,im,value⟩)))
    · exact ⟨u,up,vu.symm⟩
  have dx : G.degree x≤6 := by
    rw [←G.card_neighborFinset_eq_degree,exactN xd]
    have h := card_union_le (E.erase x) P
    rw [card_erase_of_mem (sub xd),five] at h
    omega
  obtain ⟨n,smallN,_,bd⟩ := Graph189LayerCover.order_of_cover G hc x 6 cap P arms cover
  have result : Fintype.card V≤23 := by
    have cases : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases cases with rfl|rfl|rfl <;> omega
  exact ⟨M,two,fun v ve high => full v (mem_filter.mpr ⟨ve,high⟩),all,clique,result⟩
theorem data (p : G.Walk a b) (hc : G.Connected) (six : G.secondSmallestDegree=6)
    (cap : ∀ v, G.distEven v≤7) (five : p.support.toFinsetᶜ.card=5)
    (limit : ∀ M : Finset (Fin p.support.length), M.card=3 → ∀ f : M↪(p.support.toFinsetᶜ : Finset V),
      (∀ i : M, G.Adj p.support[i.val.val] (f i).val) → False) :
    let E := p.support.toFinsetᶜ
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      (∀ v∈E, 6 ≤ G.degree v → ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M) ∧
      (∀ v∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v → i∈M) ∧
      G.IsClique (E : Set V) ∧ Fintype.card V≤23 := by
  exact window p p.support.toFinsetᶜ (fun _ _ _ _ outside => by simpa using outside) hc six cap five limit
end Graph189FiveExteriorData
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleExchange
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b x y : V}
theorem impossible (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (q : G.Walk x y) (hq : q.IsPath) (outside : List.Disjoint q.support p.support)
    (length : q.support.length=5) (room : p.support.length≤18)
    (M : Finset (Fin p.support.length)) (two : M.card=2)
    (first : ∀ i : Fin p.support.length, G.Adj p.support[i.val] x ↔ i∈M)
    (last : ∀ i∈M, G.Adj p.support[i.val] y)
    (common : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val]∈r.support →
      q.support⊆r.support → r.length=p.length →
      ∀ c∈r.support, ∀ u∉r.support, ∀ w∉r.support, G.Adj c u → G.Adj c w)
    (cap : G.distEven x≤7) : False := by
  classical
  let A := M.orderEmbOfFin two
  let I := A 0
  let J := A 1
  have im : I∈M := M.orderEmbOfFin_mem two 0
  have jm : J∈M := M.orderEmbOfFin_mem two 1
  have lt : I < J := A.strictMono (show (0:Fin 2)<1 by decide)
  have pair : M={I,J} := by
    symm
    apply eq_of_subset_of_card_le (by simpa [insert_subset_iff] using And.intro im jm)
    rw [two,card_pair lt.ne]
  have backwards : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using outside
  have left := prefix_of_detour p hp mx I q.reverse hq.reverse backwards ((first I).mpr im).symm
  have middle := interval_of_detour p hp mx I J lt q hq outside ((first I).mpr im) (last J jm).symm
  have right := suffix_of_detour p hp mx J q.reverse hq.reverse backwards (last J jm)
  rw [Walk.support_reverse,List.length_reverse,length] at left right
  rw [length] at middle
  have choose : (I.val=5 ∧ I.val ≤ t.val) ∨
      (J.val=I.val+6 ∧ (t.val ≤ I.val ∨ J.val ≤ t.val)) ∨
      (p.support.length=J.val+6 ∧ t.val ≤ J.val) := by omega
  have gap : ∃ lo hi, lo < hi ∧ hi ≤ p.support.length ∧ hi-lo=5 ∧ (t.val < lo ∨ hi ≤ t.val) ∧
      (lo=0 ∨ ∃ i∈M,i.val+1=lo) ∧ (hi=p.support.length ∨ ∃ i∈M,i.val=hi) ∧
      (0 < lo ∨ hi < p.support.length) ∧ ∀ j∈Ico lo hi, j≠I.val ∧ j≠J.val := by
    rcases choose with ⟨e,keep⟩|⟨e,keep⟩|⟨e,keep⟩
    · refine ⟨0,I.val,by omega,I.isLt.le,by omega,Or.inr keep,Or.inl rfl,Or.inr ⟨I,im,rfl⟩,Or.inr I.isLt,?_⟩
      intro j hj
      have := mem_Ico.mp hj
      omega
    · refine ⟨I.val+1,J.val,by omega,J.isLt.le,by omega,by omega,Or.inr ⟨I,im,rfl⟩,
        Or.inr ⟨J,jm,rfl⟩,Or.inl (by omega),?_⟩
      intro j hj
      have := mem_Ico.mp hj
      omega
    · refine ⟨J.val+1,p.support.length,by omega,le_rfl,by omega,Or.inl (by omega),
        Or.inr ⟨J,jm,rfl⟩,Or.inl rfl,Or.inl (by omega),?_⟩
      intro j hj
      have := mem_Ico.mp hj
      omega
  obtain ⟨lo,hi,ne,top,sz,safe,lb,ub,one,empty⟩ := gap
  have witnesses := interval_exchange_witnesses_with_route p hp t M q hq outside
    (fun i h => ⟨(first i).mpr h,last i h⟩) common ne top (sz.trans length.symm) safe lb ub one
  have marks : contactPositions p x={I.val,J.val} := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,edge⟩ := (mem_contactPositions _ _ _).mp h
      have m := (first ⟨n,hn⟩).mp (by simpa only [get_at] using edge)
      simpa only [pair,mem_insert,mem_singleton,Fin.ext_iff] using m
    · intro h
      rcases mem_insert.mp h with e|e
      · subst n
        exact (mem_contactPositions _ _ _).mpr ⟨I.isLt,by simpa only [get_at] using (first I).mpr im⟩
      · obtain rfl := mem_singleton.mp e
        exact (mem_contactPositions _ _ _).mpr ⟨J.isLt,by simpa only [get_at] using (first J).mpr jm⟩
  exact Graph189FourTerminalGap.impossible_of_length p hp
    (List.disjoint_left.mp outside q.start_mem_support) (i:=I.val) (j:=J.val) (lo:=lo) (hi:=hi) (m:=5)
    (by omega) (by omega) (by omega)
    marks top (by rw [←sz,Nat.add_sub_of_le ne.le]) empty witnesses cap
end Graph189FiveCycleExchange
end

section
open Finset SimpleGraph Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189FiveCycleSpanning
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected) (degree : G.secondSmallestDegree=6)
    (cap : ∀ v, G.distEven v≤7) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=5) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have we : W=E := eq_of_subset_of_card_le (fun v hv => mem_compl.mpr fun h =>
    off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)) (by
      have n : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
      change E.card=5 at size
      omega)
  have order : Fintype.card V≤25 := by
    obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
    have quad := Graph189QuadraticOrder.rooted hcG z 6 cap
    rw [sz,degree] at quad
    omega
  have limit (M : Finset (Fin p.support.length)) (three : M.card=3) (f : M↪E)
      (contact : ∀ i : M, G.Adj p.support[i.val.val] (f i).val) : False := by
    let incl : E↪W := ⟨fun u => ⟨u.val,we.symm ▸ u.property⟩,fun _ _ e => Subtype.ext (congrArg (fun t : W => t.val) e)⟩
    have lower := Graph189FiveCycleContacts.triple p hp mx C hc five off M three (f.trans incl) contact
    omega
  obtain ⟨M,two,full,_,clique,short⟩ := Graph189FiveExteriorData.data p hcG degree cap size limit
  obtain ⟨z,high⟩ : ∃ z, ∀ u, u≠z → 6 ≤ G.degree u := by
    by_cases high : ∀ u, 6 ≤ G.degree u
    · exact ⟨a,fun u _ => high u⟩
    push Not at high
    obtain ⟨z,lo⟩ := high
    exact ⟨z,fun u ne => by
      have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u z ne
      omega⟩
  have many : 2≤(E.erase z).card := by
    change E.card=5 at size
    by_cases inE : z∈E
    · rw [card_erase_of_mem inE,size]; decide
    · rw [erase_eq_of_notMem inE,size]; decide
  obtain ⟨x,xx,y,yy,xy⟩ := one_lt_card.mp (show 1<(E.erase z).card by omega)
  obtain ⟨xz,xe⟩ := mem_erase.mp xx
  obtain ⟨yz,ye⟩ := mem_erase.mp yy
  let X : E := ⟨x,xe⟩
  let Y : E := ⟨y,ye⟩
  let H := G.induce (E : Set V)
  have all : H=⊤ := by
    ext u v
    constructor
    · exact fun h => h.ne
    · exact fun h => clique u.property v.property (fun eq => h (Subtype.ext eq))
  obtain ⟨s,hs⟩ : ∃ s : H.Walk X Y, s.IsHamiltonian := by
    rw [all]
    exact Graph189TerminalLeafClosure.complete_prescribed _ _ (fun e => xy (congrArg Subtype.val e))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := s.map inc
  have qp : q.IsPath := hs.isPath.map Subtype.val_injective
  have qlen : q.support.length=5 := by
    change (s.map inc).support.length=5
    rw [Walk.support_map,List.length_map,hs.length_support]
    change Fintype.card E=5
    rw [Fintype.card_coe]; exact size
  have onQ {v : V} (ve : v∈E) : v∈q.support := by
    change v∈(s.map inc).support
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨v,ve⟩,hs.mem_support ⟨v,ve⟩,rfl⟩
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    change v∈(s.map inc).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact fun hit => (mem_compl.mp u.property) (List.mem_toFinset.mpr hit)
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  let t : Fin p.support.length := if on : z∈p.support then
    ⟨p.support.idxOf z,List.idxOf_lt_length_iff.mpr on⟩ else ⟨0,by have := p.length_support; omega⟩
  have keep {L : List V} (old : p.support[t.val]∈L) (new : q.support⊆L) : z∈L := by
    by_cases on : z∈p.support
    · simpa [t,on,List.getElem_idxOf] using old
    · exact new (onQ (mem_compl.mpr (fun h => on (List.mem_toFinset.mp h))))
  apply Graph189FiveCycleExchange.impossible p hp t mx q qp dis qlen (by change E.card=5 at size; omega)
    M two (full x xe (high x xz)) (fun i mi => (full y ye (high y yz) i).mpr mi) _ (cap x)
  intro a' b' s' path old new eq c seen u un w wn cu
  have sz := s'.length_support
  have pp := p.length_support
  let F := s'.support.toFinsetᶜ
  have pop' := card_add_card_compl s'.support.toFinset
  rw [List.toFinset_card_of_nodup path.support_nodup] at pop'
  change s'.support.length+F.card=Fintype.card V at pop'
  change E.card=5 at size
  have sf : F.card=5 := by omega
  have max' : ∀ {u v}, ∀ t : G.Walk u v, t.IsPath → t.length ≤ s'.length := fun t ht => eq ▸ mx t ht
  have away (v : V) (vf : v∈F) : v∉s'.support := fun h => (mem_compl.mp vf) (List.mem_toFinset.mpr h)
  have large (v : V) (vf : v∈F) : 6 ≤ G.degree v := high v (fun e => away _ vf (e ▸ keep old new))
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let D := univ.filter (fun w => G.dist v w=2)
    have inc : insert v D⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [D])] at bound
    change D.card+1 ≤ G.distEven v at bound
    exact Nat.le_of_succ_le_succ (bound.trans (cap v))
  let J := G.induce (F : Set V)
  have dense (v : F) : Fintype.card F+1≤2*J.degree v := by
    have half := (high_exterior_half s' path max' (away v.val v.property) (quota v.val) (large _ v.property)
      minimum (fun a b la lb => by
        by_contra ne
        have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
        omega)).2
    have int : J.degree v=(G.neighborFinset v.val\s'.support.toFinset).card := by
      rw [degree_induce_filter]
      congr 1
      ext w
      simp [F]
    rw [Fintype.card_coe,sf,int]
    have := large _ v.property
    omega
  have bounds (N : Finset (Fin s'.support.length)) (three : N.card=3) (f : N↪F)
      (edges : ∀ i : N, G.Adj s'.support[i.val.val] (f i).val) : False := by
    have n := exterior_hamilton_connected_matching s' path max' F (by omega) away
      (fun i j ne => by
        apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=J) le_top _
          (Graph189TerminalLeafClosure.complete_prescribed i j ne)
        intro u v _ _
        have h := dense u
        have h' := dense v
        change Fintype.card F+1 ≤ J.degree u+J.degree v
        omega) N
      (card_pos.mp (by omega)) f edges
    rw [three,sf] at n
    omega
  obtain ⟨M',_,full',_⟩ := Graph189FiveExteriorData.data s' hcG degree cap sf bounds
  obtain ⟨i,hi,val⟩ := List.mem_iff_getElem.mp seen
  let I : Fin s'.support.length := ⟨i,hi⟩
  have eu : u∈F := mem_compl.mpr (fun h => un (List.mem_toFinset.mp h))
  have ew : w∈F := mem_compl.mpr (fun h => wn (List.mem_toFinset.mp h))
  have im := (full' u eu (large u eu) I).mp (by change G.Adj s'.support[i] u; rwa [val])
  have want := (full' w ew (large w ew) I).mpr im
  simpa only [I,val] using want
end Graph189FiveCycleSpanning
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleSixData
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b r : V}
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem two_marks (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support)
    {u v : V} (uv : s(u,v)∈C.edges) {i j : ℕ}
    (im : i∈contactPositions p u) (jm : j∈contactPositions p v) (ne : i≠j) :
    (C.length≤ i ∧ i+1+C.length ≤ j ∧ j+1+C.length ≤ p.support.length) ∨
    (C.length ≤ j ∧ j+1+C.length≤ i ∧ i+1+C.length ≤ p.support.length) := by
  obtain ⟨li,ci⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨lj,cj⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,li⟩
  let K : Fin p.support.length := ⟨j,lj⟩
  have l : G.Adj p.support[I.val] u := by simpa only [I,get_at] using ci
  have h : G.Adj p.support[K.val] v := by simpa only [K,get_at] using cj
  rcases lt_or_gt_of_ne ne with before|after
  · exact Or.inl (Graph189CycleEdgeMarks.positions p hp mx C hc off uv (show I < K from before) l h)
  · exact Or.inr (Graph189CycleEdgeMarks.positions p hp mx C hc off (Sym2.eq_swap ▸ uv) (show K < I from after) h l)
theorem data (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=6) :
    ∃ w, w∉p.support ∧ w∉C.support ∧ insert w C.support.toFinset=p.support.toFinsetᶜ ∧
      G.degree w<6 ∧ (∀ v∈C.support, 6 ≤ G.degree v) ∧
      (G.neighborFinset w\p.support.toFinset)=(G.neighborFinset w∩C.support.toFinset) ∧
      (G.neighborFinset w\p.support.toFinset).card≤2 ∧
      (∀ v∈C.support, 1≤(contactPositions p v).card) ∧
      (∀ v∈C.support, ¬G.Adj w v → 2≤(contactPositions p v).card) ∧
      17 ≤ p.support.length ∧ 23 ≤ Fintype.card V ∧ 4 ≤ G.degree w ∧
      (univ.filter (fun v => G.dist w v=2)).card≤6 := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have inc : W⊆E := fun v hv => mem_compl.mpr fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have wc : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
  change E.card=6 at size
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(E\W).card by rw [card_sdiff_of_subset inc,size,wc]; decide)
  obtain ⟨we,wc'⟩ := mem_sdiff.mp hw
  have wp : w∉p.support := fun h => (mem_compl.mp we) (List.mem_toFinset.mpr h)
  have wC : w∉C.support := fun h => wc' (List.mem_toFinset.mpr h)
  have cover : insert w W=E := eq_of_subset_of_card_le (insert_subset we inc)
    (by rw [card_insert_of_notMem wc',wc,size])
  have our : G.neighborFinset w\p.support.toFinset=G.neighborFinset w∩W := by
    ext v
    constructor
    · intro hv
      obtain ⟨nb,np⟩ := mem_sdiff.mp hv
      have ve : v∈E := mem_compl.mpr np
      rw [←cover] at ve
      exact mem_inter.mpr ⟨nb,(mem_insert.mp ve).resolve_left ((G.mem_neighborFinset _ _).mp nb).ne.symm⟩
    · intro hv
      obtain ⟨nb,vc⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨nb,mem_compl.mp (inc vc)⟩
  obtain ⟨two,u,v,uv,wu,wv⟩ := Graph189FiveCycleRing.outside_neighbors hcG cap degree conn p hp mx C hc five off wp wC
  have tw : (G.neighborFinset w\p.support.toFinset).card≤2 := by rw [our]; exact two
  have point (v : V) : G.distEven v≤7 := by
    have n := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  have quota : (univ.filter (fun v => G.dist w v=2)).card≤6 := by
    let S := univ.filter (fun v => G.dist w v=2)
    have inc : insert w S⊆univ.filter (fun v => Even (G.dist w v)) := by
      intro v h
      rcases mem_insert.mp h with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [S])] at n
    change S.card+1 ≤ G.distEven w at n
    exact Nat.le_of_succ_le_succ (n.trans (point w))
  have low : G.degree w<6 := by
    by_contra! high
    have half := (high_exterior_half p hp mx wp quota high minimum
      (fun a b la lb => by
        by_contra ne
        have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
        omega)).2
    omega
  have high (v : V) (cv : v∈C.support) : 6 ≤ G.degree v := by
    have ne : v≠w := fun e => wC (e ▸ cv)
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v w ne
    omega
  have count (v : V) : (G.neighborFinset v\p.support.toFinset).card+(contactPositions p v).card=G.degree v := by
    rw [contact_card_neighbors p hp,←G.card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_inter _ _
  have neighborhood (v : V) (cv : v∈C.support) : G.neighborFinset v\p.support.toFinset⊆E.erase v := by
    intro x hx
    obtain ⟨vx,np⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp vx).ne.symm,mem_compl.mpr np⟩
  have positive (v : V) (cv : v∈C.support) : 1≤(contactPositions p v).card := by
    have n := card_le_card (neighborhood v cv)
    rw [card_erase_of_mem (inc (List.mem_toFinset.mpr cv)),size] at n
    have := high v cv
    have := count v
    omega
  have rich (v : V) (cv : v∈C.support) (notw : ¬G.Adj w v) : 2≤(contactPositions p v).card := by
    have sub : G.neighborFinset v\p.support.toFinset⊆(E.erase v).erase w := by
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
      exact mem_erase.mpr ⟨fun eq => notw (eq ▸ e).symm,neighborhood v cv hy⟩
    have dif : w≠v := fun e => wC (e ▸ cv)
    have n := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨dif,we⟩),card_erase_of_mem (inc (List.mem_toFinset.mpr cv)),size] at n
    have := high v cv
    have := count v
    omega
  have ru := rich u (C.fst_mem_support_of_mem_edges uv) wu
  have rv := rich v (C.snd_mem_support_of_mem_edges uv) wv
  obtain ⟨i,im⟩ := card_pos.mp (show 0<(contactPositions p u).card by omega)
  obtain ⟨j,jm,ne⟩ := exists_mem_ne (show 1<(contactPositions p v).card by omega) i
  have spread := two_marks p hp mx C hc off uv im jm ne.symm
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have n := Graph189QuadraticOrder.rooted hcG w 6 point
  exact ⟨w,wp,wC,cover,low,high,our,tw,positive,rich,by omega,by omega,by omega,quota⟩
end Graph189FiveCycleSixData
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleIsolated
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=6) {w : V} (wp : w∉p.support) (wc : w∉C.support)
    (high : 4 ≤ G.degree w) (low : G.degree w<6) (isolated : G.neighborFinset w\p.support.toFinset=∅)
    (quota : (univ.filter (fun v => G.dist w v=2)).card≤6) : False := by
  classical
  have count := card_sdiff_add_card_inter (G.neighborFinset w) p.support.toFinset
  rw [isolated,card_empty,zero_add,G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp] at count
  have pair : ∃ i, i∈contactPositions p w ∧ i+2∈contactPositions p w := by
    by_contra! none
    have disjoint (i : ℕ) (im : i∈contactPositions p w) (j : ℕ) (jm : j∈contactPositions p w)
        (lt : i < j) : i+3 ≤ j := by
      obtain ⟨ii,ci⟩ := (mem_contactPositions p w i).mp im
      obtain ⟨jj,cj⟩ := (mem_contactPositions p w j).mp jm
      have step := omitted_contact_spacing p hp mx wp ⟨i,ii⟩ ⟨j,jj⟩ (show (⟨i,ii⟩:Fin p.support.length)<⟨j,jj⟩ from lt)
        (by simpa only [get_at] using ci) (by simpa only [get_at] using cj)
      change i+2 ≤ j at step
      have ne : i+2≠j := fun eq => none i im (eq ▸ jm)
      omega
    have bound := double_positions_le_path_shell p hp mx wp disjoint
    have inc : p.support.toFinset.filter (fun v => G.dist w v=2)⊆univ.filter (fun v => G.dist w v=2) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    have n := (card_le_card inc).trans quota
    omega
  obtain ⟨i,im,jm⟩ := pair
  obtain ⟨_,ci⟩ := (mem_contactPositions p w i).mp im
  obtain ⟨jj,cj⟩ := (mem_contactPositions p w (i+2)).mp jm
  obtain ⟨u,v,q,hq,eq,supp⟩ := swap_contact_midpoint p hp wp i jj ci cj
  have contains : w∈q.support := List.mem_toFinset.mp (supp ▸ mem_insert_self _ _)
  have outside (v : V) (cv : v∈C.support) : v∉q.support := by
    intro h
    have mem := List.mem_toFinset.mpr h
    rw [supp] at mem
    rcases mem_insert.mp mem with rfl|e
    · exact wc cv
    · exact off _ cv (List.mem_toFinset.mp (mem_erase.mp e).2)
  have pn := card_add_card_compl p.support.toFinset
  have qn := card_add_card_compl q.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pn
  rw [List.toFinset_card_of_nodup hq.support_nodup] at qn
  have ps := p.length_support
  have qs := q.length_support
  obtain ⟨v,vq,_,_,small,_⟩ := Graph189FiveCycleSixData.data hcG cap degree conn minimum q hq
    (fun t ht => eq ▸ mx t ht) C hc five outside (by omega)
  have distinct : v≠w := fun e => vq (e ▸ contains)
  have high := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v w distinct
  omega
end Graph189FiveCycleIsolated
end
