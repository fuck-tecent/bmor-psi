import Conjectures.ArxivProblems.DeanGeneral.OddPaths

/- Open Math Agents #103669, jeongminl and contributors, Apache 2.0.
   Ported to the finite graph statement. -/

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset

theorem component_pivot_or_dense_end_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 3 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    (floor : ℕ) (floor_le : floor ≤ k) (Q : Prop)
    (dense : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj]
      (e : B ↪g G) (b : W), IsTwoConn B → (∀ w, e w ∈ T) →
      (∀ w ≠ b, k ≤ B.degree w + (G.neighborFinset (e w) ∩ C).card) →
      (∀ w ≠ b, (G.neighborFinset (e w) ∩ C).card ≤ L) →
      ∀ u v : W, u ≠ b → v ≠ b → u ≠ v → k-floor < (G.neighborFinset (e u) ∩ C).card →
        k-floor < (G.neighborFinset (e v) ∩ C).card → Q) :
    let loss := fun v : V => (G.neighborFinset v ∩ C).card
    Q ∨ ∃ u ∈ T, u ≠ r ∧ 1 ≤ loss u ∧
      ∀ v ∈ T, u ≠ v → ∀ j, (∀ w ∈ T, w ≠ u → w ≠ v → w ≠ r → loss w ≤ j) →
        RootedPathTheorem (max floor (k-min j (loss u))) →
        Admissible (Through G u v T) (k-min j (loss u)-1) := by
  classical
  let D := G.induce T
  let loss := fun v : V => (G.neighborFinset v ∩ C).card
  obtain ⟨a⟩ := con.nonempty
  let r' : T := if hr : r ∈ T then ⟨r,hr⟩ else a
  change Q ∨ ∃ u ∈ T, u ≠ r ∧ 1 ≤ loss u ∧ ∀ v ∈ T, u ≠ v → ∀ j,
    (∀ w ∈ T, w ≠ u → w ≠ v → w ≠ r → loss w ≤ j) → RootedPathTheorem (max floor (k-min j (loss u))) →
    Admissible (Through G u v T) (k-min j (loss u)-1)
  have lower (v : T) : G.degree v.val ≤ D.degree v+loss v.val := by
    let e := Function.Embedding.subtype (· ∈ T)
    have sub : G.neighborFinset v.val ⊆ (D.neighborFinset v).map e ∪ (G.neighborFinset v.val ∩ C) := by
      intro w hw
      by_cases h : w ∈ C
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,h⟩)
      · exact mem_union_left _ (mem_map.mpr ⟨⟨w,by by_contra miss; exact h (boundaryC _ v.property _ miss ((G.mem_neighborFinset _ _).mp hw))⟩,(D.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp hw),rfl⟩)
    have le := (card_le_card sub).trans (card_union_le ..)
    simpa [loss] using le
  have different (v : T) (hv : v ≠ r') : v.val ≠ r := by
    intro eq
    have hr : r ∈ T := eq ▸ v.property
    exact hv (Subtype.ext (by simpa [r',hr] using eq))
  have highD (v : T) (hv : v ≠ r') : k-L ≤ D.degree v := by
    have := high _ (different v hv)
    have := lower v
    have h : loss v.val ≤ L := bounded _ v.property (different v hv)
    omega
  obtain ⟨v,hv,vr⟩ := large
  let u₀ : T := ⟨v,hv⟩
  have sizeD : 3 ≤ Fintype.card T := by
    have lo := lower u₀
    have hi := high v vr
    have lV : loss v ≤ L := bounded v hv vr
    change G.degree v ≤ D.degree u₀ + loss v at lo
    have := D.degree_lt_card_verts u₀
    omega
  obtain ⟨W,inst,B,dec,b,f,sz,two,hd,mark,boundary⟩ :=
    exists_end_block_except D (by omega : 2 ≤ k-L) r' sizeD con highD
  let _ := inst
  let _ := dec
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := {b}) (t := univ) (by simp; omega)
  have zb : z ≠ b := by simpa using hz
  have bsize := (hd z zb).trans_lt (B.degree_lt_card_verts z)
  obtain ⟨v,vb,t,out,e⟩ := good_attachment (T := T) hG c₀ (fun h => Set.disjoint_left.mp dis h hc₀) f b z zb boundary
  let I := univ.erase b
  obtain ⟨u,hu,maxl⟩ := exists_max_image I (fun w => loss (f w).val)
    ⟨v,mem_erase.mpr ⟨vb,mem_univ _⟩⟩
  have pos : 1 ≤ loss (f u).val := by
    apply le_trans _ (maxl v (mem_erase.mpr ⟨vb,mem_univ _⟩))
    exact card_pos.mpr ⟨t,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,boundaryC _ (f v).property _ out e⟩⟩
  have equality (w : W) (wb : w ≠ b) : B.degree w = D.degree (f w) := by
    have eq : (B.neighborFinset w).map f.toEmbedding = D.neighborFinset (f w) := by
      ext a
      constructor
      · rintro h
        obtain ⟨j,hj,rfl⟩ := mem_map.mp h
        exact (D.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr ((B.mem_neighborFinset _ _).mp hj))
      · intro h
        have edge := (D.mem_neighborFinset _ _).mp h
        have ran : a ∈ Set.range f := by by_contra miss; exact wb (boundary _ _ edge miss)
        obtain ⟨j,rfl⟩ := ran
        exact mem_map.mpr ⟨j,(B.mem_neighborFinset _ _).mpr (f.map_rel_iff.mp edge),rfl⟩
    simpa using congrArg Finset.card eq
  have degree (w : W) (wb : w ≠ b) : k ≤ B.degree w+loss (f w).val := by
    rw [equality w wb]
    exact (high _ (different (f w) (fun eq => wb (mark w eq)))).trans (lower (f w))
  by_cases bad : ∃ w : W, w ≠ b ∧ w ≠ u ∧ k-floor < loss (f w).val
  · obtain ⟨w,wb,wu,heavy⟩ := bad
    have max := maxl w (mem_erase.mpr ⟨wb,mem_univ _⟩)
    exact Or.inl (dense B (f.trans (Embedding.induce T)) b two (fun z => (f z).property) degree
      (fun z zb => bounded _ (f z).property (different _ (fun eq => zb (mark z eq))))
      w u wb (mem_erase.mp hu).1 wu heavy (heavy.trans_le max))
  right
  refine ⟨(f u).val,(f u).property,different _ (fun eq => (mem_erase.mp hu).1 (mark u eq)),pos,?_⟩
  intro v vm ne j cap rooted
  let W' : T := ⟨v,vm⟩
  have hb (w : W) (wb : w ≠ b) (wu : w ≠ u) (wv : f w ≠ W') :
      max floor (k-min j (loss (f u).val)) ≤ B.degree w := by
    have max := maxl w (mem_erase.mpr ⟨wb,mem_univ _⟩)
    have lim := cap _ (f w).property (fun e => wu (f.injective (Subtype.ext e)))
      (fun e => wv (Subtype.ext e)) (different _ (fun eq => wb (mark w eq)))
    have hi := degree w wb
    have le : loss (f w).val ≤ k-floor := by by_contra! miss; exact bad ⟨w,wb,wu,miss⟩
    omega
  obtain ⟨a,d,ds,run⟩ := paths_from_end_block_except_terminals rooted con f b (by omega) two boundary
    u (mem_erase.mp hu).1 W' (fun h => ne (congrArg Subtype.val h)) hb
  refine ⟨a,d,ds,fun i hi => ?_⟩
  obtain ⟨q,hq,hl,_⟩ := run i (by omega)
  let emb : D ↪g G := Embedding.induce T
  change _ ∈ Through G (emb (f u)) (emb W') T
  refine ⟨q.map emb.toHom,hq.map emb.injective,by simpa using hl,?_⟩
  intro z hz
  rw [Walk.support_map,List.mem_map] at hz
  obtain ⟨a,_,rfl⟩ := hz
  exact Or.inr (Or.inr a.property)

theorem component_two_largest_attachments {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 3 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    :
    let loss := fun v : V => (G.neighborFinset v ∩ C).card
    ∃ u ∈ T, u ≠ r ∧ 1 ≤ loss u ∧
      ∀ v ∈ T, u ≠ v → ∀ j, (∀ w ∈ T, w ≠ u → w ≠ v → w ≠ r → loss w ≤ j) →
        RootedPathTheorem (k-min j (loss u)) →
        Admissible (Through G u v T) (k-min j (loss u)-1) := by
  simpa only [false_or,Nat.zero_max] using component_pivot_or_dense_end_block G C c₀ hc₀ hG hk r high T con
    dis boundaryC large bounded 0 (Nat.zero_le _) False (by
      intro W _ _ B _ e b _ _ _ cap u v ub _ _ heavy _
      have := cap u ub
      omega)

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset

theorem mem_boundary_vertices {V : Type*} {G : SimpleGraph V} {x v : V} (p : G.Walk x x)
    (hp : p.IsCycle) : v ∈ vertexSet p.getVert p.length ↔ v ∈ p.support := by
  constructor
  · rintro ⟨i,_,rfl⟩
    exact p.getVert_mem_support _
  · intro h
    obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases eq : i=p.length
    · exact ⟨0,by have := hp.three_le_length; omega,by simpa [eq] using he⟩
    · exact ⟨i,by omega,he⟩

theorem component_pivot_away_from_exception {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 4 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    (rooted : ∀ j, 1 ≤ j → j ≤ L → RootedPathTheorem (k-j)) :
    ∃ u ∈ T, u ≠ r ∧ 1 ≤ (G.neighborFinset u ∩ C).card ∧
      ∀ w ∈ T, u ≠ w → Admissible (Through G u w T) (k-(G.neighborFinset u ∩ C).card-1) := by
  obtain ⟨u,um,ur,pos,F⟩ := component_two_largest_attachments G C c₀ hc₀ hG (k := k) (L := L)
    (by omega) r high T con dis boundaryC large bounded
  have cap := bounded u um ur
  refine ⟨u,um,ur,pos,fun v vm ne => ?_⟩
  have eq := Nat.min_eq_right cap
  have P := F v vm ne L (fun w wm _ _ wr => bounded w wm wr)
    (by rw [eq]; exact rooted _ pos cap)
  simpa only [eq] using P

theorem component_pivot_at_reduced_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 4 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    (rooted : ∀ j, 1 ≤ j → j ≤ L → RootedPathTheorem (k-j)) :
    ∃ u ∈ T, 1 ≤ (G.neighborFinset u ∩ C).card ∧
      ∀ w ∈ T, u ≠ w → Admissible (Through G u w T) (k-(G.neighborFinset u ∩ C).card-1) := by
  obtain ⟨u,um,_,pos,F⟩ := component_pivot_away_from_exception G C c₀ hc₀ hG hk r high T con dis
    boundaryC large bounded rooted
  exact ⟨u,um,pos,F⟩

theorem component_paths_from_pivot {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (two : IsTwoConn G) {n : ℕ} {f : ℕ → V} (core : BoundaryOrder G n f)
    (M : Finset V) (dis : Disjoint (M : Set V) (vertexSet f n))
    (boundary : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ vertexSet f n)
    (size : 2 ≤ M.card) {u : V} (hu : u ∈ M) {t : V} (ht : t ∉ M) (edge : G.Adj u t)
    {count : ℕ} (family : ∀ v ∈ M, u ≠ v → Admissible (Through G u v (M : Set V)) count) :
    ComponentPaths G (M : Set V) n f count := by
  classical
  have outside (i : ℕ) (hi : i<n) : f i ∉ M := fun h => Set.disjoint_left.mp dis h ⟨i,hi,rfl⟩
  have hn := core.size
  have twoOut : ∃ a ∉ M, a ≠ t := by
    by_cases h : f 0=t
    · exact ⟨_,outside 1 (by omega),fun eq => by
        have := core.inj 0 (by omega) 1 (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨_,outside 0 (by omega),h⟩
  obtain ⟨v,hv,a,ha,b,hb,vu,ab,ua,vb⟩ :=
    disjoint_attachment_edges (S := M) two hu ht edge (exists_mem_ne size u) twoOut
  obtain ⟨i,hi,ei⟩ := boundary u hu a ha ua
  obtain ⟨j,hj,ej⟩ := boundary v hv b hb vb
  have ij : i ≠ j := fun eq => ab (ei.symm.trans ((congrArg _ eq).trans ej))
  obtain ⟨start,d,step,run⟩ := family v hv vu.symm
  let A := fun t : Bool => if t then j else i
  refine ⟨A,fun t => ?_,fun t => ?_,start,d,step,?_⟩
  · cases t <;> simp [A,hi,hj]
  · cases t <;> simp [A,ij,Ne.symm ij]
  intro t m hm
  obtain ⟨p,hp,hl,hs⟩ := run m hm
  have inside : PathIn G (M : Set V) u v (start+d*m) :=
    ⟨p,hp,hl,fun w hw => (hs w hw).elim (fun h => h ▸ hu) (fun h => h.elim (fun h => h ▸ hv) id)⟩
  cases t
  · simp only [A,Bool.false_eq_true,Bool.not_false,ite_false,ite_true,ei,ej]
    exact with_attachments inside ua.symm vb.symm ha hb ab
  · simp [A,ei,ej]
    exact with_attachments inside.rev vb.symm ua.symm hb ha ab.symm

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem disconnected_core_two_components {k : ℕ} (hk : 7 ≤ k) {x : V}
    (p : G.Walk x x) (hp : p.IsCycle)
    (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G)
    (bounded : ∀ w ∉ p.support, (G.neighborFinset w ∩ p.support.toFinset).card ≤ 2)
    (neighbors : ∀ w ∉ p.support, ∃ v ∉ p.support, G.Adj w v)
    (nonempty : ∃ w, w ∉ p.support) (con : ¬ (G.induce {v | v ∉ p.support}).Connected) :
    ∃ M N : Set V, Disjoint M N ∧ Disjoint M (vertexSet p.getVert p.length) ∧
      Disjoint N (vertexSet p.getVert p.length) ∧
      ComponentPaths G M p.length p.getVert ((k-5)+2) ∧ ComponentPaths G N p.length p.getVert ((k-5)+2) := by
  classical
  let C := p.support.toFinset
  let U := univ.filter (fun v => v ∉ p.support)
  have hu (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  obtain ⟨w,hw⟩ := nonempty
  have edge_out (a : V) (ha : a ∈ U) : ∃ b ∈ U, G.Adj a b := by
    obtain ⟨b,hb,e⟩ := neighbors a ((hu _).mp ha)
    exact ⟨b,(hu _).mpr hb,e⟩
  have eq : (U : Set V)={v | v ∉ p.support} := by ext v; exact hu v
  obtain ⟨a,ha,b,hb,dis⟩ := not_connected_induce_exists_disjoint_compIn
    (G := G) (U := U) ⟨w,(hu _).mpr hw⟩ (by rwa [eq])
  have out (a : V) : Disjoint (compIn G U a : Set V) (vertexSet p.getVert p.length) :=
    Set.disjoint_left.mpr (fun v h c => (hu _).mp (compIn_subset h) ((mem_boundary_vertices p hp).mp c))
  have make (a : V) (ha : a ∈ U) : ComponentPaths G (compIn G U a : Set V) p.length p.getVert
      ((k-5)+2) := by
    let M := compIn G U a
    have am : a ∈ M := self_mem_compIn ha
    obtain ⟨b,hb,ab⟩ := edge_out a ha
    have bm : b ∈ M := by by_contra miss; exact compIn_no_edge_out am hb miss ab
    have size : 2 ≤ M.card := by
      have := card_le_card (show ({a,b} : Finset V) ⊆ M by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro am bm)
      rwa [card_pair ab.ne] at this
    have ex : ∃ v ∈ M, v ≠ r := by
      by_cases h : a=r
      · exact ⟨b,bm,h ▸ ab.ne.symm⟩
      · exact ⟨a,am,h⟩
    have sep : Disjoint (M : Set V) (C : Set V) := Set.disjoint_left.mpr
      (fun v hv hc => (hu _).mp (compIn_subset hv) (List.mem_toFinset.mp hc))
    have boundary (v : V) (hv : v ∈ M) (w : V) (hw : w ∉ M) (e : G.Adj v w) : w ∈ C := by
      by_contra miss
      exact compIn_no_edge_out hv ((hu _).mpr (fun h => miss (List.mem_toFinset.mpr h))) hw e
    have bound (w : V) (hw : w ∈ M) : (G.neighborFinset w ∩ C).card ≤ 2 :=
      bounded _ ((hu _).mp (compIn_subset hw))
    obtain ⟨u,um,pos,F⟩ := component_pivot_at_reduced_degree G C x (List.mem_toFinset.mpr p.start_mem_support)
      two (k := k) (L := 2) (by omega) r high M (connected_induce_compIn ha) sep boundary ex (fun v h _ => bound v h) rooted
    obtain ⟨t,ht⟩ := card_pos.mp pos
    obtain ⟨et,tc⟩ := mem_inter.mp ht
    apply component_paths_from_pivot two (boundary_of_cycle hp) M (out a)
      (fun v hv w hw e => (mem_boundary_vertices p hp).mpr (List.mem_toFinset.mp (boundary v hv w hw e)))
      size um (fun h => Set.disjoint_left.mp sep h tc) ((G.mem_neighborFinset _ _).mp et)
    intro v hv ne
    obtain ⟨s,d,step,R⟩ := F v hv ne
    have := bound u um
    exact ⟨s,d,step,fun i hi => R i (by omega)⟩
  exact ⟨_,_,Finset.disjoint_coe.mpr dis,out a,out b,make a ha,make b hb⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions
variable {V : Type} {G : SimpleGraph V}

theorem close_exception_arc {U M : Set V} {u w a b : V} {l m : ℕ} (dis : Disjoint M U)
    (ne : u ≠ w) (hu : u ∉ U) (hw : w ∉ U) (ua : G.Adj u a) (wb : G.Adj w b)
    (exterior : m ∈ Through G u w M) (arc : PathIn G U a b l) (len : 1 ≤ l) :
    m+(l+2) ∈ G.cycleLengths := by
  obtain ⟨q,hq,hl,hs⟩ := with_attachments arc ua wb hu hw ne
  have interior : l+2 ∈ Through G u w U := ⟨q,hq,hl,fun v hv => hs v hv⟩
  exact (sum_through ne dis exterior interior).resolve_left (fun h => by change m+(l+2)=2 at h; omega)

theorem odd_one_attachment_avoiding {s k : ℕ} {f : ℕ → V} (core : BoundaryOrder G (2*s+1) f)
    (size : 2 ≤ s) (hk : 7 ≤ k) {M : Set V} (dis : Disjoint M (vertexSet f (2*s+1)))
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (ne : u ≠ w) (e₀ : G.Adj u (f 0))
    {j : ℕ} (hj : j=s+2 ∨ j=s-1) (ew : G.Adj w (f j)) (family : Admissible (Through G u w M) (k-2)) :
    ∃ a, Run G.cycleLengths a 1 k := by
  obtain ⟨p,q⟩ := core.arcs (i := 0) (j := j) (by omega) (by omega)
  have attach := fun {l m} (h : m ∈ Through G u w M)
    (t : PathIn G (vertexSet f (2*s+1)) (f 0) (f j) l) (len : 1 ≤ l) =>
      close_exception_arc dis ne (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) e₀ ew h t len
  obtain ⟨a,d,hd,h⟩ := family
  have low (i : ℕ) (hi : i<k-2) : a+d*i+(s+1) ∈ G.cycleLengths := by
    rcases hj with eq|eq
    · convert attach (h i hi) q (by omega) using 1; omega
    · convert attach (h i hi) p (by omega) using 1; omega
  have top (i : ℕ) (hi : i<k-2) : a+d*i+(s+4) ∈ G.cycleLengths := by
    rcases hj with eq|eq
    · convert attach (h i hi) p (by omega) using 1; omega
    · convert attach (h i hi) q (by omega) using 1; omega
  rcases hd with rfl|rfl
  · refine ⟨a+s+1,fun i hi => ?_⟩
    by_cases lt : i<k-2
    · convert low i lt using 1; omega
    · convert top (i-3) (by omega) using 1; omega
  · refine ⟨a+s+3,fun i hi => ?_⟩
    by_cases even : i % 2=0
    · convert low ((i+2)/2) (by omega) using 1; omega
    · convert top ((i-1)/2) (by omega) using 1; omega

theorem odd_two_attachments_avoiding {s k : ℕ} {f : ℕ → V} (core : BoundaryOrder G (2*s+1) f)
    (size : 2 ≤ s) (hk : 7 ≤ k) {M : Set V} (dis : Disjoint M (vertexSet f (2*s+1)))
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (ne : u ≠ w) (e₀ : G.Adj u (f 0))
    (e₂ : G.Adj u (f 2)) {j : ℕ} (hj : j=s+2 ∨ j=s+1) (ew : G.Adj w (f j))
    (family : Admissible (Through G u w M) (k-3)) : ∃ a, Run G.cycleLengths a 1 k := by
  obtain ⟨p,q⟩ := core.arcs (i := 0) (j := j) (by omega) (by omega)
  obtain ⟨r,t⟩ := core.arcs (i := 2) (j := j) (by omega) (by omega)
  let X := Through G u w M
  let Y := Set.Icc (s+1) (s+4)
  have sum (m : ℕ) (hm : m ∈ X) (l : ℕ) (hl : l ∈ Y) : m+l ∈ G.cycleLengths := by
    obtain ⟨le,ge⟩ := hl
    have add := fun {i l} (e : G.Adj u (f i))
      (z : PathIn G (vertexSet f (2*s+1)) (f i) (f j) l) (len : 1 ≤ l) =>
      close_exception_arc dis ne (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) e ew hm z len
    have choices : l=s+1 ∨ l=s+2 ∨ l=s+3 ∨ l=s+4 := by omega
    rcases hj with eq|eq
    · rcases choices with h|h|h|h
      · convert add e₀ q (by omega) using 1; omega
      · convert add e₂ r (by omega) using 1; omega
      · convert add e₂ t (by omega) using 1; omega
      · convert add e₀ p (by omega) using 1; omega
    · rcases choices with h|h|h|h
      · convert add e₂ r (by omega) using 1; omega
      · convert add e₀ q (by omega) using 1; omega
      · convert add e₀ p (by omega) using 1; omega
      · convert add e₂ t (by omega) using 1; omega
  have ry : Run Y (s+1) 1 4 := fun i hi => ⟨by omega,by omega⟩
  obtain ⟨a,d,step,rx⟩ := family
  have rx' : Run X a d ((k-4)+1) := fun i hi => rx i (by omega)
  rcases step with rfl|rfl
  · have h := sum_same_step (s := k-4) (t := 3) rx' ry sum
    exact ⟨_,fun i hi => h i (by omega)⟩
  · have h := sum_mixed_steps (s := k-4) (t := 2) rx' ry sum
    exact ⟨_,fun i hi => h i (by omega)⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons Finset

theorem shortest_odd_through_exception {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (r : V) (dr : 2 ≤ G.degree r)
    (oddExists : ∃ m ∈ G.cycleLengths, Odd m) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ Odd p.length ∧
      (∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) ∧
      (r ∉ p.support → ∃ v ∉ p.support, G.Adj r v) := by
  classical
  obtain ⟨⟨x,p,hp,len⟩,par⟩ := Nat.find_spec oddExists
  have odd : Odd p.length := len ▸ par
  have small (m : ℕ) (hm : m ∈ G.cycleLengths) (ho : Odd m) : p.length ≤ m :=
    len ▸ Nat.find_min' oddExists ⟨hm,ho⟩
  by_cases good : r ∉ p.support → ∃ v ∉ p.support, G.Adj r v
  · exact ⟨x,p,hp,odd,small,good⟩
  push Not at good
  obtain ⟨out,allIn⟩ := good
  have cn : 2 ≤ (G.neighborFinset r).card := by simpa using dr
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne cn a
  have ra := (G.mem_neighborFinset _ _).mp ha
  have rb := (G.mem_neighborFinset _ _).mp hb
  have idx (w : V) (e : G.Adj r w) : ∃ i < p.length, p.getVert i=w :=
    (mem_boundary_vertices p hp).mpr (by by_contra miss; exact allIn w miss e)
  obtain ⟨i,hi,ei⟩ := idx a ra
  obtain ⟨j,hj,ej⟩ := idx b rb
  have construct {i j : ℕ} (lt : i<j) (hj : j<p.length) (e₁ : G.Adj r (p.getVert i))
      (e₂ : G.Adj r (p.getVert j)) :
      ∃ q : G.Walk r r, q.IsCycle ∧ q.length=p.length := by
    obtain ⟨a,b⟩ := (boundary_of_cycle hp).arcs lt hj
    have path : PathIn G (vertexSet p.getVert p.length) (p.getVert i) (p.getVert j) (p.length-2) := by
      rcases neighbor_index_gap p hp odd small out lt hj e₁ e₂ with h|h
      · simpa only [h] using b
      · simpa only [h] using a
    obtain ⟨t,ht,hl,hs⟩ := path
    have fresh : r ∉ t.support := fun h => out ((mem_boundary_vertices p hp).mp (hs _ h))
    let q := (t.cons e₁).reverse.cons e₂
    refine ⟨q,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,?_⟩
    · simp only [q,Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr (show (t.cons e₁).IsPath from ht.cons fresh).reverse
    · have := hp.three_le_length
      simp [q,hl]; omega
    · have := hp.three_le_length
      simp [q,hl]; omega
  have ne : i ≠ j := fun h => ba (ej.symm.trans ((congrArg _ h.symm).trans ei))
  obtain ⟨q,hq,le⟩ : ∃ q : G.Walk r r, q.IsCycle ∧ q.length=p.length := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact construct h hj (ei ▸ ra) (ej ▸ rb)
    · exact construct h hi (ej ▸ rb) (ei ▸ ra)
  exact ⟨r,q,hq,le ▸ odd,fun m hm ho => le ▸ small m hm ho,fun h => (h q.start_mem_support).elim⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem odd_boundary_chordless {x : V} (p : G.Walk x x) (hp : p.IsCycle) (odd : Odd p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m)
    {i j : ℕ} (lt : i<j) (bound : j<p.length) (edge : G.Adj (p.getVert i) (p.getVert j)) :
    j-i=1 ∨ j-i=p.length-1 := by
  obtain ⟨a,b⟩ := (boundary_of_cycle hp).arcs lt bound
  have close {l} (h : PathIn G (vertexSet p.getVert p.length) (p.getVert i) (p.getVert j) l)
      (hl : 2 ≤ l) : l+1 ∈ G.cycleLengths := by
    obtain ⟨q,hq,len,_⟩ := h
    exact ⟨_,q.cons edge.symm,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using hq,by simp [len]; omega⟩,by simp [len]⟩
  by_contra! miss
  have par := Nat.odd_iff.mp odd
  by_cases even : (j-i) % 2=0
  · have := small _ (close a (by omega)) (Nat.odd_iff.mpr (by omega))
    omega
  · have := small _ (close b (by omega)) (Nat.odd_iff.mpr (by omega))
    omega

theorem orient_exception_pivot {x u a : V} (p : G.Walk x x) (hp : p.IsCycle) (odd : Odd p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) (out : u ∉ p.support)
    (ha : a ∈ G.neighborFinset u ∩ p.support.toFinset) :
    ∃ q : G.Walk a a, q.IsCycle ∧ q.length=p.length ∧
      (∀ v, v ∈ q.support ↔ v ∈ p.support) ∧
      ((G.neighborFinset u ∩ p.support.toFinset).card=2 → G.Adj u (q.getVert 2)) := by
  classical
  let N := G.neighborFinset u ∩ p.support.toFinset
  have haS := List.mem_toFinset.mp (mem_inter.mp ha).2
  have ea := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  let c := p.rotate a haS
  have hc : c.IsCycle := hp.rotate haS
  have len : c.length=p.length := Walk.length_rotate ..
  have supp (v : V) : v ∈ c.support ↔ v ∈ p.support := p.mem_support_rotate_iff ..
  by_cases two : N.card=2
  · obtain ⟨b,hb,ba⟩ := exists_mem_ne (s := N) (by omega) a
    have bs := (supp b).mpr (List.mem_toFinset.mp (mem_inter.mp hb).2)
    have eb := (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
    obtain ⟨j,eq,hj⟩ := Walk.mem_support_iff_exists_getVert.mp bs
    have bound : j<c.length := by
      by_contra! ge
      exact ba (by simpa [show j=c.length by omega] using eq.symm)
    have zero : 0<j := by
      by_contra! hz
      exact ba (by simpa [show j=0 by omega] using eq.symm)
    have gap := neighbor_index_gap c hc (len ▸ odd) (fun m hm h => len ▸ small m hm h)
      (fun h => out ((supp u).mp h)) zero bound (by simpa using ea) (eq ▸ eb)
    rcases gap with g|g
    · exact ⟨c,hc,len,supp,fun _ => by simpa [show j=2 by omega] using (eq ▸ eb : G.Adj u (c.getVert j))⟩
    · refine ⟨c.reverse,hc.reverse,by simpa using len,fun v => by simpa using supp v,fun _ => ?_⟩
      rw [Walk.getVert_reverse,show c.length-2=j by omega,eq]
      exact eb
  · exact ⟨c,hc,len,supp,fun h => (two h).elim⟩

theorem cycles_of_shortest_odd_connected_exception {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (odd : Odd p.length) (hf : 5 ≤ p.length) (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m)
    {k : ℕ} (hk : 7 ≤ k) (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (large : ∃ v ∉ p.support, v ≠ r) (two : IsTwoConn G)
    (con : (G.induce {v | v ∉ p.support}).Connected) : ∃ a, Run G.cycleLengths a 1 k := by
  classical
  let C := p.support.toFinset
  let M := {v : V | v ∉ C}
  have bound (v : V) (hv : v ∉ C) : (G.neighborFinset v ∩ C).card ≤ 2 :=
    odd_cycle_neighbor_bound p hp odd hf small (fun h => hv (List.mem_toFinset.mpr h))
  have eqC : {v : V | v ∉ C} = {v | v ∉ p.support} := by
    ext v
    exact not_congr List.mem_toFinset
  have conn : (G.induce {v | v ∉ C}).Connected := eqC ▸ con
  have sep : Disjoint M (C : Set V) := Set.disjoint_left.mpr (fun _ a b => a b)
  have front : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ C := by
    intro _ _ w hw _
    by_contra miss
    exact hw miss
  obtain ⟨v,hv,vr⟩ := large
  obtain ⟨u,hu,pos,family⟩ := component_pivot_at_reduced_degree G C x
    (List.mem_toFinset.mpr p.start_mem_support) two (k := k) (L := 2) (by omega) r high
    M conn sep front ⟨v,fun h => hv (List.mem_toFinset.mp h),vr⟩ (fun w hw _ => bound w hw) rooted
  let N := G.neighborFinset u ∩ C
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨q,hq,len,supp,second⟩ := orient_exception_pivot p hp odd small (fun h => hu (List.mem_toFinset.mpr h)) hv
  obtain ⟨s,hs⟩ := odd
  have eq : q.length=2*s+1 := by omega
  have hmin (m : ℕ) (hm : m ∈ G.cycleLengths) (ho : Odd m) : q.length ≤ m := len ▸ small _ hm ho
  have qo : Odd q.length := len ▸ ⟨s,hs⟩
  have core := boundary_of_cycle hq
  rw [eq] at core
  let alt := if N.card=1 then s-1 else s+1
  let j := if q.getVert (s+2)=r then alt else s+2
  have alt_lt : alt < 2*s+1 := by dsimp [alt]; split <;> omega
  have bounds : j < 2*s+1 := by dsimp [j]; split <;> omega
  have jr : q.getVert j ≠ r := by
    dsimp [j]
    split_ifs with h
    · intro eqr
      have he := core.inj alt alt_lt (s+2) (by omega) (eqr.trans h.symm)
      dsimp [alt] at he
      split at he <;> omega
    · exact h
  obtain ⟨w,hw,ew⟩ := outside_of_chordless q (fun lt hj e => odd_boundary_chordless q hq qo hmin lt hj e)
    j (by omega) ((by omega : 3 ≤ k).trans (high _ jr))
  have choice1 (one : N.card=1) : j=s+2 ∨ j=s-1 := by
    simp only [j,alt,ite_eq_left one]; split <;> simp
  have choice2 (one : N.card ≠ 1) : j=s+2 ∨ j=s+1 := by
    simp only [j,alt,ite_eq_right one]; split <;> simp
  have wM : w ∉ C := fun h => hw ((supp _).mpr (List.mem_toFinset.mp h))
  have dis : Disjoint M (vertexSet q.getVert (2*s+1)) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact h (List.mem_toFinset.mpr ((supp _).mp (q.getVert_mem_support i)))
  have ea : G.Adj u (q.getVert 0) := by simpa using (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
  have onN (i : ℕ) (e : G.Adj u (q.getVert i)) : q.getVert i ∈ N :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,List.mem_toFinset.mpr ((supp _).mp (q.getVert_mem_support i))⟩
  have diff (i j : ℕ) (hi : i<2*s+1) (hj : j<2*s+1) (neq : i≠j) : q.getVert i ≠ q.getVert j :=
    fun he => neq (core.inj _ hi _ hj he)
  by_cases one : N.card=1
  · have hj := choice1 one
    have ne : u ≠ w := by
      intro same
      have h := card_le_one.mp one.le _ (onN 0 ea) _ (onN j (same ▸ ew.symm))
      exact diff 0 j (by omega) (by omega) (by omega) h
    have paths := family w wM ne
    change Admissible (Through G u w M) (k-N.card-1) at paths
    rw [one] at paths
    exact odd_one_attachment_avoiding core (by omega) hk dis hu wM ne ea (choice1 one) ew.symm
      paths
  · have hj := choice2 one
    have le := bound u hu
    change N.card ≤ 2 at le
    change 1 ≤ N.card at pos
    have twoN : N.card=2 := by omega
    have e₂ := second twoN
    have ne : u ≠ w := by
      intro same
      let z := q.getVert
      have h02 := diff 0 2 (by omega) (by omega) (by decide)
      have hz := diff 0 j (by omega) (by omega) (by omega)
      have h₂ := diff 2 j (by omega) (by omega) (by omega)
      have sub : ({z 0,z 2,z j} : Finset V) ⊆ N := by
        simpa only [insert_subset_iff,singleton_subset_iff] using
          (show z 0 ∈ N ∧ z 2 ∈ N ∧ z j ∈ N from ⟨onN 0 ea,onN 2 e₂,onN _ (same ▸ ew.symm)⟩)
      have ct := card_le_card sub
      have notin : z 0 ∉ ({z 2,z j} : Finset V) :=
        fun h => ((mem_insert.mp h).elim h02 (fun he => hz (mem_singleton.mp he)))
      rw [card_insert_of_notMem notin,card_pair h₂,twoN] at ct
      omega
    have paths := family w wM ne
    change Admissible (Through G u w M) (k-N.card-1) at paths
    rw [twoN] at paths
    exact odd_two_attachments_avoiding core (by omega) hk dis hu wM ne ea e₂ (choice2 one) ew.symm
      paths

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem triangle_free_odd_degree_two_cases {k : ℕ} (hk : 7 ≤ k)
    (oddExists : ∃ m ∈ G.cycleLengths, Odd m) (triangleFree : 3 ∉ G.cycleLengths)
    (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (dr : 2 ≤ G.degree r) (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G) {Q : Prop}
    (connected : ∀ a, Run G.cycleLengths a 1 k → Q)
    (separated : ∀ {x} (p : G.Walk x x), p.IsCycle → Odd p.length → ∀ M N : Set V,
      Disjoint M N → Disjoint M (vertexSet p.getVert p.length) → Disjoint N (vertexSet p.getVert p.length) →
      ComponentPaths G M p.length p.getVert ((k-5)+2) → ComponentPaths G N p.length p.getVert ((k-5)+2) → Q) : Q := by
  classical
  obtain ⟨x,p,hp,odd,small,good⟩ := shortest_odd_through_exception r dr oddExists
  let C := p.support.toFinset
  let U := univ.filter (fun v => v ∉ p.support)
  have hu (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  have hf : 5 ≤ p.length := by
    have := hp.three_le_length
    have := Nat.odd_iff.mp odd
    have h : p.length ≠ 3 := fun h => triangleFree ⟨_,p,hp,h⟩
    omega
  have edge_out (w : V) (hw : w ∈ U) : ∃ v ∈ U, G.Adj w v := by
    by_cases eq : w=r
    · subst w
      obtain ⟨v,hv,e⟩ := good ((hu _).mp hw)
      exact ⟨v,(hu _).mpr hv,e⟩
    let W : {v : V // v ∉ p.support} := ⟨w,(hu _).mp hw⟩
    let D := G.induce {v | v ∉ p.support}
    have loss := odd_exterior_loss G p hp odd hf small W
    change G.degree w ≤ D.degree W + 2 at loss
    have := high w eq
    obtain ⟨v,e⟩ := (D.degree_pos_iff_exists_adj W).mp (by omega)
    exact ⟨v.val,(hu _).mpr v.property,e⟩
  have pick : ∃ i<p.length, p.getVert i ≠ r := by
    by_cases h : p.getVert 0=r
    · exact ⟨1,by omega,fun e => by
        have := (boundary_of_cycle hp).inj 0 (by omega) 1 (by omega) (h.trans e.symm)
        omega⟩
    · exact ⟨0,by omega,h⟩
  obtain ⟨i,hi,ir⟩ := pick
  obtain ⟨w,hw,_⟩ := outside_of_chordless p (fun h b e => odd_boundary_chordless p hp odd small h b e)
    i hi ((by omega : 3 ≤ k).trans (high _ ir))
  by_cases con : (G.induce {v | v ∉ p.support}).Connected
  · have large : ∃ v ∉ p.support, v ≠ r := by
      by_cases eq : w=r
      · obtain ⟨v,hv,e⟩ := edge_out w ((hu _).mpr hw)
        exact ⟨v,(hu _).mp hv,eq ▸ e.ne.symm⟩
      · exact ⟨w,hw,eq⟩
    obtain ⟨s,h⟩ := cycles_of_shortest_odd_connected_exception p hp odd hf small hk rooted r high large two con
    exact connected s h
  have neighbors (a : V) (ha : a ∉ p.support) : ∃ b ∉ p.support, G.Adj a b := by
    obtain ⟨b,hb,e⟩ := edge_out a ((hu _).mpr ha)
    exact ⟨b,(hu _).mp hb,e⟩
  obtain ⟨M,N,dis,sm,sn,F,H⟩ := disconnected_core_two_components hk p hp rooted r high two
    (fun _ h => odd_cycle_neighbor_bound p hp odd hf small h) neighbors ⟨w,hw⟩ con
  exact separated p hp odd M N dis sm sn F H

theorem triangle_free_odd_degree_two {k : ℕ} (hk : 7 ≤ k)
    (oddExists : ∃ m ∈ G.cycleLengths, Odd m) (triangleFree : 3 ∉ G.cycleLengths)
    (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (dr : 2 ≤ G.degree r) (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G) :
    Admissible G.cycleLengths k := by
  apply triangle_free_odd_degree_two_cases hk oddExists triangleFree rooted r dr high two
    (fun a R => ⟨a,1,Or.inl rfl,R⟩)
  intro x p hp _ M N dis sm sn F H
  obtain ⟨s,d,step,R⟩ := component_path_sum (boundary_of_cycle hp) dis sm sn F H
  exact ⟨s,d,step,fun i hi => R i (by omega)⟩

end DeanShortest

namespace DeanReduction
open SimpleGraph DeanSeparations DeanProgressions DeanBlocks DeanShortest
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

def contractTriangle (G : SimpleGraph V) {c : V} (a b : {v : V // v ≠ c}) :
    SimpleGraph {v : V // v ≠ c} where
  Adj u v := (u ≠ b ∧ v ≠ b ∧ G.Adj u.val v.val) ∨
    (u=b ∧ v ≠ b ∧ v ≠ a ∧ (G.Adj b.val v.val ∨ G.Adj c v.val)) ∨
    (v=b ∧ u ≠ b ∧ u ≠ a ∧ (G.Adj b.val u.val ∨ G.Adj c u.val))
  symm := ⟨by rintro u v (⟨hu,hv,h⟩|h|h)
              · exact Or.inl ⟨hv,hu,h.symm⟩
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by rintro u (⟨_,_,h⟩|⟨e,h,_⟩|⟨e,h,_⟩)
                  · exact h.ne rfl
                  · exact h e
                  · exact h e⟩

theorem contract_degree [Fintype V] [DecidableRel G.Adj]
    {c : V} (a b : {v : V // v ≠ c}) (u : {v : V // v ≠ c}) (ua : u ≠ a) (ub : u ≠ b)
    (unique : G.Adj u.val b.val → ¬ G.Adj u.val c) :
    letI := Classical.decRel (contractTriangle G a b).Adj
    G.degree u.val ≤ (contractTriangle G a b).degree u := by
  classical
  let H := contractTriangle G a b
  let proj (w : V) : {v : V // v ≠ c} := if h : w=c then b else ⟨w,h⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn proj
  · intro w hw
    have e := (G.mem_neighborFinset _ _).mp hw
    apply (H.mem_neighborFinset _ _).mpr
    by_cases wc : w=c
    · subst w
      simpa only [proj,dite_eq_left rfl] using (show H.Adj u b from Or.inr (Or.inr ⟨rfl,ub,ua,Or.inr e.symm⟩))
    · let W : {v : V // v ≠ c} := ⟨w,wc⟩
      change H.Adj u (proj w)
      rw [show proj w=W from dite_eq_right wc]
      by_cases wb : W=b
      · exact Or.inr (Or.inr ⟨wb,ub,ua,Or.inl (congrArg Subtype.val wb ▸ e.symm)⟩)
      · exact Or.inl ⟨ub,wb,e⟩
  · intro v hv w hw eq
    have ev := (G.mem_neighborFinset _ _).mp hv
    have ew := (G.mem_neighborFinset _ _).mp hw
    by_cases vc : v=c <;> by_cases wc : w=c
    · exact vc.trans wc.symm
    · have same : b.val=w := by simpa [proj,vc,wc] using congrArg Subtype.val eq
      exact (unique (same ▸ ew) (vc ▸ ev)).elim
    · have same : v=b.val := by simpa [proj,vc,wc] using congrArg Subtype.val eq
      exact (unique (same ▸ ev) (wc ▸ ew)).elim
    · simpa [proj,vc,wc] using congrArg Subtype.val eq

omit [DecidableEq V] in
theorem lift_tail {c : V} {a b u v : {w : V // w ≠ c}}
    (p : (contractTriangle G a b).Walk u v) (avoid : b ∉ p.support) :
    ∃ q : G.Walk u.val v.val, q.support = p.support.map Subtype.val ∧ q.length=p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons u w v e t ih =>
    have hu : u ≠ b := fun h => avoid (by simp [h])
    have tail : b ∉ t.support := fun h => avoid (by simp [h])
    have hw : w ≠ b := fun h => tail (h ▸ t.start_mem_support)
    have edge : G.Adj u.val w.val := by
      rcases e with h|h|h
      · exact h.2.2
      · exact (hu h.1).elim
      · exact (hw h.1).elim
    obtain ⟨q,hs,hl⟩ := ih tail
    exact ⟨q.cons edge,by simp [hs],by simp [hl]⟩

omit [DecidableEq V] in
theorem close_two_ways {a w b c : V} {p : G.Walk w a} (hp : p.IsPath)
    (wa : w ≠ a) (bc : G.Adj b c) (ba : G.Adj b a) (ca : G.Adj c a)
    (hb : b ∉ p.support) (hc : c ∉ p.support) (bw : G.Adj b w) :
    p.length+2 ∈ G.cycleLengths ∧ p.length+3 ∈ G.cycleLengths := by
  refine ⟨close_via_outside hp wa hb bw ba,?_⟩
  simpa [Nat.add_assoc] using close_via_outside (hp.cons hb) ba.ne
    (show c ∉ (p.cons bw).support by simp [bc.ne.symm,hc]) bc.symm ca

omit [DecidableEq V] in
theorem contract_lengths {c : V} {a b : {v : V // v ≠ c}} (ab : G.Adj a.val b.val)
    (ac : G.Adj a.val c) (bc : G.Adj b.val c)
    (p : (contractTriangle G a b).Walk b a) (hp : p.IsPath) :
    p.length+1 ∈ G.cycleLengths ∧ p.length+2 ∈ G.cycleLengths := by
  have ne : b ≠ a := fun e => ab.ne (congrArg Subtype.val e.symm)
  generalize hstart : b = x at p
  cases p with
  | nil => exact (ne hstart).elim
  | @cons x w a' e t =>
    subst x
    have hs := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨q,supp,len⟩ := lift_tail t hs.2
    have hq : q.IsPath := by
      rw [Walk.isPath_def,supp,List.nodup_map_iff Subtype.val_injective]
      exact hs.1.support_nodup
    have hb : b.val ∉ q.support := by
      rw [supp,List.mem_map]
      rintro ⟨v,h,eq⟩
      exact hs.2 ((Subtype.ext eq : v=b) ▸ h)
    have hc : c ∉ q.support := by
      rw [supp,List.mem_map]
      rintro ⟨v,_,eq⟩
      exact v.property eq
    have first : w ≠ a ∧ (G.Adj b.val w.val ∨ G.Adj c w.val) := by
      rcases e with h|h|h
      · exact (h.1 rfl).elim
      · exact h.2.2
      · exact (h.2.1 rfl).elim
    have wa := fun eq => first.1 (Subtype.ext eq)
    rcases first.2 with bw|cw
    · simpa [len,Nat.add_assoc] using close_two_ways hq wa bc ab.symm ac.symm hb hc bw
    · simpa [len,Nat.add_assoc] using close_two_ways hq wa bc.symm ac.symm ab.symm hc hb cw

theorem cycles_of_unique_triangle_edge [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k) (rooted : RootedPathTheorem k)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (unique : ∀ v, G.Adj v b → G.Adj v c → v=a)
    (size : 4 ≤ Fintype.card {v : V // v ≠ c}) (two : IsTwoConn (G.induce {v | v ≠ c}))
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) :
    ∃ start, Run G.cycleLengths start 1 k := by
  classical
  let A : {v : V // v ≠ c} := ⟨a,ac.ne⟩
  let B : {v : V // v ≠ c} := ⟨b,bc.ne⟩
  let H := contractTriangle G A B
  have ne : B ≠ A := fun e => ab.ne (congrArg Subtype.val e.symm)
  have sub : G.induce {v | v ≠ c} ≤ addEdge H B A := by
    intro u v e
    by_cases ub : u=B
    · by_cases va : v=A
      · exact Or.inr ⟨ne,Or.inl ⟨ub,va⟩⟩
      · exact Or.inl (Or.inr (Or.inl ⟨ub,fun h => e.ne (ub.trans h.symm),va,Or.inl (ub ▸ e)⟩))
    · by_cases vb : v=B
      · by_cases ua : u=A
        · exact Or.inr ⟨ne,Or.inr ⟨ua,vb⟩⟩
        · exact Or.inl (Or.inr (Or.inr ⟨vb,ub,ua,Or.inl (vb ▸ e.symm)⟩))
      · exact Or.inl (Or.inl ⟨ub,vb,e⟩)
  have deg (u : {v : V // v ≠ c}) (ub : u ≠ B) (ua : u ≠ A) (ur : u.val ≠ r) :
      k ≤ H.degree u := (high _ ur).trans (contract_degree A B u ua ub
        (fun h₁ h₂ => ua (Subtype.ext (unique u.val h₁ h₂))))
  obtain ⟨s,d,step,run⟩ := rooted H B A ne size (two.1.mono sub)
    (fun v => (two.2 v).mono (fun _ _ e => sub e)) (by
      intro u v ub ua vb va uv
      by_cases h : u.val=r
      · exact Or.inr (deg v vb va fun e => uv (Subtype.ext (h.trans e.symm)))
      · exact Or.inl (deg u ub ua h))
  have both (i : ℕ) (hi : i<k-1) :
      s+d*i+1 ∈ G.cycleLengths ∧ s+d*i+2 ∈ G.cycleLengths := by
    obtain ⟨p,hp,hl,_⟩ := run i hi
    simpa only [hl] using contract_lengths (a := A) (b := B) ab ac bc p hp
  refine ⟨s+1,fun i hi => ?_⟩
  rcases step with rfl|rfl
  · by_cases h : i<k-1
    · convert (both i h).1 using 1; omega
    · convert (both (i-1) (by omega)).2 using 1; omega
  · by_cases h : i % 2=0
    · convert (both (i/2) (by omega)).1 using 1; omega
    · convert (both (i/2) (by omega)).2 using 1; omega

end DeanReduction

namespace DeanWeak
open SimpleGraph DeanSeparations DeanBlocks

theorem lift_reach {A B : Type} {H : SimpleGraph A} {D : SimpleGraph B}
    (f : A → B) (step : ∀ {u v}, H.Adj u v → D.Reachable (f u) (f v))
    {u v : A} (h : H.Reachable u v) : D.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih => exact (step e).trans ih

theorem two_connected_delete_away_subdivision {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {z c : V} (hz : TypeII G k z)
    (cz : c ≠ z) (nc : ¬ G.Adj z c) : IsTwoConn (G.induce {v | v ≠ c}) := by
  classical
  have conn := (typeII_two_connected G hz).2 c
  obtain ⟨x,y,xy,neigh,three,_⟩ := hz
  let H := smooth G z x y
  let C : Without z := ⟨c,cz⟩
  let X : Without C := ⟨x,fun h => nc ((neigh _).mpr (Or.inl (congrArg Subtype.val h.symm)))⟩
  let Y : Without C := ⟨y,fun h => nc ((neigh _).mpr (Or.inr (congrArg Subtype.val h.symm)))⟩
  let H' := H.induce {v | v ≠ C}
  have htwo : IsTwoConn H' := three.2.2 C
  let Z : Without c := ⟨z,Ne.symm cz⟩
  refine ⟨conn, fun w => ?_⟩
  let D := (G.induce {v | v ≠ c}).induce {v | v ≠ w}
  let f (v : Without C) : Without c := ⟨v.val.val,fun eq => v.property (Subtype.ext eq)⟩
  have fx : G.Adj z (f X).val := (neigh _).mpr (Or.inl rfl)
  have fy : G.Adj z (f Y).val := (neigh _).mpr (Or.inr rfl)
  have range (t : Without c) (tz : t ≠ Z) : ∃ v, f v=t :=
    ⟨⟨⟨t.val,fun e => tz (Subtype.ext e)⟩,fun e => t.property (congrArg Subtype.val e)⟩,Subtype.ext rfl⟩
  by_cases wz : w=Z
  · subst w
    let F (v : Without C) : Without Z := ⟨f v,fun e => v.val.property (congrArg Subtype.val e)⟩
    have base (r : Without C) (root : r=X ∨ r=Y) {u v : Without C}
        (ur : u ≠ r) (vr : v ≠ r) : D.Reachable (F u) (F v) := by
      let hom : H'.induce {s | s ≠ r} →g D := ⟨fun t => F t.val,by
        intro i j e
        rcases e with orig|⟨_,⟨ix,jy⟩|⟨iy,jx⟩⟩
        · exact orig
        · rcases root with rfl|rfl
          · exact (i.property (Subtype.ext ix)).elim
          · exact (j.property (Subtype.ext jy)).elim
        · rcases root with rfl|rfl
          · exact (j.property (Subtype.ext jx)).elim
          · exact (i.property (Subtype.ext iy)).elim⟩
      exact ((htwo.2 r) ⟨u,ur⟩ ⟨v,vr⟩).map hom
    have size : 4 ≤ Fintype.card (Without z) := by
      exact three.1

    have sz : 3 ≤ Fintype.card (Without C) := by
      change 3 ≤ Fintype.card {v : Without z // ¬ v=C}
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      omega
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {X,Y}) (t := Finset.univ)
      (by have := Finset.card_le_two (a := X) (b := Y); rw [Finset.card_univ]; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    have path (v : Without Z) : D.Reachable v (F p) := by
      obtain ⟨u,e⟩ := range v.val v.property
      have eq : F u=v := Subtype.ext e
      rw [← eq]
      by_cases ex : u=X
      · exact base Y (Or.inr rfl) (fun ey => xy (congrArg Subtype.val (ex.symm.trans ey))) hp.2
      · exact base X (Or.inl rfl) ex hp.1
    exact @Connected.mk _ D (fun u v => (path u).trans (path v).symm) ⟨F p⟩
  · obtain ⟨W,hW⟩ := range w wz
    let mid : Without w := ⟨Z,Ne.symm wz⟩
    let F (v : Without W) : Without w := ⟨f v.val,fun eq => v.property
      (Subtype.ext (Subtype.ext (congrArg (fun t : Without c => t.val) (eq.trans hW.symm))))⟩
    have step {i j : Without W} (e : (H'.induce {v | v ≠ W}).Adj i j) :
        D.Reachable (F i) (F j) := by
      rcases e with orig|⟨_,⟨ix,jy⟩|⟨iy,jx⟩⟩
      · exact (show D.Adj (F i) (F j) from orig).reachable
      · have ei : D.Adj mid (F i) := (neigh _).mpr (Or.inl (congrArg Subtype.val ix))
        have ej : D.Adj mid (F j) := (neigh _).mpr (Or.inr (congrArg Subtype.val jy))
        exact ei.symm.reachable.trans ej.reachable
      · have ei : D.Adj mid (F i) := (neigh _).mpr (Or.inr (congrArg Subtype.val iy))
        have ej : D.Adj mid (F j) := (neigh _).mpr (Or.inl (congrArg Subtype.val jx))
        exact ei.symm.reachable.trans ej.reachable
    have pick : ∃ t, D.Adj mid (F t) := by
      by_cases h : X=W
      · exact ⟨⟨Y,fun he => xy (congrArg Subtype.val (h.trans he.symm))⟩,fy⟩
      · exact ⟨⟨X,h⟩,fx⟩
    obtain ⟨t,et⟩ := pick
    have reach (v : Without w) : D.Reachable mid v := by
      by_cases vz : v.val=Z
      · exact (show v=mid from Subtype.ext vz) ▸ Reachable.refl _
      obtain ⟨u,e⟩ := range v.val vz
      let U : Without W := ⟨u,fun eq => v.property (e.symm.trans ((congrArg f eq).trans hW))⟩
      have eq : F U=v := Subtype.ext e
      exact eq ▸ et.reachable.trans (lift_reach F step ((htwo.2 W) t U))
    exact @Connected.mk _ D (fun u v => (reach u).symm.trans (reach v)) ⟨mid⟩

end DeanWeak

namespace DeanReduction
open SimpleGraph DeanPolygons DeanSeparations DeanWeak DeanProgressions

theorem weak_unique_triangle_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (rooted : RootedPathTheorem k) (weak : IsWeak G k) (size : 5 ≤ Fintype.card V)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (unique : ∀ v, G.Adj v b → G.Adj v c → v=a) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have sz (v : V) : 4 ≤ Fintype.card {w : V // w ≠ v} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  obtain ⟨r,high⟩ := second_degree G weak
  have useC (hc : DeanBlocks.IsTwoConn (G.induce {v | v ≠ c})) : ∃ m ∈ G.cycleLengths, k ∣ m := by
    obtain ⟨s,R⟩ := cycles_of_unique_triangle_edge hk rooted ab ac bc unique (sz c) hc r high
    exact divisible_of_consecutive (by omega : 0 < k) R
  rcases weak with ⟨three,_⟩|⟨z,hz⟩
  · exact useC (three.2.2 c)
  have two := typeII_two_connected G hz
  have highZ := (typeII_degrees G hz).2
  obtain ⟨x,y,xy,neigh,three,minD⟩ := hz
  have hz' : TypeII G k z := ⟨x,y,xy,neigh,three,minD⟩
  by_cases adj : G.Adj x.val y.val
  · exact triangle_at_cut (by omega) rooted G z two highZ x y adj neigh (sz z)
  have independent {u v : V} (zu : G.Adj z u) (zv : G.Adj z v) : ¬ G.Adj u v := by
    intro e
    rcases (neigh _).mp zu with h|h <;> rcases (neigh _).mp zv with h'|h'
    · exact e.ne (h.trans h'.symm)
    · exact adj (h ▸ h' ▸ e)
    · exact adj (h ▸ h' ▸ e.symm)
    · exact e.ne (h.trans h'.symm)
  by_cases zc : G.Adj z c
  · have zb : ¬ G.Adj z b := fun h => independent h zc bc
    have bz : b ≠ z := fun eq => independent (eq ▸ ab.symm) (eq ▸ bc) ac
    have del := two_connected_delete_away_subdivision G hz' bz zb
    obtain ⟨s,R⟩ := cycles_of_unique_triangle_edge hk rooted ac ab bc.symm
      (fun v h₁ h₂ => unique v h₂ h₁) (sz b) del r high
    exact divisible_of_consecutive (by omega) R
  · have cz : c ≠ z := fun eq => independent (eq ▸ ac.symm) (eq ▸ bc.symm) ab
    exact useC (two_connected_delete_away_subdivision G hz' cz zc)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanShortest DeanPolygons DeanProgressions DeanBlocks DeanSeparations DeanRootCores Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cycles_of_complete_core {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    {k loss : ℕ} (hk : 7 ≤ k) (hl : loss ≤ 2)
    (rooted : RootedPathTheorem (k-loss)) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (md : ∀ v, loss+1 ≤ G.degree v) (two : IsTwoConn G)
    (lossBound : ∀ a : {v : V // v ∉ p.support},
      G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + loss)
    (clique : G.IsClique (p.support.toFinset : Set V))
    (size : loss+3 ≤ p.support.toFinset.card) (outside : ∃ w, w ∉ p.support) :
    ∃ start, Run G.cycleLengths start 1 k := by
  classical
  let U := univ.filter (fun v => v ∉ p.support)
  have memU (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  obtain ⟨w,hw⟩ := outside
  let M : Set V := compIn G U w
  obtain ⟨A,ib,di,s,d,ds,F⟩ := component_family_of_loss G p hp hl lossBound hk rooted
    r high md two memU w ((memU _).mpr hw)
  let a := p.getVert (A false)
  let b := p.getVert (A true)
  let C := p.support.toFinset
  have ha : a ∈ C := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have hb : b ∈ C := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have ne : a ≠ b := fun h => di false ((boundary_of_cycle hp).inj _ (ib _) _ (ib _) h)
  have cl : CliqueCore G a (C.erase a) := ⟨notMem_erase _ _,
    fun _ hi _ hj neq => clique (mem_erase.mp hi).2 (mem_erase.mp hj).2 neq,
    fun _ hi => clique ha (mem_erase.mp hi).2 (Ne.symm (mem_erase.mp hi).1)⟩
  have outer : Run (Through G a b M) (s+2) d ((k-loss-2)+1) := by
    intro i hi
    obtain ⟨t,ht,le,supp⟩ := F false i (by omega)
    exact ⟨t,ht,le.trans (by omega),fun v hv => supp v hv⟩
  have inner : Run (Through G a b (C : Set V)) 1 1 (loss+2) := by
    intro i hi
    have bound : i < (C.erase a).card := by rw [card_erase_of_mem ha]; change loss+3 ≤ C.card at size; omega
    obtain ⟨t,ht,le,supp⟩ := cl.paths (mem_erase.mpr ⟨ne.symm,hb⟩) bound
    rw [insert_erase ha] at supp
    exact ⟨t,ht,le.trans (by omega),fun v hv => Or.inr (Or.inr (supp v hv))⟩
  have dis : Disjoint M (C : Set V) :=
    Set.disjoint_left.mpr (fun _ h h' => (memU _).mp (compIn_subset h) (List.mem_toFinset.mp h'))
  have add := fun (m : ℕ) (hm : m ∈ Through G a b M) (n : ℕ)
    (hn : n ∈ Through G a b (C : Set V)) => sum_through ne dis hm hn
  have extract {s : ℕ} (q : Run (insert 2 G.cycleLengths) s 1 k) (large : 3 ≤ s) :
      Run G.cycleLengths s 1 k := by
    intro i hi
    exact (q i hi).resolve_left (by change s+1*i ≠ 2; omega)
  rcases ds with rfl|rfl
  · refine ⟨s+2+1,extract (fun i hi => ?_) (by omega)⟩
    exact sum_same_step (t := loss+1) outer inner add i (by omega)
  · refine ⟨s+2+1,extract (fun i hi => ?_) (by omega)⟩
    exact sum_mixed_steps outer inner add i (by omega)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanWeak DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}

def four (a b c d : V) : ℕ → V
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem diamond {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : G.Adj a c) (bd : b ≠ d) : EarPolygon G 1 4 (four a b c d) := by
  let f := four a b c d
  have inj (i : ℕ) (hi : i<4) (j : ℕ) (hj : j<4) : f i=f j → i=j := by
    have := ab.ne; have := bc.ne; have := cd.ne; have := da.ne; have := ac.ne
    interval_cases i <;> interval_cases j <;> simp_all [f,four,ne_comm]
  have step (i : ℕ) (hi : i+1<4) : G.Adj (f i) (f (i+1)) := by
    have bound : i ≤ 2 := by omega
    interval_cases i <;> first | exact ab | exact bc | exact cd
  have base : BoundaryOrder G 2 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),
    fun i hi => step i (by omega),ab.symm⟩
  have tri : BoundaryOrder G 3 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),
    fun i hi => step i (by omega),ac.symm⟩
  have sq : BoundaryOrder G 4 f := ⟨by decide,inj,step,da⟩
  exact .grow (.grow (.edge base) tri (fun _ _ => rfl)) sq (fun _ _ => rfl)

theorem outside_four_clique [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {C : Finset V}
    (sz : 4 ≤ C.card) (cl : G.IsClique (C : Set V)) (small : ∀ f, ¬ EarPolygon G 1 5 f)
    {w : V} (out : w ∉ C) : (G.neighborFinset w ∩ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ab
  let T := (C.erase a).erase b
  obtain ⟨wa,ac⟩ := mem_inter.mp ha
  obtain ⟨wb,bc⟩ := mem_inter.mp hb
  have bt : b ∈ C.erase a := mem_erase.mpr ⟨Ne.symm ab,bc⟩
  have st : 2 ≤ T.card := by simp [T,card_erase_of_mem bt,card_erase_of_mem ac]; omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<T.card)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne st x
  have prop (z : V) (hz : z ∈ T) : z ≠ a ∧ z ≠ b ∧ z ∈ C :=
    ⟨(mem_erase.mp (mem_erase.mp hz).2).1,(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).2⟩
  obtain ⟨xa,xb,xc⟩ := prop x hx
  obtain ⟨ya,yb,yc⟩ := prop y hy
  have p := diamond (cl ac xc xa.symm) (cl xc yc yx.symm) (cl yc bc yb) (cl bc ac (Ne.symm ab))
    (cl ac yc ya.symm) xb
  have fresh : w ∉ vertexSet (four a x y b) 4 := by
    rintro ⟨i,hi,e⟩
    apply out
    rw [← e]
    interval_cases i <;> assumption
  obtain ⟨f,h⟩ := grow_on_edge p (i := 0) (by decide) fresh ((G.mem_neighborFinset _ _).mp wa).symm
    ((G.mem_neighborFinset _ _).mp wb).symm
  exact small f h

theorem weak_triangle_no_five {k : ℕ} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hk : 7 ≤ k) (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) (hw : IsWeak G k)
    (size : 5 ≤ Fintype.card V) (triangle : 3 ∈ G.cycleLengths)
    (small : ∀ f, ¬ EarPolygon G 1 5 f) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  obtain ⟨f,p⟩ := ear_of_cycle (d := 1) triangle
  let a := f 0
  let b := f 1
  let c := f 2
  have ab : G.Adj a b := p.boundary.step 0 (by decide)
  have bc : G.Adj b c := p.boundary.step 1 (by decide)
  have ca : G.Adj c a := p.boundary.close
  by_cases lone : ∀ v, G.Adj v a → G.Adj v c → v=b
  · exact weak_unique_triangle_edge G (by omega) (rooted k (by omega)) hw size ab.symm bc ca.symm lone
  push Not at lone
  obtain ⟨d,da,dc,db⟩ := lone
  have q := diamond ab bc dc.symm da ca.symm db.symm
  by_cases bd : G.Adj b d
  · let C : Finset V := {a,b,c,d}
    have ac : a ≠ c := ca.ne.symm
    have ad : a ≠ d := da.ne.symm
    have cd : c ≠ d := dc.ne.symm
    have sc : C.card=4 := by simp [C,ab.ne,ac,ad,bc.ne,bd.ne,cd]
    have cl : G.IsClique (C : Set V) := by
      intro u hu v hv ne
      simp only [C,mem_coe,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
        first | contradiction | assumption | apply Adj.symm; assumption
    let t : G.Walk a a := .cons ab (.cons bc (.cons dc.symm da.toWalk))
    have ht : t.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · simp [t,Walk.cons_isPath_iff,Adj.toWalk,ab.ne.symm,bc.ne,bd.ne,ca.ne,cd,da.ne]
      · simp [t,Adj.toWalk]
    have eq : t.support.toFinset=C := by ext v; simp [t,C,Adj.toWalk]; tauto
    have lower (v : {v : V // v ∉ t.support}) :
        G.degree v.val ≤ (G.induce {v | v ∉ t.support}).degree v+1 := by
      let T := {v : V | v ∉ t.support}
      let D := G.induce T
      let e := Function.Embedding.subtype (· ∈ T)
      have sub : G.neighborFinset v.val ⊆ (D.neighborFinset v).map e ∪ (G.neighborFinset v.val ∩ C) := by
        intro w h
        by_cases wc : w ∈ C
        · exact mem_union_right _ (mem_inter.mpr ⟨h,wc⟩)
        · have wt : w ∈ T := fun h => wc (eq ▸ List.mem_toFinset.mpr h)
          exact mem_union_left _ (mem_map.mpr ⟨⟨w,wt⟩,(D.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h),rfl⟩)
      have h := (card_le_card sub).trans (card_union_le ..)
      rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
      have o : v.val ∉ C := fun h => v.property (List.mem_toFinset.mp (eq ▸ h))
      have := outside_four_clique sc.ge cl small o
      change G.degree v.val ≤ D.degree v+1
      omega
    obtain ⟨r,high⟩ := second_degree G hw
    have two := two_connected G hw
    obtain ⟨w,_,wc⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ)
      (by rw [sc,card_univ]; omega)
    obtain ⟨s,R⟩ := cycles_of_complete_core t ht hk (loss := 1) (by decide) (rooted (k-1) (by omega))
      r high (two_le_degree (by omega) two) two lower (eq ▸ cl) (by rw [eq,sc])
      ⟨w,fun h => wc (eq ▸ List.mem_toFinset.mpr h)⟩
    exact divisible_of_consecutive (by omega) R
  · apply weak_unique_triangle_edge G (by omega) (rooted k (by omega)) hw size ca bc.symm ab
    intro v va vb
    by_contra miss
    have outside : v ∉ vertexSet (four a b c d) 4 := by
      rintro ⟨i,hi,e⟩
      interval_cases i
      · exact va.ne e.symm
      · exact vb.ne e.symm
      · exact miss e.symm
      · change d=v at e
        exact bd (e ▸ vb.symm)
    obtain ⟨f,h⟩ := grow_on_edge q (i := 1) (by decide) outside vb.symm va.symm
    exact small f h

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem saturated_boundary_covers_pair {n : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g) {u : V} (fresh : u ∉ vertexSet f n)
    (full : 2*((range n).filter (fun i => G.Adj u (f i))).card=n) {i : ℕ} (hi : i+1<n) :
    G.Adj u (f i) ∨ G.Adj u (f (i+1)) := by
  classical
  let A := (range n).filter (fun i => G.Adj u (f i))
  let prev (j : ℕ) := if j=0 then n-1 else j-1
  have hn := p.boundary.size
  have form (j : ℕ) (hj : j<n) : (n-1+j) % n=prev j := by
    dsimp [prev]
    split_ifs with e
    · simp [e,Nat.mod_eq_of_lt (show n-1<n by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inj : Set.InjOn prev (↑A : Set ℕ) := by
    intro a ha b hb eq
    have := mem_range.mp (mem_filter.mp ha).1
    have := mem_range.mp (mem_filter.mp hb).1
    unfold prev at eq
    split_ifs at eq <;> omega
  have sub : A.image prev ⊆ range n \ A := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have vlt := mem_range.mp h
    refine mem_sdiff.mpr ⟨mem_range.mpr (by dsimp [prev]; split <;> omega),fun h => ?_⟩
    obtain ⟨g,q⟩ := grow_on_edge p vlt fresh e.symm (form v vlt ▸ (mem_filter.mp h).2.symm)
    exact maximal g q
  have eq : A.image prev = range n \ A := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,card_sdiff_of_subset (filter_subset ..),card_range]
    change 2*A.card=n at full
    change n-A.card ≤ A.card
    omega
  by_cases a : G.Adj u (f i)
  · exact Or.inl a
  have miss : i ∈ range n \ A := mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h => a (mem_filter.mp h).2⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp (eq ▸ miss)
  have jt := mem_range.mp (mem_filter.mp hj).1
  have ji : j=i+1 := by dsimp [prev] at e; split_ifs at e <;> omega
  exact Or.inr (ji ▸ (mem_filter.mp hj).2)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem saturated_component_cycles {q : ℕ} (hq : 3 ≤ q) {f : ℕ → V}
    (p : EarPolygon G 1 (2*q) f) {M : Set V} (dis : Disjoint M (vertexSet f (2*q)))
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (ne : u ≠ w) (ew : G.Adj w (f 0))
    (eu : G.Adj u (f 1) ∨ (G.Adj u (f 0) ∧ G.Adj u (f 2)))
    (outer : Admissible (Through G u w M) q) : ∃ start, Run G.cycleLengths start 1 (2*q+1) := by
  let C := vertexSet f (2*q)
  have add {j l m : ℕ} (hj : j=1 ∨ j=2) (e : G.Adj u (f j)) (range : j ≤ l ∧ l ≤ 2*q-j)
      (ext : m ∈ Through G u w M) : m+(l+2) ∈ G.cycleLengths := by
    have hr : PairRange (2*q) 1 (j-0) l := by
      unfold PairRange
      rw [Nat.sub_zero]
      exact ⟨(min_le_left ..).trans range.1,range.2.trans (le_max_right ..),(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
    have path := (p.pair_paths (Or.inl rfl) (by omega : 0<j) (by omega) hr).rev
    obtain ⟨t,ht,le,supp⟩ := with_attachments path e ew
      (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) ne
    exact (sum_through ne dis ext ⟨t,ht,le,supp⟩).resolve_left (by change m+(l+2) ≠ 2; omega)
  obtain ⟨a,d,step,R⟩ := outer
  rcases eu with e|⟨e₀,e₂⟩
  · have run (i : ℕ) (hi : i<q) (j : ℕ) (hj : j<2*q-1) :=
      add (l := j+1) (Or.inl rfl) e ⟨by omega,by omega⟩ (R i hi)
    refine ⟨a+3,fun i hi => ?_⟩
    rcases step with rfl|rfl
    · let s := min i (q-1)
      have hs : s ≤ q-1 := Nat.min_le_right ..
      have hsi : s ≤ i := Nat.min_le_left ..
      convert run s (by omega) (i-s) (by dsimp [s]; omega) using 1; omega
    · let s := min (i/2) (q-1)
      have hs : s ≤ q-1 := Nat.min_le_right ..
      have hsi : s ≤ i/2 := Nat.min_le_left ..
      convert run s (by omega) (i-2*s) (by dsimp [s]; omega) using 1; omega
  · have run (i : ℕ) (hi : i<q) (j : ℕ) (hj : j<2*q-3) :=
      add (l := j+2) (Or.inr rfl) e₂ ⟨by omega,by omega⟩ (R i hi)
    rcases step with rfl|rfl
    · have short : 2 ∈ Through G u w C := by
        let t := e₀.toWalk.append ew.symm.toWalk
        refine ⟨t,?_,by simp [t,Adj.toWalk],?_⟩
        · simp [t,Adj.toWalk,Walk.cons_isPath_iff,ne,e₀.ne,ew.ne.symm]
        · intro v hv
          simp only [t,Adj.toWalk,Walk.cons_append,Walk.nil_append,Walk.support_cons,Walk.support_nil,
            List.mem_cons,List.not_mem_nil,or_false] at hv
          exact hv.elim Or.inl (fun h => h.elim (fun eq => Or.inr (Or.inr ⟨0,by omega,eq.symm⟩)) (fun eq => Or.inr (Or.inl eq)))
      refine ⟨a+2,fun i hi => ?_⟩
      by_cases early : i<2
      · have ext := R i (by omega)
        have pos : 0<a+1*i := by
          obtain ⟨t,_,hl,_⟩ := ext
          rw [← hl]
          exact Nat.pos_of_ne_zero (fun h => ne ((Walk.exists_length_eq_zero_iff).mp ⟨t,h⟩))
        convert (sum_through ne dis ext short).resolve_left (by change a+1*i+2 ≠ 2; omega) using 1; omega
      · let s := min (i-2) (q-1)
        have hs : s ≤ q-1 := Nat.min_le_right ..
        have hsi : s ≤ i-2 := Nat.min_le_left ..
        convert run s (by omega) (i-2-s) (by dsimp [s]; omega) using 1; omega
    · refine ⟨a+4,fun i hi => ?_⟩
      let s := min (i/2) (q-1)
      have hs : s ≤ q-1 := Nat.min_le_right ..
      have hsi : s ≤ i/2 := Nat.min_le_left ..
      convert run s (by omega) (i-2*s) (by dsimp [s]; omega) using 1; omega

theorem rotate_saturated [Fintype V] {q : ℕ} (hq : 3 ≤ q) {f : ℕ → V}
    (p : EarPolygon G 1 (2*q) f) (maximal : ∀ g, ¬ EarPolygon G 1 (2*q+1) g)
    {M : Set V} (dis : Disjoint M (vertexSet f (2*q))) {u w : V} (hu : u ∈ M)
    {i : ℕ} (hi : i<2*q) (edge : G.Adj w (f i))
    (C : Finset V) (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f (2*q)) (cardC : C.card=2*q)
    (ct : (G.neighborFinset u ∩ C).card=q) :
    ∃ g, EarPolygon G 1 (2*q) g ∧ Disjoint M (vertexSet g (2*q)) ∧ G.Adj w (g 0) ∧
      (G.Adj u (g 1) ∨ (G.Adj u (g 0) ∧ G.Adj u (g 2))) := by
  classical
  let g := fun j => f ((j+i) % (2*q))
  have P : EarPolygon G 1 (2*q) g := .rotate p i hi (by intros; rfl)
  have subset : (range (2*q)).image g ⊆ C := by
    rintro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (hc _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have inj : Set.InjOn g (↑(range (2*q)) : Set ℕ) := fun a ha b hb =>
    P.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb)
  have cover := eq_of_subset_of_card_le subset (by rw [card_image_of_injOn inj,card_range,cardC])
  have eq : ((range (2*q)).filter (fun j => G.Adj u (g j))).image g = G.neighborFinset u ∩ C := by
    ext v
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,subset (mem_image.mpr ⟨_,hj,rfl⟩)⟩
    · intro h
      obtain ⟨e,c⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (cover ▸ c)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(G.mem_neighborFinset _ _).mp e⟩,rfl⟩
  have full := congrArg Finset.card eq
  rw [card_image_of_injOn (inj.mono (by exact filter_subset ..)),ct] at full
  have dis' : Disjoint M (vertexSet g (2*q)) := Set.disjoint_left.mpr (fun v vm h => by
    obtain ⟨j,hj,rfl⟩ := h
    exact Set.disjoint_left.mp dis vm ((hc _).mp (subset (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))))
  have adjacent {i : ℕ} (h : i+1<2*q) := saturated_boundary_covers_pair P maximal (Set.disjoint_left.mp dis' hu) (by rw [full]) h
  have E : G.Adj w (g 0) := by simpa [g,Nat.mod_eq_of_lt hi] using edge
  have which : G.Adj u (g 1) ∨ (G.Adj u (g 0) ∧ G.Adj u (g 2)) := by
    by_cases e : G.Adj u (g 1)
    · exact Or.inl e
    · exact Or.inr ⟨(adjacent (i := 0) (by omega)).resolve_right e,
        (adjacent (i := 1) (by omega)).resolve_left e⟩
  exact ⟨g,P,dis',E,which⟩

theorem close_saturated_pivot [Fintype V] {k n : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (hn : 5 ≤ n) (ord : n<k) (odd : Odd k) (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    {M : Set V} (dis : Disjoint M (vertexSet f n)) {u w : V} (hu : u ∈ M) (hw : w ∈ M)
    (ne : u ≠ w) {i : ℕ} (hi : i<n) (edge : G.Adj w (f i))
    (C : Finset V) (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f n) (cardC : C.card=n)
    (heavy : k-3 < 2*(G.neighborFinset u ∩ C).card)
    (bound : 2*(G.neighborFinset u ∩ C).card ≤ n)
    (F : Admissible (Through G u w M) (k-(G.neighborFinset u ∩ C).card-1)) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  obtain ⟨q,qk⟩ := odd
  have en : n=2*q := by omega
  have ct : (G.neighborFinset u ∩ C).card=q := by omega
  rcases en with rfl
  obtain ⟨g,P,dis',E,which⟩ := rotate_saturated (by omega) p maximal dis hu hi edge C hc cardC ct
  have count : k-(G.neighborFinset u ∩ C).card-1=q := by omega
  obtain ⟨s,R⟩ := saturated_component_cycles (by omega) P dis' hu hw ne E which (count ▸ F)
  exact divisible_of_consecutive (by omega : 0<k) (fun i hi => R i (by omega))

theorem six_short_exterior [Fintype V] {f : ℕ → V} (p : EarPolygon G 1 6 f)
    (maximal : ∀ g, ¬ EarPolygon G 1 7 g) (C : Finset V)
    (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f 6) (cardC : C.card=6) {u w : V}
    (hu : u ∉ C) (hw : w ∉ C) (ne : u ≠ w) (ct : (G.neighborFinset u ∩ C).card=3)
    {i : ℕ} (hi : i<6) (ew : G.Adj w (f i)) {l : ℕ} (hl : l=1 ∨ l=2)
    (route : l ∈ Through G u w (↑C : Set V)ᶜ) : 7 ∈ G.cycleLengths := by
  have dis : Disjoint (↑C : Set V)ᶜ (vertexSet f 6) :=
    Set.disjoint_left.mpr (fun v a b => a ((hc _).mpr b))
  obtain ⟨g,q,sep,E,which⟩ := rotate_saturated (q := 3) (by decide) p maximal dis hu hi ew C hc cardC ct
  have finish {j : ℕ} (jok : j=1 ∨ j=2) (adj : G.Adj u (g j)) : 7 ∈ G.cycleLengths := by
    have range : PairRange 6 1 (j-0) (5-l) := by
      rcases jok with rfl|rfl <;> rcases hl with rfl|rfl <;> unfold PairRange <;> decide
    have arc := (q.pair_paths (Or.inl rfl) (by omega : 0<j) (by omega) range).rev
    obtain ⟨t,ht,len,supp⟩ := with_attachments arc adj E (Set.disjoint_left.mp sep hu)
      (Set.disjoint_left.mp sep hw) ne
    have sum := sum_through ne sep route ⟨t,ht,len,supp⟩
    have eq : l+(5-l+2)=7 := by omega
    rw [eq] at sum
    exact sum.resolve_left (by decide)
  exact which.elim (fun h => finish (Or.inl rfl) h) (fun h => finish (Or.inr rfl) h.2)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem adjacent_boundary_cycles {n k L : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (hn : 5 ≤ n) (counts : L+3 ≤ n) (order : n ≤ k) {M : Set V} (dis : Disjoint M (vertexSet f n))
    {u v : V} (hu : u ∈ M) (hv : v ∈ M) (ne : u ≠ v) {j : ℕ} (hj : j=1 ∨ j=n-1)
    (eu : G.Adj u (f 0)) (ev : G.Adj v (f j)) (outer : Admissible (Through G u v M) (k-L-1)) :
    ∃ start, Run G.cycleLengths start 1 k := by
  classical
  let C := vertexSet f n
  have path (i : ℕ) (hi : i < n-1) : PathIn G C (f 0) (f j) (i+1) := by
    apply p.pair_paths (Or.inl rfl) (i := 0) (j := j) (by omega) (by omega)
    have h : j=1 ∨ j=n-1 := hj
    rcases h with h|h
    · change min (j-0) (n-(j-0)) ≤ i+1 ∧ i+1 ≤ max (j-0) (n-(j-0)) ∧ _
      rw [h,Nat.sub_zero,min_eq_left (by omega),max_eq_right (by omega)]
      exact ⟨by omega,by omega,(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
    · change min (j-0) (n-(j-0)) ≤ i+1 ∧ i+1 ≤ max (j-0) (n-(j-0)) ∧ _
      rw [h,Nat.sub_zero,show n-(n-1)=1 by omega,min_eq_right (by omega),max_eq_left (by omega)]
      exact ⟨by omega,by omega,(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
  have inside : Run {l | l ∈ Through G u v C ∧ 3 ≤ l} 3 1 ((n-3)+2) := by
    intro i hi
    obtain ⟨w,hw,len,s⟩ := with_attachments (path i (by omega)) eu ev
      (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hv) ne
    exact ⟨⟨w,hw,len.trans (by omega),s⟩,by omega⟩
  obtain ⟨a,d,step,run⟩ := outer
  have run' : Run (Through G u v M) a d ((k-L-2)+1) := fun i h => run i (by omega)
  have add (x : ℕ) (hx : x ∈ Through G u v M) (y : ℕ) (hy : y ∈ {l | l ∈ Through G u v C ∧ 3 ≤ l}) :
      x+y ∈ G.cycleLengths :=
    (sum_through ne dis hx hy.1).resolve_left (fun h => by change x+y=2 at h; have := hy.2; omega)
  rcases step with rfl|rfl
  · refine ⟨_,fun i hi => sum_same_step (t := n-3+1) run' inside add i (by omega)⟩
  · exact ⟨_,fun i hi => sum_mixed_steps run' inside add i (by omega)⟩

theorem weak_trigonal_large_core_by_components {k n : ℕ} (hk : 7 ≤ k) {f : ℕ → V}
    (p : EarPolygon G 1 n f) (hn : 5 ≤ n) (nk : n < k)
    (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G)
    (reduced : 5 ≤ k-n/2 ∨ ∀ w ∉ vertexSet f n, w ≠ r →
      (G.neighborFinset w ∩ (range n).image f).card ≤ k-5)
    (dense : ∀ {M : Set V}, Disjoint M (vertexSet f n) → ∀ {u w : V}, u ∈ M → w ∈ M → u ≠ w →
      ∀ {i : ℕ}, i<n → G.Adj w (f i) → ∀ C : Finset V, (∀ v, v ∈ C ↔ v ∈ vertexSet f n) → C.card=n →
      k-3 < 2*(G.neighborFinset u ∩ C).card → 2*(G.neighborFinset u ∩ C).card ≤ n →
      Admissible (Through G u w M) (k-(G.neighborFinset u ∩ C).card-1) → ∃ m ∈ G.cycleLengths, k ∣ m)
    (separated : ∀ M N : Set V, Disjoint M N → Disjoint M (vertexSet f n) → Disjoint N (vertexSet f n) →
      ComponentPaths G M n f ((k-(k-3)/2-3)+2) → ComponentPaths G N n f ((k-(k-3)/2-3)+2) →
      ∃ m ∈ G.cycleLengths, k ∣ m) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  by_cases noCycle : ∃ m ∈ G.cycleLengths, k ∣ m
  · exact noCycle
  let C := (range n).image f
  let U := univ \ C
  have memC {v : V} : v ∈ C ↔ v ∈ vertexSet f n := by simp [C,vertexSet]
  have image {i : ℕ} (hi : i<n) : f i ∈ C := memC.mpr ⟨i,hi,rfl⟩
  have inj : Set.InjOn f (↑(range n) : Set ℕ) := fun i hi j hj => p.boundary.inj _ (mem_range.mp hi) _ (mem_range.mp hj)
  have cardC : C.card=n := by simp [C,card_image_of_injOn inj]
  have out {v : V} : v ∈ U ↔ v ∉ C := by simp [U]
  let loss (w : V) := (G.neighborFinset w ∩ C).card
  have bound {w : V} (hw : w ∈ U) : loss w ≤ n/2 := by
    let S := (range n).filter (fun i => G.Adj w (f i))
    have eq : S.image f = G.neighborFinset w ∩ C := by
      ext v
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi,e⟩ := mem_filter.mp hi
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,image (mem_range.mp hi)⟩
      · intro h
        obtain ⟨a,b⟩ := mem_inter.mp h
        obtain ⟨i,hi,rfl⟩ := memC.mp b
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(G.mem_neighborFinset _ _).mp a⟩,rfl⟩
    have b := maximal_trigonal_neighbors p maximal (fun h => (out.mp hw) (memC.mpr h))
    change 2*S.card ≤ n at b
    change (G.neighborFinset w ∩ C).card ≤ n/2
    rw [← eq,card_image_of_injOn (inj.mono (show (S : Set ℕ) ⊆ ↑(range n) from filter_subset ..))]
    omega
  let L := min (n/2) (k-5)
  have safe : 5 ≤ k-L := by dsimp [L]; omega
  have limit {v : V} (hv : v ∈ U) (vr : v ≠ r) : loss v ≤ L := by
    apply le_min (bound hv)
    rcases reduced with h|h
    · have := bound hv
      omega
    · exact h _ (fun h => (out.mp hv) (memC.mpr h)) vr
  have select (c u : V) (hc : c ∈ C) (hr : c ≠ r) (un : ¬ G.Adj c u) : ∃ w ∈ U, w ≠ r ∧ w ≠ u ∧ G.Adj c w := by
    by_contra! no
    have sub : G.neighborFinset c ⊆ insert r (C.erase c) := by
      intro w hw
      have e := (G.mem_neighborFinset _ _).mp hw
      by_cases wc : w ∈ C
      · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,wc⟩)
      · by_cases wr : w=r
        · simp [wr]
        · by_cases wu : w=u
          · exact (un (wu ▸ e)).elim
          · exact (no w (out.mpr wc) wr wu e).elim
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [card_erase_of_mem hc,cardC] at h
    rw [card_neighborFinset_eq_degree] at h
    have := high c hr
    omega
  have base : ∃ w ∈ U, w ≠ r := by
    have pick : ∃ c ∈ C, c ≠ r := exists_mem_ne (by omega : 2 ≤ C.card) r
    obtain ⟨c,hc,cr⟩ := pick
    obtain ⟨w,hw,wr,_⟩ := select c c hc cr (fun h => h.ne rfl)
    exact ⟨w,hw,wr⟩
  obtain ⟨w,hw,wr⟩ := base
  let M := compIn G U w
  have boundary (a x : V) (hx : x ∈ compIn G U a) (y : V) (hy : y ∉ compIn G U a)
      (e : G.Adj x y) : y ∈ C := by
    by_contra miss
    exact compIn_no_edge_out hx (out.mpr miss) hy e
  have sep (a : V) : Disjoint (compIn G U a : Set V) (C : Set V) :=
    Set.disjoint_left.mpr (fun _ h => out.mp (compIn_subset h))
  have sep' (a : V) : Disjoint (compIn G U a : Set V) (vertexSet f n) :=
    Set.disjoint_left.mpr (fun _ h hv => Set.disjoint_left.mp (sep a) h (memC.mpr hv))
  have pivot (a : V) (ha : a ∈ U) (ar : a ≠ r) :=
    component_pivot_at_reduced_degree G C (f 0) (image (by omega)) two
      (k := k) (L := L) (by omega) r high (compIn G U a : Set V) (connected_induce_compIn ha)
      (sep a) (boundary a) ⟨a,self_mem_compIn ha,ar⟩ (fun _ h vr => limit (compIn_subset h) vr)
      (fun j _ hj => rooted (k-j) (by omega))
  have make (a : V) (ha : a ∈ U) (ar : a ≠ r) : ComponentPaths G (compIn G U a : Set V) n f
      ((k-(k-3)/2-3)+2) := by
    obtain ⟨u,hum,pos,F⟩ := pivot a ha ar
    obtain ⟨t,ht⟩ := card_pos.mp pos
    obtain ⟨ut,tc⟩ := mem_inter.mp ht
    have sz : 2 ≤ (compIn G U a).card := by
      by_contra! one
      have am := self_mem_compIn (G := G) ha
      have sub : G.neighborFinset a ⊆ C := by
        intro v hv
        apply boundary a a am v _ ((G.mem_neighborFinset _ _).mp hv)
        intro vm
        exact ((G.mem_neighborFinset _ _).mp hv).ne (card_le_one.mp (by omega) _ am _ vm)
      have := card_le_card sub
      rw [card_neighborFinset_eq_degree,cardC] at this
      have := high a ar
      omega
    have manageable : (G.neighborFinset u ∩ C).card ≤ (k-3)/2 := by
      by_contra! heavy
      have bigOut : ∃ v ∉ compIn G U a, v ≠ t := by
        by_cases e : f 0=t
        · exact ⟨f 1,fun h => Set.disjoint_left.mp (sep a) h (image (by omega)),fun h => by
            have := p.boundary.inj 0 (by omega) 1 (by omega) (e.trans h.symm)
            omega⟩
        · exact ⟨f 0,fun h => Set.disjoint_left.mp (sep a) h (image (by omega)),e⟩
      obtain ⟨v,vm,_,_,b,bm,vu,_,_,vb⟩ := disjoint_attachment_edges two (compIn G U a)
        hum (fun h => Set.disjoint_left.mp (sep a) h tc) ((G.mem_neighborFinset _ _).mp ut)
        (exists_mem_ne sz u) bigOut
      obtain ⟨i,hi,e⟩ := memC.mp (boundary a v vm b bm vb)
      have b := bound (compIn_subset hum)
      change (G.neighborFinset u ∩ C).card ≤ n/2 at b
      exact noCycle (dense (sep' a) hum vm vu.symm hi
        (e ▸ vb) C (fun _ => memC) cardC (by omega) (by omega) (F v vm vu.symm))
    apply component_paths_from_pivot two p.boundary _ (sep' a)
      (fun v hv w hw e => memC.mp (boundary a v hv w hw e)) sz hum
      (fun h => Set.disjoint_left.mp (sep a) h tc) ((G.mem_neighborFinset _ _).mp ut)
    intro v hv ne
    obtain ⟨s,d,step,R⟩ := F v hv ne
    have b := bound (compIn_subset hum)
    change (G.neighborFinset u ∩ C).card ≤ _ at b
    exact ⟨s,d,step,fun i hi => R i (by omega)⟩
  by_cases extra : ∃ a ∈ U, a ≠ r ∧ a ∉ M
  · obtain ⟨a,ha,ar,am⟩ := extra
    have dis : Disjoint (M : Set V) (compIn G U a : Set V) := by
      apply Set.disjoint_left.mpr
      intro v vm hv
      obtain ⟨_,t,inside⟩ := mem_compIn_iff.mp hv
      exact am (walk_in_U_stays_in_compIn vm t.reverse (fun x hx => inside x (by simpa using hx))
        a t.reverse.end_mem_support)
    exact separated _ _ dis (sep' w) (sep' a) (make w hw wr) (make a ha ar)
  obtain ⟨u,um,pos,F⟩ := pivot w hw wr
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨ua,ac⟩ := mem_inter.mp ha
  obtain ⟨i,hi,ei⟩ := memC.mp ac
  let g := fun j => f ((j+i) % n)
  have q : EarPolygon G 1 n g := .rotate p i hi (by intros; rfl)
  have gc (j : ℕ) : g j ∈ C := image (Nat.mod_lt _ (by omega))
  have e0 : G.Adj u (g 0) := by
    simpa [g,Nat.mod_eq_of_lt hi,ei] using (G.mem_neighborFinset _ _).mp ua
  have pick : ∃ j, (j=1 ∨ j=n-1) ∧ g j ≠ r := by
    by_cases h : g 1=r
    · exact ⟨n-1,Or.inr rfl,fun eq => by
        have := q.boundary.inj 1 (by omega) (n-1) (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨j,hj,jr⟩ := pick
  have notU : ¬ G.Adj (g j) u := by
    intro ej
    have fresh : u ∉ vertexSet g n := by
      rintro ⟨h,_,e⟩
      exact Set.disjoint_left.mp (sep w) um (e ▸ gc h)
    rcases hj with h|h
    · obtain ⟨t,ht⟩ := grow_on_edge q (i := 1) (by omega) fresh (h ▸ ej)
        (by simpa [show n-1+1=n by omega] using e0.symm)
      exact maximal t ht
    · obtain ⟨t,ht⟩ := grow_on_edge q (i := 0) (by omega) fresh e0.symm
        (by simpa [Nat.mod_eq_of_lt (by omega : n-1<n),h] using ej)
      exact maximal t ht
  obtain ⟨v,vU,vr,vu,ev⟩ := select (g j) u (gc j) jr notU
  have vm : v ∈ M := by by_contra miss; exact extra ⟨v,vU,vr,miss⟩
  have dis : Disjoint (M : Set V) (vertexSet g n) := Set.disjoint_left.mpr
    (fun v h ⟨j,_,e⟩ => Set.disjoint_left.mp (sep w) h (e ▸ gc j))
  have b := bound (compIn_subset um)
  change (G.neighborFinset u ∩ C).card ≤ n/2 at b
  obtain ⟨s,R⟩ := adjacent_boundary_cycles q hn (by omega) (by omega : n ≤ k) dis um vm vu.symm hj
    e0 ev.symm (F v vm vu.symm)
  exact divisible_of_consecutive (by omega) R

theorem weak_trigonal_large_core {k n : ℕ} (hk : 7 ≤ k) {f : ℕ → V}
    (p : EarPolygon G 1 n f) (hn : 5 ≤ n) (nk : n < k)
    (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G)
    (reduced : 5 ≤ k-n/2 ∨ ∀ w ∉ vertexSet f n, w ≠ r →
      (G.neighborFinset w ∩ (range n).image f).card ≤ k-5)
    (ho : Odd k) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  apply weak_trigonal_large_core_by_components hk p hn nk maximal rooted r high two reduced
    (fun {_} dis {_ _} hu hw ne {_} hi e C hc card heavy bound F => close_saturated_pivot p hn nk ho maximal dis hu hw ne hi e C hc card heavy bound F)
  intro M N dis sm sn F H
  obtain ⟨s,d,step,R⟩ := component_path_sum p.boundary dis sm sn F H
  have := Nat.odd_iff.mp ho
  exact divisible_of_odd_admissible ho ⟨s,d,step,fun i hi => R i (by omega)⟩

theorem six_finish_routes {f : ℕ → V} (p : EarPolygon G 1 6 f)
    (maximal : ∀ g, ¬ EarPolygon G 1 7 g) (C M : Finset V)
    (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f 6) (cardC : C.card=6) (dis : Disjoint M C)
    {s t a b : V} (sout : s ∉ C) (sM : s ∉ M) (tM : t ∉ M) (st : s ≠ t)
    (am : a ∈ M) (bm : b ∈ M) (sa : G.Adj s a) (bt : G.Adj b t)
    (sat : (G.neighborFinset s ∩ C).card=3)
    (endpt : t ∈ C ∨ (t ∉ C ∧ ∃ i<6, G.Adj t (f i)))
    (F : Admissible (Through G a b (M : Set V)) 3) : ∃ m ∈ G.cycleLengths, 7 ∣ m := by
  classical
  let T := (↑C : Set V)ᶜ
  have sep : Disjoint T (vertexSet f 6) := Set.disjoint_left.mpr (fun v h e => h ((hc v).mpr e))
  have sc : s ∈ T := sout
  have bound (v : V) (vm : v ∈ M) : v ∈ T := Finset.disjoint_left.mp dis vm
  obtain ⟨start,d,step,R⟩ := F
  have inside (i : ℕ) (hi : i<3) : PathIn G (M : Set V) a b (start+d*i) := by
    obtain ⟨w,hw,len,S⟩ := R i hi
    refine ⟨w,hw,len,fun v hv => ?_⟩
    rcases S v hv with h|h|h
    · exact h ▸ am
    · exact h ▸ bm
    · exact h
  have close {v : V} (vT : v ∈ T) (sv : s ≠ v) {j : ℕ} (hj : j<6) (e : G.Adj v (f j))
      (family : Admissible (Through G s v T) 3) := close_saturated_pivot (k := 7) p
        (by decide) (by decide) (by decide) maximal sep sc vT sv hj e C hc cardC
        (by omega) (by omega) (by simpa only [sat] using family)
  rcases endpt with tc|⟨tc,j,hj,e⟩
  · obtain ⟨j,hj,eq⟩ := (hc _).mp tc
    apply close (bound b bm) (fun h => sM (h ▸ bm)) hj (eq ▸ bt)
    refine ⟨start+1,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,len,S⟩ := inside i hi
    refine ⟨w.cons sa,hw.cons (fun h => sM (S _ h)),by simp [len]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (bound _ (S _ h)))
  · apply close tc st hj e
    refine ⟨start+2,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,len,S⟩ := with_attachments (inside i hi) sa bt.symm sM tM st
    refine ⟨w,hw,len.trans (by omega),fun v hv => ?_⟩
    exact (S v hv).imp_right (fun h => h.imp_right (fun h => bound _ h))

set_option maxHeartbeats 900000 in
theorem weak_six_saturated {f : ℕ → V} (p : EarPolygon G 1 6 f)
    (maximal : ∀ g, ¬ EarPolygon G 1 7 g) (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (r : V) (high : ∀ v ≠ r, 7 ≤ G.degree v) (two : IsTwoConn G)
    {s : V} (fresh : s ∉ vertexSet f 6) (sr : s ≠ r)
    (sat : (G.neighborFinset s ∩ (range 6).image f).card=3) :
    ∃ m ∈ G.cycleLengths, 7 ∣ m := by
  classical
  by_contra none
  have no7 : 7 ∉ G.cycleLengths := fun h => none ⟨7,h,dvd_refl _⟩
  let C := (range 6).image f
  let R := univ.filter (fun u => u ∉ C ∧ 3 ≤ (G.neighborFinset u ∩ C).card)
  let K := C ∪ R
  let W := univ \ K
  have hc (v : V) : v ∈ C ↔ v ∈ vertexSet f 6 := by simp [C,vertexSet]
  have inj : Set.InjOn f (↑(range 6) : Set ℕ) := fun i hi j hj => p.boundary.inj _ (mem_range.mp hi) _ (mem_range.mp hj)
  have cardC : C.card=6 := by simp [C,card_image_of_injOn inj]
  have hr (v : V) : v ∈ R ↔ v ∉ C ∧ 3 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have bound {v : V} (vc : v ∉ C) : (G.neighborFinset v ∩ C).card ≤ 3 := by
    let A := (range 6).filter (fun i => G.Adj v (f i))
    have sub : G.neighborFinset v ∩ C ⊆ A.image f := by
      intro u hu
      obtain ⟨eu,uc⟩ := mem_inter.mp hu
      obtain ⟨i,hi,rfl⟩ := (hc u).mp uc
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(G.mem_neighborFinset _ _).mp eu⟩,rfl⟩
    have h := (card_le_card sub).trans card_image_le
    have b := maximal_trigonal_neighbors p maximal (fun h => vc ((hc _).mpr h))
    change 2*A.card ≤ 6 at b
    omega
  have sR : s ∈ R := (hr _).mpr ⟨fun h => fresh ((hc _).mp h),sat.ge⟩
  have count {u : V} (ur : u ∈ R) : (G.neighborFinset u ∩ C).card=3 :=
    (bound ((hr _).mp ur).1).antisymm ((hr _).mp ur).2
  have neighbor {u : V} (ur : u ∈ R) : ∃ i<6, G.Adj u (f i) := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<(G.neighborFinset u ∩ C).card by rw [count ur]; decide)
    obtain ⟨i,hi,eq⟩ := (hc _).mp (mem_inter.mp ha).2
    exact ⟨i,hi,eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1⟩
  have noDirect {u v : V} (ur : u ∈ R) (vc : v ∉ C) (uv : G.Adj u v)
      {t : V} (tc : t ∈ C) (e : G.Adj v t) : False := by
    obtain ⟨j,hj,eq⟩ := (hc _).mp tc
    apply no7 (six_short_exterior p maximal C hc cardC ((hr _).mp ur).1 vc uv.ne
      (count ur) hj (eq ▸ e) (l := 1) (Or.inl rfl) _)
    exact ⟨uv.toWalk,by simp [uv.ne],rfl,fun w hw => by simp [Adj.toWalk] at hw; tauto⟩
  have noPair {u v w : V} (ur : u ∈ R) (vr : v ∈ R) (vc : w ∉ C) (ne : u ≠ v)
      (uw : G.Adj u w) (vw : G.Adj v w) : False := by
    obtain ⟨j,hj,ev⟩ := neighbor vr
    apply no7 (six_short_exterior p maximal C hc cardC ((hr _).mp ur).1 ((hr _).mp vr).1 ne
      (count ur) hj ev (l := 2) (Or.inr rfl) _)
    refine ⟨.cons uw vw.symm.toWalk,?_,rfl,?_⟩
    · simp [Adj.toWalk,Walk.cons_isPath_iff,uw.ne,ne,vw.ne.symm]
    · intro x hx
      simp [Adj.toWalk] at hx
      rcases hx with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (h ▸ vc))
      · exact Or.inr (Or.inl h)
  have wSpec (v : V) : v ∈ W ↔ v ∉ C ∧ v ∉ R := by simp [W,K]
  have onlyR {v t : V} (vW : v ∈ W) (tR : t ∈ R) (vt : G.Adj v t)
      {a : V} (ak : a ∈ K) (va : G.Adj v a) : a=t := by
    rcases mem_union.mp ak with ac|ar
    · exact (noDirect tR ((wSpec _).mp vW).1 vt.symm ac va).elim
    · by_contra ne
      exact noPair ar tR ((wSpec _).mp vW).1 ne va.symm vt.symm
  have loss {v : V} (vW : v ∈ W) : (G.neighborFinset v ∩ K).card ≤ 2 := by
    by_cases has : ∃ t ∈ R, G.Adj v t
    · obtain ⟨t,tR,vt⟩ := has
      have sub : G.neighborFinset v ∩ K ⊆ {t} := by
        intro a ha
        exact mem_singleton.mpr (onlyR vW tR vt (mem_inter.mp ha).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1))
      have := card_le_card sub
      rw [card_singleton] at this
      exact this.trans (by decide)
    · have sub : G.neighborFinset v ∩ K ⊆ G.neighborFinset v ∩ C := by
        intro a ha
        obtain ⟨e,ak⟩ := mem_inter.mp ha
        exact mem_inter.mpr ⟨e,(mem_union.mp ak).resolve_right (fun ar => has ⟨a,ar,(G.mem_neighborFinset _ _).mp e⟩)⟩
      have h := card_le_card sub
      obtain ⟨vc,vr⟩ := (wSpec _).mp vW
      have small : ¬ 3 ≤ (G.neighborFinset v ∩ C).card := fun big => vr ((hr _).mpr ⟨vc,big⟩)
      omega
  have pick : ∃ w ∈ W, w ≠ r ∧ G.Adj s w := by
    by_contra! miss
    have sub : G.neighborFinset s ⊆ insert r (G.neighborFinset s ∩ C) := by
      intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      by_cases vc : v ∈ C
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hv,vc⟩)
      by_cases vr : v ∈ R
      · obtain ⟨i,hi,et⟩ := neighbor vr
        exact (noDirect sR vc e ((hc _).mpr ⟨i,hi,rfl⟩) et).elim
      by_cases eq : v=r
      · simp [eq]
      · exact (miss v ((wSpec _).mpr ⟨vc,vr⟩) eq e).elim
    have le := (card_le_card sub).trans (card_insert_le ..)
    rw [card_neighborFinset_eq_degree,count sR] at le
    have := high s sr
    omega
  obtain ⟨w,wW,wr,sw⟩ := pick
  let M := compIn G W w
  have wm : w ∈ M := self_mem_compIn wW
  have sep : Disjoint (M : Set V) (K : Set V) := Set.disjoint_left.mpr
    (fun _ h => (mem_sdiff.mp (show _ ∈ W from compIn_subset h)).2)
  have dis : Disjoint M C := Finset.disjoint_left.mpr
    (fun _ h hc => Set.disjoint_left.mp sep h (mem_union_left _ hc))
  have boundary (x : V) (xm : x ∈ M) (y : V) (ym : y ∉ M) (e : G.Adj x y) : y ∈ K := by
    by_contra miss
    exact compIn_no_edge_out xm (mem_sdiff.mpr ⟨mem_univ _,miss⟩) ym e
  obtain ⟨u,um,pos,F⟩ := component_pivot_at_reduced_degree G K s (mem_union_right _ sR) two
    (k := 7) (L := 2) (by decide) r high M (connected_induce_compIn wW) sep boundary ⟨w,wm,wr⟩
    (fun _ h _ => loss (compIn_subset h)) (fun j _ hj => rooted _ (by omega))
  have fam (v : V) (vm : v ∈ M) (ne : u ≠ v) : Admissible (Through G u v (M : Set V)) 3 := by
    obtain ⟨a,d,step,H⟩ := F v vm ne
    have b := loss (compIn_subset um)
    exact ⟨a,d,step,fun i hi => H i (by omega)⟩
  have finish {h a b t : V} (hR : h ∈ R) (am : a ∈ M) (bm : b ∈ M) (tk : t ∈ K)
      (ne : h ≠ t) (ha : G.Adj h a) (bt : G.Adj b t) (paths : Admissible (Through G a b (M : Set V)) 3) :
      False := by
    apply none (six_finish_routes p maximal C M hc cardC dis ((hr _).mp hR).1
      (fun m => Set.disjoint_left.mp sep m (mem_union_right _ hR))
      (fun m => Set.disjoint_left.mp sep m tk) ne am bm ha bt (count hR) _ paths)
    rcases mem_union.mp tk with tc|tr
    · exact Or.inl tc
    · exact Or.inr ⟨((hr _).mp tr).1,neighbor tr⟩
  by_cases ru : ∃ h ∈ R, G.Adj u h
  · obtain ⟨h,hR,uh⟩ := ru
    have hm : h ∉ M := fun m => Set.disjoint_left.mp sep m (mem_union_right _ hR)
    have sz : 2 ≤ M.card := by
      by_contra! small
      have sub : G.neighborFinset w ⊆ {s} := by
        intro a ea
        have e := (G.mem_neighborFinset _ _).mp ea
        have out : a ∉ M := fun m => e.ne (card_le_one.mp (by omega) _ wm _ m)
        exact mem_singleton.mpr (onlyR wW sR sw.symm (boundary w wm a out e) e)
      have := card_le_card sub
      rw [card_neighborFinset_eq_degree,card_singleton] at this
      have := high w wr
      omega
    have outside : ∃ a ∉ M, a ≠ h := ⟨f 0,fun m => Finset.disjoint_left.mp dis m
      ((hc _).mpr ⟨0,by decide,rfl⟩),fun eq => ((hr _).mp hR).1 ((hc _).mpr ⟨0,by decide,eq⟩)⟩
    obtain ⟨v,vm,a,ao,b,bo,vu,ab,ua,vb⟩ := disjoint_attachment_edges two M um hm uh
      (exists_mem_ne sz u) outside
    have eq := onlyR (compIn_subset um) hR uh (boundary u um a ao ua) ua
    exact finish hR um vm (boundary v vm b bo vb) (eq ▸ ab) uh.symm vb (fam _ vm vu.symm)
  · obtain ⟨a,ha⟩ := card_pos.mp pos
    obtain ⟨ua,ak⟩ := mem_inter.mp ha
    have e := (G.mem_neighborFinset _ _).mp ua
    have ac := (mem_union.mp ak).resolve_right (fun ar => ru ⟨a,ar,e⟩)
    have ne : u ≠ w := fun eq => ru ⟨s,sR,eq ▸ sw.symm⟩
    obtain ⟨start,d,step,H⟩ := fam w wm ne
    apply finish sR wm um ak (fun eq => ((hr _).mp sR).1 (eq ▸ ac)) sw e
    refine ⟨start,d,step,fun i hi => ?_⟩
    obtain ⟨t,ht,len,S⟩ := H i hi
    exact ⟨t.reverse,ht.reverse,by simpa using len,fun z hz => by
      rcases S z (by simpa using hz) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩

end DeanReduction
