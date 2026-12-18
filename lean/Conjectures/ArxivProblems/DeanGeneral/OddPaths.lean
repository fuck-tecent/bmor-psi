import Conjectures.ArxivProblems.DeanGeneral.Polygons

/- Open Math Agents #103669, jeongminl and contributors, Apache 2.0.
   Ported to the finite graph statement. -/

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem close_adjacent {V : Type*} {G : SimpleGraph V} {x y : V} (e : G.Adj x y)
    (p : G.Walk x y) (hp : p.IsPath) (hl : 2 ≤ p.length) : p.length+1 ∈ G.cycleLengths := by
  let w := p.cons e.symm
  exact ⟨_,w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [w] using hp,by simp [w]; omega⟩,by simp [w]⟩

theorem shortest_cycle_adj {V : Type*} {G : SimpleGraph V} {x} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m)
    {i j} (hi : i<j) (hj : j<p.length) (edge : G.Adj (p.getVert i) (p.getVert j)) :
    j-i=1 ∨ j-i=p.length-1 := by
  obtain ⟨⟨w,hw,hl,_⟩,_⟩ := (boundary_of_cycle hp).arcs hi hj
  by_cases h : j-i=1
  · exact Or.inl h
  · have := small _ (close_adjacent edge w hw (by omega))
    omega

theorem outside_of_chordless {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x} (p : G.Walk x x)
    (chordless : ∀ {a b}, a<b → b<p.length → G.Adj (p.getVert a) (p.getVert b) →
      b-a=1 ∨ b-a=p.length-1) (i) (hi : i<p.length)
    (deg : 3 ≤ G.degree (p.getVert i)) : ∃ v ∉ p.support, G.Adj (p.getVert i) v := by
  let prev := if i=0 then p.length-1 else i-1
  let next := if i+1=p.length then 0 else i+1
  by_contra! bad
  have sub : G.neighborFinset (p.getVert i) ⊆ {p.getVert prev,p.getVert next} := by
    intro v hv
    have edge := (G.mem_neighborFinset _ _).mp hv
    have hsup : v ∈ p.support := by by_contra h; exact bad v h edge
    obtain ⟨j,he,hle⟩ := Walk.mem_support_iff_exists_getVert.mp hsup
    have idx : ∃ j<p.length, p.getVert j=v := by
      by_cases hn : j=p.length
      · exact ⟨0,by omega,by simpa [hn] using he⟩
      · exact ⟨j,by omega,he⟩
    obtain ⟨j,hj,rfl⟩ := idx
    have ne : i ≠ j := fun h => edge.ne (congrArg _ h)
    have cases : j=prev ∨ j=next := by
      rcases lt_or_gt_of_ne ne with h|h
      · have := chordless h hj edge
        dsimp [prev,next]
        split_ifs <;> omega
      · have := chordless h hi edge.symm
        dsimp [prev,next]
        split_ifs <;> omega
    simpa only [mem_insert,mem_singleton] using cases.imp (congrArg _) (congrArg _)
  have := card_le_card sub
  have := card_le_two (a := p.getVert prev) (b := p.getVert next)
  rw [← card_neighborFinset_eq_degree] at deg
  omega

theorem outside_attachment {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x} (p : G.Walk x x) (hp : p.IsCycle)
    (small : ∀ m ∈ G.cycleLengths, p.length ≤ m) (i) (hi : i<p.length)
    (deg : 3 ≤ G.degree (p.getVert i)) : ∃ v ∉ p.support, G.Adj (p.getVert i) v :=
  outside_of_chordless p (fun h hj e => shortest_cycle_adj p hp small h hj e) i hi deg

theorem bridge_arc {V : Type} {G : SimpleGraph V} {S : Set V} {u v x y : V} {a : ℕ}
    (p : PathIn G S x y a) (hu : u ∉ S) (hv : v ∉ S) (ne : u≠v)
    (ux : G.Adj u x) (vy : G.Adj v y) : a+2 ∈ Through G u v S := by
  obtain ⟨w,hw,hl,hs⟩ := p
  let q := w.cons ux
  have hq : q.IsPath := hw.cons (fun h => hu (hs _ h))
  let t := q.reverse.cons vy
  have ht : t.IsPath := hq.reverse.cons (by
    simp only [Walk.support_reverse,List.mem_reverse,q,Walk.support_cons,List.mem_cons,not_or]
    exact ⟨Ne.symm ne,fun h => hv (hs _ h)⟩)
  refine ⟨t.reverse,ht.reverse,by simp [t,q,hl],?_⟩
  intro z hz
  simp only [t,q,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hz
  exact hz.elim (fun h => Or.inr (Or.inl h)) (fun h => h.imp_right fun h => Or.inr (hs _ h))

theorem filled_gap_four {X Z : Set ℕ} {k b : ℕ} (hk : 7 ≤ k)
    (hx : Admissible X (k-2)) (left : ∀ m ∈ X, m+b ∈ Z)
    (right : ∀ m ∈ X, m+(b+4) ∈ Z) : Admissible Z k := by
  obtain ⟨a,d,step,run⟩ := hx
  refine ⟨a+b,d,step,fun i hi => ?_⟩
  by_cases h : i<k-2
  · simpa only [Nat.add_right_comm a b (d*i)] using left _ (run i h)
  rcases step with rfl|rfl
  · have h' := right _ (run (i-4) (by omega))
    convert h' using 1; omega
  · have h' := right _ (run (i-2) (by omega))
    convert h' using 1; omega

theorem exterior_degree_loss {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m) (hf : 5 ≤ p.length)
    (a : {v : V // v ∉ p.support}) :
    G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + 1 := by
  classical
  let T := {v : V | v ∉ p.support}
  let D := G.induce T
  let N := (G.neighborFinset a.val).filter (fun b => b ∈ p.support)
  have atMost : N.card ≤ 1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    obtain ⟨hb,hbp⟩ := mem_filter.mp hb
    obtain ⟨hc,hcp⟩ := mem_filter.mp hc
    exact unique_neighbor p hp small (by omega) a.property hbp hcp
      ((G.mem_neighborFinset _ _).mp hb) ((G.mem_neighborFinset _ _).mp hc))
  let e := Function.Embedding.subtype (· ∈ T)
  have sub : G.neighborFinset a.val ⊆ (D.neighborFinset a).map e ∪ N := by
    intro b hb
    by_cases h : b ∈ p.support
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)
    · exact mem_union_left _ (mem_map.mpr ⟨⟨b,h⟩,(D.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hb),rfl⟩)
  have h₁ := card_le_card sub
  have h₂ := card_union_le ((D.neighborFinset a).map e) N
  rw [card_map,card_neighborFinset_eq_degree] at h₂
  rw [card_neighborFinset_eq_degree] at h₁
  change G.degree a.val ≤ D.degree a+1
  omega

theorem good_attachment {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : Set V} (hG : IsTwoConn G) (x : V) (hx : x ∉ T)
    {W : Type} [Fintype W] {B : SimpleGraph W} (f : B ↪g G.induce T) (b z : W) (hz : z ≠ b)
    (boundary : ∀ u w, (G.induce T).Adj (f u) w → w ∉ Set.range f → u=b) :
    ∃ u ≠ b, ∃ t ∉ T, G.Adj (f u).val t := by
  classical
  let i (w : W) : V := (f w).val
  let R := univ.image i
  have inj : Function.Injective i := fun a b eq => f.injective (Subtype.ext eq)
  have hzr : i z ∈ R := mem_image.mpr ⟨z,mem_univ _,rfl⟩
  have hxr : x ∉ R := by
    rintro h
    obtain ⟨w,_,he⟩ := mem_image.mp h
    exact hx (he ▸ (f w).property)
  have xb : x ≠ i b := fun he => hx (he.symm ▸ (show i b ∈ T from (f b).property))
  have zb : i z ≠ i b := fun e => hz (inj e)
  obtain ⟨w,hw⟩ := (reachable_induce_iff (U := {v | v ≠ i b}) zb xb).mp
    ((hG.2 (i b)) ⟨i z,zb⟩ ⟨x,xb⟩)
  obtain ⟨v,hv,t,ht,edge,_,q,hq⟩ := first_exit R hzr hxr w
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  have hub : u ≠ b := fun he => (hw _ (hq _ q.end_mem_support).2) (congrArg i he)
  refine ⟨u,hub,t,?_,edge⟩
  intro hin
  apply hub (boundary u ⟨t,hin⟩ edge ?_)
  rintro ⟨a,he⟩
  exact ht (mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val he⟩)

theorem admissible_connected_exterior_degree_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m)
    {s k : ℕ} (hlen : p.length=2*s) (hsize : 3 ≤ s) (hk : 7 ≤ k)
    (rooted : RootedPathTheorem (k-1)) (r : V) (hdeg : ∀ v ≠ r, k ≤ G.degree v)
    (mindeg : ∀ v, 2 ≤ G.degree v) (hG : IsTwoConn G)
    (ht : (G.induce {v | v ∉ p.support}).Connected) : Admissible G.cycleLengths k := by
  classical
  let T := {v : V | v ∉ p.support}
  let D := G.induce T
  obtain ⟨a⟩ := ht.nonempty
  let r' : T := if hr : r ∈ T then ⟨r,hr⟩ else a
  have lower := exterior_degree_loss G p hp small (by omega)
  have high (v : T) (hv : v ≠ r') : k-1 ≤ D.degree v := by
    have ne : v.val ≠ r := by
      intro he
      have hr : r ∈ T := he ▸ v.property
      exact hv (Subtype.ext (by simpa [r',hr] using he))
    have := hdeg _ ne
    have := lower v
    change k-1 ≤ (G.induce {v | v ∉ p.support}).degree v
    omega
  have cardT : 3 ≤ Fintype.card T := by
    have := lower a
    have := mindeg a.val
    obtain ⟨z,e⟩ := (D.degree_pos_iff_exists_adj a).mp (by
      change 0 < (G.induce {v | v ∉ p.support}).degree a
      omega)
    by_cases h : a=r'
    · have := high z (fun he => e.ne (h.trans he.symm))
      have := D.degree_lt_card_verts z
      omega
    · have := high a h
      have := D.degree_lt_card_verts a
      omega
  obtain ⟨W,inst,B,dec,b,f,sz,two,deg,_,boundary⟩ :=
    exists_end_block_except D (by omega : 2 ≤ k-1) r' cardT ht high
  let _ := inst
  let _ := dec
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := {b}) (t := univ) (by simp; omega)
  have hzb : z ≠ b := by simpa using hz
  have bsize := (deg z hzb).trans_lt (B.degree_lt_card_verts z)
  obtain ⟨u,hub,t,hout,edge⟩ := good_attachment (T := T) hG x (fun h => h p.start_mem_support)
    f b z hzb boundary
  have htp : t ∈ p.support := by by_contra h; exact hout h
  let c₀ := p.rotate t htp
  have hc₀ : c₀.IsCycle := hp.rotate htp
  have cl₀ : c₀.length=p.length := Walk.length_rotate ..
  have oriented : ∃ c : G.Walk t t, c.IsCycle ∧ c.length=p.length ∧
      (∀ v, v ∈ c.support ↔ v ∈ p.support) ∧ c.getVert (s-2) ≠ r := by
    by_cases miss : c₀.getVert (s-2)=r
    · refine ⟨c₀.reverse,hc₀.reverse,by simpa using cl₀,fun v => by
        simp [c₀],?_⟩
      rw [Walk.getVert_reverse]
      intro eq
      have := (boundary_of_cycle hc₀).inj _ (by omega) _ (by omega) (eq.trans miss.symm)
      omega
    · exact ⟨c₀,hc₀,cl₀,fun v => p.mem_support_rotate_iff ..,miss⟩
  obtain ⟨c,hc,cl,hsupp,miss⟩ := oriented
  have hmin : ∀ m ∈ G.cycleLengths, c.length ≤ m := fun m hm => cl ▸ small m hm
  obtain ⟨v,hv,vy⟩ := outside_attachment c hc hmin (s-2) (by omega) (by have := hdeg _ miss; omega)
  let W' : T := ⟨v,fun h => hv ((hsupp _).mpr h)⟩
  have ux : G.Adj (c.getVert 0) (f u).val := by simpa using edge.symm
  have hu : (f u).val ∉ c.support := fun h => (f u).property ((hsupp _).mp h)
  have ne : (f u).val ≠ v := by
    intro he
    have hh := unique_neighbor c hc hmin (by omega) hu (c.getVert_mem_support 0)
      (c.getVert_mem_support (s-2)) ux.symm (by simpa [he] using vy.symm)
    have := (boundary_of_cycle hc).inj 0 (by omega) (s-2) (by omega) hh
    omega
  obtain ⟨b₀,d,hstep,run⟩ := paths_from_end_block rooted ht f b (by omega) two deg
    boundary u hub W' (fun h => ne (congrArg Subtype.val h))
  let X := Through G (f u).val v T
  have inside : Admissible X (k-2) := by
    refine ⟨b₀,d,hstep,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,_⟩ := run i (by omega)
    let e : D ↪g G := Embedding.induce T
    change _ ∈ Through G (e (f u)) (e W') T
    refine ⟨w.map e.toHom,hw.map e.injective,by simpa using hl,?_⟩
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨a,_,rfl⟩ := hz
    exact Or.inr (Or.inr a.property)
  let S := vertexSet c.getVert c.length
  have idx (a : V) (ha : a ∈ S) : a ∈ c.support := by
    obtain ⟨i,_,rfl⟩ := ha
    exact c.getVert_mem_support i
  have dis : Disjoint T S := Set.disjoint_left.mpr (fun a h h' => h ((hsupp a).mp (idx a h')))
  have combine {l m} (hl : l ∈ X) (hm : m ∈ Through G (f u).val v S) (hs : 3 ≤ m) :
      l+m ∈ G.cycleLengths :=
    (sum_through ne dis hl hm).resolve_left (fun h => by change l+m=2 at h; omega)
  obtain ⟨one,two⟩ := (boundary_of_cycle hc).arcs (i := 0) (j := s-2) (by omega) (by omega)
  have short := bridge_arc one (fun h => hu (idx _ h)) (fun h => hv (idx _ h)) ne ux.symm vy.symm
  have long := bridge_arc two (fun h => hu (idx _ h)) (fun h => hv (idx _ h)) ne ux.symm vy.symm
  apply filled_gap_four hk inside (b := s)
  · intro m hm
    exact combine hm (by convert short using 1; omega) (by omega)
  · intro m hm
    exact combine hm (by convert long using 1; omega) (by omega)

end DeanShortest

namespace DeanPolygons
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def offset (n r i : ℕ) := if r ≤ i then i-r else n-r+i

theorem offset_lt {n r i : ℕ} (hr : r<n) (hi : i<n) : offset n r i<n := by
  unfold offset
  split <;> omega

theorem offset_vertex {n r i : ℕ} (hr : r<n) (hi : i<n) :
    (offset n r i+r) % n=i := by
  unfold offset
  split_ifs with h
  · rw [Nat.sub_add_cancel h,Nat.mod_eq_of_lt hi]
  · rw [show n-r+i+r=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem disjoint_arcs {n f} (b : BoundaryOrder G n f) (A B : Bool → ℕ)
    (ha : ∀ i, A i<n) (hb : ∀ i, B i<n) (da : ∀ i, A i ≠ A (!i)) (db : ∀ i, B i ≠ B (!i)) :
    ∃ (i j : Bool) (S T : Set V) (l m : ℕ),
      S ⊆ vertexSet f n ∧ T ⊆ vertexSet f n ∧ Disjoint S T ∧
      PathIn G S (f (A i)) (f (B j)) l ∧ PathIn G T (f (A (!i))) (f (B (!j))) m := by
  classical
  let delta (x : Bool × Bool) := offset n (A x.1) (B x.2)
  obtain ⟨⟨i,j⟩,_,least⟩ := Finset.univ.exists_min_image delta Finset.univ_nonempty
  let r := A i
  let s := offset n r (B j)
  let a := offset n r (A (!i))
  let t := offset n r (B (!j))
  have rr := ha i
  have sN : s<n := offset_lt rr (hb j)
  have aN : a<n := offset_lt rr (ha (!i))
  have tN : t<n := offset_lt rr (hb (!j))
  have ltBlue : s<t := by
    have h : s ≤ t := least (i,!j) (Finset.mem_univ _)
    have hs := offset_vertex rr (hb j)
    have ht := offset_vertex rr (hb (!j))
    change (s+r) % n=B j at hs
    change (t+r) % n=B (!j) at ht
    exact lt_of_le_of_ne h (fun he => db j (hs.symm.trans (he ▸ ht)))
  have ltRed : s<a := by
    have h : s ≤ offset n (A (!i)) (B j) := least (!i,j) (Finset.mem_univ _)
    have neq := da i
    have hr' := ha (!i)
    have hj := hb j
    dsimp [s,a,r,offset] at h ⊢
    split_ifs at h <;> split_ifs <;> omega
  let g := fun k => f ((k+r) % n)
  have bg : BoundaryOrder G n g := b.rotate rr (fun _ _ => rfl)
  have shift (k : ℕ) (hk : k<n) : g (offset n r k)=f k := congrArg f (offset_vertex rr hk)
  have atZero : g 0=f (A i) := by simp [g,r,Nat.mod_eq_of_lt rr]
  let low := min a t
  let high := max a t
  have lh : low ≤ high := by dsimp [low,high]; omega
  have highN : high<n := by dsimp [high]; omega
  have lowS : s<low := by dsimp [low]; omega
  have interval (l h : ℕ) (ord : l ≤ h) (bound : h<n) :
      PathIn G (g '' Set.Icc l h) (g l) (g h) (h-l) := by
    have q := interval_path (G := G) (f := g) (i := l) (t := h-l)
      (fun a _ ha b _ hb eq => bg.inj a (by omega) b (by omega) eq)
      (fun a _ ha => bg.step a (by omega))
    simpa only [Nat.add_sub_of_le ord] using q
  let S := g '' Set.Icc 0 s
  let T := g '' Set.Icc low high
  have subset (l h : ℕ) : g '' Set.Icc l h ⊆ vertexSet f n := by
    rintro _ ⟨k,_,rfl⟩
    exact ⟨(k+r) % n,Nat.mod_lt _ (by omega),rfl⟩
  refine ⟨i,j,S,T,s,high-low,subset _ _,subset _ _,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨k,⟨_,hk⟩,rfl⟩ ⟨l,⟨hl,hl'⟩,he⟩
    have := bg.inj l (by omega) k (by omega) he
    omega
  · simpa only [Nat.sub_zero,atZero,show g s=f (B j) from shift _ (hb j)] using interval 0 s (by omega) sN
  · have q := interval low high lh highN
    have sa : g a=f (A (!i)) := shift _ (ha _)
    have st : g t=f (B (!j)) := shift _ (hb _)
    by_cases h : a ≤ t
    · simpa only [T,← sa,← st,show low=a from min_eq_left h, show high=t from max_eq_right h] using q
    · have h' := le_of_not_ge h
      simpa only [T,← sa,← st,show low=t from min_eq_right h',show high=a from max_eq_left h'] using q.rev

end DeanPolygons

namespace DeanBlocks
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
theorem cross_avoiding (ht : IsTwoConn G) (S : Finset V) (r : V)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) (har : a ≠ r) (hbr : b ≠ r) :
    ∃ u ∈ S, ∃ v ∉ S, u ≠ r ∧ v ≠ r ∧ G.Adj u v := by
  obtain ⟨w,hs⟩ := (reachable_induce_iff (U := {v | v ≠ r}) har hbr).mp
    ((ht.2 r) ⟨a,har⟩ ⟨b,hbr⟩)
  obtain ⟨u,hu,v,hv,e,hv',q,hq⟩ := first_exit S ha hb w
  exact ⟨u,hu,v,hv,hs u (hq u q.end_mem_support).2,hs v hv',e⟩

theorem disjoint_attachment_edges (ht : IsTwoConn G) (S : Finset V) {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hadj : G.Adj x y)
    (hx' : ∃ a ∈ S, a ≠ x) (hy' : ∃ b ∉ S, b ≠ y) :
    ∃ u ∈ S, ∃ v ∉ S, ∃ w ∉ S, u ≠ x ∧ v ≠ w ∧ G.Adj x v ∧ G.Adj u w := by
  classical
  by_cases alt : ∃ u ∈ S, ∃ w ∉ S, u ≠ x ∧ w ≠ y ∧ G.Adj u w
  · obtain ⟨u,hu,w,hw,hux,hwy,e⟩ := alt
    exact ⟨u,hu,y,hy,w,hw,hux,Ne.symm hwy,hadj,e⟩
  obtain ⟨a,ha,hax⟩ := hx'
  obtain ⟨b,hb,hby⟩ := hy'
  obtain ⟨u,hu,w,hw,hux,_,e⟩ := cross_avoiding ht S x ha hy hax (fun h => hy (h ▸ hx))
  have he : w=y := by by_contra hh; exact alt ⟨u,hu,w,hw,hux,hh,e⟩
  subst w
  obtain ⟨s,hs,t,houtside,_,hty,edge⟩ := cross_avoiding ht S y hx hb (fun h => hy (h ▸ hx)) hby
  have he : s=x := by by_contra hh; exact alt ⟨s,hs,t,houtside,hh,hty,edge⟩
  exact ⟨u,hu,t,houtside,y,hy,hux,hty,he ▸ edge,e⟩

end DeanBlocks

namespace DeanShortest
open SimpleGraph DeanProgressions DeanPolygons DeanSeparations DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}

theorem with_attachments {S : Set V} {a b x y l} (p : PathIn G S a b l)
    (xa : G.Adj x a) (yb : G.Adj y b) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    PathIn G (insert x (insert y S)) x y (l+2) := by
  obtain ⟨w,hw,hl,hs⟩ := p
  let q := w.cons xa
  have hq : q.IsPath := hw.cons (fun h => hx (hs _ h))
  let t := q.reverse.cons yb
  have ht : t.IsPath := hq.reverse.cons (by
    simp only [Walk.support_reverse,List.mem_reverse,q,Walk.support_cons,List.mem_cons,not_or]
    exact ⟨Ne.symm hxy,fun h => hy (hs _ h)⟩)
  refine ⟨t.reverse,ht.reverse,by simp [t,q,hl],?_⟩
  intro z hz
  simp only [t,q,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hz
  exact hz.elim (fun h => Or.inr (Or.inl h)) (fun h => h.imp_right fun h => Or.inr (hs _ h))

theorem ends {S : Set V} {a b l} (p : PathIn G S a b l) : a ∈ S ∧ b ∈ S := by
  obtain ⟨w,_,_,hs⟩ := p
  exact ⟨hs _ w.start_mem_support,hs _ w.end_mem_support⟩

def ComponentPaths (G : SimpleGraph V) (M : Set V) (n : ℕ) (f : ℕ → V) (count : ℕ) : Prop :=
  ∃ A : Bool → ℕ, (∀ i, A i<n) ∧ (∀ i, A i ≠ A (!i)) ∧
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i j, j<count →
      PathIn G (insert (f (A i)) (insert (f (A (!i))) M)) (f (A i)) (f (A (!i))) (a+d*j+2)

theorem component_path_sum {n f} (b : BoundaryOrder G n f) {M N : Set V}
    (hd : Disjoint M N) (hm : Disjoint M (vertexSet f n)) (hn : Disjoint N (vertexSet f n))
    {s t : ℕ} (left : ComponentPaths G M n f (s+2))
    (right : ComponentPaths G N n f (t+2)) : Admissible G.cycleLengths (s+t+3) := by
  obtain ⟨A,ab,ad,a,d,ds,L⟩ := left
  obtain ⟨B,bb,bd,c,e,es,R⟩ := right
  obtain ⟨i,j,S,T,l,m,subS,subT,st,arc,arc'⟩ := disjoint_arcs b A B ab bb ad bd
  let x := f (A i)
  let y := f (A (!i))
  let u := f (B j)
  let v := f (B (!j))
  have near : u ∈ S := (ends arc).2
  have far : v ∈ T := (ends arc').2
  have ne : x ≠ y := fun h => ad i (b.inj _ (ab _) _ (ab _) h)
  let X := {z : ℕ | z ∈ Through G x y M ∧ 2 ≤ z}
  let Y := {z : ℕ | z ∈ Through G x y (N ∪ vertexSet f n) ∧ 2 ≤ z}
  have runX : Admissible X (s+2) := by
    refine ⟨a+2,d,ds,fun t ht => ?_⟩
    refine ⟨?_,by omega⟩
    obtain ⟨w,hw,hl,hs⟩ := L i t ht
    exact ⟨w,hw,hl.trans (by omega),fun z hz => hs z hz⟩
  have runY : Admissible Y (t+2) := by
    refine ⟨l+c+2+m,e,es,fun t ht => ?_⟩
    refine ⟨?_,by omega⟩
    have q := R j t ht
    let U := insert u (insert v N)
    have meet : JoinAt S U u := by
      intro z hS hU
      rcases hU with hz|hz|hN
      · exact hz
      · exact (Set.disjoint_left.mp st hS (hz ▸ far)).elim
      · exact (Set.disjoint_left.mp hn hN (subS hS)).elim
    have meet' : JoinAt (S ∪ U) T v := by
      intro z hz hT
      rcases hz with hS | hU
      · exact (Set.disjoint_left.mp st hS hT).elim
      rcases hU with hu|hv|hN
      · exact (Set.disjoint_left.mp st (hu ▸ near) hT).elim
      · exact hv
      · exact (Set.disjoint_left.mp hn hN (subT hT)).elim
    obtain ⟨w,hw,hl,hs⟩ := join_paths (join_paths arc q meet) arc'.rev meet'
    refine ⟨w,hw,hl.trans (by omega),fun z hz => Or.inr (Or.inr ?_)⟩
    rcases hs z hz with (hS|hU)|hT
    · exact Or.inr (subS hS)
    · rcases hU with h|h|h
      · exact Or.inr (subS (h ▸ near))
      · exact Or.inr (subT (h ▸ far))
      · exact Or.inl h
    · exact Or.inr (subT hT)
  have sep : Disjoint M (N ∪ vertexSet f n) := Set.disjoint_union_right.mpr ⟨hd,hm⟩
  apply add_admissible runX runY
  intro h hX j hY
  have total := sum_through ne sep hX.1 hY.1
  exact total.resolve_left (fun he => by
    change h+j=2 at he
    have := hX.2
    have := hY.2
    omega)

theorem cycles_of_two_components {n f} (b : BoundaryOrder G n f) {M N : Set V}
    (hd : Disjoint M N) (hm : Disjoint M (vertexSet f n)) (hn : Disjoint N (vertexSet f n))
    {k : ℕ} (hk : 7 ≤ k) (left : ComponentPaths G M n f (k-2))
    (right : ComponentPaths G N n f (k-2)) : Admissible G.cycleLengths k := by
  have eq : k-2=(k-4)+2 := by omega
  rw [eq] at left right
  obtain ⟨a,d,step,h⟩ := component_path_sum b hd hm hn left right
  exact ⟨a,d,step,fun i hi => h i (by omega)⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem component_family_of_loss {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    {loss : ℕ} (hloss : loss ≤ 2)
    (lowerExterior : ∀ a : {v : V // v ∉ p.support},
      G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + loss)
    {k : ℕ} (hk : 7 ≤ k) (rooted : RootedPathTheorem (k-loss)) (r : V) (deg : ∀ v ≠ r, k ≤ G.degree v)
    (mindeg : ∀ v, loss+1 ≤ G.degree v) (hG : IsTwoConn G)
    {U : Finset V} (hU : ∀ a, a ∈ U ↔ a ∉ p.support) (w : V) (hw : w ∈ U) :
    ComponentPaths G (compIn G U w : Set V) p.length p.getVert (k-loss-1) := by
  classical
  let M := compIn G U w
  let S : Set V := M
  let D := G.induce S
  let T := {v : V | v ∉ p.support}
  have incl (v : V) (hv : v ∈ S) : v ∈ T := (hU _).mp (compIn_subset hv)
  have exitToCycle (v : V) (hv : v ∈ S) (u : V) (hu : u ∉ S) (e : G.Adj v u) : u ∈ p.support := by
    by_contra h
    exact compIn_no_edge_out hv ((hU _).mpr h) hu e
  have lower (a : S) : G.degree a.val ≤ D.degree a+loss := by
    let b : T := ⟨a.val,incl _ a.property⟩
    have h := lowerExterior b
    have eq : D.degree a = (G.induce T).degree b := by
      have h₁ := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := S) a)
      have h₂ := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := T) b)
      simp only [card_map,card_neighborFinset_eq_degree] at h₁ h₂
      refine Eq.trans ?_ (h₁.trans (Eq.trans ?_ h₂.symm))
      · exact congrArg (@SimpleGraph.degree _ D a) (Subsingleton.elim _ _)
      apply congrArg Finset.card
      ext v
      simp only [mem_inter,Set.mem_toFinset,mem_neighborFinset]
      constructor
      · rintro ⟨e,hin⟩
        exact ⟨e,incl _ hin⟩
      · rintro ⟨e,hin⟩
        exact ⟨e,by by_contra miss; exact hin (exitToCycle _ a.property v miss e)⟩
    rw [eq]
    exact h
  let W : S := ⟨w,self_mem_compIn hw⟩
  let r' : S := if hr : r ∈ S then ⟨r,hr⟩ else W
  have high (v : S) (hv : v ≠ r') : k-loss ≤ D.degree v := by
    have hne : v.val ≠ r := by
      intro he
      have hr : r ∈ S := he ▸ v.property
      exact hv (Subtype.ext (by simpa [r',hr] using he))
    have := deg _ hne
    have := lower v
    omega
  have sizeD : 3 ≤ Fintype.card S := by
    have lw := lower W
    change G.degree w ≤ _ at lw
    have := mindeg w
    obtain ⟨t,et⟩ := (D.degree_pos_iff_exists_adj W).mp (by omega)
    by_cases h : W=r'
    · have := high t (fun he => et.ne (h.trans he.symm))
      have := D.degree_lt_card_verts t
      omega
    · have := high W h
      have := D.degree_lt_card_verts W
      omega
  have hconn : D.Connected := connected_induce_compIn hw
  obtain ⟨Z,inst,B,dec,b,f,sz,ht,hd,_,boundary⟩ :=
    exists_end_block_except D (by omega : 2 ≤ k-loss) r' sizeD hconn high
  let _ := inst
  let _ := dec
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := {b}) (t := univ) (by simp; omega)
  have hzb : z ≠ b := by simpa using hz
  have bsize := (hd z hzb).trans_lt (B.degree_lt_card_verts z)
  have xo : x ∉ S := fun h => incl _ h p.start_mem_support
  obtain ⟨u,hub,t,hout,edge⟩ := good_attachment hG x xo f b z hzb boundary
  let X := (f u).val
  have hx : X ∈ M := (f u).property
  have sx : ∃ a ∈ M, a ≠ X := ⟨(f b).val,(f b).property,fun h => hub
    (f.injective (Subtype.ext h.symm))⟩
  have sy : ∃ a ∉ M, a ≠ t := by
    have := hp.three_le_length
    have hne := (boundary_of_cycle hp).inj 0 (by omega) 1 (by omega)
    have outside (i : ℕ) : p.getVert i ∉ M := fun h => incl _ h (p.getVert_mem_support i)
    by_cases he : p.getVert 0=t
    · exact ⟨_,outside 1,fun h => by have := hne (he.trans h.symm); omega⟩
    · exact ⟨_,outside 0,he⟩
  obtain ⟨y,hy,a,ha,b',hb',hyx,hab,ea,eb⟩ :=
    disjoint_attachment_edges (S := M) hG hx hout edge sx sy
  have index (v : V) (h : v ∈ p.support) : ∃ i<p.length, p.getVert i=v := by
    obtain ⟨i,he,hle⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases hn : i=p.length
    · exact ⟨0,by have := hp.three_le_length; omega,by simpa [hn] using he⟩
    · exact ⟨i,by omega,he⟩
  obtain ⟨i,hi,ei⟩ := index a (exitToCycle X hx a ha ea)
  obtain ⟨j,hj,ej⟩ := index b' (exitToCycle y hy b' hb' eb)
  have ij : i ≠ j := fun h => hab (ei.symm.trans ((congrArg _ h).trans ej))
  let Y : S := ⟨y,hy⟩
  obtain ⟨start,d,step,run⟩ := paths_from_end_block rooted hconn f b (by omega) ht hd boundary
    u hub Y (fun h => hyx (congrArg Subtype.val h).symm)
  let A := fun t : Bool => if t then j else i
  refine ⟨A,fun t => ?_,fun t => ?_,start,d,step,?_⟩
  · cases t <;> simp [A,hi,hj]
  · cases t <;> simp [A,ij,Ne.symm ij]
  intro t n hn
  obtain ⟨path,hp',hl,_⟩ := run n (by omega)
  let e : D ↪g G := Embedding.induce S
  have inside : PathIn G S (e (f u)) (e Y) (start+d*n) := by
    refine ⟨path.map e.toHom,hp'.map e.injective,by simpa using hl,?_⟩
    intro v h
    rw [Walk.support_map,List.mem_map] at h
    obtain ⟨a,_,rfl⟩ := h
    exact a.property
  cases t
  · simp only [A,Bool.false_eq_true,Bool.not_false,ite_false,ite_true,ei,ej]
    exact with_attachments inside ea.symm eb.symm ha hb' hab
  · simp [A,ei,ej]
    exact with_attachments inside.rev eb.symm ea.symm hb' ha (Ne.symm hab)

theorem admissible_shortest_even_degree_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m)
    {s k : ℕ} (hlen : p.length=2*s) (hsize : 3 ≤ s) (hk : 7 ≤ k)
    (rooted : RootedPathTheorem (k-1)) (r : V) (hdeg : ∀ v ≠ r, k ≤ G.degree v)
    (mindeg : ∀ v, 2 ≤ G.degree v) (hG : IsTwoConn G) : Admissible G.cycleLengths k := by
  classical
  by_cases con : (G.induce {v | v ∉ p.support}).Connected
  · exact admissible_connected_exterior_degree_two G p hp small hlen hsize hk rooted r hdeg mindeg hG con
  let U := univ.filter (fun v => v ∉ p.support)
  have hu (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  have heq : (U : Set V)={v | v ∉ p.support} := by ext v; exact hu v
  have disc : ¬ (G.induce (U : Set V)).Connected := by rwa [heq]
  have pick : ∃ i<p.length, p.getVert i ≠ r := by
    by_cases h : p.getVert 0=r
    · refine ⟨1,by omega,fun eq => ?_⟩
      have := (boundary_of_cycle hp).inj 0 (by omega) 1 (by omega) (h.trans eq.symm)
      omega
    · exact ⟨0,by omega,h⟩
  obtain ⟨i,hi,hr⟩ := pick
  obtain ⟨v,hv,_⟩ := outside_attachment p hp small i hi (by have := hdeg _ hr; omega)
  obtain ⟨a,ha,b,hb,dis⟩ := not_connected_induce_exists_disjoint_compIn ⟨v,(hu _).mpr hv⟩ disc
  have outside (w : V) : Disjoint (compIn G U w : Set V) (vertexSet p.getVert p.length) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact (hu _).mp (compIn_subset h) (p.getVert_mem_support i)
  exact cycles_of_two_components (boundary_of_cycle hp) (Finset.disjoint_coe.mpr dis)
    (outside a) (outside b) hk (component_family_of_loss G p hp (loss := 1) (by decide)
      (exterior_degree_loss G p hp small (by omega)) hk rooted r hdeg mindeg hG hu a ha)
    (component_family_of_loss G p hp (loss := 1) (by decide)
      (exterior_degree_loss G p hp small (by omega)) hk rooted r hdeg mindeg hG hu b hb)

theorem admissible_square_free_degree_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : G.Coloring Bool) (square : 4 ∉ G.cycleLengths)
    {k : ℕ} (hk : 7 ≤ k) (rooted : RootedPathTheorem (k-1)) (r : V)
    (hdeg : ∀ v ≠ r, k ≤ G.degree v) (mindeg : ∀ v, 2 ≤ G.degree v)
    (hG : IsTwoConn G) : Admissible G.cycleLengths k := by
  classical
  have hcard : 2 ≤ (G.neighborFinset r).card := by
    rw [card_neighborFinset_eq_degree]
    have := mindeg r
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne hcard a
  have ea := (G.mem_neighborFinset _ _).mp ha
  have eb := (G.mem_neighborFinset _ _).mp hb
  let S := {v : V | v ≠ r}
  let A : S := ⟨a,ea.ne.symm⟩
  let B : S := ⟨b,eb.ne.symm⟩
  obtain ⟨w⟩ := hG.2 r A B
  let q := w.toPath
  let e : G.induce S ↪g G := Embedding.induce _
  let t := q.val.map e.toHom
  have out : r ∉ t.support := by
    intro h
    rw [show t=q.val.map e.toHom from rfl,Walk.support_map,List.mem_map] at h
    obtain ⟨v,_,hv⟩ := h
    exact v.property hv
  have hex : ∃ n, n ∈ G.cycleLengths :=
    ⟨_,close_via_outside (p := t) (q.property.map e.injective) (Ne.symm ne) out ea eb⟩
  obtain ⟨v,p,hp,hl⟩ := Nat.find_spec hex
  have even := (color.even_length_iff_congr p).mpr Iff.rfl
  obtain ⟨s,hs⟩ := even
  have not4 : p.length ≠ 4 := fun h => square ⟨v,p,hp,h⟩
  have := hp.three_le_length
  exact admissible_shortest_even_degree_two G p hp (fun m hm => hl ▸ Nat.find_min' hex hm)
    (by omega : p.length=2*s) (by omega) hk rooted r hdeg mindeg hG

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem odd_exterior_loss {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (ho : Odd p.length) (hf : 5 ≤ p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m)
    (a : {v : V // v ∉ p.support}) :
    G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + 2 := by
  classical
  let T := {v : V | v ∉ p.support}
  let D := G.induce T
  let N := G.neighborFinset a.val ∩ p.support.toFinset
  let e := Function.Embedding.subtype (· ∈ T)
  have sub : G.neighborFinset a.val ⊆ (D.neighborFinset a).map e ∪ N := by
    intro b hb
    by_cases h : b ∈ p.support
    · exact mem_union_right _ (mem_inter.mpr ⟨hb,List.mem_toFinset.mpr h⟩)
    · exact mem_union_left _ (mem_map.mpr ⟨⟨b,h⟩,(D.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hb),rfl⟩)
  have loss := (card_le_card sub).trans (card_union_le ..)
  rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at loss
  have bound : N.card ≤ 2 := odd_cycle_neighbor_bound p hp ho hf small a.property
  change G.degree a.val ≤ D.degree a + 2
  omega

end DeanShortest

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem grow_last {n f} (p : EarPolygon G 1 n f) {w : V}
    (out : w ∉ vertexSet f n) (last : G.Adj (f (n-1)) w) (first : G.Adj w (f 0)) :
    ∃ g, EarPolygon G 1 (n+1) g := by
  let g := fun i => if i=n then w else f i
  have hn := p.boundary.size
  have old (i : ℕ) (hi : i<n) : g i = f i := ite_eq_right (by omega)
  have fresh (i : ℕ) (hi : i<n) : f i ≠ w := fun he => out ⟨i,hi,he⟩
  refine ⟨g,.grow p ⟨by omega,?_,?_,?_⟩ (fun i hi => (old i hi).symm)⟩
  · intro i hi j hj h
    by_cases ei : i=n <;> by_cases ej : j=n
    · omega
    · subst i
      rw [old j (by omega)] at h
      exact (fresh j (by omega) (by simpa [g] using h.symm)).elim
    · subst j
      rw [old i (by omega)] at h
      exact (fresh i (by omega) (by simpa [g] using h)).elim
    · exact p.boundary.inj i (by omega) j (by omega) (by simpa [g,ei,ej] using h)
  · intro i hi
    rw [old i (by omega)]
    by_cases e : i+1=n
    · rw [e,show g n=w by simp [g],show i=n-1 by omega]
      exact last
    · rw [old _ (by omega)]
      exact p.boundary.step _ (by omega)
  · simpa [g,show 0 ≠ n by omega] using first

theorem grow_on_edge {n f} (p : EarPolygon G 1 n f) {i : ℕ} (hi : i<n) {w : V}
    (out : w ∉ vertexSet f n) (here : G.Adj (f i) w) (prev : G.Adj (f ((n-1+i) % n)) w) :
    ∃ g, EarPolygon G 1 (n+1) g := by
  have size := p.boundary.size
  let g := fun j => f ((j+i) % n)
  have q : EarPolygon G 1 n g := .rotate p i hi (by intros; rfl)
  exact grow_last q (by rintro ⟨j,_,h⟩; exact out ⟨_,Nat.mod_lt _ (by omega),h⟩)
    prev (by simpa [g,Nat.mod_eq_of_lt hi] using here.symm)

theorem maximal_trigonal_neighbors [DecidableEq V] [DecidableRel G.Adj] {n f}
    (p : EarPolygon G 1 n f) (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    {w : V} (out : w ∉ vertexSet f n) :
    2 * ((range n).filter (fun i => G.Adj w (f i))).card ≤ n := by
  classical
  let A := (range n).filter fun i => G.Adj w (f i)
  let prev := fun i : ℕ => (n-1+i) % n
  have size := p.boundary.size
  have ev (i : ℕ) (hi : i<n) : prev i = if i=0 then n-1 else i-1 := by
    split_ifs with hz
    · simp [prev,hz,Nat.mod_eq_of_lt (show n-1<n by omega)]
    · dsimp [prev]
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inj : Set.InjOn prev (↑A : Set ℕ) := by
    intro i hi j hj e
    have bi := mem_range.mp (mem_filter.mp hi).1
    have bj := mem_range.mp (mem_filter.mp hj).1
    rw [ev i bi,ev j bj] at e
    split_ifs at e <;> omega
  have sub : A.image prev ⊆ range n \ A := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨bi,ei⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),fun h => ?_⟩
    obtain ⟨g,q⟩ := grow_on_edge p (mem_range.mp bi) out ei.symm (mem_filter.mp h).2.symm
    exact maximal g q
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset (filter_subset ..),card_range] at h
  have hle := card_le_card (show A ⊆ range n from filter_subset ..)
  rw [card_range] at hle
  change A.card ≤ n-A.card at h
  change 2*A.card ≤ n
  omega

end DeanPolygons

namespace DeanWeak
open SimpleGraph DeanSeparations DeanBlocks

def ThreeConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, IsTwoConn (G.induce {w | w ≠ v})

abbrev Without {V : Type} (z : V) := {v : V // v ≠ z}

abbrev smooth {V : Type} (G : SimpleGraph V) (z : V) (x y : Without z) :=
  addEdge (G.induce {v | v ≠ z}) x y

def TypeII {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (z : V) : Prop :=
  ∃ (x y : Without z), x ≠ y ∧ (∀ v, G.Adj z v ↔ v = x.val ∨ v = y.val) ∧
    ThreeConnected (smooth G z x y) ∧ k ≤ (smooth G z x y).minDegree

def IsWeak {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (ThreeConnected G ∧ ∃ r, ∀ v ≠ r, k ≤ G.degree v) ∨ ∃ z, TypeII G k z

theorem smooth_degree_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (x y : Without z) (hx : G.Adj z x.val) (hy : G.Adj z y.val)
    (v : Without z) : (smooth G z x y).degree v ≤ G.degree v.val := by
  classical
  let H := smooth G z x y
  let f (w : Without z) : V := if G.Adj v.val w.val then w.val else z
  have new_neighbor {w : Without z} (ha : H.Adj v w) (hn : ¬G.Adj v.val w.val) :
      (v = x ∧ w = y) ∨ (v = y ∧ w = x) := (ha.resolve_left hn).2
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    have ha : H.Adj v w := (mem_neighborFinset ..).mp hw
    apply (mem_neighborFinset ..).mpr
    by_cases hadj : G.Adj v.val w.val
    · simp [f,hadj]
    · rw [show f w = z from ite_eq_right hadj]
      rcases new_neighbor ha hadj with ⟨h,_⟩ | ⟨h,_⟩
      · simpa [h] using hx.symm
      · simpa [h] using hy.symm
  · intro a ha b hb he
    have ha' : H.Adj v a := (mem_neighborFinset ..).mp ha
    have hb' : H.Adj v b := (mem_neighborFinset ..).mp hb
    by_cases h1 : G.Adj v.val a.val <;> by_cases h2 : G.Adj v.val b.val
    · exact Subtype.ext (by simpa [f,h1,h2] using he)
    · exact (a.property (by simpa [f,h1,h2] using he)).elim
    · exact (b.property (by simpa [f,h1,h2] using he.symm)).elim
    · have ha'' := new_neighbor ha' h1
      have hb'' := new_neighbor hb' h2
      grind

theorem typeII_degrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {z : V} (h : TypeII G k z) :
    G.degree z = 2 ∧ ∀ v ≠ z, k ≤ G.degree v := by
  obtain ⟨x,y,hxy,hn,_,hk⟩ := h
  constructor
  · have hset : G.neighborFinset z = {x.val,y.val} := by
      ext v
      simp [hn]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (fun h => hxy (Subtype.ext h))]
  · intro v hv
    exact (hk.trans ((smooth G z x y).minDegree_le_degree ⟨v,hv⟩)).trans
      (smooth_degree_le G z x y ((hn _).mpr (Or.inl rfl)) ((hn _).mpr (Or.inr rfl)) ⟨v,hv⟩)

theorem second_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hw : IsWeak G k) : ∃ r, ∀ v ≠ r, k ≤ G.degree v := by
  rcases hw with ⟨_,h⟩ | ⟨r,h⟩
  · exact h
  · exact ⟨r,(typeII_degrees G h).2⟩

end DeanWeak

namespace DeanExceptions
open SimpleGraph

def side {k : ℕ} (i : Fin (2*k)) : Fin k ⊕ Fin k :=
  let j : Fin k := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then Sum.inl j else Sum.inr j

end DeanExceptions

namespace DeanSeparations
open SimpleGraph DeanBlocks Finset

def LargeSideTheorem (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ r, (G.induce {v | v ≠ r}).Connected) →
    ∀ r : V, (∀ v ≠ r, k ≤ G.degree v) →
    ∀ {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)],
    4 ≤ Fintype.card S → 4 ≤ Fintype.card T →
    ∀ (x y : V), x ≠ y → ∀ (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T),
    Boundary G S ⟨x,hxS⟩ ⟨y,hyS⟩ → Boundary G T ⟨x,hxT⟩ ⟨y,hyT⟩ →
    (∀ v ∈ S, v ∈ T → v = x ∨ v = y) → ∃ m ∈ G.cycleLengths, k ∣ m

theorem large_sides_of_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hp : RootedPathTheorem k) :
    LargeSideTheorem k := by
  intro V _ _ G _ hc hdel r hd S T _ _ hs ht x y hxy hxS hyS hxT hyT bs bt sep
  exact odd_separator hk ho hp G hc hdel r hd hs ht x y hxy hxS hyS hxT hyT bs bt sep

theorem component_reps {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) (x y : V) (hxy : x ≠ y)
    (u v : V) (hu : u ∈ (univ \ {x,y} : Finset V)) (hv : v ∈ (univ \ {x,y} : Finset V))
    (hdj : Disjoint (compIn G (univ \ {x,y}) u) (compIn G (univ \ {x,y}) v)) :
    (∃ m ∈ G.cycleLengths, k ∣ m) ∨
      ((u = r ∨ v = r) ∧ r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ {x,y}) := by
  classical
  have card_eq {A : Type} (i j : Fintype A) : @Fintype.card A i = @Fintype.card A j :=
    congrArg (@Fintype.card A) (Subsingleton.elim i j)
  let R : Finset V := {x,y}
  let U := univ \ R
  let C (u : V) := compIn G U u
  let W (u : V) := C u ∪ R
  have hUr : univ \ U ⊆ R := by simp [U]
  have hmem (a : V) : x ∈ W a ∧ y ∈ W a := by simp [W,R]
  have boundary (a : V) : Boundary G (W a : Set V) ⟨x,(hmem a).1⟩ ⟨y,(hmem a).2⟩ := by
    intro b t hab hout
    have hb : b.val ∈ C a ∨ b.val ∈ R := mem_union.mp b.property
    rcases hb with hin | hr
    · have ht : t ∉ C a := fun h => hout (mem_union_left _ h)
      have htr : t ∉ R := fun h => hout (mem_union_right _ h)
      exact (compIn_no_edge_out hin (mem_sdiff.mpr ⟨mem_univ _,htr⟩) ht hab).elim
    · rcases mem_insert.mp hr with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext (mem_singleton.mp hy))
  have small {a : V} (ha : a ∈ U) (hsmall : ¬ 4 ≤ Fintype.card (W a : Set V)) :
      a = r ∧ r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ R := by
    have deg (v : V) (h : v ∈ C a) : G.degree v ≤ 2 := by
      have hlt := (G.induce (W a : Set V)).degree_lt_card_verts
        ⟨v, mem_union_left R h⟩
      rw [degree_induce_compIn_union h hUr] at hlt
      omega
    have eqr (v : V) (h : v ∈ C a) : v = r := by
      by_contra hne
      have := hd v hne
      have := deg v h
      omega
    have ha' : a ∈ C a := self_mem_compIn ha
    have ar := eqr a ha'
    have hnot := (mem_sdiff.mp ha).2
    have hx : a ≠ x := fun h => hnot (by simp [R,h])
    have hy : a ≠ y := fun h => hnot (by simp [R,h])
    refine ⟨ar,ar ▸ hx,ar ▸ hy,?_⟩
    intro w hw
    by_contra hwr
    have hadj := (mem_neighborFinset ..).mp hw
    have hwu : w ∈ U := mem_sdiff.mpr ⟨mem_univ _,hwr⟩
    by_cases hwc : w ∈ C a
    · exact hadj.ne (eqr w hwc).symm
    · exact compIn_no_edge_out ha' hwu hwc (ar ▸ hadj)
  by_cases su : 4 ≤ Fintype.card (W u : Set V)
  · by_cases sv : 4 ≤ Fintype.card (W v : Set V)
    · left
      apply cut G htwo.1 htwo.2 r hd (S := (W u : Set V)) (T := (W v : Set V))
        (by convert su using 1; exact card_eq _ _) (by convert sv using 1; exact card_eq _ _) x y hxy
        (hmem u).1 (hmem u).2 (hmem v).1 (hmem v).2 (boundary u) (boundary v)
      intro w hwu hwv
      by_cases hw : w ∈ R
      · simpa [R] using hw
      · exact (Finset.disjoint_left.mp hdj ((mem_union.mp hwu).resolve_right hw)
          ((mem_union.mp hwv).resolve_right hw)).elim
    · exact Or.inr ⟨Or.inr (small hv sv).1,(small hv sv).2⟩
  · exact Or.inr ⟨Or.inl (small hu su).1,(small hu su).2⟩

theorem component_cases {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) (x y : V) (hxy : x ≠ y)
    (hcut : ¬ (G.induce ((univ \ {x,y} : Finset V) : Set V)).Connected)
    (hsize : 3 ≤ Fintype.card V) :
    (∃ m ∈ G.cycleLengths, k ∣ m) ∨
      (r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ {x,y}) := by
  classical
  let R : Finset V := {x,y}
  let U := univ \ R
  have hrs : R.card = 2 := card_pair hxy
  have hU : U.Nonempty := by
    apply card_pos.mp
    have h := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ] at h
    change 0 < (univ \ R).card
    omega
  obtain ⟨u,hu,v,hv,hdj⟩ := not_connected_induce_exists_disjoint_compIn hU hcut
  exact (component_reps hk cut G r htwo hd x y hxy u v hu hv hdj).imp_right And.right

theorem reachable_after_pair {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (htwo : IsTwoConn G) (hd : ∀ v ≠ r, k ≤ G.degree v)
    (hno : ¬ ∃ m ∈ G.cycleLengths, k ∣ m) (x y : V) (hxy : x ≠ y)
    (u v : ((univ \ {x,y} : Finset V) : Set V)) (hu : u.val ≠ r) (hv : v.val ≠ r) :
    (G.induce ((univ \ {x,y} : Finset V) : Set V)).Reachable u v := by
  classical
  by_contra hr
  let U : Finset V := univ \ {x,y}
  have hdj : Disjoint (compIn G U u.val) (compIn G U v.val) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hwU,p,hp⟩ := mem_compIn_iff.mp hw
    obtain ⟨_,q,hq⟩ := mem_compIn_iff.mp hw'
    have pu := (reachable_induce_iff (U := (U : Set V)) u.property hwU).mpr ⟨p,hp⟩
    have qv := (reachable_induce_iff (U := (U : Set V)) v.property hwU).mpr ⟨q,hq⟩
    exact hr (pu.trans qv.symm)
  rcases component_reps hk cut G r htwo hd x y hxy u.val v.val u.property v.property hdj
    with h | ⟨eq,_⟩
  · exact hno h
  · exact eq.elim hu hv

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanWeak DeanBlocks Finset

def delete_pair_iso {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (y : Without x) :
    ((G.induce {v | v ≠ x}).induce {v | v ≠ y}) ≃g
      G.induce ((univ \ {x,y.val} : Finset V) : Set V) := by
  classical
  exact {
    toFun := fun v => ⟨v.val.val, by
      simp only [mem_coe,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
      exact ⟨v.val.property, fun h => v.property (Subtype.ext h)⟩⟩
    invFun := fun v => by
      have h : v.val ≠ x ∧ v.val ≠ y.val := by simpa using v.property
      exact ⟨⟨v.val,h.1⟩, fun e => h.2 (congrArg Subtype.val e)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }

theorem typeI_or_cycle {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) (hr : 3 ≤ G.degree r) :
    (ThreeConnected G ∧ ∃ s, ∀ v ≠ s, k ≤ G.degree v) ∨ ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  by_cases ans : ∃ m ∈ G.cycleLengths, k ∣ m
  · exact Or.inr ans
  left
  have hsize := G.degree_lt_card_verts r
  refine ⟨⟨by omega,htwo.1,?_⟩,⟨r,hd⟩⟩
  intro x
  refine ⟨htwo.2 x,?_⟩
  intro y
  apply (delete_pair_iso G x y).connected_iff.mpr
  by_contra hcut
  obtain h | ⟨_,_,hsub⟩ := component_cases hk cut G r htwo hd x y.val
    (Ne.symm y.property) hcut (by omega)
  · exact ans h
  · have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_pair (Ne.symm y.property)] at hle
    omega

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanProgressions DeanBlocks

theorem edge_through {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) (T : Set V) :
    1 ∈ Through G x y T := by
  refine ⟨.cons h .nil, Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne),rfl,?_⟩
  intro w hw
  simp at hw
  tauto

theorem two_through {V : Type} {G : SimpleGraph V} {x y z : V}
    (hx : G.Adj x z) (hy : G.Adj z y) (hne : x ≠ y) :
    2 ∈ Through G x y {z} := by
  refine ⟨.cons hx (.cons hy .nil), ?_, rfl, ?_⟩
  · apply Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hy.ne))
    simp [hx.ne,hne]
  · intro w hw
    simp at hw ⊢
    tauto

theorem triangle_at_cut {k : ℕ} (hk : 3 ≤ k) (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (htwo : IsTwoConn G) (hd : ∀ v ≠ r, k ≤ G.degree v)
    (x y : {v : V // v ≠ r}) (hadj : G.Adj x.val y.val)
    (hn : ∀ v, G.Adj r v ↔ v = x.val ∨ v = y.val)
    (hsize : 4 ≤ Fintype.card {v : V // v ≠ r}) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have card_eq {A : Type} (i j : Fintype A) : @Fintype.card A i = @Fintype.card A j :=
    congrArg (@Fintype.card A) (Subsingleton.elim i j)
  let W : Set V := {v | v ≠ r}
  have bound : Boundary G W x y := by
    intro a v h hv
    have eq : v = r := by simpa [W] using hv
    obtain ha | ha := (hn _).mp (eq ▸ h.symm)
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext ha)
  obtain ⟨a,d,step,run⟩ := paths_on_side hpaths G htwo.1 htwo.2 r hd
    (W := W) hsize x y (fun e => hadj.ne (congrArg Subtype.val e)) bound
  let X := Through G x.val y.val (W \ {x.val,y.val})
  let Y := Through G x.val y.val {r}
  let Z := insert 2 G.cycleLengths
  have join : ∀ m ∈ X, ∀ n ∈ Y, m+n ∈ Z := by
    have dis : Disjoint (W \ {x.val,y.val}) ({r} : Set V) :=
      Set.disjoint_left.mpr (fun v hv hw => hv.1 (Set.mem_singleton_iff.mp hw))
    exact fun _ hm _ hn' => sum_through hadj.ne dis hm hn'
  have pair : Run Y 1 1 2 := by
    intro i hi
    interval_cases i
    · exact edge_through hadj _
    · exact two_through ((hn _).mpr (Or.inl rfl)).symm ((hn _).mpr (Or.inr rfl)) hadj.ne
  have eq : k-1 = (k-2)+1 := by omega
  rw [eq] at run
  have growth : Run Z (a+1) 1 k := by
    rcases step with rfl | rfl
    · exact fun i hi => sum_same_step run pair join i (by omega)
    · exact fun i hi => sum_mixed_steps run pair join i (by omega)
  obtain ⟨m, hm, hdiv⟩ := divisible_of_consecutive (by omega) growth
  rcases hm with h2 | hm
  · have := Nat.le_of_dvd (by decide : 0 < 2) (show k ∣ 2 from h2 ▸ hdiv)
    omega
  · exact ⟨_,hm,hdiv⟩

end DeanSeparations

namespace DeanWeak
open SimpleGraph DeanBlocks DeanSeparations

theorem omit_root {V : Type} (G : SimpleGraph V) (x y b : V)
    (hroot : b = x ∨ b = y) (hc : ((addEdge G x y).induce {v | v ≠ b}).Connected)
    {u v : V} (hu : u ≠ b) (hv : v ≠ b) : G.Reachable u v := by
  let f : (addEdge G x y).induce {v | v ≠ b} →g G := ⟨Subtype.val, by
    intro a t h
    rcases h with h | ⟨_, h | h⟩
    · exact h
    · exact (hroot.elim (fun hb => a.property (h.1.trans hb.symm))
        (fun hb => t.property (h.2.trans hb.symm))).elim
    · exact (hroot.elim (fun hb => t.property (h.2.trans hb.symm))
        (fun hb => a.property (h.1.trans hb.symm))).elim⟩
  exact (hc ⟨u,hu⟩ ⟨v,hv⟩).map f

theorem connected_before_root_edge {W : Type} [Fintype W] (G : SimpleGraph W) (x y : W)
    (hne : x ≠ y) (size : 3 ≤ Fintype.card W)
    (del : ∀ w, ((addEdge G x y).induce {v | v ≠ w}).Connected) : G.Connected := by
  classical
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := Finset.univ) (by
      rw [Finset.card_univ, Finset.card_pair hne]
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have reach (u : W) : G.Reachable u w := by
    by_cases h : u = x
    · exact omit_root G x y y (Or.inr rfl) (del y) (h ▸ hne) hw.2
    · exact omit_root G x y x (Or.inl rfl) (del x) h hw.1
  exact @Connected.mk _ G (fun u v => (reach u).trans (reach v).symm) ⟨x⟩

theorem connected_remove_shortcut {W : Type} [Fintype W] (G : SimpleGraph W) (x y : W)
    (hne : x ≠ y) (hH : ThreeConnected (addEdge G x y)) : G.Connected :=
  connected_before_root_edge G x y hne (by have := hH.1; omega) (fun v => (hH.2.2 v).1)

theorem follow {A B : Type} {H : SimpleGraph A} {G : SimpleGraph B} (f : A → B)
    (h : ∀ {u v}, H.Adj u v → G.Reachable (f u) (f v)) {u v : A} (hr : H.Reachable u v) :
    G.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Reachable.refl _
  | cons ha _ ih => exact (h ha).trans ih

theorem typeII_two_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {z : V} (h : TypeII G k z) : IsTwoConn G := by
  obtain ⟨x,y,hxy,hn,h3,_⟩ := h
  have hx := (hn _).mpr (Or.inl rfl : x.val = x.val ∨ x.val = y.val)
  have hy := (hn _).mpr (Or.inr rfl : y.val = x.val ∨ y.val = y.val)
  have hbase := connected_remove_shortcut (G.induce {v | v ≠ z}) x y hxy h3
  constructor
  · have reach (v : V) : G.Reachable z v := by
      by_cases h : v = z
      · exact h ▸ Reachable.refl _
      · exact hx.reachable.trans ((hbase x ⟨v,h⟩).map (Embedding.induce {v | v ≠ z}).toHom)
    exact @Connected.mk _ G (fun u v => (reach u).symm.trans (reach v)) ⟨z⟩
  · intro r
    by_cases hr : r = z
    · exact hr ▸ hbase
    let r' : Without z := ⟨r,hr⟩
    let T := G.induce {v | v ≠ r}
    let mid : Without r := ⟨z, Ne.symm hr⟩
    let f (a : {v : Without z // v ≠ r'}) : Without r :=
      ⟨a.val.val, fun eq => a.property (Subtype.ext eq)⟩
    have step {a b : {v : Without z // v ≠ r'}}
        (h : ((smooth G z x y).induce {v | v ≠ r'}).Adj a b) : T.Reachable (f a) (f b) := by
      rcases h with h | ⟨_,hh | hh⟩
      · exact (show T.Adj (f a) (f b) from h).reachable
      · have h1 : T.Adj mid (f a) := (hn _).mpr (Or.inl (congrArg Subtype.val hh.1))
        have h2 : T.Adj mid (f b) := (hn _).mpr (Or.inr (congrArg Subtype.val hh.2))
        exact h1.symm.reachable.trans h2.reachable
      · have h1 : T.Adj mid (f a) := (hn _).mpr (Or.inr (congrArg Subtype.val hh.1))
        have h2 : T.Adj mid (f b) := (hn _).mpr (Or.inl (congrArg Subtype.val hh.2))
        exact h1.symm.reachable.trans h2.reachable
    have root : ∃ a : {v : Without z // v ≠ r'}, T.Adj mid (f a) := by
      by_cases h : x = r'
      · exact ⟨⟨y, by grind⟩, hy⟩
      · exact ⟨⟨x,h⟩, hx⟩
    obtain ⟨a,ha⟩ := root
    have reach (v : Without r) : T.Reachable mid v := by
      by_cases hv : v.val = z
      · have he : v = mid := Subtype.ext hv
        exact he ▸ Reachable.refl _
      · let b : {v : Without z // v ≠ r'} :=
          ⟨⟨v.val,hv⟩, fun eq => v.property (congrArg Subtype.val eq)⟩
        exact ha.reachable.trans (follow f step ((h3.2.2 r').1 a b))
    exact @Connected.mk _ T (fun u v => (reach u).symm.trans (reach v)) ⟨mid⟩

theorem two_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hw : IsWeak G k) : IsTwoConn G := by
  rcases hw with ⟨h,_⟩ | ⟨z,h⟩
  · exact ⟨h.2.1,fun v => (h.2.2 v).1⟩
  · exact typeII_two_connected G h

theorem smooth_degree_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (x y : Without z) (hne : x ≠ y) (hmiss : ¬G.Adj x.val y.val)
    (hn : ∀ w, G.Adj z w ↔ w = x.val ∨ w = y.val) (v : Without z) :
    (smooth G z x y).degree v = G.degree v.val := by
  classical
  refine le_antisymm (smooth_degree_le G z x y ((hn _).mpr (Or.inl rfl))
    ((hn _).mpr (Or.inr rfl)) v) ?_
  let H := smooth G z x y
  let f (w : Without z) : V := if G.Adj v.val w.val then w.val else z
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_surjOn f
  intro w hw
  have ha := (G.mem_neighborFinset _ _).mp hw
  by_cases hwz : w = z
  · subst w
    have root := (hn _).mp ha.symm
    rcases root with he | he
    · have vx : v = x := Subtype.ext he
      subst v
      exact ⟨y, (H.mem_neighborFinset ..).mpr (addEdge_adj_self _ hne), by simp [f,hmiss]⟩
    · have vy : v = y := Subtype.ext he
      subst v
      have hmiss' : ¬ G.Adj y.val x.val := fun h => hmiss h.symm
      exact ⟨x, (H.mem_neighborFinset ..).mpr (addEdge_adj_self _ hne).symm, by simp [f,hmiss']⟩
  · exact ⟨⟨w,hwz⟩, (H.mem_neighborFinset ..).mpr (Or.inl ha), by simp [f,ha]⟩

end DeanWeak

namespace DeanWeak
open SimpleGraph DeanSeparations Finset

theorem smooth_connected_after_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (z : V) (x y : Without z) (hxy : x ≠ y) (hn : ∀ w, G.Adj z w ↔ w = x.val ∨ w = y.val)
    (a b : Without z)
    (hsize : (univ \ {a,b} : Finset (Without z)).Nonempty)
    (reach : ∀ u v : ((univ \ {a.val,b.val} : Finset V) : Set V), u.val ≠ z → v.val ≠ z →
      (G.induce ((univ \ {a.val,b.val} : Finset V) : Set V)).Reachable u v) :
    ((smooth G z x y).induce ((univ \ {a,b} : Finset (Without z)) : Set (Without z))).Connected := by
  classical
  let S : Finset V := univ \ {a.val,b.val}
  let T : Finset (Without z) := univ \ {a,b}
  let e : (T : Set (Without z)) ↪ (S : Set V) := {
    toFun := fun u => ⟨u.val.val, by
      have h : u.val ≠ a ∧ u.val ≠ b := by simpa [T] using u.property
      simpa [S] using And.intro (fun ha => h.1 (Subtype.ext ha)) (fun hb => h.2 (Subtype.ext hb))⟩
    inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : (S : Set V) => t.val) h)) }
  have outside {v : (S : Set V)} (hv : v ∉ Set.range e) : v.val = z := by
    by_contra h
    let w : Without z := ⟨v.val,h⟩
    have hSv : v.val ≠ a.val ∧ v.val ≠ b.val := by simpa [S] using v.property
    have ht : w ∈ T := by
      simp only [T,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
      exact ⟨fun he => hSv.1 (congrArg Subtype.val he),fun he => hSv.2 (congrArg Subtype.val he)⟩
    exact hv ⟨⟨w,ht⟩,rfl⟩
  let root (u : (T : Set (Without z))) := u.val = x ∨ u.val = y
  obtain ⟨w,hw⟩ := hsize
  let t : (T : Set (Without z)) := if h : ∃ u, root u then h.choose else ⟨w,hw⟩
  have ht (h : ∃ u, root u) : root t := by
    simpa only [t,dite_eq_left h] using h.choose_spec
  apply connected_of_accessible_projection (H := G.induce (S : Set V)) e t
    (fun u v => reach _ _ u.val.property v.val.property) (fun _ _ h => Or.inl h)
  intro u v h hv
  have hav : G.Adj v.val u.val.val := h.symm
  rw [outside hv] at hav
  have hu : root u := ((hn _).mp hav).imp Subtype.ext Subtype.ext
  have ht' := ht ⟨u,hu⟩
  change u = t ∨ (smooth G z x y).Adj u.val t.val
  rcases hu with hu | hu <;> rcases ht' with ht | ht
  · exact Or.inl (Subtype.ext (hu.trans ht.symm))
  · exact Or.inr (Or.inr ⟨hxy,Or.inl ⟨hu,ht⟩⟩)
  · exact Or.inr (Or.inr ⟨hxy,Or.inr ⟨hu,ht⟩⟩)
  · exact Or.inl (Subtype.ext (hu.trans ht.symm))

end DeanWeak

namespace DeanReduction
open SimpleGraph DeanWeak DeanBlocks DeanSeparations Finset

lemma two_le_degree {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card W) (h2 : IsTwoConn G) (v : W) :
    2 ≤ G.degree v := by
  by_contra hlt
  have hle1 : (G.neighborFinset v).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    omega
  rcases Nat.eq_zero_or_pos (G.neighborFinset v).card with h0 | hpos
  · have hex : ∃ w : W, w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : Fintype.card W ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b ↦ by rw [hall a, hall b])
      omega
    rcases hex with ⟨w, hwv⟩
    obtain ⟨p⟩ := h2.1 v w
    cases p with
    | nil => exact hwv rfl
    | cons hadj _ =>
      have hm : _ ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
      rw [Finset.card_eq_zero.mp h0] at hm
      simp at hm
  · have hc1 : (G.neighborFinset v).card = 1 := by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨u, hu⟩
    have hex : ∃ w : W, w ≠ v ∧ w ≠ u := by
      have hsub : ({v, u} : Finset W).card ≤ 2 := Finset.card_le_two
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {v, u}) (t := Finset.univ) (by simp; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw⟩
    rcases hex with ⟨w, hwv, hwu⟩
    have hv_ne_u : v ≠ u := by
      rintro rfl
      have hm : v ∈ G.neighborFinset v := by simp [hu]
      exact G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp hm)
    obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ u}) hv_ne_u hwu).mp
      ((h2.2 u) ⟨v, hv_ne_u⟩ ⟨w, hwu⟩)
    cases p with
    | nil => exact hwv rfl
    | @cons _ nxt _ hadj _ =>
      have hm : nxt ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
      rw [hu, Finset.mem_singleton] at hm
      exact hp nxt (by simp) hm

theorem weak_or_cycle {k : ℕ} (hk : 7 ≤ k) (cut : LargeSideTheorem k) (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (hc : 3 ≤ Fintype.card V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) : IsWeak G k ∨ ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  by_cases ans : ∃ m ∈ G.cycleLengths, k ∣ m
  · exact Or.inr ans
  left
  by_cases hr : 3 ≤ G.degree r
  · exact Or.inl ((typeI_or_cycle (by omega) cut G r htwo hd hr).resolve_right ans)
  right
  have h2 := two_le_degree hc htwo r
  have d2 : (G.neighborFinset r).card = 2 := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp d2
  have hn : ∀ w, G.Adj r w ↔ w = x ∨ w = y := by
    intro w
    rw [← mem_neighborFinset,heq,mem_insert,mem_singleton]
  have hx : G.Adj r x := (hn _).mpr (Or.inl rfl)
  have hy : G.Adj r y := (hn _).mpr (Or.inr rfl)
  let X : Without r := ⟨x,hx.ne.symm⟩
  let Y : Without r := ⟨y,hy.ne.symm⟩
  have hXY : X ≠ Y := fun e => hxy (congrArg Subtype.val e)
  have hcard : 4 ≤ Fintype.card (Without r) := by
    have hlarge := (hd x hx.ne.symm).trans_lt (G.degree_lt_card_verts x)
    change 4 ≤ Fintype.card {w : V // ¬ w = r}
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_subtype_eq]
    omega
  have miss : ¬ G.Adj X.val Y.val := fun h =>
    ans (triangle_at_cut (by omega) hpaths G r htwo hd X Y h hn hcard)
  let H := smooth G r X Y
  have dH (w : Without r) : k ≤ H.degree w := by
    rw [show H.degree w = G.degree w.val from smooth_degree_eq G r X Y hXY miss hn w]
    exact hd _ w.property
  have bnd : Boundary G {w | w ≠ r} X Y := by
    intro w v h hout
    have eq : v = r := by simpa using hout
    exact ((hn w.val).mp (eq ▸ h.symm)).imp Subtype.ext Subtype.ext
  obtain ⟨hH,hHr⟩ := rooted_side htwo.1 htwo.2 hXY bnd
  refine ⟨r,X,Y,hXY,hn,⟨hcard,hH,?_⟩,?_⟩
  · intro a
    refine ⟨hHr a,?_⟩
    intro b
    apply (delete_pair_iso H a b).connected_iff.mpr
    have hne : a ≠ b.val := Ne.symm b.property
    have hab : a.val ≠ b.val.val := fun eq => hne (Subtype.ext eq)
    have nonempty : (univ \ {a,b.val} : Finset (Without r)).Nonempty := by
      apply card_pos.mp
      have hh := card_sdiff_add_card_eq_card (subset_univ ({a,b.val} : Finset (Without r)))
      rw [card_univ,card_pair hne] at hh
      omega
    exact smooth_connected_after_pair G r X Y hXY hn a b.val nonempty
      (reachable_after_pair (by omega) cut G r htwo hd ans a.val b.val.val hab)
  · exact @SimpleGraph.le_minDegree_of_forall_le_degree _ H _ _ ⟨X⟩ k dH

theorem odd_target_of_weak
    (paths : ∀ k, 7 ≤ k → Odd k → RootedPathTheorem k)
    (weak : ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}, 7 ≤ k → Odd k →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWeak G k →
        ∃ m ∈ G.cycleLengths, k ∣ m) :
    DeanPorted.OddGoal := by
  intro V _ _ k hk ho G _ hc hd
  apply divisible_of_block (k := k) (by omega) _ G hc hd
  intro W _ _ B _ r hsize htwo hdeg
  exact (weak_or_cycle hk (large_sides_of_odd (by omega) ho (paths k hk ho)) (paths k hk ho) B r hsize htwo hdeg).elim
    (weak hk ho B) id

end DeanReduction

namespace DeanSeparations
open scoped Classical
open SimpleGraph DeanPolygons DeanProgressions DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}

def Pair (G : SimpleGraph V) (S : Set V) (u v : V) (lower : ℕ) : Prop :=
  ∃ a b, PathIn G S u v a ∧ PathIn G S u v b ∧ a % 2 ≠ b % 2 ∧ lower ≤ a ∧ lower ≤ b

theorem Pair.rev {S u v l} (p : Pair G S u v l) : Pair G S v u l := by
  obtain ⟨a,b,x,y,hs,ha,hb⟩ := p
  exact ⟨a,b,x.rev,y.rev,hs,ha,hb⟩

theorem Pair.mono {S U u v l m} (p : Pair G S u v l) (hs : S ⊆ U) (h : m ≤ l) :
    Pair G U u v m := by
  obtain ⟨a,b,x,y,hd,ha,hb⟩ := p
  exact ⟨a,b,x.enlarge hs,y.enlarge hs,hd,by omega,by omega⟩

theorem Pair.prepend {S T u v w l m} (q : PathIn G T u v l)
    (p : Pair G S v w m) (meet : JoinAt T S v) : Pair G (T ∪ S) u w (l+m) := by
  obtain ⟨a,b,x,y,hd,ha,hb⟩ := p
  exact ⟨_,_,join_paths q x meet,join_paths q y meet,by omega,by omega,by omega⟩

theorem coloring_or_odd_cycle [Fintype V] (hc : G.Connected) :
    Nonempty (G.Coloring Bool) ∨ ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ Odd p.length := by
  classical
  obtain ⟨B,sub,tree⟩ := hc.exists_isTree_le
  let c := B.recolorOfEquiv finTwoEquiv tree.coloringTwo
  by_cases valid : ∀ u v, G.Adj u v → c u ≠ c v
  · exact Or.inl ⟨⟨c,fun {u v} h => valid u v h⟩⟩
  push Not at valid
  obtain ⟨u,v,e,eq⟩ := valid
  obtain ⟨w⟩ := tree.connected u v
  let q := w.toPath
  have even := (c.even_length_iff_congr q.val).mpr (by rw [eq])
  have pos : 0 < q.val.length := by
    have h := Walk.not_nil_of_ne (p := q.val) e.ne
    exact Walk.not_nil_iff_lt_length.mp h
  let f := SimpleGraph.Hom.ofLE sub
  let p := q.val.map f
  have hp : p.IsPath := q.property.map (Function.injective_id)
  have hl : p.length=q.val.length := Walk.length_map _ _
  let cy := p.cons e.symm
  have len : cy.length=q.val.length+1 := by simp [cy,hl]
  exact Or.inr ⟨_,cy,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [cy] using hp,by obtain ⟨a,ha⟩ := even; omega⟩,
    Nat.odd_iff.mpr (by have := Nat.even_iff.mp even; omega)⟩

theorem Pair.lift {H : SimpleGraph V} (le : G ≤ H) {S u v lo}
    (p : Pair G S u v lo) : Pair H S u v lo := by
  have lift {l} (h : PathIn G S u v l) : PathIn H S u v l := by
    obtain ⟨w,hw,hl,hs⟩ := h
    let f := SimpleGraph.Hom.ofLE le
    have h' : PathIn H S (f u) (f v) l := by
      refine ⟨w.map f,hw.map Function.injective_id,by simpa using hl,?_⟩
      intro z hz
      rw [Walk.support_map,List.mem_map] at hz
      obtain ⟨a,ha,rfl⟩ := hz
      exact hs _ ha
    exact h'
  obtain ⟨a,b,ha,hb,ne,h₁,h₂⟩ := p
  exact ⟨a,b,lift ha,lift hb,ne,h₁,h₂⟩

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions DeanPolygons

theorem paths_from_end_block_except_terminals {V W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {B : SimpleGraph W} [DecidableRel B.Adj] {k : ℕ}
    (paths : RootedPathTheorem k) (hc : G.Connected) (f : B ↪g G) (b : W)
    (hs : 4 ≤ Fintype.card W) (ht : IsTwoConn B)
    (boundary : ∀ v w, G.Adj (f v) w → w ∉ Set.range f → v=b)
    (u : W) (hub : u ≠ b) (v : V) (hne : f u ≠ v)
    (hd : ∀ z ≠ b, z ≠ u → f z ≠ v → k ≤ B.degree z) :
    Admissible (Through G (f u) v Set.univ) (k-1) := by
  classical
  let S := Set.range f
  have family (t : W) (hut : u ≠ t) (avoid : ∀ z, z ≠ t → f z ≠ v) :
      ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<k-1, PathIn G S (f u) (f t) (a+d*i) := by
    have aug : B ≤ addEdge B u t := le_addEdge _ _ _
    obtain ⟨a,d,step,run⟩ := paths B u t hut hs (ht.1.mono aug)
      (fun r => (ht.2 r).mono (fun _ _ h => Or.inl h)) (by
        intro v w vu vt wu wt h
        by_cases eq : v=b
        · exact Or.inr (hd w (fun he => h (eq.trans he.symm)) wu (avoid w wt))
        · exact Or.inl (hd v eq vu (avoid v vt)))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,_⟩ := run i hi
    refine ⟨w.map f.toHom,hw.map f.injective,by simpa using hl,?_⟩
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨w,_,rfl⟩ := hz
    exact ⟨w,rfl⟩
  by_cases hv : v ∈ S
  · obtain ⟨t,rfl⟩ := hv
    obtain ⟨a,d,step,h⟩ := family t (fun e => hne (congrArg f e)) (fun z ne eq => ne (f.injective eq))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨p,hp,hl,_⟩ := h i hi
    exact ⟨p,hp,hl,by simp⟩
  let T := {w : V | w=f b ∨ w ∉ S}
  let C : T := ⟨f b,Or.inl rfl⟩
  let Y : T := ⟨v,Or.inr hv⟩
  let incl := Function.Embedding.subtype (· ∈ T)
  have htconn : (G.induce T).Connected := by
    apply connected_of_accessible_projection incl C (fun a b => hc (incl a) (incl b))
      (fun _ _ h => h)
    intro a w h hw
    have hout : w ∉ T := fun hin => hw ⟨⟨w,hin⟩,rfl⟩
    have win : w ∈ S := by by_contra miss; exact hout (Or.inr miss)
    obtain ⟨z,rfl⟩ := win
    left
    apply Subtype.ext
    exact a.property.resolve_right (fun ha => hout (Or.inl (congrArg f (boundary z a.val h.symm ha))))
  obtain ⟨q⟩ := htconn C Y
  let p := q.toPath
  let e : G.induce T ↪g G := Embedding.induce T
  have tail : PathIn G T (e C) (e Y) p.val.length := by
    refine ⟨p.val.map e.toHom,p.property.map e.injective,by simp,?_⟩
    intro w hw
    rw [Walk.support_map,List.mem_map] at hw
    obtain ⟨t,_,rfl⟩ := hw
    exact t.property
  obtain ⟨a,d,step,run⟩ := family b hub (fun z _ eq => hv ⟨z,eq⟩)
  refine ⟨a+p.val.length,d,step,fun i hi => ?_⟩
  obtain ⟨w,hw,hl,_⟩ := join_paths (run i hi) tail (fun _ hin ht => ht.resolve_right (fun h => h hin))
  exact ⟨w,hw,hl.trans (by omega),by simp⟩

end DeanSeparations
