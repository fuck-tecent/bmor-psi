import Conjectures.ArxivProblems.DeanGeneral.OddCore

/- Open Math Agents #103669, jeongminl and contributors, Apache 2.0.
   Ported to the finite graph statement. -/

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tetragonal_enlarged_core_bounds {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    let X := C ∪ R
    (∀ a ∈ R, ∀ v ∉ C, G.Adj a v → (G.neighborFinset v ∩ X).card ≤ 1) ∧
      ∀ v ∉ X, (G.neighborFinset v ∩ X).card ≤ m-2 := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  change (∀ a ∈ R, ∀ v ∉ C, G.Adj a v → (G.neighborFinset v ∩ X).card ≤ 1) ∧
    ∀ v ∉ X, (G.neighborFinset v ∩ X).card ≤ m-2
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have fresh {z : V} (h : z ∉ C) : z ∉ vertexSet f (2*m) := fun t => h ((memC _).mpr t)
  have one (a : V) (ar : a ∈ R) (v : V) (vc : v ∉ C) (av : G.Adj a v) :
      (G.neighborFinset v ∩ X).card ≤ 1 := by
    have A := (memR _).mp ar
    have no := no_core_neighbors_beside_heavy hm p color maximum (fresh A.1) (fresh vc) av A.2
    have only (z : V) (h : z ∈ G.neighborFinset v ∩ X) : z=a := by
      obtain ⟨e,inside⟩ := mem_inter.mp h
      have vz := (G.mem_neighborFinset _ _).mp e
      rcases mem_union.mp inside with zc|zr
      · obtain ⟨i,hi,rfl⟩ := (memC _).mp zc
        exact (no i hi vz).elim
      · by_contra ne
        have Z := (memR _).mp zr
        obtain ⟨g,Q⟩ := tetragonal_shared_heavy_grows hm p color (Ne.symm ne)
          (fresh A.1) (fresh Z.1) (fresh vc) av vz.symm A.2 Z.2
        exact maximum g Q
    exact card_le_one.mpr (fun u hu w hw => (only u hu).trans (only w hw).symm)
  refine ⟨one,fun v vo => ?_⟩
  have vc : v ∉ C := fun h => vo (mem_union_left _ h)
  by_cases sees : ∃ a ∈ R, G.Adj a v
  · obtain ⟨a,ar,av⟩ := sees
    exact (one a ar v vc av).trans (by omega)
  · have sub : G.neighborFinset v ∩ X ⊆ G.neighborFinset v ∩ C := by
      intro a h
      obtain ⟨e,ax⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨e,(mem_union.mp ax).resolve_right (fun ar => sees ⟨a,ar,((G.mem_neighborFinset _ _).mp e).symm⟩)⟩
    have bound : ¬ m-1 ≤ (G.neighborFinset v ∩ C).card := fun h => vo (mem_union_right _ ((memR _).mpr ⟨vc,h⟩))
    exact (card_le_card sub).trans (by omega)

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def LinkedIn (G : SimpleGraph V) (S : Set V) (a b c d : V) : Prop :=
  ∃ U W : Set V, U ⊆ S ∧ W ⊆ S ∧ Disjoint U W ∧
    (∃ l, PathIn G U a c l) ∧ ∃ l, PathIn G W b d l

def Pairable (G : SimpleGraph V) (S : Set V) (a b c d : V) : Prop :=
  LinkedIn G S a b c d ∨ LinkedIn G S a b d c

structure CoreLinkage (G : SimpleGraph V) (S : Set V) : Prop where
  connected : ∀ a ∈ S, ∀ b ∈ S, ∃ l, PathIn G S a b l
  pairs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d → Pairable G S a b c d

theorem LinkedIn.mono {S T : Set V} {a b c d} (h : LinkedIn G S a b c d) (st : S ⊆ T) :
    LinkedIn G T a b c d := by
  obtain ⟨U,W,us,ws,sep,P,Q⟩ := h
  exact ⟨U,W,us.trans st,ws.trans st,sep,P,Q⟩

theorem LinkedIn.flip {S : Set V} {a b c d} (h : LinkedIn G S a b c d) :
    LinkedIn G S b a d c := by
  obtain ⟨U,W,us,ws,sep,P,Q⟩ := h
  exact ⟨W,U,ws,us,sep.symm,Q,P⟩

theorem LinkedIn.rev {S : Set V} {a b c d} (h : LinkedIn G S a b c d) :
    LinkedIn G S c d a b := by
  obtain ⟨U,W,us,ws,sep,⟨l,P⟩,⟨t,Q⟩⟩ := h
  exact ⟨U,W,us,ws,sep,⟨l,P.rev⟩,t,Q.rev⟩

theorem Pairable.rev {S : Set V} {a b c d} (h : Pairable G S a b c d) : Pairable G S c d a b :=
  h.imp LinkedIn.rev (fun p => p.rev.flip)

theorem Pairable.flip {S : Set V} {a b c d} (h : Pairable G S a b c d) : Pairable G S b a c d :=
  h.elim (fun p => Or.inr p.flip) (fun p => Or.inl p.flip)

theorem LinkedIn.prepend {S : Set V} {a b c d z} (h : LinkedIn G S a b c d)
    (zo : z ∉ S) (e : G.Adj z a) : LinkedIn G (insert z S) z b c d := by
  obtain ⟨U,W,us,ws,sep,⟨l,P⟩,Q⟩ := h
  refine ⟨insert z U,W,Set.insert_subset_insert us,ws.trans (Set.subset_insert ..),?_,
    ⟨_,P.prepend_fresh e (fun u => zo (us u))⟩,Q⟩
  exact Set.disjoint_left.mpr (fun x hx wx => hx.elim (fun eq => zo (eq ▸ ws wx)) (fun ux => Set.disjoint_left.mp sep ux wx))

theorem point_path {S : Set V} {x : V} (hx : x ∈ S) : PathIn G S x x 0 :=
  ⟨.nil,Walk.IsPath.nil,rfl,fun _ h => (by simpa using h : _=x) ▸ hx⟩

theorem CoreLinkage.add_vertex {S : Set V} (H : CoreLinkage G S) {z p q : V} (zo : z ∉ S)
    (ps : p ∈ S) (qs : q ∈ S) (pq : p ≠ q) (zp : G.Adj z p) (zq : G.Adj z q) :
    CoreLinkage G (insert z S) := by
  have via (v : V) (vs : v ∈ S) : ∃ l, PathIn G (insert z S) z v l := by
    obtain ⟨l,P⟩ := H.connected p ps v vs
    exact ⟨_,P.prepend_fresh zp zo⟩
  refine ⟨?_,?_⟩
  · intro a ha b hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact ⟨0,point_path (Or.inl rfl)⟩
    · exact via _ hb
    · obtain ⟨l,P⟩ := via _ ha
      exact ⟨l,P.rev⟩
    · obtain ⟨l,P⟩ := H.connected a ha b hb
      exact ⟨l,P.enlarge (Set.subset_insert ..)⟩
  · have new (b : V) (bs : b ∈ S) (c d : V) (cs : c ∈ insert z S) (ds : d ∈ insert z S) (cd : c ≠ d) :
        Pairable G (insert z S) z b c d := by
      have both (d : V) (ds : d ∈ S) : LinkedIn G (insert z S) z b z d := by
        refine ⟨{z},S,Set.singleton_subset_iff.mpr (Or.inl rfl),Set.subset_insert ..,?_,
          ⟨0,point_path rfl⟩,H.connected b bs d ds⟩
        exact Set.disjoint_left.mpr (fun v h vs => zo ((Set.mem_singleton_iff.mp h) ▸ vs))
      rcases cs with rfl|cs
      · exact Or.inl (both d (ds.resolve_left (Ne.symm cd)))
      rcases ds with rfl|ds
      · exact Or.inr (both c cs)
      obtain ⟨v,vs,vb,e⟩ : ∃ v ∈ S, v ≠ b ∧ G.Adj z v := by
        by_cases pb : p=b
        · exact ⟨q,qs,pb ▸ (Ne.symm pq),zq⟩
        · exact ⟨p,ps,pb,zp⟩
      exact (H.pairs v vs b bs c cs d ds vb cd).imp (fun h => h.prepend zo e) (fun h => h.prepend zo e)
    intro a ha b hb c hc d hd ab cd
    rcases ha with rfl|ha
    · exact new b (hb.resolve_left (Ne.symm ab)) c d hc hd cd
    rcases hb with rfl|hb
    · exact (new a ha c d hc hd cd).flip
    rcases hc with rfl|hc
    · exact (new d (hd.resolve_left (Ne.symm cd)) a b (Or.inr ha) (Or.inr hb) ab).rev
    rcases hd with rfl|hd
    · exact (new c hc a b (Or.inr ha) (Or.inr hb) ab).flip.rev
    exact (H.pairs a ha b hb c hc d hd ab cd).imp
      (fun p => p.mono (Set.subset_insert ..)) (fun p => p.mono (Set.subset_insert ..))

theorem boundary_core_linkage {n : ℕ} {f : ℕ → V} (p : BoundaryOrder G n f) : CoreLinkage G (vertexSet f n) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ⟨_,(p.arcs lt hj).1⟩
    · exact ⟨0,point_path ⟨i,hi,rfl⟩⟩
    · exact ⟨_,(p.arcs gt hi).1.rev⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ ab cd
    let A := fun s : Bool => if s then b else a
    let B := fun s : Bool => if s then d else c
    have da : a ≠ b := fun e => ab (congrArg f e)
    have db : c ≠ d := fun e => cd (congrArg f e)
    obtain ⟨i,j,U,W,l,t,us,ws,dis,P,Q⟩ := disjoint_arcs p A B
      (by intro s; cases s <;> simp [A,ha,hb]) (by intro s; cases s <;> simp [B,hc,hd])
      (by intro s; cases s <;> simp [A,da,Ne.symm da]) (by intro s; cases s <;> simp [B,db,Ne.symm db])
    have h : LinkedIn G (vertexSet f n) (f (A i)) (f (A (!i))) (f (B j)) (f (B (!j))) :=
      ⟨U,W,us,ws,dis,⟨l,P⟩,t,Q⟩
    cases i <;> cases j
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h.flip
    · exact Or.inl h.flip

theorem enlarged_core_linkage [DecidableEq V] {S : Set V} (H : CoreLinkage G S) (R : Finset V)
    (outside : ∀ z ∈ R, z ∉ S) (neighbors : ∀ z ∈ R, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ G.Adj z p ∧ G.Adj z q) :
    CoreLinkage G (S ∪ (R : Set V)) := by
  induction R using Finset.induction_on with
  | empty => simpa using H
  | @insert z R fresh ih =>
    obtain ⟨a,as,b,bs,ab,za,zb⟩ := neighbors z (Finset.mem_insert_self ..)
    have old := ih (fun y yr => outside y (Finset.mem_insert_of_mem yr))
      (fun y yr => neighbors y (Finset.mem_insert_of_mem yr))
    have zo : z ∉ S ∪ (R : Set V) := fun h => h.elim (outside z (Finset.mem_insert_self ..)) fresh
    simpa only [Finset.coe_insert,Set.union_insert] using old.add_vertex zo (Or.inl as) (Or.inl bs) ab za zb

end DeanPolygons

namespace DeanShortest
open SimpleGraph DeanBlocks DeanPolygons DeanProgressions DeanSeparations Finset
variable {V : Type} {G : SimpleGraph V}

def PortFamily (G : SimpleGraph V) (M X : Set V) (k : ℕ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ∃ s d, (d=1 ∨ d=2) ∧
    ∀ i < k, PathIn G (insert a (insert b M)) a b (s+d*i+2)

theorem exterior_port_family [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M X : Finset V) (two : IsTwoConn G) (con : (G.induce (M : Set V)).Connected)
    (big : 2 ≤ M.card) (core : 2 ≤ X.card) (dis : Disjoint M X)
    (boundary : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X)
    {k : ℕ} (hk : 7 ≤ k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (bounded : ∀ v ∈ M, v ≠ r → (G.neighborFinset v ∩ X).card ≤ 2) :
    PortFamily G M X (k-3) := by
  obtain ⟨c,cX⟩ := card_pos.mp (by omega : 0<X.card)
  obtain ⟨w,wm,wr⟩ := exists_mem_ne big r
  obtain ⟨u,um,ur,pos,F⟩ := component_pivot_away_from_exception G X c cX two
    (k := k) (L := 2) (by omega) r high M con (Finset.disjoint_coe.mpr dis)
    boundary ⟨w,wm,wr⟩ bounded (fun _ _ _ => paths _ (by omega))
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨ua,ax⟩ := mem_inter.mp ha
  obtain ⟨b,bx,ba⟩ := exists_mem_ne core a
  have fresh (x : V) (xx : x ∈ X) : x ∉ M := fun h => Finset.disjoint_left.mp dis h xx
  obtain ⟨v,vm,x,xm,y,ym,vu,xy,ux,vy⟩ := disjoint_attachment_edges two M um (fresh a ax)
    ((G.mem_neighborFinset _ _).mp ua) (exists_mem_ne big u) ⟨b,fresh b bx,ba⟩
  obtain ⟨s,d,step,F⟩ := F v vm vu.symm
  have b := bounded u um ur
  refine ⟨x,boundary u um x xm ux,y,boundary v vm y ym vy,xy,s,d,step,fun i hi => ?_⟩
  obtain ⟨q,hq,hl,S⟩ := F i (by omega)
  apply with_attachments (S := (M : Set V)) _ ux.symm vy.symm xm ym xy
  exact ⟨q,hq,hl,fun z hz => (S _ hz).elim (fun h => h ▸ um) (fun h => h.elim (fun e => e ▸ vm) id)⟩

theorem enlarged_component_path_sum {M N X : Set V} (links : CoreLinkage G X)
    (hd : Disjoint M N) (hm : Disjoint M X) (hn : Disjoint N X) {s t : ℕ}
    (left : PortFamily G M X (s+2)) (right : PortFamily G N X (t+2)) :
    Admissible G.cycleLengths (s+t+3) := by
  obtain ⟨a,ax,b,bx,ab,start,d,step,L⟩ := left
  obtain ⟨c,cx,e,ex,ce,other,g,gs,R⟩ := right
  have use {c e : V} (link : LinkedIn G X a b c e)
      (R : ∀ i < t+2, PathIn G (insert c (insert e N)) c e (other+g*i+2)) :
      Admissible G.cycleLengths (s+t+3) := by
    obtain ⟨U,W,us,ws,sep,⟨l,P⟩,⟨m,Q⟩⟩ := link
    have ends {S : Set V} {a b : V} {l} (p : PathIn G S a b l) : b ∈ S := by
      obtain ⟨w,_,_,su⟩ := p
      exact su b w.end_mem_support
    have cu := ends P
    have ew := ends Q
    let A := {z : ℕ | z ∈ Through G a b M ∧ 2 ≤ z}
    let B := {z : ℕ | z ∈ Through G a b (N ∪ X) ∧ 2 ≤ z}
    have LA : Admissible A (s+2) := by
      refine ⟨start+2,d,step,fun i hi => ?_⟩
      obtain ⟨p,hp,lp,T⟩ := L i hi
      exact ⟨⟨p,hp,lp.trans (by omega),T⟩,by omega⟩
    have RB : Admissible B (t+2) := by
      refine ⟨l+other+2+m,g,gs,fun i hi => ?_⟩
      let K := insert c (insert e N)
      have meet : JoinAt U K c := by
        intro v vu vk
        rcases vk with eq|eq|vn
        · exact eq
        · exact (Set.disjoint_left.mp sep vu (eq ▸ ew)).elim
        · exact (Set.disjoint_left.mp hn vn (us vu)).elim
      have meet' : JoinAt (U ∪ K) W e := by
        intro v hv vw
        rcases hv with vu|(eq|eq|vn)
        · exact (Set.disjoint_left.mp sep vu vw).elim
        · exact (Set.disjoint_left.mp sep (eq ▸ cu) vw).elim
        · exact eq
        · exact (Set.disjoint_left.mp hn vn (ws vw)).elim
      obtain ⟨p,hp,lp,S⟩ := join_paths (join_paths P (R i hi) meet) Q.rev meet'
      refine ⟨⟨p,hp,lp.trans (by omega),fun z hz => Or.inr (Or.inr ?_)⟩,by omega⟩
      rcases S z hz with (zu|(eq|eq|zn))|zw
      · exact Or.inr (us zu)
      · exact Or.inr (us (eq ▸ cu))
      · exact Or.inr (ws (eq ▸ ew))
      · exact Or.inl zn
      · exact Or.inr (ws zw)
    exact add_admissible LA RB (fun a ha b hb =>
      (sum_through ab (Set.disjoint_union_right.mpr ⟨hd,hm⟩) ha.1 hb.1).resolve_left
        (by change a+b ≠ 2; have := ha.2; have := hb.2; omega))
  rcases links.pairs a ax b bx c cx e ex ab ce with h|h
  · exact use h R
  · exact use h (fun i hi => Set.insert_comm e c N ▸ (R i hi).rev)

end DeanShortest

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem small_ports_close {k m j : ℕ} (hk : 7 ≤ k) (hm : 3 ≤ m) (small : m ≤ 4)
    (ho : Odd k) {g : ℕ → V} (Q : EarPolygon G 2 (2*m) g) (side : j=1 ∨ j=2*m-1)
    {X M : Set V} (sub : vertexSet g (2*m) ⊆ X) (sep : Disjoint M X)
    {u v A B : V} (um : u ∈ M) (vm : v ∈ M) (ne : u ≠ v) (ab : A ≠ B)
    (uA : G.Adj u A) (vB : G.Adj v B) (ax : A ∈ X) (bx : B ∈ X)
    (left : A=g 0 ∨ (A ∉ vertexSet g (2*m) ∧ G.Adj A (g 0)))
    (right : B=g j ∨ (B ∉ vertexSet g (2*m) ∧ G.Adj B (g j)))
    (F : Admissible (Through G u v M) (k-(m-2)-1)) :
    ∃ l ∈ G.cycleLengths, k ∣ l := by
  have family (t : ℕ) (ht : t < m) : PathIn G (vertexSet g (2*m)) (g 0) (g j) (1+2*t) := by
    apply Q.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega)
    unfold PairRange
    rcases side with eq|eq <;> rw [eq,Nat.sub_zero] <;> omega
  have I : ∃ s, ∀ t < m, PathIn G X A B (s+2*t) := by
    rcases left with rfl|⟨freshA,ea⟩ <;> rcases right with rfl|⟨freshB,eb⟩
    · exact ⟨1,fun t ht => (family t ht).enlarge sub⟩
    · refine ⟨2,fun t ht => ?_⟩
      have P := (((family t ht).rev.prepend_fresh eb freshB).rev).enlarge (Set.insert_subset bx sub)
      exact (show 1+2*t+1=2+2*t by omega) ▸ P
    · refine ⟨2,fun t ht => ?_⟩
      have P := ((family t ht).prepend_fresh ea freshA).enlarge (Set.insert_subset ax sub)
      exact (show 1+2*t+1=2+2*t by omega) ▸ P
    · refine ⟨3,fun t ht => ?_⟩
      have P := (with_attachments (family t ht) ea eb freshA freshB ab).enlarge
        (Set.insert_subset ax (Set.insert_subset bx sub))
      exact (show 1+2*t+2=3+2*t by omega) ▸ P
  obtain ⟨s,I⟩ := I
  let Y := {l | l ∈ Through G u v X ∧ 3 ≤ l}
  have inner : Admissible Y ((m-2)+2) := by
    refine ⟨s+2,2,Or.inr rfl,fun t ht => ?_⟩
    have P := I t (by omega)
    have pos : 0<s+2*t := by
      obtain ⟨w,_,lw,_⟩ := P
      by_contra! zero
      exact ab (Walk.exists_length_eq_zero_iff.mp ⟨w,by omega⟩)
    obtain ⟨p,hp,lp,S⟩ := with_attachments P uA vB (Set.disjoint_left.mp sep um) (Set.disjoint_left.mp sep vm) ne
    exact ⟨⟨p,hp,lp.trans (by omega),S⟩,by omega⟩
  rw [show k-(m-2)-1=(k-m-1)+2 by omega] at F
  obtain ⟨a,d,step,R⟩ := add_admissible F inner (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne sep ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible ho ⟨a,d,step,fun i hi => R i (by omega)⟩

theorem small_optimal_tetragonal_core {m k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hm : 3 ≤ m) (small : m ≤ 4)
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) (weak : IsWeak G k) (color : G.Coloring Bool)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (maximum : ∀ h, ¬ EarPolygon G 2 (2*m+2) h)
    {w z : V} :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    z ∈ R → w ∉ C ∪ R → G.Adj z w → ∃ l ∈ G.cycleLengths, k ∣ l := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  let U := univ \ X
  change z ∈ R → w ∉ X → G.Adj z w → _
  intro zr wo zw
  let M := compIn G U w
  have memU (v : V) : v ∈ U ↔ v ∉ X := by simp [U]
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have cX : C ⊆ X := subset_union_left
  have rX : R ⊆ X := subset_union_right
  have fu (i : ℕ) (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  have two := two_connected G weak
  obtain ⟨r,high⟩ := second_degree G weak
  have ord := p.order_le
  have minimum (v : V) := two_le_degree (by omega : 3 ≤ Fintype.card V) two v
  obtain ⟨one,cap⟩ := tetragonal_enlarged_core_bounds hm p color maximum
  have out {a v : V} (vm : v ∈ compIn G U a) : v ∉ X := (memU _).mp (compIn_subset vm)
  have sep (a : V) : Disjoint (compIn G U a) X := Finset.disjoint_left.mpr (fun _ h => out h)
  have bd (a v : V) (vm : v ∈ compIn G U a) (b : V) (bo : b ∉ compIn G U a) (e : G.Adj v b) : b ∈ X :=
    by by_contra miss; exact compIn_no_edge_out vm ((memU _).mpr miss) bo e
  have wu := (memU w).mpr wo
  have wm : w ∈ M := self_mem_compIn wu
  have size (a : V) (au : a ∈ U) (lt : (G.neighborFinset a ∩ X).card < G.degree a) : 2 ≤ (compIn G U a).card := by
    by_contra! tiny
    have am := self_mem_compIn (G := G) au
    have sub : G.neighborFinset a ⊆ G.neighborFinset a ∩ X := by
      intro b hb
      have e := (G.mem_neighborFinset _ _).mp hb
      exact mem_inter.mpr ⟨hb,bd a a am b (fun bm => e.ne (card_le_one.mp (by omega) _ am _ bm)) e⟩
    have h := card_le_card sub
    rw [card_neighborFinset_eq_degree] at h
    omega
  have big : 2 ≤ M.card := size w wu ((one z zr w (fun c => wo (cX c)) zw).trans_lt (minimum w))
  have sizeX : 2 ≤ X.card := by
    have s : {f 0,f 1} ⊆ X := insert_subset (cX (fu 0 (by omega))) (singleton_subset_iff.mpr (cX (fu 1 (by omega))))
    have h := card_le_card s
    rwa [card_pair (p.boundary.step 0 (by omega)).ne] at h
  by_cases extra : ∃ a ∈ U, a ≠ r ∧ a ∉ M
  · obtain ⟨a,au,ar,am⟩ := extra
    have lim : (G.neighborFinset a ∩ X).card ≤ m-2 := cap a ((memU _).mp au)
    have bigA := size a au (lt_of_lt_of_le (by omega) (high a ar))
    have make (b : V) (bu : b ∈ U) (lg : 2 ≤ (compIn G U b).card) :=
      exterior_port_family (compIn G U b) X two (connected_induce_compIn bu) lg sizeX
        (sep b) (bd b) hk r high paths (fun t tm _ => (cap t (out tm)).trans (by omega))
    have dis : Disjoint (M : Set V) (compIn G U a : Set V) := by
      apply Set.disjoint_left.mpr
      intro t tm ta
      obtain ⟨_,q,S⟩ := mem_compIn_iff.mp ta
      exact am (walk_in_U_stays_in_compIn tm q.reverse (fun v hv => S v (by simpa using hv)) a q.reverse.end_mem_support)
    have link : CoreLinkage G (X : Set V) := by
      have eq : (C : Set V)=vertexSet f (2*m) := Set.ext memC
      rw [show (X : Set V)=(C : Set V) ∪ (R : Set V) from Finset.coe_union ..,eq]
      apply enlarged_core_linkage (boundary_core_linkage p.boundary)
      · intro t ht tc
        exact ((memR _).mp ht).1 ((memC _).mpr tc)
      · intro t ht
        have bound := ((memR _).mp ht).2
        obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset t ∩ C).card)
        obtain ⟨d,hd,db⟩ := exists_mem_ne (by omega : 2 ≤ (G.neighborFinset t ∩ C).card) b
        exact ⟨b,(memC _).mp (mem_inter.mp hb).2,d,(memC _).mp (mem_inter.mp hd).2,db.symm,
          (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp hd).1⟩
    have count : k-3=(k-5)+2 := by omega
    have L := make w wu big
    have N := make a au bigA
    rw [count] at L N
    obtain ⟨s,d,step,F⟩ := enlarged_component_path_sum link dis (Finset.disjoint_coe.mpr (sep w))
      (Finset.disjoint_coe.mpr (sep a)) L N
    exact divisible_of_odd_admissible ho ⟨s,d,step,fun i hi => F i (by omega)⟩
  have cover (v : V) (vu : v ∈ U) (vr : v ≠ r) : v ∈ M := by
    by_contra miss
    exact extra ⟨v,vu,vr,miss⟩
  have inM (a : V) (ar : a ∈ R) (v : V) (vu : v ∈ U) (av : G.Adj a v) : v ∈ M := by
    by_cases vr : v=r
    · have outside := size v vu ((one a ar v (fun c => (memU _).mp vu (cX c)) av).trans_lt (minimum v))
      obtain ⟨y,ym,yv⟩ := exists_mem_ne outside v
      have yM := cover y (compIn_subset ym) (vr ▸ yv)
      obtain ⟨_,q,S⟩ := mem_compIn_iff.mp ym
      exact walk_in_U_stays_in_compIn yM q.reverse (fun t ht => S t (by simpa using ht)) v q.reverse.end_mem_support
    · exact cover v vu vr
  let active := fun a : V => ∃ v ∈ M, G.Adj v a
  have activeOr (a : V) (ar : a ∈ R) (nr : a ≠ r) : active a := by
    by_contra none
    have sub : G.neighborFinset a ⊆ G.neighborFinset a ∩ C := by
      intro v hv
      have av := (G.mem_neighborFinset _ _).mp hv
      refine mem_inter.mpr ⟨hv,?_⟩
      by_contra vc
      by_cases vr : v ∈ R
      · have lo := ((memR v).mp vr).2
        have b : (G.neighborFinset v ∩ X).card ≤ 1 := one a ar v vc av
        have le := Finset.card_le_card (Finset.inter_subset_inter_left (s := G.neighborFinset v) cX)
        omega
      · have vu : v ∈ U := (memU _).mpr (fun h => (mem_union.mp h).elim vc vr)
        exact none ⟨v,inM a ar v vu av,av.symm⟩
    have b := (card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color a)
    rw [card_neighborFinset_eq_degree] at b
    have := high a nr
    omega
  obtain ⟨t,tm,tr⟩ := exists_mem_ne big r
  have dis := Finset.disjoint_coe.mpr (sep w)
  obtain ⟨u,um,_,pos,F⟩ := component_pivot_away_from_exception G X (f 0) (cX (fu 0 (by omega)))
    two (k := k) (L := m-2) (by omega) r high M (connected_induce_compIn wu) dis (bd w)
    ⟨t,tm,tr⟩ (fun v vm _ => cap v (out vm)) (fun j _ _ => paths (k-j) (by omega))
  obtain ⟨A,hA⟩ := card_pos.mp pos
  obtain ⟨eA,ax⟩ := mem_inter.mp hA
  have uA := (G.mem_neighborFinset _ _).mp eA
  have arm : ∃ i<2*m, A=f i ∨ (A ∈ R ∧ G.Adj A (f i)) := by
    rcases mem_union.mp ax with ac|ar
    · obtain ⟨i,hi,eq⟩ := (memC _).mp ac
      exact ⟨i,hi,Or.inl eq.symm⟩
    · have b := ((memR _).mp ar).2
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset A ∩ C).card)
      obtain ⟨i,hi,rfl⟩ := (memC _).mp (mem_inter.mp hx).2
      exact ⟨i,hi,Or.inr ⟨ar,(G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩⟩
  obtain ⟨i,hi,arm⟩ := arm
  let g := fun j => f ((j+i) % (2*m))
  have Q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have zero : g 0=f i := by simp [g,Nat.mod_eq_of_lt hi]
  have gc (j : ℕ) : g j ∈ C := fu _ (Nat.mod_lt _ (by omega))
  have inc : vertexSet g (2*m) ⊆ (C : Set V) := by rintro _ ⟨j,_,rfl⟩; exact gc j
  have arm' : A=g 0 ∨ (A ∈ R ∧ G.Adj A (g 0)) := zero ▸ arm
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by revert ab bc; decide +revert
  have edge (j : ℕ) (side : j=1 ∨ j=2*m-1) : G.Adj (g 0) (g j) := side.elim
    (fun eq => eq ▸ Q.boundary.step 0 (by omega)) (fun eq => eq ▸ Q.boundary.close.symm)
  have noDouble (y : V) (yr : y ∈ R) (uy : G.Adj u y) (v : V) (vx : v ∈ X) (uv : G.Adj u v) : y=v :=
    card_le_one.mp (one y yr u (fun c => out um (cX c)) uy.symm) y
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uy,rX yr⟩) v (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vx⟩)
  have finish (j : ℕ) (side : j=1 ∨ j=2*m-1) (v B : V) (vm : v ∈ M) (ne : u ≠ v)
      (ab : A ≠ B) (vB : G.Adj v B) (bx : B ∈ X) (right : B=g j ∨ (B ∈ R ∧ G.Adj B (g j))) :
      ∃ l ∈ G.cycleLengths, k ∣ l := by
    have fresh (b : V) (br : b ∈ R) : b ∉ vertexSet g (2*m) := fun c => ((memR _).mp br).1 (inc c)
    apply small_ports_close hk hm small ho Q side (inc.trans cX) dis um vm ne ab uA vB ax bx
      (arm'.imp_right (fun h => ⟨fresh _ h.1,h.2⟩)) (right.imp_right (fun h => ⟨fresh _ h.1,h.2⟩))
    obtain ⟨s,d,step,E⟩ := F v vm ne
    have bound : (G.neighborFinset u ∩ X).card ≤ m-2 := cap u (out um)
    exact ⟨s,d,step,fun i hi => E i (by omega)⟩
  by_cases heavy : ∃ b ∈ R, active b ∧ color b=color (g 0)
  · obtain ⟨b,br,⟨v,vm,vb⟩,col⟩ := heavy
    have e1 := color.valid (edge _ (Or.inl rfl))
    have el := color.valid (edge _ (Or.inr rfl))
    have choices := tetragonal_heavy_hits_pair p.boundary color ((memR _).mp br).2
      ((memC _).mp (gc 1)) ((memC _).mp (gc (2*m-1))) (fun eq => by have := Q.boundary.inj 1 (by omega) (2*m-1) (by omega) eq; omega)
      (col ▸ e1) (same e1.symm el)
    obtain ⟨j,side,bj⟩ : ∃ j, (j=1 ∨ j=2*m-1) ∧ G.Adj b (g j) :=
      choices.elim (fun e => ⟨1,Or.inl rfl,e⟩) (fun e => ⟨_,Or.inr rfl,e⟩)
    have ab : A ≠ b := by
      intro eq
      rcases arm' with h|⟨_,h⟩
      · exact ((memR _).mp br).1 (eq ▸ h ▸ gc 0)
      · exact color.valid h (eq ▸ col)
    exact finish j side v b vm (fun eq => ab (noDouble b br (eq ▸ vb) A ax uA).symm) ab vb (rX br) (Or.inr ⟨br,bj⟩)
  · obtain ⟨j,side,jr⟩ : ∃ j, (j=1 ∨ j=2*m-1) ∧ g j ≠ r := by
      by_cases e : g 1=r
      · exact ⟨_,Or.inr rfl,fun h => by have := Q.boundary.inj 1 (by omega) (2*m-1) (by omega) (e.trans h.symm); omega⟩
      · exact ⟨1,Or.inl rfl,e⟩
    have outside : ∃ v ∈ M, G.Adj v (g j) := by
      by_contra! none
      have sub : G.neighborFinset (g j) ⊆ insert r (G.neighborFinset (g j) ∩ C) := by
        intro v hv
        by_cases vr : v=r
        · simp [vr]
        refine mem_insert_of_mem (mem_inter.mpr ⟨hv,?_⟩)
        have e := (G.mem_neighborFinset _ _).mp hv
        by_contra vc
        by_cases br : v ∈ R
        · exact heavy ⟨v,br,activeOr v br vr,same (color.valid e).symm (color.valid (edge j side)).symm⟩
        · exact none v (cover v ((memU _).mpr (fun h => (mem_union.mp h).elim vc br)) vr) e.symm
      have b := (card_le_card sub).trans (card_insert_le ..)
      rw [card_neighborFinset_eq_degree] at b
      have low := tetragonal_neighbor_bound p.boundary color (g j)
      change (G.neighborFinset (g j) ∩ C).card ≤ m at low
      have := high _ jr
      omega
    obtain ⟨v,vm,ve⟩ := outside
    have ab : A ≠ g j := by
      rcases arm' with e|⟨ar,_⟩
      · exact e ▸ (edge j side).ne
      · exact fun eq => ((memR _).mp ar).1 (eq ▸ gc j)
    have ne : u ≠ v := by
      intro eq
      have uj : G.Adj u (g j) := eq ▸ ve
      rcases arm' with ag|⟨ar,_⟩
      · exact color.valid (edge j side) (same (color.valid (ag ▸ uA : G.Adj u (g 0))).symm (color.valid uj))
      · exact ab (noDouble A ar uA (g j) (cX (gc j)) uj)
    exact finish j side v (g j) vm ne ab ve (cX (gc _)) (Or.inl rfl)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanWeak DeanBlocks DeanPolygons DeanShortest DeanProgressions DeanSeparations Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_heavy_ends {m k : ℕ} (hm : 5 ≤ m) (hk : 7 ≤ k) (odd : Odd k)
    (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    {M : Set V} {u v x y : V} (um : u ∈ M) (vm : v ∈ M) (ne : u ≠ v) (diff : x ≠ y)
    (ux : G.Adj u x) (vy : G.Adj v y) (family : Admissible (Through G u v M) (k-3)) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    Disjoint M (↑(C ∪ R) : Set V) → x ∈ C ∪ R → y ∈ C ∪ R → (x ∈ R ∨ y ∈ R) →
      ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  change Disjoint M (X : Set V) → x ∈ X → y ∈ X → (x ∈ R ∨ y ∈ R) → _
  intro dis xx yx heavy
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have sub (z : V) (zr : z ∈ R) : insert z (vertexSet f (2*m)) ⊆ (X : Set V) := by
    intro t ht
    rcases ht with eq|tc
    · exact eq ▸ mem_union_right _ zr
    · exact mem_union_left _ ((memC _).mpr tc)
  have core {x y : V} (xx : x ∈ X) (yr : y ∈ R) (ne : x ≠ y) :
      ∃ s, ∀ i < m-1, PathIn G (X : Set V) x y (s+2*i) := by
    have H := (memR _).mp yr
    have get {a : V} (ac : a ∈ C) := tetragonal_heavy_port_paths (by omega : 3 ≤ m) p color
      (fun c => H.1 ((memC _).mpr c)) ((memC _).mp ac) H.2
    rcases mem_union.mp xx with xc|xr
    · obtain ⟨s,F⟩ := get xc
      exact ⟨s,fun i hi => (F i hi).enlarge (sub y yr)⟩
    · have h := (memR _).mp xr
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ C).card)
      obtain ⟨e,ac⟩ := mem_inter.mp ha
      obtain ⟨s,F⟩ := get ac
      have fresh : x ∉ insert y (vertexSet f (2*m)) := fun t => t.elim ne (fun c => h.1 ((memC _).mpr c))
      refine ⟨s+1,fun i hi => ?_⟩
      have P := (F i hi).prepend_fresh ((G.mem_neighborFinset _ _).mp e) fresh
      exact (show s+2*i+1=s+1+2*i by omega) ▸ P.enlarge (Set.insert_subset xx (sub y yr))
  have I : ∃ s, ∀ i < m-1, PathIn G (X : Set V) x y (s+2*i) := by
    rcases heavy with hr|hr
    · obtain ⟨s,I⟩ := core yx hr diff.symm
      exact ⟨s,fun i hi => (I i hi).rev⟩
    · exact core xx hr diff
  obtain ⟨s,I⟩ := I
  let Inner := {l | l ∈ Through G u v (X : Set V) ∧ 3 ≤ l}
  have inside : Admissible Inner ((m-3)+2) := by
    refine ⟨s+2,2,Or.inr rfl,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,S⟩ := with_attachments (I i (by omega)) ux vy (Set.disjoint_left.mp dis um) (Set.disjoint_left.mp dis vm) ne
    have posL : 0 < s+2*i := by
      obtain ⟨q,_,lq,_⟩ := I i (by omega)
      by_contra! zero
      exact diff (Walk.exists_length_eq_zero_iff.mp ⟨q,by omega⟩)
    exact ⟨⟨w,hw,hl.trans (by omega),S⟩,by omega⟩
  have ext : Admissible (Through G u v M) ((k-5)+2) := by
    simpa only [show k-5+2=k-3 by omega] using family
  obtain ⟨a,d,step,P⟩ := add_admissible ext inside (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne dis ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible odd ⟨a,d,step,fun i hi => P i (by omega)⟩

theorem bipartite_tetragonal_component_meeting_heavy {m k : ℕ} (hm : 5 ≤ m) (hk : 7 ≤ k)
    (odd : Odd k) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) (weak : IsWeak G k) (color : G.Coloring Bool)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g)
    (M : Finset V) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (big : 2 ≤ M.card)
    (conn : (G.induce (M : Set V)).Connected) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    Disjoint M (C ∪ R) → (∀ u ∈ M, ∀ v ∉ M, G.Adj u v → v ∈ C ∪ R) →
    (∀ u ∈ M, u ≠ r → (G.neighborFinset u ∩ (C ∪ R)).card ≤ 2) →
    (∃ w ∈ M, ∃ z ∈ R, G.Adj w z) → ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  change Disjoint M X → (∀ u ∈ M, ∀ v ∉ M, G.Adj u v → v ∈ X) →
    (∀ u ∈ M, u ≠ r → (G.neighborFinset u ∩ X).card ≤ 2) →
    (∃ w ∈ M, ∃ z ∈ R, G.Adj w z) → _
  intro sep boundary limited meets
  change Disjoint M X at sep
  have dis := Finset.disjoint_coe.mpr sep
  have memC (z : V) : z ∈ C ↔ z ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have inC (j : ℕ) (hj : j<2*m) : f j ∈ X := mem_union_left _ ((memC _).mpr ⟨j,hj,rfl⟩)
  have two := two_connected G weak
  obtain ⟨t,tm,tr⟩ := exists_mem_ne big r
  obtain ⟨u,um,ur,pos,F⟩ := component_pivot_away_from_exception G X (f 0) (inC 0 (by omega))
    two (k := k) (L := 2) (by omega) r high M conn dis boundary ⟨t,tm,tr⟩ limited
    (fun j _ hj => paths _ (by omega))
  change 1 ≤ (G.neighborFinset u ∩ X).card at pos
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨eu,zx⟩ := mem_inter.mp hz
  have attach : G.Adj u z := (G.mem_neighborFinset _ _).mp eu
  have out (x : V) (xm : x ∈ M) : x ∉ X := Finset.disjoint_left.mp sep xm
  have finish (v : V) (vm : v ∈ M) (ne : u ≠ v) (x y : V) (xx : x ∈ X) (yx : y ∈ X)
      (diff : x ≠ y) (ux : G.Adj u x) (vy : G.Adj v y) (heavy : x ∈ R ∨ y ∈ R) :
      ∃ z ∈ G.cycleLengths, k ∣ z := by
    apply bipartite_tetragonal_heavy_ends hm hk odd color p um vm ne diff ux vy ?_ dis xx yx heavy
    obtain ⟨a,d,step,P⟩ := F v vm ne
    have b := limited u um ur
    change (G.neighborFinset u ∩ X).card ≤ 2 at b
    exact ⟨a,d,step,fun i hi => P i (by omega)⟩
  by_cases sees : ∃ a ∈ R, G.Adj u a
  · obtain ⟨a,ar,ua⟩ := sees
    have ha := (memR _).mp ar
    have axs : a ∈ X := mem_union_right _ ar
    have aout : a ∉ M := fun am => out _ am axs
    have pick : ∃ b ∉ M, b ≠ a :=
      ⟨f 0,fun h => out _ h (inC 0 (by omega)),fun eq => ha.1 ((memC _).mpr ⟨0,by omega,eq⟩)⟩
    obtain ⟨v,vm,x,xm,y,ym,vu,diff,ux,vy⟩ := disjoint_attachment_edges two M um aout ua (exists_mem_ne big u) pick
    have xx := boundary u um x xm ux
    have yx := boundary v vm y ym vy
    have no := no_core_neighbors_beside_heavy (by omega : 3 ≤ m) p color maximum
      (fun c => ha.1 ((memC _).mpr c)) (fun c => out _ um (mem_union_left _ ((memC _).mpr c))) ua.symm ha.2
    have xr : x ∈ R := (mem_union.mp xx).resolve_left (by
      intro xc
      obtain ⟨j,hj,rfl⟩ := (memC _).mp xc
      exact no j hj ux)
    exact finish v vm vu.symm x y xx yx diff ux vy (Or.inl xr)
  · obtain ⟨v,vm,y,yr,vy⟩ := meets
    have zc := (mem_union.mp zx).resolve_right (fun zr => sees ⟨z,zr,attach⟩)
    exact finish v vm (fun eq => sees ⟨y,yr,eq ▸ vy⟩) z y zx (mem_union_right _ yr)
      (fun eq => ((memR _).mp yr).1 (eq ▸ zc)) attach vy (Or.inr yr)

end DeanReduction

namespace DeanPolygons
open SimpleGraph Finset

theorem cyclic_window_meets {m : ℕ} [NeZero m] (A B : Finset (ZMod m))
    (ha : A.Nonempty) (hb : B.Nonempty) (off : ZMod m) {r : ℕ}
    (large : m < A.card+B.card+r) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ j ≤ r, x = y+off+j := by
  classical
  let W := fun n : ℕ => univ.filter (fun x : ZMod m => ∃ y ∈ B, ∃ j ≤ n, x=y+off+j)
  have mem (n : ℕ) (x : ZMod m) : x ∈ W n ↔ ∃ y ∈ B, ∃ j ≤ n, x=y+off+j := by simp [W]
  have mono (n : ℕ) : W n ⊆ W (n+1) := by
    intro x hx
    obtain ⟨y,hy,j,hj,e⟩ := (mem _ _).mp hx
    exact (mem _ _).mpr ⟨y,hy,j,by omega,e⟩
  obtain ⟨b,bb⟩ := hb
  have base (n : ℕ) : b+off ∈ W n := (mem _ _).mpr ⟨b,bb,0,by omega,by simp⟩
  have bound (n : ℕ) : min m (B.card+n) ≤ (W n).card := by
    induction n with
    | zero =>
      have le : B.card ≤ (W 0).card := by
        apply card_le_card_of_injOn (fun y => y+off)
        · intro y hy
          exact (mem _ _).mpr ⟨y,hy,0,le_rfl,by simp⟩
        · intro u _ v _ eq
          exact add_right_cancel eq
      omega
    | succ n ih =>
      by_cases full : W n=univ
      · have h := card_le_card (mono n)
        rw [full,card_univ,ZMod.card] at h
        omega
      have grow : ∃ x ∈ W n, x+1 ∉ W n := by
        by_contra! closed
        apply full
        apply eq_univ_of_forall
        intro x
        have all (j : ℕ) : b+off+(j : ZMod m) ∈ W n := by
          induction j with
          | zero => simpa using base n
          | succ j hj => simpa only [Nat.cast_succ,← add_assoc] using closed _ hj
        simpa using all (x-(b+off)).val
      obtain ⟨x,hx,miss⟩ := grow
      obtain ⟨y,hy,j,hj,e⟩ := (mem _ _).mp hx
      have new : x+1 ∈ W (n+1) := (mem _ _).mpr ⟨y,hy,j+1,by omega,by simp [e,add_assoc]⟩
      have h := card_le_card (insert_subset new (mono n))
      rw [card_insert_of_notMem miss] at h
      omega
  by_contra! none
  have dis : Disjoint A (W r) := Finset.disjoint_left.mpr (by
    intro x ax wx
    obtain ⟨y,hy,j,hj,e⟩ := (mem _ _).mp wx
    exact none x ax y hy j hj e)
  have le := card_le_univ (A ∪ W r)
  rw [card_union_of_disjoint dis,ZMod.card] at le
  have := bound r
  have := card_pos.mpr ha
  omega

def circularGap (m a b : ℕ) : ℕ :=
  min (max a b - min a b) (2*m - (max a b - min a b))

theorem wrap_once {x y m : ℕ} (hx : x<2*m) (hy : y<2*m) (eq : x % m=y % m) :
    x=y ∨ x=y+m ∨ y=x+m := by
  have modval (a : ℕ) (ha : a<2*m) : a % m = if a < m then a else a-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [modval x hx,modval y hy] at eq
  split_ifs at eq <;> omega

theorem near_attachment_indices {m t p q : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (hp : p ≤ 1) (hq : q ≤ 1) (ht : 1 ≤ t) (room : t+2 ≤ m)
    (sa : t ≤ A.card) (sb : 3 ≤ B.card)
    :
    ∃ x ∈ A, ∃ y ∈ B, circularGap m (2*x.val+p) (2*y.val+q) ≤ m-t-1 := by
  let h := m-t-1
  let l := (h+p-q)/2
  have bh : 1 ≤ h := by dsimp [h]; omega
  have bl : 2*l ≤ h+p-q ∧ h+p-q < 2*l+2 := by dsimp [l]; omega
  obtain ⟨x,ax,y,by',j,hj,eq⟩ := cyclic_window_meets A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) (-(l : ZMod m)) (r := h-1) (by dsimp [h]; omega)
  have e : ((x.val+l : ℕ) : ZMod m) = ((y.val+j : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,eq]
    abel
  have xm := x.val_lt
  have ym := y.val_lt
  have gap := wrap_once (x := x.val+l) (y := y.val+j) (m := m) (by dsimp [h] at *; omega)
    (by dsimp [h] at *; omega) ((ZMod.natCast_eq_natCast_iff' ..).mp e)
  refine ⟨x,ax,y,by',?_⟩
  unfold circularGap
  dsimp [h] at *
  omega

theorem near_distinct_same_color {m t p : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ht : 1 ≤ t) (room : t+2 ≤ m) (sa : t ≤ A.card) (sb : 3 ≤ B.card) :
    ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ circularGap m (2*x.val+p) (2*y.val+p) ≤ 2*(m-t-1) := by
  obtain ⟨x,ax,y,by',j,hj,eq⟩ := cyclic_window_meets A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) 1 (r := m-t-2) (by omega)
  have e : (x.val : ZMod m) = ((y.val+1+j : ℕ) : ZMod m) := by
    simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using eq
  have xm := x.val_lt
  have ym := y.val_lt
  have gap := wrap_once (x := x.val) (y := y.val+1+j) (m := m) (by omega) (by omega)
    ((ZMod.natCast_eq_natCast_iff' ..).mp e)
  refine ⟨x,ax,y,by',fun he => ?_,?_⟩
  · have := congrArg ZMod.val he
    omega
  · unfold circularGap
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tetragonal_attachment_coordinates {m : ℕ} [NeZero m] {f : ℕ → V}
    (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) (u : V) :
    ∃ e ≤ 1, (G.neighborFinset u ∩ (range (2*m)).image f) =
      (univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+e)))).image (fun x => f (2*x.val+e)) := by
  classical
  have hn := p.size
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have rep (i : ℕ) (hi : i<2*m) : color (f i)=color (f (i % 2)) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases low : i<2
      · rw [Nat.mod_eq_of_lt low]
      have step := same (color.valid (p.step (i-2) (by omega))) (color.valid (p.step (i-2+1) (by omega)))
      rw [show i-2+1+1=i by omega] at step
      exact step.symm.trans ((ih (i-2) (by omega) (by omega)).trans (by rw [show (i-2) % 2=i % 2 by omega]))
  let e := if color u=color (f 0) then 1 else 0
  have ep : e ≤ 1 := by dsimp [e]; split <;> omega
  have index (i : ℕ) (hi : i<2*m) (ui : G.Adj u (f i)) : i % 2=e := by
    have a := color.valid ui
    rw [rep i hi] at a
    dsimp [e]
    split_ifs with eq
    · by_contra! no
      exact a (by rwa [show i % 2=0 by omega])
    · by_contra! no
      rw [show i % 2=1 by omega] at a
      exact a (same eq (color.valid (p.step 0 (by omega))))
  let A := univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+e)))
  have sub : G.neighborFinset u ∩ (range (2*m)).image f ⊆ A.image (fun x => f (2*x.val+e)) := by
    intro z hz
    obtain ⟨edge,c⟩ := mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp c
    have ib := mem_range.mp hi
    have ui := (G.mem_neighborFinset _ _).mp edge
    have e' := index i ib ui
    let a : ZMod m := ((i/2 : ℕ) : ZMod m)
    have av : a.val=i/2 := ZMod.val_natCast_of_lt (a := i/2) (by omega)
    have eq : 2*a.val+e=i := by omega
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,eq ▸ ui⟩,congrArg f eq⟩
  refine ⟨e,ep,Finset.Subset.antisymm sub ?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have xm := x.val_lt
  exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2,
    mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩⟩

theorem attachment_parity_class {m : ℕ} [NeZero m] {f : ℕ → V}
    (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) (u : V) :
    ∃ e ≤ 1, (G.neighborFinset u ∩ (range (2*m)).image f).card ≤
      (univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+e)))).card := by
  obtain ⟨e,ep,E⟩ := tetragonal_attachment_coordinates p color u
  exact ⟨e,ep,E ▸ card_image_le⟩

theorem tetragonal_attachment_distances {m t : ℕ} (ht : 1 ≤ t) (room : t+2 ≤ m)
    {f : ℕ → V} (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) {u v : V}
    (du : t ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card)
    (dv : 3 ≤ (G.neighborFinset v ∩ (range (2*m)).image f).card) :
    ∃ i<2*m, ∃ j<2*m, i ≠ j ∧ G.Adj u (f i) ∧ G.Adj v (f j) ∧
      (circularGap m i j ≤ m-t-1 ∨
        ((∃ c<2*m, G.Adj u (f c) ∧ G.Adj v (f c)) ∧ circularGap m i j ≤ 2*(m-t-1))) := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨a,ha,sa⟩ := attachment_parity_class p color u
  obtain ⟨b,hb,sb⟩ := attachment_parity_class p color v
  let A := univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+a)))
  let B := univ.filter (fun x : ZMod m => G.Adj v (f (2*x.val+b)))
  have da : t ≤ A.card := du.trans sa
  have db : 3 ≤ B.card := dv.trans sb
  by_cases shared : ∃ x ∈ A, ∃ y ∈ B, 2*x.val+a=2*y.val+b
  · obtain ⟨x,hx,y,hy,eq⟩ := shared
    obtain rfl : a=b := by omega
    obtain ⟨z,hz,w,hw,ne,near⟩ := near_distinct_same_color (p := a) ht room da db
    have xv := x.val_lt
    have zv := z.val_lt
    have wv := w.val_lt
    refine ⟨_,by omega,_,by omega,fun h => ne ?_,(mem_filter.mp hz).2,(mem_filter.mp hw).2,
      Or.inr ⟨⟨_,by omega,(mem_filter.mp hx).2,eq ▸ (mem_filter.mp hy).2⟩,near⟩⟩
    have e : z.val=w.val := by omega
    exact (ZMod.natCast_zmod_val z).symm.trans ((congrArg (fun n : ℕ => (n : ZMod m)) e).trans (ZMod.natCast_zmod_val w))
  · obtain ⟨x,hx,y,hy,near⟩ := near_attachment_indices ha hb ht room da db
    have xv := x.val_lt
    have yv := y.val_lt
    exact ⟨2*x.val+a,by omega,2*y.val+b,by omega,fun h => shared ⟨x,hx,y,hy,h⟩,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,Or.inl near⟩

end DeanPolygons

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_high_pair {m k t : ℕ} (odd : Odd k) (mk : m<k)
    (ht : 1 ≤ t) (room : t+2 ≤ m) (color : G.Coloring Bool) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) {u v : V} (ne : u ≠ v) {M : Set V}
    (dis : Disjoint M (vertexSet f (2*m))) (um : u ∈ M) (vm : v ∈ M)
    (du : t ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card)
    (dv : 3 ≤ (G.neighborFinset v ∩ (range (2*m)).image f).card)
    (outer : Admissible (Through G u v M) (k-t-1)) : ∃ l ∈ G.cycleLengths, k ∣ l := by
  obtain ⟨i,hi,j,hj,ij,ui,vj,alt⟩ := tetragonal_attachment_distances ht room p.boundary color du dv
  let h := circularGap m i j
  have hh : 1 ≤ h ∧ h ≤ m := by dsimp [h,circularGap]; omega
  let T := vertexSet f (2*m)
  have inside (z : ℕ) (hz : z ≤ m-h) : h+2+2*z ∈ Through G u v T := by
    have P : PathIn G T (f i) (f j) (h+2*z) := by
      rcases lt_or_gt_of_ne ij with lt|gt
      · apply p.pair_paths (Or.inr rfl) lt hj
        unfold PairRange
        dsimp [h,circularGap] at *
        omega
      · apply PathIn.rev
        apply p.pair_paths (Or.inr rfl) gt hi
        unfold PairRange
        dsimp [h,circularGap] at *
        omega
    obtain ⟨q,hq,lq,S⟩ := with_attachments P ui vj (Set.disjoint_left.mp dis um) (Set.disjoint_left.mp dis vm) ne
    exact ⟨q,hq,lq.trans (by omega),S⟩
  have parity {S S' : Set V} {a b : ℕ} (P : a ∈ Through G u v S) (Q : b ∈ Through G u v S') :
      a % 2=b % 2 := by
    obtain ⟨p,_,rfl,_⟩ := P
    obtain ⟨q,_,rfl,_⟩ := Q
    have e := (color.even_length_iff_congr p).trans (color.even_length_iff_congr q).symm
    rw [Nat.even_iff,Nat.even_iff] at e
    omega
  obtain ⟨a,d,step,F⟩ := outer
  have par := parity (F 0 (by omega)) (F 1 (by omega))
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at par
  obtain rfl : d=2 := by omega
  have add (x y : ℕ) (hx : x ∈ Through G u v M) (hy : y ∈ Through G u v T) (yl : 2 ≤ y) :
      x+y ∈ G.cycleLengths := by
    obtain ⟨p',hp,lp,S⟩ := hx
    have pos : 0 < x := by by_contra! z; exact ne (Walk.exists_length_eq_zero_iff.mp ⟨p',by omega⟩)
    exact (sum_through ne dis (show x ∈ Through G u v M from ⟨p',hp,lp,S⟩) hy).resolve_left
      (by change x+y ≠ 2; omega)
  have sums (z : ℕ) (hz : z < (k-t-2)+(m-h)+1) :
      a+(h+2)+2*z ∈ G.cycleLengths := by
    let b := min z (k-t-2)
    have b1 : b ≤ k-t-2 := Nat.min_le_right ..
    have b2 : b ≤ z := Nat.min_le_left ..
    have rem : z-b ≤ m-h := by dsimp [b]; omega
    have len := add _ _ (F b (by omega)) (inside (z-b) rem) (by omega)
    convert len using 1
    omega
  rcases alt with small|⟨⟨c,hc,uc,vc⟩,bound⟩
  · change h ≤ m-t-1 at small
    exact divisible_of_odd_step_two odd (fun z hz => sums z (by omega))
  · change h ≤ 2*(m-t-1) at bound
    have short : 2 ∈ Through G u v T := by
      refine ⟨.cons uc vc.symm.toWalk,?_,rfl,?_⟩
      · simp [Adj.toWalk,Walk.cons_isPath_iff,uc.ne,ne,vc.ne.symm]
      · intro w hw
        simp [Adj.toWalk] at hw
        rcases hw with e|e|e
        · exact Or.inl e
        · exact Or.inr (Or.inr (e ▸ (show f c ∈ T from ⟨c,hc,rfl⟩)))
        · exact Or.inr (Or.inl e)
    have ph := parity (inside 0 (by omega)) short
    apply divisible_of_odd_step_two (a := a+2) odd
    intro z hz
    by_cases low : z<k-t-1
    · have len := add _ _ (F z low) short (by omega)
      convert len using 1
      omega
    · have len := sums (z-h/2) (by omega)
      convert len using 1
      omega

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset

def portAdj {W : Type} (B : SimpleGraph W) (P : Bool → Finset W) :
    Bool ⊕ W → Bool ⊕ W → Prop
  | .inr v,.inr w => B.Adj v w
  | .inl c,.inr w | .inr w,.inl c => w ∈ P c
  | .inl _,.inl _ => False

def portGraph {W : Type} (B : SimpleGraph W) (P : Bool → Finset W) : SimpleGraph (Bool ⊕ W) where
  Adj := portAdj B P
  symm := ⟨fun a b => by cases a <;> cases b <;> intro h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a => by cases a <;> intro h <;> first | exact h | exact h.ne rfl⟩

theorem port_connected_cover {V W : Type} {H : SimpleGraph V} {B : SimpleGraph W}
    (con : B.Connected) (e : B →g H) (join : ∀ v, ∃ w, H.Reachable v (e w)) : H.Connected := by
  obtain ⟨b⟩ := con.nonempty
  apply @Connected.mk _ H _ ⟨e b⟩
  intro x y
  obtain ⟨a,hx⟩ := join x
  obtain ⟨b,hy⟩ := join y
  exact hx.trans (((con a b).map e).trans hy.symm)

theorem port_two_connected {W : Type} {B : SimpleGraph W} (two : IsTwoConn B)
    {P : Bool → Finset W} (active : ∀ c, (P c).Nonempty)
    (survive : ∀ w, ∃ c, ∃ v ∈ P c, v ≠ w) :
    IsTwoConn (addEdge (portGraph B P) (.inl false) (.inl true)) := by
  let H := addEdge (portGraph B P) (.inl false) (.inl true)
  have lift {v w : W} (vw : B.Adj v w) : H.Adj (.inr v) (.inr w) := Or.inl vw
  have arm {c : Bool} {w : W} (wc : w ∈ P c) : H.Adj (.inl c) (.inr w) := Or.inl wc
  have roots : H.Adj (.inl false) (.inl true) := Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩
  constructor
  · apply port_connected_cover two.1 (show B →g H from ⟨Sum.inr,fun h => lift h⟩)
    intro x
    cases x with
    | inr w => exact ⟨w,Reachable.refl _⟩
    | inl c => obtain ⟨v,hv⟩ := active c; exact ⟨v,(arm hv).reachable⟩
  · intro r
    cases r with
    | inl c =>
      let D := H.induce {v | v ≠ .inl c}
      let e : B →g D := ⟨fun w => ⟨.inr w,by simp⟩,fun h => lift h⟩
      apply port_connected_cover two.1 e
      rintro ⟨x,hx⟩
      cases x with
      | inr w => exact ⟨w,Reachable.refl _⟩
      | inl t =>
        obtain ⟨v,hv⟩ := active t
        exact ⟨v,(show D.Adj ⟨.inl t,hx⟩ (e v) from arm hv).reachable⟩
    | inr w =>
      let D := H.induce {v | v ≠ .inr w}
      let F := B.induce {v | v ≠ w}
      let e : F →g D := ⟨fun a => ⟨.inr a.val,fun h => a.property (Sum.inr.inj h)⟩,fun h => lift h⟩
      apply port_connected_cover (two.2 w) e
      rintro ⟨x,hx⟩
      cases x with
      | inr v =>
        exact ⟨⟨v,fun h => hx (congrArg Sum.inr h)⟩,Reachable.refl _⟩
      | inl b =>
        obtain ⟨c,v,hv,ne⟩ := survive w
        let a : {v : W // v ≠ w} := ⟨v,ne⟩
        let node (b : Bool) : {v : Bool ⊕ W // v ≠ .inr w} := ⟨.inl b,by simp⟩
        have near : D.Adj (node c) (e a) := arm hv
        have cross : D.Adj (node false) (node true) := roots
        exact ⟨a,(show D.Reachable (node b) (node c) from by
          cases b <;> cases c <;> first | exact Reachable.refl _ | exact cross.reachable | exact cross.symm.reachable).trans near.reachable⟩

theorem lift_port_middle {W : Type} {B : SimpleGraph W} {P : Bool → Finset W}
    (p : (portGraph B P).Walk (.inl false) (.inl true)) (hp : p.IsPath) :
    ∃ u ∈ P false, ∃ v ∈ P true, ∃ q : B.Walk u v, q.IsPath ∧ q.length+2=p.length := by
  classical
  have two : 2 ≤ p.length := by
    have zero : p.length ≠ 0 := fun h => by have := Walk.exists_length_eq_zero_iff.mp ⟨p,h⟩; simp_all
    have one : p.length ≠ 1 := fun h => Walk.adj_of_length_eq_one h
    omega
  obtain ⟨w,hw⟩ : ∃ w : W, p.getVert 1=.inr w := by
    cases eq : p.getVert 1 with
    | inr w => exact ⟨w,rfl⟩
    | inl c =>
      have e := p.adj_getVert_succ (i := 0) (by omega)
      rw [Walk.getVert_zero,show 0+1=1 by omega,eq] at e
      exact e.elim
  let g := fun i => (p.getVert (i+1)).elim (fun _ => w) id
  have atVert (i : ℕ) (hi : i ≤ p.length-2) : p.getVert (i+1)=.inr (g i) := by
    dsimp [g]
    cases eq : p.getVert (i+1) with
    | inr v => rfl
    | inl b =>
      cases b
      · have := hp.getVert_injOn (by change i+1 ≤ _; omega) (by change 0 ≤ _; omega)
          (eq.trans p.getVert_zero.symm)
        omega
      · have := hp.getVert_injOn (by change i+1 ≤ _; omega) (by change p.length ≤ _; omega)
          (eq.trans p.getVert_length.symm)
        omega
  have start : g 0 ∈ P false := by
    have e := p.adj_getVert_succ (i := 0) (by omega)
    rw [p.getVert_zero,atVert 0 (by omega)] at e
    exact e
  have stop : g (p.length-2) ∈ P true := by
    have e := p.adj_getVert_succ (i := p.length-2+1) (by omega)
    rw [atVert _ (by omega),show p.length-2+1+1=p.length by omega,p.getVert_length] at e
    exact e
  obtain ⟨q,hq,lq,_⟩ := interval_path (G := B) (f := g) (i := 0) (t := p.length-2)
    (fun a _ ha b _ hb eq => by
      have E := (atVert a (by omega)).trans ((congrArg Sum.inr eq).trans (atVert b (by omega)).symm)
      have := hp.getVert_injOn (by change a+1 ≤ _; omega) (by change b+1 ≤ _; omega) E
      omega)
    (fun a _ ha => by
      have E := p.adj_getVert_succ (i := a+1) (by omega)
      rw [atVert a (by omega),atVert (a+1) (by omega)] at E
      exact E)
  exact ⟨g 0,start,g (0+(p.length-2)),by simpa only [Nat.zero_add] using stop,q,hq,by omega⟩

theorem dense_port_paths {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj]
    (two : IsTwoConn B) (size : 2 ≤ Fintype.card W) (P : Bool → Finset W)
    (active : ∀ c, (P c).Nonempty) (survive : ∀ w, ∃ c, ∃ v ∈ P c, v ≠ w)
    (r : W) (deg : ∀ w ≠ r, 5 ≤ B.degree w + (if w ∈ P false then 1 else 0) + (if w ∈ P true then 1 else 0))
    (rooted : RootedPathTheorem 5) :
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<4, ∃ u ∈ P false, ∃ v ∈ P true,
      ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i := by
  classical
  let H := portGraph B P
  let emb : W ↪ Bool ⊕ W := ⟨Sum.inr,Sum.inr_injective⟩
  have degree (w : W) : B.degree w+(if w ∈ P false then 1 else 0)+(if w ∈ P true then 1 else 0) ≤ H.degree (.inr w) := by
    let N := (B.neighborFinset w).map emb
    have base : N ⊆ H.neighborFinset (.inr w) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      exact (H.mem_neighborFinset _ _).mpr ((B.mem_neighborFinset _ _).mp ha)
    have card : N.card=B.degree w := by simp [N]
    have fresh (c : Bool) : Sum.inl c ∉ N := by simp [N,emb]
    have edge (c : Bool) (h : w ∈ P c) : .inl c ∈ H.neighborFinset (.inr w) := (H.mem_neighborFinset _ _).mpr h
    rw [← H.card_neighborFinset_eq_degree (.inr w)]
    split_ifs with l r r
    · have b := card_le_card (insert_subset (edge true r) (insert_subset (edge false l) base))
      rw [card_insert_of_notMem (by simp [fresh]),card_insert_of_notMem (fresh false),card] at b
      omega
    · have b := card_le_card (insert_subset (edge false l) base)
      rw [card_insert_of_notMem (fresh false),card] at b
      omega
    · have b := card_le_card (insert_subset (edge true r) base)
      rw [card_insert_of_notMem (fresh true),card] at b
      omega
    · have b := card_le_card base
      omega
  have con := port_two_connected two active survive
  obtain ⟨a,d,ds,F⟩ := rooted H (.inl false) (.inl true) (by simp) (by simp; omega) con.1 con.2 (by
    intro v w vf vt wf wt ne
    cases v with
    | inl c => cases c <;> contradiction
    | inr v =>
      cases w with
      | inl c => cases c <;> contradiction
      | inr w =>
        by_cases vr : v=r
        · exact Or.inr ((deg _ (fun e => ne (congrArg Sum.inr (vr.trans e.symm)))).trans (degree w))
        · exact Or.inl ((deg _ vr).trans (degree v)))
  have run (i : ℕ) (hi : i<4) := F i (by omega)
  obtain ⟨p,hp,lp,_⟩ := run 0 (by decide)
  obtain ⟨_,_,_,_,q,_,lq⟩ := lift_port_middle p hp
  simp only [Nat.mul_zero,Nat.add_zero] at lp
  refine ⟨a-2,d,ds,fun i hi => ?_⟩
  obtain ⟨p,hp,hl,_⟩ := run i hi
  obtain ⟨u,hu,v,hv,w,hw,lw⟩ := lift_port_middle p hp
  exact ⟨u,hu,v,hv,w,hw,by omega⟩

end DeanReduction

namespace DeanPolygons
open SimpleGraph Finset DeanShortest DeanProgressions

theorem full_of_successor {m : ℕ} [NeZero m] {B : Finset (ZMod m)} {b : ZMod m}
    (bb : b ∈ B) (next : ∀ y ∈ B, y+1 ∈ B) : B=univ := by
  apply eq_univ_of_forall
  intro x
  have all (i : ℕ) : b+(i : ZMod m) ∈ B := by
    induction i with
    | zero => simpa using bb
    | succ i ih => simpa only [Nat.cast_succ,← add_assoc] using next _ ih
  simpa using all (x-b).val

theorem full_shift {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ha : m ≤ 2*A.card) (hb : m ≤ 2*B.card) (t : ZMod m)
    (no : ∀ y ∈ B, y+t ∉ A) : ∀ y, y ∈ B ↔ y+t ∉ A := by
  let f := fun x : ZMod m => x+t
  have inj : Function.Injective f := fun _ _ h => add_right_cancel h
  have sub : B.image f ⊆ Aᶜ := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_compl.mpr (no y hy)
  have eq : B.image f=Aᶜ := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_compl,ZMod.card]
    omega)
  intro y
  constructor
  · exact no y
  · intro off
    obtain ⟨x,hx,e⟩ := mem_image.mp (eq ▸ (show f y ∈ Aᶜ from mem_compl.mpr off))
    exact (inj e) ▸ hx

theorem half_pair_same {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ha : m ≤ 2*A.card) (hb : m ≤ 2*B.card) (different : A ≠ B ∨ m < A.card+B.card) :
    ∃ y ∈ B, y+1 ∈ A ∨ y-1 ∈ A := by
  by_contra! none
  have plus := full_shift ha hb 1 (fun y hy => (none y hy).1)
  have minus (y : ZMod m) : y ∈ B ↔ y-1 ∉ A := by
    simpa only [sub_eq_add_neg] using full_shift ha hb (-1) (fun y hy => by simpa only [sub_eq_add_neg] using (none y hy).2) y
  have two (y : ZMod m) : y ∈ B ↔ y+1+1 ∈ B := by
    rw [plus y,minus (y+1+1),add_sub_cancel_right]
  have positive := NeZero.pos m
  obtain ⟨x,ax⟩ := card_pos.mp (by omega : 0<A.card)
  have separate (y : ZMod m) (hy : y ∈ B) : y+1 ∉ B := by
    intro succ
    have all (j : ℕ) : y+(j : ZMod m) ∈ B ∧ y+(j : ZMod m)+1 ∈ B := by
      induction j with
      | zero => simpa using And.intro hy succ
      | succ j ih =>
        simp only [Nat.cast_succ,← add_assoc]
        exact ⟨ih.2,(two _).mp ih.1⟩
    have full : x-1 ∈ B := by simpa using (all (x-1-y).val).1
    exact (plus (x-1)).mp full (by simpa using ax)
  have sub : B ⊆ A := by
    intro y hy
    by_contra miss
    have previous : y-1 ∈ B := (plus _).mpr (by simpa using miss)
    exact separate _ previous (by simpa using hy)
  have dis : Disjoint A (B.image (fun y => y+1)) := Finset.disjoint_left.mpr (by
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (none y hy).1 hx)
  have le := card_le_univ (A ∪ B.image (fun y => y+1))
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ h => add_right_cancel h),ZMod.card] at le
  exact different.elim (fun h => h (eq_of_subset_of_card_le sub (by omega)).symm) (by omega)

theorem half_pair_opposite {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ha : m ≤ 2*A.card) (hb : m ≤ 2*B.card) :
    ∃ y ∈ B, y ∈ A ∨ y+1 ∈ A := by
  by_contra! none
  have zero (y : ZMod m) : y ∈ B ↔ y ∉ A := by
    simpa using full_shift ha hb 0 (fun y hy => by simpa using (none y hy).1) y
  have one := full_shift ha hb 1 (fun y hy => (none y hy).2)
  have pos := NeZero.pos m
  obtain ⟨b,bb⟩ := card_pos.mp (by omega : 0<B.card)
  obtain ⟨a,aa⟩ := card_pos.mp (by omega : 0<A.card)
  have full := full_of_successor bb (fun y hy => (zero (y+1)).mpr ((one y).mp hy))
  exact (zero a).mp (full ▸ mem_univ _) aa

theorem gap_succ {m a b p q : ℕ} (hm : 3 ≤ m) (ab : a < m) (bb : b < m)
    (_hp : p ≤ 1) (_hq : q ≤ 1) (step : (a=b+1 ∨ a=0 ∧ b+1=m) ∨ (b=a+1 ∨ b=0 ∧ a+1=m)) :
    p=q → circularGap m (2*a+p) (2*b+q)=2 := by
  unfold circularGap
  omega

theorem zsucc {m : ℕ} [NeZero m] (hm : 2 ≤ m) (y : ZMod m) :
    (y+1).val=y.val+1 ∨ (y+1).val=0 ∧ y.val+1=m := by
  let _ : Fact (1 < m) := ⟨hm⟩
  rw [ZMod.val_add,ZMod.val_one]
  have hy := y.val_lt
  by_cases h : y.val+1 < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · rw [show y.val+1=m by omega,Nat.mod_self]
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem dense_regular_ports {m : ℕ} (hm : 5 ≤ m) {f : ℕ → V} (p : BoundaryOrder G (2*m) f)
    (color : G.Coloring Bool) {u v : V} :
    let C := (range (2*m)).image f
    let N := fun z => G.neighborFinset z ∩ C
    m ≤ 2*(N u).card → m ≤ 2*(N v).card →
    (N u ≠ N v ∨ m < (N u).card+(N v).card) →
    ∃ i<2*m, ∃ j<2*m, i ≠ j ∧ G.Adj u (f i) ∧ G.Adj v (f j) ∧
      (circularGap m i j=1 ∨ circularGap m i j=2) := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let C := (range (2*m)).image f
  let N := fun z => G.neighborFinset z ∩ C
  change m ≤ 2*(N u).card → m ≤ 2*(N v).card → _ → _
  intro du dv different
  change N u ≠ N v ∨ m < (N u).card+(N v).card at different
  obtain ⟨a,pa,Aeq⟩ := tetragonal_attachment_coordinates p color u
  obtain ⟨b,pb,Beq⟩ := tetragonal_attachment_coordinates p color v
  let A := univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+a)))
  let B := univ.filter (fun x : ZMod m => G.Adj v (f (2*x.val+b)))
  change N u=A.image (fun x => f (2*x.val+a)) at Aeq
  change N v=B.image (fun x => f (2*x.val+b)) at Beq
  have ua : (N u).card ≤ A.card := Aeq ▸ card_image_le
  have vb : (N v).card ≤ B.card := Beq ▸ card_image_le
  have ha : m ≤ 2*A.card := by omega
  have hb : m ≤ 2*B.card := by omega
  have finish (x : ZMod m) (hx : x ∈ A) (y : ZMod m) (hy : y ∈ B)
      (gap : circularGap m (2*x.val+a) (2*y.val+b)=1 ∨ circularGap m (2*x.val+a) (2*y.val+b)=2) :
      ∃ i<2*m, ∃ j<2*m, i ≠ j ∧ G.Adj u (f i) ∧ G.Adj v (f j) ∧
        (circularGap m i j=1 ∨ circularGap m i j=2) := by
    have xi := x.val_lt
    have yi := y.val_lt
    exact ⟨_,by omega,_,by omega,fun e => by simp [e,circularGap] at gap,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,gap⟩
  by_cases parity : a=b
  · subst b
    have diff : A ≠ B ∨ m < A.card+B.card := different.imp
      (fun h e => h (Aeq.trans (e ▸ Beq.symm))) (fun _ => by omega)
    obtain ⟨y,hy,yes|yes⟩ := half_pair_same ha hb diff
    · exact finish _ yes y hy (Or.inr (gap_succ (by omega) (y+1).val_lt y.val_lt pa pa
        (Or.inl (zsucc (by omega) y)) rfl))
    · have z := zsucc (by omega : 2 ≤ m) (y-1)
      rw [sub_add_cancel] at z
      exact finish _ yes y hy (Or.inr (gap_succ (by omega) (y-1).val_lt y.val_lt pa pa (Or.inr z) rfl))
  · have split : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases split with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨y,hy,yes|yes⟩ := half_pair_opposite ha hb
      · exact finish y yes y hy (Or.inl (by unfold circularGap; omega))
      · have z := zsucc (by omega : 2 ≤ m) y
        have yl := y.val_lt
        exact finish _ yes y hy (Or.inl (by unfold circularGap; omega))
    · obtain ⟨x,hx,yes|yes⟩ := half_pair_opposite hb ha
      · exact finish x hx x yes (Or.inl (by unfold circularGap; omega))
      · have z := zsucc (by omega : 2 ≤ m) x
        have xl := x.val_lt
        exact finish x hx _ yes (Or.inl (by unfold circularGap; omega))

end DeanPolygons
