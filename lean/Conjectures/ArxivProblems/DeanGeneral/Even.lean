import Conjectures.ArxivProblems.DeanGeneral.Odd

/- Open Math Agents #103620, jeongminl and Ali Uyar, Apache 2.0.
   Share the polygon, separation, progression and path lemmas with the odd case. -/
def DeanPorted.EvenGoal : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    8 ≤ k → Even k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m
/-! The even case of Dean’s conjecture from the rooted path theorem. -/

namespace DeanProgressions
open SimpleGraph


theorem divisible_of_even_step_two {S : Set ℕ} {a q : ℕ} (hq : 0 < q)
    (he : Even a) (h : Run S a 2 q) : ∃ m ∈ S, (2*q) ∣ m := by
  obtain ⟨b, hb⟩ := he
  obtain ⟨i, hi, hm⟩ := next_multiple hq b
  refine ⟨_, h i hi, ?_⟩
  rw [show a + 2*i = 2*(b+i) by omega]
  exact Nat.mul_dvd_mul_left 2 hm


theorem even_bipartite_half {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    {q : ℕ} (hq : 2 ≤ q) (h : Admissible G.cycleLengths q) :
    ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  have he : ∀ m ∈ G.cycleLengths, Even m := by
    rintro m ⟨v,w,_,rfl⟩
    exact (c.even_length_iff_congr w).2 Iff.rfl
  obtain ⟨a,d,hd,hr⟩ := h
  have h0 := he _ (hr 0 (by omega))
  have h1 := he _ (hr 1 (by omega))
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rcases hd with rfl | rfl
  · obtain ⟨b,hb⟩ := h0
    obtain ⟨t,ht⟩ := h1
    omega
  · exact divisible_of_even_step_two (by omega) h0 hr

end DeanProgressions

namespace DeanPolygons
open SimpleGraph DeanProgressions
variable {V : Type} {G : SimpleGraph V}

def CoreParity (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ p < 2, ∃ l, PathIn G S x y l ∧ l % 2=p

theorem odd_boundary_parity {n f} (b : BoundaryOrder G n f) (odd : Odd n) :
    CoreParity G (vertexSet f n) := by
  have hn := Nat.odd_iff.mp odd
  have pick {i j : ℕ} (lt : i<j) (hj : j<n) (p : ℕ) (hp : p<2) :
      ∃ l, PathIn G (vertexSet f n) (f i) (f j) l ∧ l % 2=p := by
    obtain ⟨u,v⟩ := b.arcs lt hj
    by_cases eq : (j-i) % 2=p
    · exact ⟨_,u,eq⟩
    · exact ⟨_,v,by omega⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne p hp
  rcases lt_or_gt_of_ne (fun h => ne (congrArg f h)) with h|h
  · exact pick h hj p hp
  · obtain ⟨l,P,par⟩ := pick h hi p hp
    exact ⟨l,P.rev,par⟩

theorem trigonal_core_parity {n f} (p : EarPolygon G 1 n f) (hn : 3 ≤ n) :
    CoreParity G (vertexSet f n) := by
  induction p with
  | edge _ => omega
  | @rotate n f g old r hr eq ih =>
    have setEq : vertexSet g n=vertexSet f n := by
      ext v
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨_,Nat.mod_lt _ (by omega),(eq j hj).symm⟩
      · rintro ⟨j,hj,rfl⟩
        by_cases le : r ≤ j
        · exact ⟨j-r,by omega,by rw [eq _ (by omega),Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
        · exact ⟨n-r+j,by omega,by rw [eq _ (by omega),show n-r+j+r=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩
    exact setEq ▸ ih hn
  | @grow n f g old b eq ih =>
    by_cases small : n=2
    · apply odd_boundary_parity b
      exact ⟨1,by omega⟩
    have size := old.boundary.size
    have prev := ih (by omega)
    let S := vertexSet f n
    have same : vertexSet g (n+1)=insert (g n) S := by
      ext v
      constructor
      · rintro ⟨i,hi,rfl⟩
        by_cases last : i=n
        · exact Or.inl (congrArg g last)
        · exact Or.inr ⟨i,by omega,eq i (by omega)⟩
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨n,by omega,rfl⟩
        · exact ⟨i,by omega,(eq i hi).symm⟩
    have fresh : g n ∉ S := by
      rintro ⟨i,hi,h⟩
      have := b.inj i (by omega) n (by omega) ((eq i hi).symm.trans h)
      omega
    rw [same]
    have via {y : V} (ys : y ∈ S) (p : ℕ) (hp : p<2) :
        ∃ l, PathIn G (insert (g n) S) (g n) y l ∧ l % 2=p := by
      have ports : ∃ w ∈ S, w ≠ y ∧ G.Adj (g n) w := by
        by_cases h : g 0=y
        · refine ⟨g (n-1),⟨n-1,by omega,eq _ (by omega)⟩,fun e => ?_,?_⟩
          · have := b.inj (n-1) (by omega) 0 (by omega) (e.trans h.symm)
            omega
          · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using (b.step (n-1) (by omega)).symm
        · exact ⟨g 0,⟨0,by omega,eq _ (by omega)⟩,h,by simpa using b.close⟩
      obtain ⟨w,ws,wy,e⟩ := ports
      obtain ⟨l,P,par⟩ := prev w ws y ys wy (1-p) (by omega)
      exact ⟨_,P.prepend_fresh e fresh,by omega⟩
    rintro x (rfl|xs) y (rfl|ys) ne p hp
    · exact (ne rfl).elim
    · exact via ys p hp
    · obtain ⟨l,P,par⟩ := via xs p hp
      exact ⟨l,P.rev,par⟩
    · obtain ⟨l,P,par⟩ := prev x xs y ys ne p hp
      exact ⟨l,P.enlarge (Set.subset_insert ..),par⟩

end DeanPolygons

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations
variable {V : Type} {G : SimpleGraph V}

theorem add_linked_paths {S T M N X : Set V} {x y u v : V} (ne : x ≠ y)
    (hd : Disjoint M N) (hm : Disjoint M X) (hn : Disjoint N X)
    (sx : S ⊆ X) (tx : T ⊆ X) (st : Disjoint S T)
    {a b c e : ℕ} (P : PathIn G S x u a) (Q : PathIn G T y v b)
    (L : PathIn G (insert x (insert y M)) x y c) (R : PathIn G (insert u (insert v N)) u v e)
    (large : 2 < c+(a+e+b)) : c+(a+e+b) ∈ G.cycleLengths := by
  have endmem {F : Set V} {x y : V} {n : ℕ} (p : PathIn G F x y n) : y ∈ F := by
    obtain ⟨w,_,_,s⟩ := p
    exact s _ w.end_mem_support
  have us := endmem P
  have vt := endmem Q
  let K := insert u (insert v N)
  have meet : JoinAt S K u := by
    intro z zs h
    rcases h with eq|eq|zn
    · exact eq
    · exact (Set.disjoint_left.mp st zs (eq ▸ vt)).elim
    · exact (Set.disjoint_left.mp hn zn (sx zs)).elim
  have meet' : JoinAt (S ∪ K) T v := by
    rintro z (zs|eq|eq|zn) zt
    · exact (Set.disjoint_left.mp st zs zt).elim
    · exact (Set.disjoint_left.mp st (eq ▸ us) zt).elim
    · exact eq
    · exact (Set.disjoint_left.mp hn zn (tx zt)).elim
  obtain ⟨p,hp,lp,s⟩ := join_paths (join_paths P R meet) Q.rev meet'
  have other : a+e+b ∈ Through G x y (N ∪ X) := by
    refine ⟨p,hp,lp,fun z hz => Or.inr (Or.inr ?_)⟩
    rcases s z hz with (zs|(eq|eq|zn))|zt
    · exact Or.inr (sx zs)
    · exact Or.inr (sx (eq ▸ us))
    · exact Or.inr (tx (eq ▸ vt))
    · exact Or.inl zn
    · exact Or.inr (tx zt)
  exact (sum_through ne (Set.disjoint_union_right.mpr ⟨hd,hm⟩) L other).resolve_left (by change c+(a+e+b) ≠ 2; omega)

theorem even_component_sum {q n f} (hq : 0<q) (boundary : BoundaryOrder G n f)
    (parity : CoreParity G (vertexSet f n)) {M N : Set V} (hd : Disjoint M N)
    (hm : Disjoint M (vertexSet f n)) (hn : Disjoint N (vertexSet f n)) {s t : ℕ}
    (ms : q ≤ s) (mt : q ≤ t) (total : 2*q+1 ≤ s+t)
    (left : ComponentPaths G M n f s) (right : ComponentPaths G N n f t) :
    ∃ z ∈ G.cycleLengths, 2*q ∣ z := by
  by_contra miss
  have stepOne {X : Set V} (dis : Disjoint X (vertexSet f n)) {a d count : ℕ}
      (ds : d=1 ∨ d=2) (enough : q ≤ count) {x y : V}
      (xc : x ∈ vertexSet f n) (yc : y ∈ vertexSet f n) (xy : x ≠ y)
      (F : ∀ i<count, PathIn G (insert x (insert y X)) x y (a+d*i+2)) : d=1 := by
    rcases ds with h|rfl
    · exact h
    exfalso
    apply miss
    obtain ⟨l,P,par⟩ := parity x xc y yc xy (a % 2) (by omega)
    have pos : 0<l := by
      obtain ⟨p,_,len,_⟩ := P
      by_contra! zero
      exact xy (Walk.exists_length_eq_zero_iff.mp ⟨p,by omega⟩)
    obtain ⟨w,hw,lw,ws⟩ := P
    have inner : l ∈ Through G x y (vertexSet f n) := ⟨w,hw,lw,fun z hz => Or.inr (Or.inr (ws _ hz))⟩
    apply divisible_of_even_step_two (a := a+2+l) hq (Nat.even_iff.mpr (by omega))
    intro i hi
    have cyc := (sum_through xy dis (show a+2*i+2 ∈ Through G x y X from F i (by omega)) inner).resolve_left
      (by change a+2*i+2+l ≠ 2; omega)
    convert cyc using 1; omega
  obtain ⟨A,ab,ad,a,d,ds,L⟩ := left
  obtain ⟨B,bb,bd,c,e,es,R⟩ := right
  have ain (i : Bool) : f (A i) ∈ vertexSet f n := ⟨_,ab _,rfl⟩
  have bin (i : Bool) : f (B i) ∈ vertexSet f n := ⟨_,bb _,rfl⟩
  have ane (i : Bool) : f (A i) ≠ f (A (!i)) := fun h => ad _ (boundary.inj _ (ab _) _ (ab _) h)
  have bne (i : Bool) : f (B i) ≠ f (B (!i)) := fun h => bd _ (boundary.inj _ (bb _) _ (bb _) h)
  obtain rfl := stepOne hm ds ms (ain false) (ain _) (ane false) (L false)
  obtain rfl := stepOne hn es mt (bin false) (bin _) (bne false) (R false)
  obtain ⟨i,j,S,T,l,m,sx,tx,st,P,Q⟩ := disjoint_arcs boundary A B ab bb ad bd
  apply miss
  apply divisible_of_consecutive (a := a+2+(l+(c+2)+m)) (by omega : 0<2*q)
  intro z hz
  let b := min z (s-1)
  have small := Nat.min_le_left z (s-1)
  have last := Nat.min_le_right z (s-1)
  have h := add_linked_paths (ane i) hd hm hn sx tx st P Q (L i b (by omega))
    (R j (z-b) (by dsimp [b]; omega)) (by omega)
  convert h using 1; omega

end DeanShortest

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem dense_boundary_port {n f} (hn : 5 ≤ n) (p : EarPolygon G 1 n f)
    (maximum : ∀ g, ¬ EarPolygon G 1 (n+1) g) {u : V} (fresh : u ∉ vertexSet f n)
    (dense : n ≤ 2*((range n).filter (fun i => G.Adj u (f i))).card+1) :
    G.Adj u (f 1) ∨ G.Adj u (f (n-1)) ∨ (G.Adj u (f 0) ∧ (G.Adj u (f 2) ∨ G.Adj u (f (n-2)))) := by
  classical
  let A := (range n).filter (fun i => G.Adj u (f i))
  let prev (i : ℕ) := if i=0 then n-1 else i-1
  let next (i : ℕ) := if i+1=n then 0 else i+1
  have form (i : ℕ) (hi : i<n) : (n-1+i) % n=prev i := by
    dsimp [prev]
    split_ifs with z
    · simp [z,Nat.mod_eq_of_lt (by omega : n-1<n)]
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inv (i : ℕ) (hi : i<n) : next (prev i)=i := by dsimp [next,prev]; split_ifs <;> omega
  have inj : Set.InjOn prev (↑A : Set ℕ) := fun i hi j hj eq =>
    (inv i (mem_range.mp (mem_filter.mp hi).1)).symm.trans ((congrArg next eq).trans (inv j (mem_range.mp (mem_filter.mp hj).1)))
  let H := A ∪ A.image prev
  have dis : Disjoint A (A.image prev) := Finset.disjoint_left.mpr (by
    rintro a ha hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have jt := mem_range.mp (mem_filter.mp hj).1
    obtain ⟨g,P⟩ := grow_on_edge p jt fresh (mem_filter.mp hj).2.symm (form j jt ▸ (mem_filter.mp ha).2.symm)
    exact maximum g P)
  have sh : H ⊆ range n := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have bound := mem_range.mp (mem_filter.mp ha).1
      exact mem_range.mpr (by dsimp [prev]; split <;> omega)
  have thin : ((range n) \ H).card ≤ 1 := by
    rw [card_sdiff_of_subset sh,card_range,show H.card=A.card+A.card from (card_union_of_disjoint dis).trans (by rw [card_image_of_injOn inj])]
    change n ≤ 2*A.card+1 at dense
    omega
  have hole (i : ℕ) (hi : i<n) (here : ¬ G.Adj u (f i)) (there : ¬ G.Adj u (f (next i))) : i ∈ range n \ H := by
    refine mem_sdiff.mpr ⟨mem_range.mpr hi,fun h => ?_⟩
    rcases mem_union.mp h with h|h
    · exact here (mem_filter.mp h).2
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      have e : next i=j := he ▸ inv j (mem_range.mp (mem_filter.mp hj).1)
      exact there (e ▸ (mem_filter.mp hj).2)
  by_cases r : G.Adj u (f 1)
  · exact Or.inl r
  by_cases l : G.Adj u (f (n-1))
  · exact Or.inr (Or.inl l)
  right; right
  have zero : G.Adj u (f 0) := by
    by_contra no
    have a := hole 0 (by omega) no (by simpa [next,show 1 ≠ n by omega] using r)
    have b := hole (n-1) (by omega) l (by simpa [next,Nat.sub_add_cancel (by omega : 1 ≤ n)] using no)
    have := card_le_one.mp thin _ a _ b
    omega
  refine ⟨zero,?_⟩
  by_contra! miss
  have a := hole 1 (by omega) r (by simpa [next,show 2 ≠ n by omega] using miss.1)
  have b := hole (n-2) (by omega) miss.2 (by simpa [next,show n-2+1=n-1 by omega,show n-1 ≠ n by omega] using l)
  have := card_le_one.mp thin _ a _ b
  omega

theorem close_dense_even_trigonal {q n : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (hq : 4 ≤ q) (ord : n<2*q) (maximum : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    {M : Set V} (dis : Disjoint M (vertexSet f n)) {u w : V} (hu : u ∈ M) (hw : w ∈ M)
    (ne : u ≠ w) {i : ℕ} (hi : i<n) (edge : G.Adj w (f i))
    (C : Finset V) (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f n) (cardC : C.card=n)
    (heavy : 2*q-3 < 2*(G.neighborFinset u ∩ C).card)
    (bound : 2*(G.neighborFinset u ∩ C).card ≤ n)
    (F : Admissible (Through G u w M) (2*q-(G.neighborFinset u ∩ C).card-1)) :
    ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  classical
  have ct : (G.neighborFinset u ∩ C).card=q-1 := by omega
  let g := fun j => f ((j+i) % n)
  have P : EarPolygon G 1 n g := .rotate p i hi (by intros; rfl)
  have subset : (range n).image g ⊆ C := by
    rintro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (hc _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have inj : Set.InjOn g (↑(range n) : Set ℕ) := fun a ha b hb =>
    P.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb)
  have cover := eq_of_subset_of_card_le subset (by rw [card_image_of_injOn inj,card_range,cardC])
  have eq : ((range n).filter (fun j => G.Adj u (g j))).image g = G.neighborFinset u ∩ C := by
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
  have dis' : Disjoint M (vertexSet g n) := Set.disjoint_left.mpr (fun v vm h => by
    obtain ⟨j,hj,rfl⟩ := h
    exact Set.disjoint_left.mp dis vm ((hc _).mp (subset (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))))
  have z := dense_boundary_port (by omega : 5 ≤ n) P maximum (Set.disjoint_left.mp dis' hu) (by rw [full]; omega)
  have e0 : G.Adj w (g 0) := by simpa [g,Nat.mod_eq_of_lt hi] using edge
  obtain ⟨a,d,ds,R⟩ := F
  have arc {j t : ℕ} (jj : 0<j) (jn : j<n) (adj : G.Adj u (g j))
      (tlo : min j (n-j) ≤ t) (thi : t ≤ max j (n-j)) (c : ℕ) (cc : c<q) :
      a+d*c+(t+2) ∈ G.cycleLengths := by
    have inner := (P.pair_paths (Or.inl rfl) jj jn (l := t) (by
      unfold PairRange
      simpa only [Nat.sub_zero,Nat.mod_one] using And.intro tlo (And.intro thi (rfl : 0=0)))).rev
    obtain ⟨w',hp,lp,s⟩ := with_attachments inner adj e0 (Set.disjoint_left.mp dis' hu) (Set.disjoint_left.mp dis' hw) ne
    exact (sum_through ne dis' (R c (by omega)) ⟨w',hp,lp,s⟩).resolve_left (by change a+d*c+(t+2) ≠ 2; omega)
  have route {h j : ℕ} (hh : h=1 ∨ h=2) (atJ : j=h ∨ j=n-h) (adj : G.Adj u (g j))
      (i : ℕ) (hi : i<q) (t : ℕ) (lo : h ≤ t) (up : t ≤ n-h) :
      a+d*i+(t+2) ∈ G.cycleLengths :=
    arc (by omega) (by omega) adj (by omega) (by omega) i hi
  obtain ⟨h,j,hh,atJ,adj,common⟩ : ∃ h j, (h=1 ∨ h=2) ∧ (j=h ∨ j=n-h) ∧ G.Adj u (g j) ∧ (h=2 → G.Adj u (g 0)) := by
    rcases z with yes|yes|⟨z,yes|yes⟩
    · exact ⟨1,1,Or.inl rfl,Or.inl rfl,yes,by omega⟩
    · exact ⟨1,n-1,Or.inl rfl,Or.inr rfl,yes,by omega⟩
    · exact ⟨2,2,Or.inr rfl,Or.inl rfl,yes,fun _ => z⟩
    · exact ⟨2,n-2,Or.inr rfl,Or.inr rfl,yes,fun _ => z⟩
  have run := route hh atJ adj
  rcases ds with rfl|rfl
  · by_cases one : h=1
    · apply divisible_of_consecutive (a := a+3) (by omega : 0<2*q)
      intro b hb
      let i := min b (q-1)
      have low := Nat.min_le_left b (q-1)
      have high := Nat.min_le_right b (q-1)
      have res := run i (by omega) (b-i+1) (by omega) (by dsimp [i]; omega)
      convert res using 1; omega
    have z := common (by omega)
    have short : 2 ∈ Through G u w (vertexSet g n) := by
      refine ⟨.cons z e0.symm.toWalk,?_,rfl,?_⟩
      · simp [Adj.toWalk,Walk.cons_isPath_iff,z.ne,e0.ne.symm,ne]
      · intro y hy
        simp [Adj.toWalk] at hy
        rcases hy with eq|eq|eq
        · exact Or.inl eq
        · exact Or.inr (Or.inr ⟨0,by omega,eq.symm⟩)
        · exact Or.inr (Or.inl eq)
    apply divisible_of_consecutive (a := a+2) (by omega : 0<2*q)
    intro b hb
    by_cases early : b<q
    · have outer := R b (by omega)
      have big : a+1*b ≠ 0 := by
        obtain ⟨w',_,lw,_⟩ := outer
        exact fun zero => ne (Walk.exists_length_eq_zero_iff.mp ⟨w',lw.trans zero⟩)
      have res := (sum_through ne dis' outer short).resolve_left (by change a+1*b+2 ≠ 2; omega)
      convert res using 1; omega
    let i := min (b-2) (q-1)
    have lo := Nat.min_le_left (b-2) (q-1)
    have up := Nat.min_le_right (b-2) (q-1)
    have res := run i (by omega) (b-i) (by omega) (by dsimp [i]; omega)
    convert res using 1; omega
  · apply divisible_of_consecutive (a := a+(h+2)) (by omega : 0<2*q)
    intro b hb
    let i := min (b/2) (q-1)
    have lo := Nat.min_le_left (b/2) (q-1)
    have up := Nat.min_le_right (b/2) (q-1)
    have res := run i (by omega) (h+b-2*i) (by omega) (by dsimp [i]; omega)
    convert res using 1; omega

end DeanReduction

namespace DeanProgressions
open SimpleGraph

theorem length_or_next {a k : ℕ} (hk : 0 < k) :
    (∃ i < k-1, k ∣ a+i) ∨ k ∣ a+(k-1) := by
  by_cases h : ∃ i < k-1, k ∣ a+i
  · exact Or.inl h
  · right
    have exists_i : ∃ i < k, k ∣ a+i := by
      obtain ⟨m, ⟨i,hi,rfl⟩, hm⟩ := divisible_of_consecutive
        (S := {m | ∃ i < k, a+i = m}) hk (a := a)
        (fun i hi => ⟨i,hi,by simp⟩)
      exact ⟨i,hi,hm⟩
    obtain ⟨i,hi,hdiv⟩ := exists_i
    by_cases hi' : i < k-1
    · exact (h ⟨i,hi',hdiv⟩).elim
    · rwa [show k-1 = i by omega]

theorem even_two_cut {V : Type*} {G : SimpleGraph V} {x y : V} {S T : Set V}
    {q : ℕ} (hq : 2 ≤ q) (hne : x ≠ y) (hd : Disjoint S T)
    (hs : Admissible (Through G x y S) (2*q-1))
    {p t : ℕ} (hp : p ∈ Through G x y T) (ht : t ∈ Through G x y T)
    (hpar : p % 2 ≠ t % 2) : ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  obtain ⟨a,d,hstep,run⟩ := hs
  let L := insert 2 G.cycleLengths
  have shift {b} (hb : b ∈ Through G x y T) : Run L (a+b) d (2*q-1) := by
    intro i hi
    rw [show a+b+d*i = (a+d*i)+b by omega]
    exact sum_through hne hd (run i hi) hb
  suffices ans : ∃ m ∈ L, 2*q ∣ m by
    obtain ⟨m,hm,hdiv⟩ := ans
    rcases hm with h2 | hcyc
    · have h := Nat.le_of_dvd (by decide : 0 < 2) (show 2*q ∣ 2 from h2 ▸ hdiv)
      omega
    · exact ⟨_,hcyc,hdiv⟩
  rcases hstep with rfl | rfl
  · rcases length_or_next (a := a+p) (by omega : 0 < 2*q) with ⟨i,hi,hm⟩ | hlast
    · exact ⟨_, by simpa using shift hp i hi, hm⟩
    rcases length_or_next (a := a+t) (by omega : 0 < 2*q) with ⟨i,hi,hm⟩ | hlast'
    · exact ⟨_, by simpa using shift ht i hi, hm⟩
    have h1 := dvd_trans (dvd_mul_right 2 q) hlast
    have h2 := dvd_trans (dvd_mul_right 2 q) hlast'
    omega
  · by_cases he : Even (a+p)
    · exact divisible_of_even_step_two (by omega) he (fun i hi => shift hp i (by omega))
    · have he' : Even (a+t) := by rw [Nat.even_iff] at *; omega
      exact divisible_of_even_step_two (by omega) he' (fun i hi => shift ht i (by omega))

end DeanProgressions

namespace DeanExceptions
open SimpleGraph

theorem cycleLengths_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) : G.cycleLengths ⊆ H.cycleLengths := by
  rintro m ⟨v, w, hw, rfl⟩
  exact ⟨f v, w.map f.toHom, hw.map f.injective, by simp⟩


end DeanExceptions

namespace DeanSeparations
open SimpleGraph DeanProgressions

def BipartiteCycleTheorem (q : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj],
    B.Coloring Bool → 4 ≤ Fintype.card W → ∀ x y : W,
    (∀ w ≠ x, w ≠ y → 2*q ≤ B.degree w) → Admissible B.cycleLengths q

def RootParityTheorem : Prop :=
  ∀ {W : Type} [Fintype W] (B : SimpleGraph W) (x y : W), x ≠ y →
    4 ≤ Fintype.card W → (addEdge B x y).Connected →
    (∀ r, ((addEdge B x y).induce {v | v ≠ r}).Connected) →
    Nonempty (B.Coloring Bool) ∨ ∃ p ∈ Through B x y Set.univ,
      ∃ t ∈ Through B x y Set.univ, p % 2 ≠ t % 2

theorem lift_through {V : Type} {G : SimpleGraph V} {S : Set V} (x y : S) :
    Through (G.induce S) x y Set.univ ⊆ Through G x.val y.val (S \ {x.val,y.val}) := by
  rintro m ⟨p,hp,rfl,_⟩
  let f : G.induce S ↪g G := Embedding.induce S
  have h : p.length ∈ Through G (f x) (f y) (S \ {x.val,y.val}) := by
    refine ⟨p.map f.toHom,hp.map f.injective,by simp,?_⟩
    intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨w,_,rfl⟩ := hv
    change w.val = x.val ∨ w.val = y.val ∨ w.val ∈ S \ {x.val,y.val}
    by_cases hx : w.val = x.val <;> by_cases hy : w.val = y.val <;> simp [hx,hy,w.property]
  exact h

theorem large_sides_of_even {q : ℕ} (hq : 2 ≤ q) (paths : RootedPathTheorem (2*q))
    (cycles : BipartiteCycleTheorem q) (parity : RootParityTheorem) : LargeSideTheorem (2*q) := by
  intro V _ _ G _ hc hdel r hd S T _ _ hs ht x y hxy hxS hyS hxT hyT bs bt sep
  let core (W : Set V) := W \ {x,y}
  have dis : Disjoint (core S) (core T) :=
    Set.disjoint_left.mpr (fun v hv hw => hv.2 (sep v hv.1 hw.1))
  have side {W U : Set V} [DecidablePred (· ∈ W)] (hx : x ∈ W) (hy : y ∈ W)
      (hsz : 4 ≤ Fintype.card W) (hb : Boundary G W ⟨x,hx⟩ ⟨y,hy⟩)
      (hdis : Disjoint (core U) (core W)) (hr : r ∉ core W)
      (hu : Admissible (Through G x y (core U)) (2*q-1)) :
      ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
    let X : W := ⟨x,hx⟩
    let Y : W := ⟨y,hy⟩
    have ne : X ≠ Y := fun eq => hxy (congrArg Subtype.val eq)
    obtain ⟨hc',hdel'⟩ := rooted_side hc hdel ne hb
    rcases parity (G.induce W) X Y ne hsz hc' hdel' with hcolor | ⟨p,hp,t,ht,hpar⟩
    · obtain ⟨c⟩ := hcolor
      have hadm := cycles (G.induce W) c hsz X Y (by
        intro w hwx hwy
        rw [degree_on_side hb w hwx hwy]
        apply hd
        intro eq
        apply hr
        rw [← eq]
        exact ⟨w.property, fun h => (h.elim (fun he => hwx (Subtype.ext he))
          (fun he => hwy (Subtype.ext he)))⟩)
      obtain ⟨m,hm,hdiv⟩ := even_bipartite_half c hq hadm
      exact ⟨m,DeanExceptions.cycleLengths_copy (Embedding.induce W).toCopy hm,hdiv⟩
    · exact even_two_cut hq hxy hdis hu (lift_through X Y hp) (lift_through X Y ht) hpar
  by_cases hr : r ∈ core S
  · exact side hxT hyT ht bt dis (Set.disjoint_left.mp dis hr)
      (paths_on_side paths G hc hdel r hd hs _ _ (fun eq => hxy (congrArg Subtype.val eq)) bs)
  · exact side hxS hyS hs bs dis.symm hr
      (paths_on_side paths G hc hdel r hd ht _ _ (fun eq => hxy (congrArg Subtype.val eq)) bt)

end DeanSeparations

namespace DeanReduction
open SimpleGraph DeanWeak DeanBlocks DeanSeparations Finset


theorem dean_ge_seven_of_weak {k : ℕ} (hk : 7 ≤ k)
    (cut : LargeSideTheorem k) (paths : RootedPathTheorem k)
    (weak : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj],
      IsWeak B k → ∃ m ∈ B.cycleLengths, k ∣ m)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : k ≤ G.minDegree) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  apply divisible_of_block (k := k) (by omega) _ G hc hd
  intro W _ _ B _ r hs ht hv
  exact (weak_or_cycle hk cut paths B r hs ht hv).elim (weak B) id

theorem even_target_of_weak
    (paths : ∀ q, 4 ≤ q → RootedPathTheorem (2*q))
    (cycles : ∀ q, 4 ≤ q → BipartiteCycleTheorem q)
    (parity : RootParityTheorem)
    (weak : ∀ {V : Type} [Fintype V] [DecidableEq V] (q : ℕ), 4 ≤ q →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWeak G (2*q) →
        ∃ m ∈ G.cycleLengths, (2*q) ∣ m) :
    DeanPorted.EvenGoal := by
  intro V _ _ k hk he G _ hc hd
  obtain ⟨q,hq⟩ := he
  obtain rfl : k = 2*q := by omega
  have h4 : 4 ≤ q := by omega
  exact dean_ge_seven_of_weak (by omega) (large_sides_of_even (by omega) (paths q h4)
    (cycles q h4) parity) (paths q h4) (fun B _ => weak q h4 B) G hc hd

end DeanReduction

namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions Finset

theorem block_cycle_run {V : Type} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {k q : ℕ} (hk : q+3 ≤ k) (hq : 1 ≤ q)
    (rooted : RootedPathTheorem k) (r : V) (hn : 3 ≤ Fintype.card V) (ht : IsTwoConn B)
    (hd : ∀ v ≠ r, k ≤ B.degree v) : Admissible B.cycleLengths q := by
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {r}) (t := univ)
    (by simp; omega)
  have hsr : s ≠ r := by simpa using hs
  have hds := hd s hsr
  have hsize := B.degree_lt_card_verts s
  obtain ⟨t,hadj⟩ := (B.degree_pos_iff_exists_adj s).mp (by omega : 0 < B.degree s)
  have eq : addEdge B s t = B := by
    ext a b
    constructor
    · rintro (h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
      · exact h
      · exact hadj
      · exact hadj.symm
    · exact Or.inl
  obtain ⟨a,d,step,run⟩ := rooted B s t hadj.ne (by omega)
    (by simpa only [eq] using ht.1) (by simpa only [eq] using ht.2) (by
      intro u v _ _ _ _ huv
      by_cases hu : u=r
      · exact Or.inr (hd v fun h => huv (hu.trans h.symm))
      · exact Or.inl (hd u hu))
  refine ⟨a+2*d+1,d,step,?_⟩
  intro i hi
  obtain ⟨w,hw,hl,_⟩ := run (i+2) (by omega)
  let c := w.cons hadj.symm
  have hlen : c.length = a+2*d+1+d*i := by simp [c,hl]; ring
  refine ⟨_,c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [c] using hw,?_⟩,hlen⟩
  rw [hlen]
  rcases step with rfl|rfl <;> omega

theorem bipartite_cycles_from_odd_rooted {q : ℕ} (hq : 4 ≤ q)
    (rooted : RootedPathTheorem (2*q-1)) : BipartiteCycleTheorem q := by
  intro V _ _ B _ _ hn x y hd
  classical
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card (s := {x,y}) (t := univ) (by
    have := Finset.card_le_two (a := x) (b := y)
    rw [card_univ]
    omega)
  simp only [mem_insert, mem_singleton,not_or] at hw
  let U := univ.erase x
  have hwU : w ∈ U := mem_erase.mpr ⟨hw.1,mem_univ _⟩
  let C := compIn B U w
  let S : Set V := C
  let D := B.induce S
  have wc : w ∈ S := self_mem_compIn hwU
  have hconn : D.Connected := connected_induce_compIn hwU
  have lower (v : S) : B.degree v.val ≤ D.degree v+1 := by
    let e := Function.Embedding.subtype (· ∈ S)
    have sub : B.neighborFinset v.val ⊆ insert x ((D.neighborFinset v).map e) := by
      intro u hu
      by_cases h : u=x
      · exact mem_insert.mpr (Or.inl h)
      have adj := (B.mem_neighborFinset _ _).mp hu
      have hc : u ∈ S := by
        by_contra miss
        exact compIn_no_edge_out v.property (mem_erase.mpr ⟨h,mem_univ _⟩) miss adj
      exact mem_insert.mpr (Or.inr (mem_map.mpr ⟨⟨u,hc⟩,(D.mem_neighborFinset _ _).mpr adj,rfl⟩))
    have le1 := card_le_card sub
    have le2 := Finset.card_insert_le x ((D.neighborFinset v).map e)
    rw [card_map,card_neighborFinset_eq_degree] at le2
    rw [card_neighborFinset_eq_degree] at le1
    omega
  let r : S := if h : y ∈ S then ⟨y,h⟩ else ⟨w,wc⟩
  have deg (v : S) (hv : v ≠ r) : 2*q-1 ≤ D.degree v := by
    have vx := (mem_erase.mp (compIn_subset v.property)).1
    have vy : v.val ≠ y := by
      intro he
      have hy : y ∈ S := he ▸ v.property
      exact hv (Subtype.ext (by simpa [r,hy] using he))
    have := hd v.val vx vy
    have := lower v
    omega
  have cardD := D.degree_lt_card_verts ⟨w,wc⟩
  have hW := lower ⟨w,wc⟩
  have hwdeg := hd w hw.1 hw.2
  change B.degree w ≤ _ at hW
  obtain ⟨W,inst,H,dec,rH,⟨e⟩,hs,ht,hdeg⟩ :=
    exists_block_except D (by omega : 2 ≤ 2*q-1) r (by omega) hconn deg
  let _ := inst
  let _ := dec
  obtain ⟨a,d,hstep,run⟩ := block_cycle_run H (by omega : q+3 ≤ 2*q-1) (by omega)
    rooted rH hs ht hdeg
  exact ⟨a,d,hstep,fun i hi => DeanExceptions.cycleLengths_copy
    (show H ↪g B from e.trans (Embedding.induce S)).toCopy (run i hi)⟩

end DeanSeparations

namespace DeanReduction
open SimpleGraph DeanSeparations DeanProgressions DeanWeak

theorem even_weak_bipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq : 4 ≤ q)
    (rooted : RootedPathTheorem (2*q-1)) (hw : IsWeak G (2*q))
    (color : G.Coloring Bool) : ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  have size : 4 ≤ Fintype.card V := by
    rcases hw with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
  obtain ⟨r,deg⟩ := second_degree G hw
  exact even_bipartite_half color (by omega)
    (bipartite_cycles_from_odd_rooted hq rooted G color size r r (fun w h _ => deg w h))

end DeanReduction

namespace DeanSeparations
open scoped Classical
open SimpleGraph DeanPolygons DeanProgressions DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}


structure Ear (G : SimpleGraph V) (S : Set V) where
  n : ℕ
  f : ℕ → V
  size : 2 ≤ n
  first : f 0 ∈ S
  last : f n ∈ S
  inj : ∀ i ≤ n, ∀ j ≤ n, f i=f j → i=j
  edge : ∀ i<n, G.Adj (f i) (f (i+1))
  fresh : ∀ i, 0 < i → i<n → f i ∉ S

theorem next_ear [Fintype V] [DecidableEq V] (S : Finset V)
    (ht : IsTwoConn G) (hs : 2 ≤ S.card) {t : V} (ht' : t ∉ S) :
    Nonempty (Ear G (S : Set V)) := by
  classical
  let U := univ \ S
  let K := compIn G U t
  have tK : t ∈ K := self_mem_compIn (mem_sdiff.mpr ⟨mem_univ _,ht'⟩)
  have out (a : V) (ha : a ∈ K) : a ∉ S := (mem_sdiff.mp (compIn_subset ha)).2
  have cross (a v : V) (ha : a ∈ K) (hv : v ∉ K) (e : G.Adj a v) : v ∈ S := by
    by_contra miss
    exact compIn_no_edge_out ha (mem_sdiff.mpr ⟨mem_univ _,miss⟩) hv e
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<S.card)
  obtain ⟨w⟩ := ht.1 t z
  obtain ⟨a,ha,x,hx,e,_,_⟩ := first_exit K tK (fun h => out _ h hz) w
  have xs := cross a x ha hx e
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hs x
  have tx : t ≠ x := fun he => ht' (he ▸ xs)
  obtain ⟨w',avoid⟩ := (reachable_induce_iff (U := {v | v ≠ x}) tx hne).mp
    ((ht.2 x) ⟨t,tx⟩ ⟨y,hne⟩)
  obtain ⟨b,hb,v,hv,e',hv',_⟩ := first_exit K tK (fun h => out _ h hy) w'
  have vs := cross b v hb hv e'
  have vx : v ≠ x := avoid _ hv'
  let A : (K : Set V) := ⟨a,ha⟩
  let B : (K : Set V) := ⟨b,hb⟩
  obtain ⟨q⟩ := (connected_induce_compIn (G := G) (show t ∈ U from mem_sdiff.mpr ⟨mem_univ _,ht'⟩)) A B
  let p := q.toPath
  let emb : G.induce (K : Set V) ↪g G := Embedding.induce _
  have pi : PathIn G (K : Set V) (emb A) (emb B) p.val.length := by
    refine ⟨p.val.map emb.toHom,p.property.map emb.injective,by simp,?_⟩
    intro z h
    rw [Walk.support_map,List.mem_map] at h
    obtain ⟨d,_,rfl⟩ := h
    exact d.property
  obtain ⟨q',path,len,supp⟩ := DeanShortest.with_attachments pi e.symm e'.symm hx hv (Ne.symm vx)
  have hi := path.getVert_injOn
  refine ⟨⟨q'.length,q'.getVert,by omega,by simpa using xs,by simpa using vs,
    fun i hi' j hj he => hi hi' hj he,fun _ h => q'.adj_getVert_succ h,?_⟩⟩
  intro i hp hn hin
  rcases supp _ (q'.getVert_mem_support i) with h|h|h
  · have := hi (show i ≤ q'.length by omega) (show 0 ≤ q'.length by omega)
      (show q'.getVert i=q'.getVert 0 by simpa using h)
    omega
  · have := hi (show i ≤ q'.length by omega) (show q'.length ≤ q'.length from le_rfl) (show q'.getVert i=q'.getVert q'.length by simpa using h)
    omega
  · exact out _ h hin

def ParityCore (G : SimpleGraph V) (C S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u≠v → Pair G S u v (if u ∈ C ∧ v ∈ C then 1 else 2)

theorem grow_parity {S C : Set V} (E : Ear G S) (core : ParityCore G C S) :
    ParityCore G C (S ∪ E.f '' Set.Icc 0 E.n) := by
  classical
  let T := S ∪ E.f '' Set.Icc 0 E.n
  have slice (i j : ℕ) (hij : i ≤ j) (hj : j ≤ E.n) :
      PathIn G (E.f '' Set.Icc i j) (E.f i) (E.f j) (j-i) := by
    have p := interval_path (G := G) (f := E.f) (i := i) (t := j-i)
      (fun a _ ha b _ hb eq => E.inj a (by omega) b (by omega) eq)
      (fun a _ ha => E.edge a (by omega))
    rwa [Nat.add_sub_of_le hij] at p
  have incl (i j : ℕ) (hj : j ≤ E.n) : E.f '' Set.Icc i j ⊆ T := by
    rintro _ ⟨a,⟨_,ha⟩,rfl⟩
    exact Or.inr ⟨a,⟨by omega,by omega⟩,rfl⟩
  have prefixMeet (i : ℕ) (hi : i<E.n) : JoinAt (E.f '' Set.Icc 0 i) S (E.f 0) := by
    rintro _ ⟨j,⟨_,hj⟩,rfl⟩ hs
    by_cases he : j=0
    · rw [he]
    · exact (E.fresh j (by omega) (by omega) hs).elim
  have suffixMeet (i : ℕ) (hi : 0 < i) : JoinAt (E.f '' Set.Icc i E.n) S (E.f E.n) := by
    rintro _ ⟨j,⟨hj,hj'⟩,rfl⟩ hs
    by_cases he : j=E.n
    · rw [he]
    · exact (E.fresh j (by omega) (by omega) hs).elim
  have old {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hne : a≠b) : Pair G S a b 1 := by
    exact (core _ ha _ hb hne).mono Set.Subset.rfl (by split <;> omega)
  have newOld (i : ℕ) (hi : 0 < i) (hi' : i<E.n) (z : V) (hz : z ∈ S) : Pair G T (E.f i) z 2 := by
    by_cases he : E.f 0=z
    · have ne : E.f E.n ≠ z := fun h => by
        have := E.inj _ le_rfl _ (Nat.zero_le _) (h.trans he.symm)
        have := E.size
        omega
      have h := (old E.last hz ne).prepend (slice i E.n (by omega) le_rfl) (suffixMeet i hi)
      exact h.mono (Set.union_subset (incl _ _ le_rfl) Set.subset_union_left) (by omega)
    · have h := (old E.first hz he).prepend (slice 0 i (by omega) (by omega)).rev (prefixMeet i hi')
      exact h.mono (Set.union_subset (incl _ _ (by omega)) Set.subset_union_left) (by omega)
  have newNew {i j : ℕ} (hi : 0 < i) (hij : i<j) (hj : j<E.n) : Pair G T (E.f i) (E.f j) 2 := by
    have ne : E.f 0 ≠ E.f E.n := fun h => by
      have := E.inj _ (Nat.zero_le _) _ le_rfl h
      omega
    have pref := (old E.first E.last ne).prepend (slice 0 i (by omega) (by omega)).rev
      (prefixMeet i (by omega))
    have meet : JoinAt (E.f '' Set.Icc j E.n) ((E.f '' Set.Icc 0 i) ∪ S) (E.f E.n) := by
      intro z hz hz'
      rcases hz' with hp|hs
      · obtain ⟨a,⟨ha,ha'⟩,rfl⟩ := hz
        obtain ⟨b,⟨_,hb⟩,eq⟩ := hp
        have := E.inj b (by omega) a ha' eq
        omega
      · exact suffixMeet j (by omega) z hz hs
    have h := pref.rev.prepend (slice j E.n (by omega) le_rfl) meet
    exact h.rev.mono (Set.union_subset (incl _ _ le_rfl)
      (Set.union_subset (incl _ _ (by omega)) Set.subset_union_left)) (by omega)
  intro u hu v hv ne
  have idx (a : V) (ha : a ∈ T) (hs : a ∉ S) : ∃ i, 0 < i ∧ i<E.n ∧ E.f i=a := by
    obtain ⟨i,⟨_,hi⟩,he⟩ := ha.resolve_left hs
    have hn : i ≠ E.n := fun eq => hs (he ▸ eq ▸ E.last)
    have h0 : i ≠ 0 := fun eq => hs (he ▸ eq ▸ E.first)
    exact ⟨i,by omega,by omega,he⟩
  by_cases us : u ∈ S <;> by_cases vs : v ∈ S
  · exact (core u us v vs ne).mono Set.subset_union_left le_rfl
  · obtain ⟨j,hj,hj',rfl⟩ := idx v hv vs
    exact (newOld j hj hj' u us).rev.mono Set.Subset.rfl (by split <;> omega)
  · obtain ⟨i,hi,hi',rfl⟩ := idx u hu us
    exact (newOld i hi hi' v vs).mono Set.Subset.rfl (by split <;> omega)
  · obtain ⟨i,hi,hi',rfl⟩ := idx u hu us
    obtain ⟨j,hj,hj',rfl⟩ := idx v hv vs
    have nij : i ≠ j := fun h => ne (congrArg _ h)
    have h : Pair G T (E.f i) (E.f j) 2 := (lt_or_gt_of_ne nij).elim
      (fun h => newNew hi h hj') (fun h => (newNew hj h hi').rev)
    exact h.mono Set.Subset.rfl (by split <;> omega)


theorem on_odd_cycle {x} (p : G.Walk x x) (hp : p.IsCycle) (ho : Odd p.length)
    {u v} (hu : u ∈ p.support) (hv : v ∈ p.support) (ne : u≠v) :
    Pair G {z | z ∈ p.support} u v 1 := by
  obtain ⟨a,b,ha,hb,hl,sa,sb⟩ := DeanShortest.complementary_arcs p hp hu hv ne
  have pos (w : G.Walk u v) : 1 ≤ w.length := by
    cases w with
    | nil => exact (ne rfl).elim
    | cons => simp
  exact ⟨_,_,⟨a,ha,rfl,fun _ h => sa h⟩,⟨b,hb,rfl,fun _ h => sb h⟩,by
    have := Nat.odd_iff.mp ho
    omega,pos a,pos b⟩


theorem spanning_parity [Fintype V] [DecidableEq V] (ht : IsTwoConn G)
    (C : Finset V) (sz : 2 ≤ C.card) (base : ParityCore G C C) :
    ParityCore G C Set.univ := by
  classical
  let good := fun S : Finset V => C ⊆ S ∧ ParityCore G C S
  let sets := univ.filter good
  have seed : C ∈ sets := mem_filter.mpr ⟨mem_univ _,Subset.rfl,base⟩
  obtain ⟨S,hS,maximal⟩ := sets.exists_max_image Finset.card ⟨C,seed⟩
  obtain ⟨sub,hs⟩ := (mem_filter.mp hS).2
  suffices eq : S=univ by simpa [eq] using hs
  by_contra bad
  obtain ⟨t,_,ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := univ) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,bad⟩))
  obtain ⟨ear⟩ := next_ear S ht (sz.trans (card_le_card sub)) ht'
  let U := S ∪ (Finset.Icc 0 ear.n).image ear.f
  have eq : (U : Set V) = (S : Set V) ∪ ear.f '' Set.Icc 0 ear.n := by ext; simp [U]
  have extend : ParityCore G (C : Set V) (U : Set V) := eq ▸ grow_parity ear hs
  have sub' : S ⊆ U := subset_union_left
  have hU : U ∈ sets := mem_filter.mpr ⟨mem_univ _,sub.trans sub',extend⟩
  have hlt : S.card < U.card := by
    apply card_lt_card (ssubset_iff_of_subset sub' |>.mpr ?_)
    have size := ear.size
    exact ⟨ear.f 1,mem_union_right _ (mem_image.mpr ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩),
      ear.fresh 1 (by omega) (by omega)⟩
  exact (Nat.not_lt_of_ge (maximal U hU)) hlt

theorem omit_root_edge {G : SimpleGraph V} {x y : V} {n : ℕ}
    (h : PathIn (addEdge G x y) Set.univ x y n) (hn : 2 ≤ n) :
    n ∈ Through G x y Set.univ := by
  obtain ⟨w,hw,hl,_⟩ := h
  have keep : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    rintro ⟨a,b⟩ he
    have ha := w.edges_subset_edgeSet he
    rcases ha with ha | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ha
    · have := hw.length_eq_one_of_mem_edges he
      omega
    · have := hw.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      omega
  exact ⟨w.transfer G keep,by simpa [Walk.isPath_def] using hw.support_nodup,
    by simpa using hl,by simp⟩

theorem root_parity : RootParityTheorem := by
  classical
  intro V _ G x y hxy size hc del
  have conn := DeanWeak.connected_before_root_edge G x y hxy (by omega) del
  rcases coloring_or_odd_cycle conn with color|⟨z,p,cycle,odd⟩
  · exact Or.inl color
  right
  let C := p.support.toFinset
  let H := addEdge G x y
  have sz : 2 ≤ C.card := by
    let v := p.getVert 1
    have edge : G.Adj z v := by
      simpa [v] using p.adj_getVert_succ (i := 0) (by have := cycle.three_le_length; omega)
    have ne := edge.ne
    have sub : ({z,v} : Finset V) ⊆ C := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact List.mem_toFinset.mpr p.start_mem_support
      · obtain rfl := mem_singleton.mp ht
        exact List.mem_toFinset.mpr (p.getVert_mem_support _)
    simpa [card_pair ne] using card_le_card sub
  have initial (u v : V) (hu : u ∈ C) (hv : v ∈ C) (h : u≠v) : Pair G (C : Set V) u v 1 := by
    have h' := on_odd_cycle p cycle odd (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) h
    exact h'.mono (fun _ h => List.mem_toFinset.mpr h) le_rfl
  by_cases both : x ∈ C ∧ y ∈ C
  · obtain ⟨a,b,⟨w,hw,hl,_⟩,⟨w',hw',hl',_⟩,h,_,_⟩ := initial _ _ both.1 both.2 hxy
    exact ⟨a,⟨w,hw,hl,by simp⟩,b,⟨w',hw',hl',by simp⟩,h⟩
  have core : ParityCore H (C : Set V) C := by
    intro u hu v hv h
    rw [ite_eq_left ⟨hu,hv⟩]
    exact (initial _ _ hu hv h).lift (le_addEdge _ _ _)
  have paths := spanning_parity (G := H) ⟨hc,del⟩ C sz core x (Set.mem_univ _) y (Set.mem_univ _) hxy
  simp only [Finset.mem_coe,ite_eq_right both] at paths
  obtain ⟨a,b,ha,hb,par,lo,lo'⟩ := paths
  exact ⟨a,omit_root_edge ha lo,b,omit_root_edge hb lo',par⟩

end DeanSeparations

namespace DeanReduction
open SimpleGraph DeanBlocks DeanWeak DeanSeparations DeanPolygons DeanProgressions

theorem even_target_from_rooted_and_weak
    (paths : ∀ k, 7 ≤ k → RootedPathTheorem k)
    (weak : ∀ {V : Type} [Fintype V] [DecidableEq V] (q : ℕ), 4 ≤ q →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWeak G (2*q) →
        ∃ m ∈ G.cycleLengths, (2*q) ∣ m) :
    DeanPorted.EvenGoal :=
  even_target_of_weak (fun q h => paths (2*q) (by omega))
    (fun q h => bipartite_cycles_from_odd_rooted h (paths (2*q-1) (by omega))) root_parity weak

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanBlocks DeanWeak DeanSeparations

theorem even_weak_from_paths (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] (q : ℕ) (hq : 4 ≤ q)
    (G : SimpleGraph V) [DecidableRel G.Adj] (weak : IsWeak G (2*q)) :
    ∃ m ∈ G.cycleLengths, (2*q) ∣ m := by
  classical
  have two := two_connected G weak
  obtain ⟨r,high⟩ := second_degree G weak
  have four : 4 ≤ Fintype.card V := by
    rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
  obtain ⟨v,vr⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) r
  have size := (high v vr).trans_lt (G.degree_lt_card_verts v)
  rcases coloring_or_odd_cycle two.1 with bip|⟨x,w,hw,wo⟩
  · exact even_weak_bipartite G hq (paths _ (by omega)) weak bip.some
  by_cases tri : 3 ∈ G.cycleLengths
  · by_contra miss
    obtain ⟨n,f,p,hn,nk,maximum⟩ := trigonal_core_of_no_divisible (by omega : 3 ≤ 2*q) tri miss
    have large : 5 ≤ n := by
      by_contra! little
      exact miss (weak_triangle_no_five (by omega) paths weak (by omega) tri (fun g t => by have := maximum _ g t; omega))
    have max' (g : ℕ → V) (t : EarPolygon G 1 (n+1) g) : False := by have := maximum _ g t; omega
    apply miss
    apply weak_trigonal_large_core_by_components (by omega) p large nk max' paths r high two (Or.inl (by omega))
      (fun {_} dis {_ _} hu hw ne {_} hi e C hc ct heavy bound F => close_dense_even_trigonal p hq nk max' dis hu hw ne hi e C hc ct heavy bound F)
    intro M N dis sm sn F H
    exact even_component_sum (by omega) p.boundary (trigonal_core_parity p (by omega)) dis sm sn
      (by omega) (by omega) (by omega) F H
  apply triangle_free_odd_degree_two_cases (by omega : 7 ≤ 2*q) ⟨w.length,⟨x,w,hw,rfl⟩,wo⟩ tri
    (fun j _ hj => paths _ (by omega)) r (two_le_degree (by omega) two r) high two
    (fun _ => divisible_of_consecutive (by omega))
  intro x p hp odd M N dis sm sn F H
  exact even_component_sum (by omega) (boundary_of_cycle hp) (odd_boundary_parity (boundary_of_cycle hp) odd)
    dis sm sn (by omega) (by omega) (by omega) F H

end DeanReduction

open SimpleGraph DeanSeparations DeanProgressions


theorem deanEven : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H3 := by
  intro h
  have paths (k : ℕ) (hk : 5 ≤ k) : RootedPathTheorem k := by
    intro V _ _ H _ x y xy sz con cut high
    rw [← edge_bridge H xy] at con cut
    obtain ⟨a,d,hd,run⟩ := h k hk H x y xy sz con cut high
    refine ⟨a,d,hd,fun i hi => ?_⟩
    obtain ⟨p,hp,len⟩ := run i hi
    exact ⟨p,hp,len,by simp⟩
  apply DeanReduction.even_target_from_rooted_and_weak (fun k hk => paths k (by omega))
  intro V _ _ q hq G _ hw
  exact DeanReduction.even_weak_from_paths paths q hq G hw
