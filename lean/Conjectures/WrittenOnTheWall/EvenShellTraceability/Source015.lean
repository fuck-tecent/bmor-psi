import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source014

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open SimpleGraph Finset Graph189OptimalExterior Graph189ExteriorGap
namespace Graph189ExteriorLeaf
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
def LongCycles (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀(S : Finset V)(z : V),z∈S → ∀q : ℕ,3 ≤ S.card → 2*q < S.card →
    (∀u∈S,(G.induce (S.erase u:Set V)).Preconnected) →
    (∀u∈S,u≠z → q≤(G.neighborFinset u∩S).card) →
    ∃a,∃Q : G.Walk a a,Q.IsCycle ∧ (∀v∈Q.support,v∈S) ∧ 2*q ≤ Q.length
omit [Nontrivial V] in
theorem circumference (long : LongCycles G) (S : Finset V) (z : V) (zs : z∈S)
    (q : ℕ) (three : 3 ≤ S.card) (two : ∀u∈S,(G.induce (S.erase u:Set V)).Preconnected)
    (deg : ∀u∈S,u≠z → q≤(G.neighborFinset u∩S).card) :
    ∃a,∃Q : G.Walk a a,Q.IsCycle ∧ (∀v∈Q.support,v∈S) ∧ min S.card (2*q) ≤ Q.length := by
  by_cases small : S.card≤2*q
  · obtain ⟨a,Q,cycle,inside,len⟩ := Graph189FanCycle.induced_small_cycle S zs three small two deg
    exact ⟨a,Q,cycle,inside,len.symm ▸ min_le_left _ _⟩
  obtain ⟨a,Q,cycle,inside,len⟩ := long S z zs q three (by omega) two deg
  exact ⟨a,Q,cycle,inside,(min_le_right _ _).trans len⟩
theorem three_connected_of_long_cycles (hc : G.Connected)
    (cap : MaxEvenBound G)
    (lo : 7 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤21)
    (upper : Fintype.card V≤5*G.secondSmallestDegree-5) (minimum : 3 ≤ G.minDegree)
    (conn : 3 ≤ G.vertexConnectivity) (long : LongCycles G) : ∃a b,∃Q : G.Walk a b,Q.IsHamiltonian := by
  classical
  by_contra bad
  let k := G.secondSmallestDegree
  obtain ⟨a,b,p,C,h⟩ := choose hc cap (by omega) minimum bad
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have quota := Graph189OrdinaryPathGap.second_layer_budget point
  have unique (u v : V) (hu : G.degree u < k) (hv : G.degree v < k) : u=v := by
    by_contra ne
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne).elim
      (Nat.not_le_of_gt hu) (Nat.not_le_of_gt hv)
  have minDeg (v : V) := minimum.trans (G.minDegree_le_degree v)
  have gap : p.support.length+(k+1)/2+1 < Fintype.card V := by
    by_contra! short
    exact bad (Graph189OrdinaryPathGap.traceable_of_near_unrestricted hc point (by omega) minimum p h.path short)
  obtain ⟨v,vc,vh⟩ := h.high
  obtain ⟨z,zc,others⟩ : ∃z∈C,∀u∈C,u≠z → k ≤ G.degree u := by
    by_cases ex : ∃u∈C,G.degree u < k
    · obtain ⟨z,zc,low⟩ := ex
      exact ⟨z,zc,fun u _ ne => Nat.le_of_not_lt (fun miss => ne (unique _ _ miss low))⟩
    exact ⟨v,vc,fun u uc _ => Nat.le_of_not_lt (fun miss => ex ⟨_,uc,miss⟩)⟩
  let N (x : V) := (G.neighborFinset x∩C).card
  by_cases cut : ∃w∈C,¬(G.induce (C.erase w:Set V)).Preconnected
  · obtain ⟨D,w,L,avoid,interior,noncut⟩ := exists_leaf h.connected z cut
    have all (u : V) (ud : u∈D) : k ≤ G.degree u := others _ (L.sub ud) (fun eq => avoid (eq ▸ ud))
    obtain ⟨x,xd,least⟩ := D.exists_min_image N L.nonempty
    by_cases short : D.card+3≤2*N x
    · exact no_short_leaf h L conn (fun u ud => (noncut u ud).2) all
        (fun u ud => short.trans (Nat.mul_le_mul_left _ (least u ud))) lo hi upper quota minDeg unique
    let B := insert w D
    have sub : B⊆C := insert_subset L.gate L.sub
    have card : B.card=D.card+1 := card_insert_of_notMem L.fresh
    have localEq (u : V) (ud : u∈D) : (G.neighborFinset u∩B)=(G.neighborFinset u∩C) := by
      apply Subset.antisymm (inter_subset_inter_left sub)
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
      exact mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_insert.mpr (L.exits _ ud _ (mem_inter.mp hy).2 e).symm⟩
    have half := (all _ xd).trans (internal_half h (L.sub xd) (all _ xd) (quota _) minDeg unique)
    change k≤2*N x at half
    have lim := card_le_card (inter_subset_right (s₁:=G.neighborFinset x) (s₂:=B))
    rw [localEq _ xd] at lim
    change N x ≤ B.card at lim
    change 7 ≤ k at lo
    obtain ⟨c,Q,cycle,inside,len⟩ := circumference long B w (mem_insert_self _ _) (N x) (by omega) (by
      intro u ub
      rcases mem_insert.mp ub with eq|ud
      · subst u
        have erase : B.erase w=D := erase_insert L.fresh
        rwa [erase]
      exact (noncut _ ud).2) (by
      intro u ub ne
      have ud : u∈D := (mem_insert.mp ub).resolve_left ne
      rw [localEq _ ud]; exact least _ ud)
    apply no_long_leaf_cycle h L conn xd (all _ xd) (noncut _ xd).1 _ Q cycle (fun u mem => sub (inside u mem)) _ lo hi upper quota minDeg unique
    · change 2*N x ≤ D.card+2; omega
    · change 2*N x ≤ Q.length+1; omega
  have two (w : V) (wc : w∈C) : (G.induce (C.erase w:Set V)).Preconnected :=
    Classical.byContradiction (fun fail => cut ⟨_,wc,fail⟩)
  let H := C.filter (fun u => k ≤ G.degree u)
  obtain ⟨x,xH,least⟩ := H.exists_min_image N ⟨v,mem_filter.mpr ⟨vc,vh⟩⟩
  obtain ⟨xc,xh⟩ := mem_filter.mp xH
  by_cases large : 2*N x ≤ C.card
  · have half := xh.trans (internal_half h xc xh (quota _) minDeg unique)
    change k≤2*N x at half
    change 7 ≤ k at lo
    obtain ⟨c,Q,cycle,inside,len⟩ := circumference long C z zc (N x) (by omega) two
      (fun u uc ne => least u (mem_filter.mpr ⟨uc,others u uc ne⟩))
    rw [min_eq_right large] at len
    exact no_large_component h conn two xc xh large Q cycle inside len lo hi upper quota minDeg unique
  apply no_dense_component h _ lo upper (Or.inl conn) quota minDeg unique gap
  intro u uc uh
  have low := least u (mem_filter.mpr ⟨uc,uh⟩)
  change C.card+1≤2*N u
  omega
end Graph189ExteriorLeaf
end

section
open Finset SimpleGraph
namespace Graph189WedgeOrder
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem strict_order (hc : G.Connected) {x y z i : V} (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : ¬G.Adj y z) (yi : G.Adj y i) (zi : G.Adj z i) (high : G.degree x < G.degree i)
    {k : ℕ} (cap : ∀v,G.distEven v ≤ k+1) :
    Fintype.card V+(k+1)*(G.neighborFinset x∪(G.neighborFinset y∪G.neighborFinset z)).card <
      3*k+2+k*(G.degree x+G.distEven x)+G.degree y+G.degree z := by
  classical
  let N := G.neighborFinset x
  let C := G.neighborFinset y∩G.neighborFinset z
  let I := C∩N
  let E (a : V) := univ.filter (fun v => Even (G.dist a v))
  let O := (E y∪E z)∩E x
  have incX : x∈C := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,(G.mem_neighborFinset _ _).mpr xz.symm⟩
  have noX : x∉I := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).2)
  have cover : insert x I⊆C := insert_subset incX inter_subset_left
  have base := wedge_order_with_overlap hc xy xz yz cap
  change Fintype.card V+_+(C.card-(I.card+1))+O.card ≤ _ at base
  by_cases large : I.card+2 ≤ C.card
  · omega
  have cnt := card_insert_of_notMem noX
  have eq : insert x I=C := eq_of_subset_of_card_le cover (by omega)
  have inside {a : V} (h : a∈C) (other : a≠x) : a∈N := by
    rw [←eq] at h
    exact (mem_inter.mp ((mem_insert.mp h).resolve_left other)).2
  have ix : i≠x := fun e => (Nat.lt_irrefl _ (e ▸ high))
  have iN := inside (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yi,(G.mem_neighborFinset _ _).mpr zi⟩) ix
  obtain ⟨v,iv,vn,vx⟩ : ∃ v,G.Adj i v ∧ v∉N ∧ v≠x := by
    by_contra! fail
    have inc : G.neighborFinset i⊆insert x (N.erase i) := by
      intro v hv
      have edge := (G.mem_neighborFinset _ _).mp hv
      by_cases vn : v∈N
      · exact mem_insert_of_mem (mem_erase.mpr ⟨edge.ne.symm,vn⟩)
      exact mem_insert.mpr (Or.inl (fail v edge vn))
    have count := (card_le_card inc).trans (card_insert_le _ _)
    have er := card_erase_add_one iN
    change (N.erase i).card+1=(G.neighborFinset x).card at er
    rw [G.card_neighborFinset_eq_degree] at count er
    omega
  have notC : v∉C := fun h => vn (inside h vx)
  have even2 {a : V} (ai : G.Adj a i) (av : ¬G.Adj a v) : v∈E a := by
    have d := hc.dist_triangle (u:=a) (v:=i) (w:=v)
    rw [dist_eq_one_iff_adj.mpr ai,dist_eq_one_iff_adj.mpr iv] at d
    have not1 : G.dist a v≠1 := fun eq => av (dist_eq_one_iff_adj.mp eq)
    exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
  have ex := even2 ((G.mem_neighborFinset _ _).mp iN) (fun edge => vn ((G.mem_neighborFinset _ _).mpr edge))
  have ez : v∈E y∪E z := by
    by_cases a : G.Adj y v
    · exact mem_union_right _ (even2 zi (fun b => notC (mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr a,(G.mem_neighborFinset _ _).mpr b⟩)))
    exact mem_union_left _ (even2 yi a)
  have pos : 0 < O.card := card_pos.mpr ⟨v,mem_inter.mpr ⟨ez,ex⟩⟩
  omega
end Graph189WedgeOrder
end

section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CutSides.CutSides
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem strict_low_cut (sides : Graph189CutSides.CutSides G A B S) (hc : G.Connected)
    (smaller : ∀T : Finset V,T.card < S.card → (G.induce {u : V | u∉T}).Connected)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree) {z : V} (zin : z∈S)
    (low : G.degree z < G.secondSmallestDegree) :
    ∃r ≤ S.card, G.secondSmallestDegree-G.degree z+1 ≤ r ∧
      Fintype.card V+G.secondSmallestDegree*(G.secondSmallestDegree-G.degree z)<
        2*G.secondSmallestDegree+(G.secondSmallestDegree+1)*r := by
  classical
  obtain ⟨a,aa,b,bb,az,bz,r,eq,_,rs,deficit,_⟩ := sides.low_cut_deficit hc smaller cap zin low
  let k := G.secondSmallestDegree
  let R := G.neighborFinset a∩G.neighborFinset b
  let U := G.neighborFinset a∪G.neighborFinset b
  let W := G.neighborFinset z∪U
  change r=R.card at eq
  obtain ⟨i,inR,other⟩ := exists_mem_ne (show 1 < R.card by omega) z
  have high {v : V} (ne : v≠z) := (degree_pair (G:=G) v z ne).resolve_right (not_le.mpr low)
  have non := sides.no_cross _ aa _ bb
  have wedge := Graph189WedgeOrder.strict_order (k:=G.secondSmallestDegree) hc az.symm bz.symm non
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp inR).1)
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp inR).2) (low.trans_le (high other))
    (fun v => by simpa only [Nat.add_comm] using cap v)
  change Fintype.card V+(k+1)*W.card<3*k+2+k*(G.degree z+G.distEven z)+G.degree a+G.degree b at wedge
  have neq : a≠b := fun e => disjoint_left.mp sides.apart (e ▸ aa) bb
  have aabs : a∉U := by
    intro h
    rcases mem_union.mp h with h|h
    · exact G.irrefl ((G.mem_neighborFinset _ _).mp h)
    · exact non ((G.mem_neighborFinset _ _).mp h).symm
  have babs : b∉U := by simp [U,G.mem_neighborFinset,non]
  have inc : insert a (insert b U)⊆W := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr az.symm)
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr bz.symm)
    exact mem_union_right _ hv
  have count := card_le_card inc
  rw [card_insert_of_notMem (by simp [neq,aabs]),card_insert_of_notMem babs] at count
  have union := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at union
  change U.card+R.card=G.degree a+G.degree b at union
  have mult := Nat.mul_le_mul_left (k+1) (show G.degree a+G.degree b+2 ≤ W.card+r by omega)
  have eps := Nat.mul_le_mul_left k (show G.distEven z ≤ k+1 by simpa [k,Nat.add_comm] using cap z)
  have deg := Nat.mul_le_mul_left k (Nat.add_le_add (high az.ne) (high bz.ne))
  change k*(k+k) ≤ k*(G.degree a+G.degree b) at deg
  have diff := congrArg (fun t : ℕ => k*t) (show G.degree z+(k-G.degree z)=k by dsimp [k]; omega)
  refine ⟨r,rs,deficit,?_⟩
  change Fintype.card V+k*(k-G.degree z)<2*k+(k+1)*r
  nlinarith only [wedge,mult,eps,deg,diff]
end Graph189CutSides.CutSides
end

section
open SimpleGraph Finset OMA.BondyK
namespace Graph189LinkedDegreeSum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {c : ℕ} {f : ℕ → V} {H : Finset V}
theorem successor_set (hD : Cy G c f) {q : ℕ} {s : ℕ → ℕ}
    (hs : ∀ i j, i < j → j ≤ q → s i < s j) (period : s q=s 0+c) :
    ∃T : Finset V, T.card=q ∧ (∑ v∈T,G.degree v)=
      (∑ i∈range q,G.degree (f (s i+1))) ∧ ∀ v∈T,∃t,f t=v := by
  let a (i : ℕ) := f (s i+1)
  have inj : Set.InjOn a (range q : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have bounds {l : ℕ} (hl : l < q) : s 0+1 ≤ s l+1 ∧ s l+1 < s 0+1+c := by
      have up := hs l q hl le_rfl
      rcases Nat.eq_zero_or_pos l with rfl|pos
      · constructor <;> omega
      have lo := hs 0 l pos hl.le
      omega
    by_contra ne
    have diff : s i+1≠s j+1 := by
      rcases lt_or_gt_of_ne ne with lt|gt
      · have := hs i j lt hj'.le; omega
      · have := hs j i gt hi'.le; omega
    exact hD.ne_of_window (bounds hi').1 (bounds hi').2 (bounds hj').1 (bounds hj').2 diff eq
  refine ⟨(range q).image a,by rw [card_image_of_injOn inj,card_range],
    sum_image (fun i hi j hj eq => inj hi hj eq),?_⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact ⟨s i+1,rfl⟩
theorem linked_contra_sum (hD : Cy G c f) (hC : Comp G f H) {k : ℕ}
    (hk : 1 ≤ k) (hkn : ∀ T : Finset V, T.card=k+1 → Fintype.card V+k*(k-1)≤∑ v∈T,G.degree v) (hK : KSep G k)
    {D : Finset V} (hDH : D ⊆ H) (hDk : k + 1 ≤ D.card)
    (hDl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ X, HP G D x y X ∧ k ≤ X.length) : False := by
  set Cs := (Finset.range c).image f with hCs
  have hsepk := sep_ge hD hC hK hDH hDk
  have hHD : D.card ≤ H.card := Finset.card_le_card hDH
  have hk1 : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp; ring
  by_cases h : ∀ S : Finset V, (∀ l, ABP G D Cs l → ∃ x ∈ l, x ∈ S) → k + 1 ≤ S.card
  · obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs (k + 1) h
    obtain ⟨s, hs, hsq, hatt, hph, -⟩ := ends_sorted hD hC hDH hDl (by omega) P hP hdisj
    have := succ_deg hD hC (q := k + 1) (by omega) hs hsq hatt
      (fun i hi j hj hij => by simpa using hph i hi j hj hij)
    obtain ⟨T,card,eq,_⟩ := successor_set hD hs hsq
    have hsum := hkn T card
    rw [eq] at hsum
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    omega
  · push_neg at h
    obtain ⟨S, hS, hSk⟩ := h
    have hSc : S.card = k := le_antisymm (by omega) (hsepk S hS)
    obtain ⟨P, hP, hdisj⟩ := menger_trim D Cs k (fun S' hS' => hsepk S' hS')
    obtain ⟨s, hs, hsq, hatt, hph, hend⟩ := ends_sorted hD hC hDH hDl hk P hP hdisj
    have hmeet : ∀ i, ∃ x ∈ P i, x ∈ S := fun i => hS _ (hP i).1
    choose σ hσP hσS using hmeet
    have σinj : Function.Injective σ := by
      intro i j hij; by_contra hne; exact hdisj i j hne _ (hσP i) (hij ▸ hσP j)
    have himg : Finset.univ.image σ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hσS i
      · rw [Finset.card_image_of_injective _ σinj, hSc]; simp
    have onP : ∀ x ∈ S, ∃ i, x ∈ P i := by
      intro x hx; rw [← himg] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, hσP i⟩
    obtain ⟨v, hvD, hvS⟩ : ∃ v ∈ D, v ∉ S := by
      by_contra h'; push_neg at h'
      have := Finset.card_le_card (show D ⊆ S from h'); omega
    have hvH := hDH hvD
    have hN : ∀ t, G.Adj v (f t) → ∃ j < k, f t = f (s j) := by
      intro t hvt
      have hl : ABP G D Cs [v, f t] := ⟨by simp; intro h; exact hC.off v hvH t h.symm,
        by simp [hvt], ⟨v, hvD, rfl⟩, ⟨f t, hD.mem_cset t, rfl⟩⟩
      obtain ⟨x, hx, hxS⟩ := hS _ hl
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd hxS hvS
      · obtain ⟨i, hi⟩ := onP _ hxS
        obtain ⟨j, hj, hjl⟩ := hend i
        refine ⟨j, hj, ?_⟩
        have hne : P i ≠ [] := by intro h; rw [h] at hi; simp at hi
        have hsplit := List.dropLast_append_getLast hne
        rw [← hsplit] at hi
        rcases List.mem_append.mp hi with h1 | h1
        · exact absurd (hD.mem_cset t) ((hP i).2.2 _ h1)
        · simp at h1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hjl
          simp at hjl; rw [h1, hjl]
    have hv := vert_deg hD hC hvH hN
    have hsd := succ_deg hD hC (q := k) hk hs hsq hatt
      (fun i hi j hj hij => (hph i hi j hj hij).mono (by omega))
    obtain ⟨T,card,eq,on⟩ := successor_set hD hs hsq
    have absent : v∉T := fun mem => by
      obtain ⟨t,ht⟩ := on v mem
      exact hC.off v hvH t ht
    have hsum := hkn (insert v T) (by rw [card_insert_of_notMem absent,card])
    rw [sum_insert absent,eq] at hsum
    omega
end Graph189LinkedDegreeSum
end

section
open Finset SimpleGraph Graph189ExteriorDegreeCycle Graph189UniversalCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189WeightedCriticalOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem sum_at_completion (w : V) (T : Finset V) {l : ℕ} (size : T.card=l+1) :
    l*G.secondSmallestDegree+G.minDegree≤∑ v∈T,(completeAt G w).degree v := by
  classical
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have high (v : V) (ne : v≠z) : G.secondSmallestDegree≤(completeAt G w).degree v := by
    apply le_trans _ (degree_le_completeAt w v)
    rcases degree_pair (G:=G) v z ne with h|h
    · exact h
    · exact h.trans (least ▸ G.minDegree_le_degree v)
  obtain ⟨a,ha,others⟩ : ∃a∈T,∀v∈T,v≠a → v≠z := by
    by_cases yes : z∈T
    · exact ⟨z,yes,fun _ _ h => h⟩
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
    exact ⟨a,ha,fun v hv eq e => yes (e ▸ hv)⟩
  have bd := sum_le_sum (s:=T.erase a) (fun v hv => high v (others v (mem_erase.mp hv).2 (mem_erase.mp hv).1))
  have er := card_erase_add_one ha
  have count : (T.erase a).card=l := by omega
  simp only [sum_const,count,smul_eq_mul] at bd
  have base := (G.minDegree_le_degree a).trans (degree_le_completeAt w a)
  have split := sum_erase_add T (fun v => (completeAt G w).degree v) ha
  omega
theorem order (bad : ¬ Traceable G)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) (two : 2 ≤ G.vertexConnectivity)
    (wide : 2*G.vertexConnectivity+5 ≤ G.secondSmallestDegree)
    (room : G.vertexConnectivity < Fintype.card V-1)
    (critical : 3*G.vertexConnectivity<2*(G.minDegree+1))
    (minimum : G.secondSmallestDegree+6≤2*G.minDegree) :
    (G.vertexConnectivity+1)*G.secondSmallestDegree+G.minDegree <
      Fintype.card V+(G.vertexConnectivity+1)*G.vertexConnectivity := by
  classical
  by_contra! short
  obtain ⟨w,conn⟩ := Graph189CriticalConnectivity.exists_completion (G:=G) room critical
  let K := completeAt G w
  have mk : G.minDegree ≤ K.minDegree := minDegree_le_completeAt w
  have twoK (v : V) : 2 ≤ K.degree v := by have := K.minDegree_le_degree v; omega
  obtain ⟨b,R,hR,_⟩ := cycle_of_degree (G:=K) w (d:=2) (by decide) twoK
  obtain ⟨a,C,hC,longest⟩ := exists_longest_cycle K ⟨b,R,hR⟩
  obtain ⟨core⟩ := Graph189ArbitraryHalfExterior.completion_core w C hC longest bad (by omega) (by omega) cap
  let l := G.vertexConnectivity+1
  have enough : l≤(G.secondSmallestDegree-3)/2 := by dsimp [l]; omega
  have linked := Graph189RotationLinked.of_minimum (G:=core.graph) core.root
    (by dsimp [l]; omega : 3 ≤ l) (fun x => enough.trans (core.degree x))
  obtain ⟨H,D,cy,comp,sep,sub,count,paths⟩ := OMA.BondyK.graph189_linked_witness
    (fun S h => Graph189CutSides.connected_after_smaller_deletion (G:=K) S (h.trans_le conn))
    C hC longest (Graph189LinkedExterior.map core.hom core.injective linked)
  apply Graph189LinkedDegreeSum.linked_contra_sum cy comp (by dsimp [l]; omega : 1 ≤ l) _ sep sub count paths
  intro T size
  have sum := sum_at_completion (G:=G) w T size
  apply le_trans _ sum
  simpa [l] using short
end Graph189WeightedCriticalOrder
end

section
open Finset SimpleGraph Graph189UniversalCycle
namespace Graph189FourFiveFloor
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem order (hc : G.Connected)
    (cap : MaxEvenBound G)
    (bad : ¬∃ a b,∃p : G.Walk a b,p.IsHamiltonian)
    (sector : (G.vertexConnectivity=4 ∧ 13 ≤ G.secondSmallestDegree) ∨
      (G.vertexConnectivity=5 ∧ 15 ≤ G.secondSmallestDegree)) :
    let n := Fintype.card V
    let k := G.secondSmallestDegree
    (G.vertexConnectivity=4 → 6*k ≤ n+20 ∧ (24 ≤ k → 6*k ≤ n+19)) ∧
      (G.vertexConnectivity=5 → 7*k ≤ n+31) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  let s := G.vertexConnectivity
  change (s=4 ∧ 13 ≤ k) ∨ (s=5 ∧ 15 ≤ k) at sector
  change (s=4 → 6*k ≤ n+20 ∧ (24 ≤ k → 6*k ≤ n+19)) ∧ (s=5 → 7*k ≤ n+31)
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using upper v
  have floor := Graph189RotationLinked.base_order bad point (l:=s) (by rcases sector with h|h <;> omega)
    le_rfl (by change 2*s+1 ≤ k; rcases sector with h|h <;> omega)
  change (s+1)*(k-s+2) ≤ n+1 at floor
  have room : G.vertexConnectivity < n-1 := by
    change s < n-1
    rcases sector with ⟨hs,hk⟩|⟨hs,hk⟩ <;> rw [hs] at floor ⊢ <;> omega
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have degree := Graph189CutSides.connectivity_le_degree (G:=G) z
  change s ≤ G.degree z at degree
  by_cases free : ∀T : Finset V,T.card=s → z∈T → (G.induce {v : V | v∉T}).Connected
  · have conn := completeAt_connectivity_add_one z room free
    have del : ¬∃a b,∃p : (G.induce {v : V | v≠z}).Walk a b,p.IsHamiltonian := by
      rintro ⟨a,b,p,hp⟩
      exact bad (Graph189RootedSplice.traceable_of_hamiltonian_minimum_deletion_unrestricted
        hc z least.symm (by rcases sector with h|h <;> omega)
        (by change 5 ≤ k; rcases sector with h|h <;> omega) point p hp)
    have bound := Graph189RotationLinked.minimum_order z least.symm bad del point (l:=s+1)
      (by rcases sector with h|h <;> omega) conn (by change 2*(s+1)+1 ≤ k; rcases sector with h|h <;> omega)
    change (s+2)*(k-(s+1)+2)-1 ≤ n at bound
    rcases sector with ⟨hs,hk⟩|⟨hs,hk⟩ <;> rw [hs] at bound ⊢ <;> omega
  push Not at free
  obtain ⟨S,size,inside,cut⟩ := free
  have remain : ∃v,v∉S := by
    by_contra! full
    rw [eq_univ_iff_forall.mpr full,card_univ] at size
    change n=s at size
    change s < n-1 at room
    omega
  obtain ⟨A,B,sides⟩ := Graph189CutSides.exists_cutSides_of_disconnected S remain cut
  have smaller (T : Finset V) (h : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_eq size)
  have near := sides.anchor_degree smaller upper inside
  change k+1 ≤ G.degree z+S.card at near
  have weighted := Graph189WeightedCriticalOrder.order bad point (by change 2 ≤ s; rcases sector with h|h <;> omega)
    (by change 2*s+5 ≤ k; rcases sector with h|h <;> omega) room
    (by change 3*s<2*(G.minDegree+1); rcases sector with h|h <;> omega)
    (by change k+6≤2*G.minDegree; rcases sector with h|h <;> omega)
  change (s+1)*k+G.minDegree < n+(s+1)*s at weighted
  by_cases low : G.degree z < k
  swap
  · rcases sector with ⟨hs,hk⟩|⟨hs,hk⟩ <;> rw [hs] at weighted ⊢ <;> omega
  obtain ⟨r,rs,_,debit⟩ := sides.strict_low_cut hc smaller upper inside low
  change n+k*(k-G.degree z)<2*k+(k+1)*r at debit
  have max := Nat.mul_le_mul_left (k+1) (rs.trans_eq size)
  have ident : k*(k-G.degree z)=(k-1)*(k-G.degree z)+(k-G.degree z) := by
    calc
      _ = (k-1+1)*(k-G.degree z) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = _ := by ring
  have prod (t : ℕ) (ht : t ≤ k-G.degree z) := Nat.mul_le_mul_left (k-1) ht
  rcases sector with ⟨hs,hk⟩|⟨hs,hk⟩ <;> rw [hs] at weighted max ⊢
  · have one : k-G.degree z≤1 := by by_contra! h; have := prod 2 (by omega); omega
    have zero (big : 24 ≤ k) : k-G.degree z=0 := by
      by_contra! nz
      have := prod 1 (by omega)
      omega
    exact ⟨fun _ => ⟨by omega,fun big => by have := zero big; omega⟩,by omega⟩
  · have two : k-G.degree z≤2 := by by_contra! h; have := prod 3 (by omega); omega
    omega
end Graph189FourFiveFloor
end

section
namespace Graph189SecondLayerBudget
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem layer_two_card (v : V) (T : Finset V) {k : ℕ}
    (two : ∀ t ∈ T, G.dist v t = 2) (cap : G.distEven v ≤ k+1) : T.card ≤ k := by
  classical
  let E := univ.filter (fun u => Even (G.dist v u))
  have self : v ∈ E := by simp [E]
  have sub : T ⊆ E.erase v := by
    intro t ht
    have h := two t ht
    have ne : t ≠ v := by rintro rfl; simp at h
    exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _, by rw [h]; decide⟩⟩
  change E.card ≤ k+1 at cap
  have := card_le_card sub
  rw [card_erase_of_mem self] at this
  omega
theorem column_limit (hc : G.Connected) (x b : V) (C : Finset V) {k : ℕ}
    (large : k ≤ G.degree x) (hb : G.dist x b=2) {i : V}
    (xi : G.Adj x i) (ib : G.Adj i b) (layer : ∀y∈C,G.dist x y=3)
    (cap : ∀a,G.distEven a ≤ k+1) :
    (C.filter (fun y => G.Adj b y)).card≤2*k-(G.degree x-k)-1 := by
  classical
  let A := G.neighborFinset x
  let P := A.filter (G.Adj b)
  let Q := A.filter (fun a => G.dist b a=2)
  by_cases active : (C.filter (fun y => G.Adj b y)).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp active]
    simp
  obtain ⟨y,hy⟩ := active
  obtain ⟨hy,by'⟩ := mem_filter.mp hy
  have boundP := layer_two_card y P (by
    intro a ha
    obtain ⟨aa,ba⟩ := mem_filter.mp ha
    have d := layer y hy
    have low := hc.dist_triangle (u:=x) (v:=a) (w:=y)
    have up := hc.dist_triangle (u:=a) (v:=b) (w:=y)
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp aa)] at low
    rw [dist_eq_one_iff_adj.mpr ba.symm,dist_eq_one_iff_adj.mpr by'] at up
    rw [dist_comm]; omega) (cap y)
  have root : x∉Q := by
    intro h
    exact G.irrefl ((G.mem_neighborFinset _ _).mp (mem_filter.mp h).1)
  have boundQ := layer_two_card b (insert x Q) (by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · rwa [dist_comm]
    exact (mem_filter.mp h).2) (cap b)
  rw [card_insert_of_notMem root] at boundQ
  have inc : A.filter (fun a => G.dist a b≤2)⊆P∪Q := by
    intro a ha
    obtain ⟨aa,le⟩ := mem_filter.mp ha
    have one := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp aa)
    have neq : G.dist a b≠0 := by
      intro zero
      have eq := hc.dist_eq_zero_iff.mp zero
      rw [eq] at one
      omega
    by_cases near : G.dist a b=1
    · exact mem_union_left _ (mem_filter.mpr ⟨aa,(dist_eq_one_iff_adj.mp near).symm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨aa,by rw [dist_comm]; omega⟩)
  have h := (card_le_card inc).trans (card_union_le P Q)
  have count := Graph189ColumnCancel.column hc x b i C large xi ib layer (cap i)
  change _+(G.degree x-k)≤(A.filter (fun a => G.dist a b≤2)).card at count
  omega
theorem bounds (hc : G.Connected) (x : V) (B C : Finset V) {k w : ℕ}
    (large : k ≤ G.degree x) (hB : ∀ b ∈ B, G.dist x b = 2)
    (pred : ∀ b ∈ B, ∃ i, G.Adj x i ∧ G.Adj i b)
    (hC : ∀ y ∈ C, G.dist x y = 3) (cap : ∀ a, G.distEven a ≤ k+1)
    (width : ∀ y ∈ C, w ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
      (B.filter (fun b => G.Adj b y)).card) : (w-k)*C.card ≤ k*k ∧
      (w-k)*C.card ≤ k*(2*k-(G.degree x-k)-1) := by
  classical
  let A := G.neighborFinset x
  have hb := layer_two_card x B hB (cap x)
  have row (y : V) (hy : y ∈ C) : w-k ≤ (B.filter (fun b => G.Adj b y)).card := by
    have h := layer_two_card y (A.filter (fun a => G.dist a y = 2)) (by
      intro a ha
      rw [dist_comm]
      exact (mem_filter.mp ha).2) (cap y)
    have := width y hy
    change w ≤ (A.filter _).card + _ at this
    omega
  have col (b : V) (bb : b ∈ B) : (C.filter (fun y => G.Adj b y)).card ≤ k := by
    obtain ⟨i,hxi,hib⟩ := pred b bb
    have h := Graph189ColumnCancel.column hc x b i C large hxi hib hC (cap i)
    have size := card_le_card (filter_subset (fun a => G.dist a b ≤ 2) (G.neighborFinset x))
    rw [G.card_neighborFinset_eq_degree] at size
    omega
  have rows := sum_le_sum row
  have cols := sum_le_sum col
  have transpose : (∑ y ∈ C, (B.filter (fun b => G.Adj b y)).card) =
      ∑ b ∈ B, (C.filter (fun y => G.Adj b y)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [transpose] at rows
  simp only [sum_const, smul_eq_mul] at rows cols
  rw [Nat.mul_comm (w-k)]
  refine ⟨(rows.trans cols).trans (Nat.mul_le_mul_right k hb),?_⟩
  have more (b : V) (bb : b∈B) : (C.filter (fun y => G.Adj b y)).card≤2*k-(G.degree x-k)-1 := by
    obtain ⟨i,xi,ib⟩ := pred b bb
    exact column_limit hc x b C large (hB b bb) xi ib hC cap
  have cols' := sum_le_sum more
  simp only [sum_const,smul_eq_mul] at cols'
  exact (rows.trans cols').trans (Nat.mul_le_mul_right _ hb)
end Graph189SecondLayerBudget
end

section
open Finset
namespace Graph189MatchingGroups
theorem exists_maximal_pairs {B A : Type*} [DecidableEq B] [DecidableEq A]
    (left : Finset B) (right : Finset A) (linked : B → A → Prop) :
    ∃ M : Finset (B × A),
      (∀ p ∈ M, p.1 ∈ left ∧ p.2 ∈ right ∧ linked p.1 p.2) ∧
      Set.InjOn Prod.fst (M : Set (B × A)) ∧
      Set.InjOn Prod.snd (M : Set (B × A)) ∧
      ∀ b ∈ left, ∀ a ∈ right, linked b a →
        (∃ p ∈ M, p.1 = b) ∨ (∃ p ∈ M, p.2 = a) := by
  classical
  let edges := (left ×ˢ right).filter (fun p => linked p.1 p.2)
  let candidates := edges.powerset.filter (fun (M : Finset (B × A)) =>
    Set.InjOn Prod.fst (M : Set (B × A)) ∧ Set.InjOn Prod.snd (M : Set (B × A)))
  have hzero : (∅ : Finset (B × A)) ∈ candidates := by simp [candidates, Set.InjOn]
  obtain ⟨M,hM,hmax⟩ := exists_max_image candidates Finset.card ⟨∅,hzero⟩
  obtain ⟨hsub, hinjB, hinjA⟩ := mem_filter.mp hM
  have he : M ⊆ edges := mem_powerset.mp hsub
  refine ⟨M, ?_, hinjB, hinjA, ?_⟩
  · intro p hp
    obtain ⟨hprod, hlink⟩ := mem_filter.mp (he hp)
    exact ⟨(mem_product.mp hprod).1, (mem_product.mp hprod).2, hlink⟩
  · intro b hb a ha hlink
    by_cases hmissB : ∃ p ∈ M, p.1 = b
    · exact Or.inl hmissB
    by_cases hmissA : ∃ p ∈ M, p.2 = a
    · exact Or.inr hmissA
    exfalso
    let p : B × A := (b,a)
    have hp : p ∈ edges := mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hlink⟩
    have hnot : p ∉ M := fun hm => hmissB ⟨p,hm,rfl⟩
    have hIns : insert p M ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp he), ?_, ?_⟩
      · intro q hq r hr heq
        change q ∈ insert p M at hq
        change r ∈ insert p M at hr
        rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
        · rfl
        · exact (hmissB ⟨r,hr,heq.symm⟩).elim
        · exact (hmissB ⟨q,hq,heq⟩).elim
        · exact hinjB hq hr heq
      · intro q hq r hr heq
        change q ∈ insert p M at hq
        change r ∈ insert p M at hr
        rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
        · rfl
        · exact (hmissA ⟨r,hr,heq.symm⟩).elim
        · exact (hmissA ⟨q,hq,heq⟩).elim
        · exact hinjA hq hr heq
    have h := hmax (insert p M) hIns
    rw [card_insert_of_notMem hnot] at h
    omega
theorem exists_matching_groups {B A T : Type*}
    [DecidableEq B] [DecidableEq A] [DecidableEq T] [Nonempty (B × A)] [Nonempty T]
    (left : Finset B) (targets : Finset T) (column : T → A) (linked : B → A → Prop)
    (accessible : ∀ x ∈ targets, ∃ b ∈ left, linked b (column x)) :
    ∃ (M : Finset (B × A)) (group : T → B × A) (rep : B × A → T),
      (∀ p ∈ M, p.1 ∈ left ∧ p.2 ∈ targets.image column ∧ linked p.1 p.2) ∧
      Set.InjOn Prod.fst (M : Set (B × A)) ∧
      Set.InjOn Prod.snd (M : Set (B × A)) ∧
      (∀ x ∈ targets, group x ∈ M ∧ linked (group x).1 (column x)) ∧
      ∀ p ∈ M, rep p ∈ targets ∧ column (rep p) = p.2 ∧ group (rep p) = p := by
  classical
  obtain ⟨M, hM, hfst, hsnd, hmax⟩ := exists_maximal_pairs left (targets.image column) linked
  have eligible (x : T) (hx : x ∈ targets) : ∃ p ∈ M,
      linked p.1 (column x) ∧ (∀ q ∈ M, q.2 = column x → p = q) := by
    by_cases hcol : ∃ q ∈ M, q.2 = column x
    · obtain ⟨q,hq,heq⟩ := hcol
      refine ⟨q,hq,heq ▸ (hM q hq).2.2,?_⟩
      intro p hp hep
      exact hsnd hq hp (heq.trans hep.symm)
    · obtain ⟨b,hb,hlink⟩ := accessible x hx
      rcases hmax b hb (column x) (mem_image_of_mem column hx) hlink with h | h
      · obtain ⟨p,hp,heq⟩ := h
        exact ⟨p,hp,heq.symm ▸ hlink,fun q hq hqeq => (hcol ⟨q,hq,hqeq⟩).elim⟩
      · exact (hcol h).elim
  let group (x : T) : B × A := if hx : x ∈ targets then (eligible x hx).choose else Classical.arbitrary _
  have hg (x : T) (hx : x ∈ targets) : group x ∈ M ∧ linked (group x).1 (column x) ∧
      ∀ q ∈ M, q.2 = column x → group x = q := by simpa only [group,dif_pos hx] using (eligible x hx).choose_spec
  have hre (p : B × A) (hp : p ∈ M) : ∃ x ∈ targets, column x = p.2 :=
    mem_image.mp (hM p hp).2.1
  let rep (p : B × A) : T := if hp : p ∈ M then (hre p hp).choose else Classical.arbitrary _
  refine ⟨M,group,rep,hM,hfst,hsnd,fun x hx => ⟨(hg x hx).1,(hg x hx).2.1⟩,?_⟩
  intro p hp
  have ht : rep p ∈ targets ∧ column (rep p) = p.2 := by
    simpa only [rep,dif_pos hp] using (hre p hp).choose_spec
  exact ⟨ht.1,ht.2,(hg (rep p) ht.1).2.2 p hp ht.2.symm⟩
end Graph189MatchingGroups
end

section
open Finset
open scoped BigOperators
namespace Graph189MatchedCharging
theorem card_targets_le {I V : Type*} [DecidableEq I] [DecidableEq V]
    (M : Finset I) (targets : Finset V) (group : V → I)
    (quota fixed : I → Finset V) (witness : I → I → V) (credit : I → ℕ) {k : ℕ}
    (cover : ∀ x ∈ targets, group x ∈ M)
    (cap : ∀ p ∈ M, (quota p).card ≤ k + 1)
    (fixed_card : ∀ p ∈ M, (fixed p).card + credit p = 3)
    (hfixed : ∀ p ∈ M, fixed p ⊆ quota p)
    (hrow : ∀ p ∈ M, ∀ x ∈ targets, group x = p → x ∈ quota p ∧ x ∉ fixed p)
    (hwit : ∀ p ∈ M, ∀ q ∈ M, q ≠ p →
      witness p q ∈ quota p ∧ witness p q ∉ fixed p ∧
      (witness p q ∈ targets → group (witness p q) ≠ p))
    (hinj : ∀ p ∈ M, Set.InjOn (witness p) (↑(M.erase p) : Set I)) :
    targets.card + M.card * (M.card + 1) ≤ M.card * k + ∑ p ∈ M, credit p := by
  classical
  let row := fun p => targets.filter (fun x => group x = p)
  let extras := fun p => (M.erase p).image (witness p)
  have row_bound (p : I) (hp : p ∈ M) : (row p).card + (M.card+1) ≤ k + credit p := by
    have d0 : Disjoint (row p) (fixed p) := by
      rw [Finset.disjoint_left]
      intro x hx hf
      obtain ⟨ht,hg⟩ := mem_filter.mp hx
      exact (hrow p hp x ht hg).2 hf
    have d1 : Disjoint (row p ∪ fixed p) (extras p) := by
      rw [Finset.disjoint_left]
      intro x hx he
      obtain ⟨q,hq,rfl⟩ := mem_image.mp he
      obtain ⟨hne,hqm⟩ := mem_erase.mp hq
      have hqval := hwit p hp q hqm hne
      rcases mem_union.mp hx with hr | hf
      · obtain ⟨ht,hg⟩ := mem_filter.mp hr
        exact hqval.2.2 ht hg
      · exact hqval.2.1 hf
    have sub : (row p ∪ fixed p) ∪ extras p ⊆ quota p := by
      intro x hx
      rcases mem_union.mp hx with hf | he
      · rcases mem_union.mp hf with hr | hf
        · obtain ⟨ht,hg⟩ := mem_filter.mp hr
          exact (hrow p hp x ht hg).1
        · exact hfixed p hp hf
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hqm⟩ := mem_erase.mp hq
        exact (hwit p hp q hqm hne).1
    have h := (card_le_card sub).trans (cap p hp)
    rw [card_union_of_disjoint d1,card_union_of_disjoint d0] at h
    have he : (extras p).card + 1 = M.card := by
      change ((M.erase p).image (witness p)).card + 1 = M.card
      rw [card_image_of_injOn (hinj p hp),card_erase_add_one hp]
    have hf := fixed_card p hp
    omega
  have hsum := Finset.sum_le_sum (s:=M) fun p hp => row_bound p hp
  have hfib : ∑ p ∈ M, (row p).card = targets.card := by
    have hf := Finset.sum_card_fiberwise_eq_card_filter targets M group
    have hfilter : targets.filter (fun x => group x ∈ M) = targets := filter_eq_self.mpr cover
    simpa only [hfilter] using hf
  calc
    targets.card + M.card * (M.card + 1) = ∑ p ∈ M, ((row p).card + (M.card + 1)) := by
      rw [Finset.sum_add_distrib,hfib,Finset.sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ p ∈ M, (k + credit p) := hsum
    _ = M.card * k + ∑ p ∈ M, credit p := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
theorem union_add_credits_le {V : Type*} [DecidableEq V]
    (E0 E1 E2 Q D1 D2 : Finset V)
    (hq : Q ⊆ E1 ∩ E2) (h1 : D1 ⊆ E0 ∩ E1) (h2 : D2 ⊆ E0 ∩ E2)
    (hd : Disjoint Q (D1 ∩ D2)) :
    ((E1 ∪ E2) ∪ E0).card + Q.card + D1.card + D2.card ≤ E0.card + E1.card + E2.card := by
  classical
  have hBoth : Q ∪ (D1 ∩ D2) ⊆ E1 ∩ E2 := by
    intro v hv
    rcases mem_union.mp hv with hqv | hDv
    · exact hq hqv
    · obtain ⟨hDv1,hDv2⟩ := mem_inter.mp hDv
      exact mem_inter.mpr ⟨(mem_inter.mp (h1 hDv1)).2,(mem_inter.mp (h2 hDv2)).2⟩
  have hEither : D1 ∪ D2 ⊆ (E1 ∪ E2) ∩ E0 := by
    intro v hv
    rcases mem_union.mp hv with hd1 | hd2
    · obtain ⟨hh0,hh1⟩ := mem_inter.mp (h1 hd1)
      exact mem_inter.mpr ⟨mem_union_left _ hh1,hh0⟩
    · obtain ⟨hh0,hh2⟩ := mem_inter.mp (h2 hd2)
      exact mem_inter.mpr ⟨mem_union_right _ hh2,hh0⟩
  have hB := Finset.card_le_card hBoth
  rw [card_union_of_disjoint hd] at hB
  have hE := Finset.card_le_card hEither
  have h01 := card_union_add_card_inter E1 E2
  have h02 := card_union_add_card_inter (E1 ∪ E2) E0
  have hD := card_union_add_card_inter D1 D2
  omega
end Graph189MatchedCharging
end

section
open Finset SimpleGraph
open scoped BigOperators
namespace Graph189MatchedRows
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def evenSet (v : V) : Finset V := Finset.univ.filter (fun w => Even (G.dist v w))
def credit (y z : V) (p : V × V) : ℕ :=
  (if G.Adj p.1 y then 1 else 0) + (if G.Adj p.1 z then 1 else 0)
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem nonadj_of_layers {x u v : V} (hu : G.dist x u = 1) (hv : G.dist x v = 3) :
    ¬G.Adj u v := by
  intro h
  have hh := h.diff_dist_adj (u:=x)
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem evenSet_of_two_edges (hc : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬G.Adj a c) : c ∈ evenSet G a := by
  have h := hc.dist_triangle (u:=a) (v:=b) (w:=c)
  rw [dist_eq_one_iff_adj.mpr hab,dist_eq_one_iff_adj.mpr hbc] at h
  have hne : G.dist a c ≠ 1 := fun hh => hac (dist_eq_one_iff_adj.mp hh)
  exact Finset.mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
theorem matched_rows_le (hc : G.Connected) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : y ≠ z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (targets : Finset V) (column : V → V) (M : Finset (V × V))
    (group : V → V × V) (rep : V × V → V)
    (htarget : ∀ v ∈ targets, G.dist x v = 3 ∧ G.Adj (column v) v)
    (hM : ∀ p ∈ M, G.dist x p.1 = 1 ∧ G.dist x p.2 = 2 ∧ G.Adj p.1 p.2 ∧
      ¬G.Adj y p.2 ∧ ¬G.Adj z p.2)
    (hfst : Set.InjOn Prod.fst (M : Set (V × V)))
    (hsnd : Set.InjOn Prod.snd (M : Set (V × V)))
    (hgroup : ∀ v ∈ targets, group v ∈ M ∧ G.Adj (group v).1 (column v))
    (hrep : ∀ p ∈ M, rep p ∈ targets ∧ column (rep p) = p.2 ∧ group (rep p) = p) :
    targets.card + M.card * (M.card + 1) ≤ M.card * k + ∑ p ∈ M, credit G y z p := by
  classical
  let fixed (p : V × V) := insert p.1 (({y,z} : Finset V).filter fun v => ¬G.Adj p.1 v)
  let witness (p q : V × V) := if G.Adj p.1 q.2 then rep q
    else if G.Adj p.1 q.1 then q.2 else q.1
  have ep (p : V × V) (hp : p ∈ M) : p.1 ≠ y ∧ p.1 ≠ z := by
    have hh := hM p hp
    exact ⟨fun he => hh.2.2.2.1 (he ▸ hh.2.2.1),fun he => hh.2.2.2.2 (he ▸ hh.2.2.1)⟩
  have dy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hxz
  have fixed_layer (p : V × V) (hp : p ∈ M) (a : V) (ha : a ∈ fixed p) : G.dist x a = 1 := by
    rcases mem_insert.mp ha with h | h
    · rw [h]; exact (hM p hp).1
    · have hv := (mem_filter.mp h).1
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact dy
      · exact dz
  have rep_layer (p : V × V) (hp : p ∈ M) : G.dist x (rep p) = 3 :=
    (htarget _ (hrep p hp).1).1
  refine Graph189MatchedCharging.card_targets_le M targets group
    (fun p => evenSet G p.1) fixed witness (credit G y z)
    (fun v hv => (hgroup v hv).1) (fun p _ => cap p.1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hey,hez⟩ := ep p hp
    have h₁ : p.1 ∉ ({y,z} : Finset V) := by simp [hey,hez]
    change (insert p.1 (({y,z} : Finset V).filter fun v => ¬G.Adj p.1 v)).card + _ = 3
    rw [card_insert_of_notMem (fun h => h₁ ((mem_filter.mp h).1))]
    by_cases hy : G.Adj p.1 y <;> by_cases hz : G.Adj p.1 z <;>
      simp [Finset.filter_insert,Finset.filter_singleton, credit, *]
  · intro p hp a ha
    rcases mem_insert.mp ha with rfl | hh
    · simp [evenSet]
    · obtain ⟨hset,hnadj⟩ := mem_filter.mp hh
      simp only [mem_insert,mem_singleton] at hset
      have hpx : G.Adj p.1 x := (dist_eq_one_iff_adj.mp (hM p hp).1).symm
      rcases hset with rfl | rfl
      · exact evenSet_of_two_edges G hc hpx hxy hnadj
      · exact evenSet_of_two_edges G hc hpx hxz hnadj
  · intro p hp v hv hgp
    obtain ⟨hvd,hav⟩ := htarget v hv
    have hpa := (hgroup v hv).2
    rw [hgp] at hpa
    exact ⟨evenSet_of_two_edges G hc hpa hav (nonadj_of_layers G (hM p hp).1 hvd),
      fun hf => by have hh := fixed_layer p hp v hf; omega⟩
  · intro p hp q hq hne
    by_cases hpa : G.Adj p.1 q.2
    · have hav : G.Adj q.2 (rep q) := by
        simpa [(hrep q hq).2.1] using (htarget _ (hrep q hq).1).2
      simp only [witness,if_pos hpa]
      exact ⟨evenSet_of_two_edges G hc hpa hav (nonadj_of_layers G (hM p hp).1 (rep_layer q hq)),
        fun hf => by have hh := fixed_layer p hp _ hf; have hd := rep_layer q hq; omega,
        fun _ => by simpa [(hrep q hq).2.2] using hne⟩
    by_cases hpb : G.Adj p.1 q.1
    · simp only [witness,if_neg hpa,if_pos hpb]
      exact ⟨evenSet_of_two_edges G hc hpb (hM q hq).2.2.1 hpa,
        fun hf => by have hh := fixed_layer p hp _ hf; have hd := (hM q hq).2.1; omega,
        fun ht => by have hd₁ := (hM q hq).2.1; have hd₂ := (htarget _ ht).1; omega⟩
    · simp only [witness,if_neg hpa,if_neg hpb]
      have hpx : G.Adj p.1 x := (dist_eq_one_iff_adj.mp (hM p hp).1).symm
      have hxq : G.Adj x q.1 := dist_eq_one_iff_adj.mp (hM q hq).1
      refine ⟨evenSet_of_two_edges G hc hpx hxq hpb,?_,?_⟩
      · intro hf
        rcases mem_insert.mp hf with he | he
        · exact hne (hfst hq hp he)
        · have hset := (mem_filter.mp he).1
          simp [(ep q hq).1,(ep q hq).2] at hset
      · intro ht
        have hd₁ := (hM q hq).1
        have hd₂ := (htarget _ ht).1
        omega
  · intro p _ q hq r hr heq
    change q ∈ M.erase p at hq
    change r ∈ M.erase p at hr
    have hqm := (mem_erase.mp hq).2
    have hrm := (mem_erase.mp hr).2
    have auxiliary (q : V × V) (hq : q ∈ M) :
        (witness p q = rep q ∧ G.dist x (witness p q) = 3) ∨
        (witness p q = q.2 ∧ G.dist x (witness p q) = 2) ∨
        (witness p q = q.1 ∧ G.dist x (witness p q) = 1) := by
      by_cases hpa : G.Adj p.1 q.2
      · exact Or.inl (by simp [witness,hpa,rep_layer q hq])
      by_cases hpb : G.Adj p.1 q.1
      · exact Or.inr (Or.inl (by simp [witness,hpa,hpb,(hM q hq).2.1]))
      · exact Or.inr (Or.inr (by simp [witness,hpa,hpb,(hM q hq).1]))
    rcases auxiliary q hqm with ⟨hqv,hqd⟩ | ⟨hqv,hqd⟩ | ⟨hqv,hqd⟩ <;>
      rcases auxiliary r hrm with ⟨hrv,hrd⟩ | ⟨hrv,hrd⟩ | ⟨hrv,hrd⟩ <;>
      try (rw [heq,hrd] at hqd; omega)
    all_goals have heq' := hqv.symm.trans (heq.trans hrv)
    · exact (hrep q hqm).2.2.symm.trans ((congrArg group heq').trans (hrep r hrm).2.2)
    · exact hsnd hqm hrm heq'
    · exact hfst hqm hrm heq'
end Graph189MatchedRows
end

section
open Finset SimpleGraph
open scoped BigOperators
namespace Graph189MatchedWedge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
theorem wedge_order_matched (hc : G.Connected) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : y ≠ z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (far : ∀ a b : V,
      (5 ≤ G.dist x a ∧ 5 ≤ G.dist y a ∧ 5 ≤ G.dist z a) →
      (5 ≤ G.dist x b ∧ 5 ≤ G.dist y b ∧ 5 ≤ G.dist z b) → a = b) :
    ∃ t ε : ℕ, ε ≤ 1 ∧
      t + ε + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card ≤
        G.degree x + G.distEven x ∧
      Fintype.card V + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card +
        t*(t+1) ≤ 3*k+2 + G.degree y + G.degree z + t*k + ε := by
  classical
  let _ : Nonempty V := ⟨x⟩
  let E := Graph189MatchedRows.evenSet G
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let Z := G.neighborFinset z
  let S := Y ∪ Z
  let U := X ∪ S
  let Q := X \ S
  let C := Y ∩ Z
  let I := C ∩ X
  let A := E x \ S
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ G.dist y w = G.dist x w ∧
    G.dist z w = G.dist x w ∧ ¬Even (G.dist x w))
  let targets := T.filter (fun w => G.dist x w = 3)
  let rem := T \ targets
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have memN (v w : V) : w ∈ G.neighborFinset v ↔ G.Adj v w := G.mem_neighborFinset v w
  have near_even (a v w : V) (ha : G.Adj a v) (hw : G.Adj v w) (hn : ¬G.Adj a w) : w ∈ E a :=
    Graph189MatchedRows.evenSet_of_two_edges G hc ha hw hn
  have scset : S \ X ⊆ E x := by
    intro v hv
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
    have hna : ¬G.Adj x v := fun hh => hn ((memN _ _).mpr hh)
    rcases mem_union.mp hs with hy|hz
    · exact near_even x y v hxy ((memN _ _).mp hy) hna
    · exact near_even x z v hxz ((memN _ _).mp hz) hna
  have ac : A.card + U.card ≤ G.distEven x + G.degree x := by
    have dj : Disjoint A (S \ X) := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    have sub : A ∪ (S \ X) ⊆ E x := by
      intro v hv
      exact (mem_union.mp hv).elim (fun ha => (mem_sdiff.mp ha).1) (fun hb => scset hb)
    have h := card_le_card sub
    rw [card_union_of_disjoint dj] at h
    have hc1 := Finset.card_sdiff_add_card_inter S X
    have hc2 := Finset.card_union_add_card_inter X S
    rw [Finset.inter_comm S X] at hc1
    have hd : X.card = G.degree x := G.card_neighborFinset_eq_degree x
    change _ ≤ G.distEven x at h
    change _ + (X ∪ S).card ≤ _
    omega
  have qc : Q.card + G.degree y + G.degree z = U.card + C.card := by
    have h1 := Finset.card_sdiff_add_card_inter X S
    have h2 := Finset.card_union_add_card_inter X S
    have h3 := Finset.card_union_add_card_inter Y Z
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    have hz : Z.card = G.degree z := G.card_neighborFinset_eq_degree z
    change S.card+C.card=Y.card+Z.card at h3
    change (X \ S).card+_+_=(X ∪ S).card+C.card
    omega
  have ics : I.card + 1 ≤ C.card := by
    have notI : x ∉ I := fun h => (G.loopless.irrefl x) ((memN _ _).mp (mem_inter.mp h).2)
    have sub : insert x I ⊆ C := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hh
      · exact mem_inter.mpr ⟨(memN _ _).mpr hxy.symm,(memN _ _).mpr hxz.symm⟩
      · exact (mem_inter.mp hh).1
    have hh := card_le_card sub
    rwa [card_insert_of_notMem notI] at hh
  have qs : Q ⊆ E y ∩ E z := by
    intro w hw
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hw
    exact mem_inter.mpr ⟨near_even y x w hxy.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_left _ ((memN _ _).mpr h))),
      near_even z x w hxz.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_right _ ((memN _ _).mpr h)))⟩
  have all : univ ⊆ (((E y ∪ E z) ∪ E x) ∪ I) ∪ T := by
    intro v _
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ ((show v ∈ E y from mem_filter.mpr ⟨mem_univ _,ey⟩)))))
    by_cases ez : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ((show v ∈ E z from mem_filter.mpr ⟨mem_univ _,ez⟩)))))
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((show v ∈ E x from mem_filter.mpr ⟨mem_univ _,ex⟩))))
    have y1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have y2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    have z1 := hc.dist_triangle (u:=x) (v:=z) (w:=v)
    have z2 := hc.dist_triangle (u:=z) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at y1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at y2
    rw [dist_eq_one_iff_adj.mpr hxz] at z1
    rw [dist_eq_one_iff_adj.mpr hxz.symm] at z2
    have ox := ex
    rw [Nat.even_iff] at ox ey ez
    by_cases hl : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,by omega,by omega,ex⟩)
    · have nx (a : V) (h : G.dist a v = 1) := (memN a v).mpr (dist_eq_one_iff_adj.mp h)
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨nx y (by omega),nx z (by omega)⟩,nx x (by omega)⟩))
  have hrem_props (a : V) (ha : a ∈ rem) : 5 ≤ G.dist x a ∧ 5 ≤ G.dist y a ∧ 5 ≤ G.dist z a := by
    obtain ⟨hT,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hthree,hey,hez,hodd⟩ := (mem_filter.mp hT).2
    have hneq : G.dist x a ≠ 3 := fun h => hn (mem_filter.mpr ⟨hT,h⟩)
    rw [Nat.even_iff] at hodd
    omega
  have hrem : rem.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    far a b (hrem_props a ha) (hrem_props b hb)
  have has_column (v : V) (hv : v ∈ targets) : ∃ a, G.dist x a = 2 ∧ G.Adj a v :=
    predecessor (G := G) ((mem_filter.mp hv).2 : G.dist x v = 2+1)
  let column (v : V) := if hv : v ∈ targets then (has_column v hv).choose else x
  have column_props (v : V) (hv : v ∈ targets) : G.dist x (column v) = 2 ∧ G.Adj (column v) v := by
    simpa only [column,dif_pos hv] using (has_column v hv).choose_spec
  have avoid (a v : V) (hv : v ∈ T) (hav : G.Adj a v) : ¬G.Adj y a ∧ ¬G.Adj z a := by
    obtain ⟨hthree,hey,hez,_⟩ := (mem_filter.mp hv).2
    constructor
    · intro hya
      have h := hc.dist_triangle (u:=y) (v:=a) (w:=v)
      rw [dist_eq_one_iff_adj.mpr hya,dist_eq_one_iff_adj.mpr hav] at h
      omega
    · intro hza
      have h := hc.dist_triangle (u:=z) (v:=a) (w:=v)
      rw [dist_eq_one_iff_adj.mpr hza,dist_eq_one_iff_adj.mpr hav] at h
      omega
  have accessible (v : V) (hv : v ∈ targets) : ∃ b ∈ X, G.Adj b (column v) := by
    obtain ⟨b,hb,hba⟩ := predecessor (G:=G) ((column_props v hv).1 : G.dist x (column v) = 1+1)
    exact ⟨b,(memN x b).mpr (dist_eq_one_iff_adj.mp hb),hba⟩
  obtain ⟨M,group,rep,hm,hfst,hsnd,hgroup,hrep⟩ :=
    Graph189MatchingGroups.exists_matching_groups X targets column G.Adj accessible
  have match_props (p : V × V) (hp : p ∈ M) : G.dist x p.1 = 1 ∧ G.dist x p.2 = 2 ∧
      G.Adj p.1 p.2 ∧ ¬G.Adj y p.2 ∧ ¬G.Adj z p.2 := by
    obtain ⟨hb,ha,hba⟩ := hm p hp
    obtain ⟨v,hv,he⟩ : ∃ v ∈ targets, column v = p.2 := mem_image.mp ha
    have hc' := column_props v hv
    have havoid := avoid _ _ (mem_filter.mp hv).1 hc'.2
    rw [he] at hc' havoid
    exact ⟨dist_eq_one_iff_adj.mpr ((memN _ _).mp hb),hc'.1,hba,havoid⟩
  have row_bound := Graph189MatchedRows.matched_rows_le G hc hxy hxz hyz cap targets column M group rep
    (fun v hv => ⟨(mem_filter.mp hv).2,(column_props v hv).2⟩) match_props hfst hsnd hgroup hrep
  let M1 := M.filter (fun p => G.Adj p.1 y)
  let M2 := M.filter (fun p => G.Adj p.1 z)
  let D1 := M1.image Prod.snd
  let D2 := M2.image Prod.snd
  have col_in_A (p : V × V) (hp : p ∈ M) : p.2 ∈ A := by
    obtain ⟨_,hda,_,hny,hnz⟩ := match_props p hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hda]⟩,
      fun hs => (mem_union.mp hs).elim (fun hh => hny ((memN _ _).mp hh)) (fun hh => hnz ((memN _ _).mp hh))⟩
  have D1sub : D1 ⊆ E x ∩ E y := by
    intro v hv
    obtain ⟨p,hm1,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hby⟩ := mem_filter.mp hm1
    have hp' := match_props p hp
    exact mem_inter.mpr ⟨(mem_sdiff.mp (col_in_A p hp)).1,near_even _ _ _ hby.symm hp'.2.2.1 hp'.2.2.2.1⟩
  have D2sub : D2 ⊆ E x ∩ E z := by
    intro v hv
    obtain ⟨p,hm2,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hbz⟩ := mem_filter.mp hm2
    have hp' := match_props p hp
    exact mem_inter.mpr ⟨(mem_sdiff.mp (col_in_A p hp)).1,near_even _ _ _ hbz.symm hp'.2.2.1 hp'.2.2.2.2⟩
  have QD : Disjoint Q (D1 ∩ D2) := by
    rw [Finset.disjoint_left]
    intro v hq hD
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_inter.mp hD).1
    have hl : G.dist x v = 1 := dist_eq_one_iff_adj.mpr ((memN _ _).mp (mem_sdiff.mp hq).1)
    have hl' := (match_props p (mem_filter.mp hp).1).2.1
    rw [he] at hl'
    omega
  have hcredits : ∑ p ∈ M, Graph189MatchedRows.credit G y z p = D1.card + D2.card := by
    have inj1 : Set.InjOn Prod.snd (M1 : Set (V × V)) := by
      intro a ha b hb he
      exact hsnd (mem_filter.mp (show a ∈ M1 from ha)).1 (mem_filter.mp (show b ∈ M1 from hb)).1 he
    have inj2 : Set.InjOn Prod.snd (M2 : Set (V × V)) := by
      intro a ha b hb he
      exact hsnd (mem_filter.mp (show a ∈ M2 from ha)).1 (mem_filter.mp (show b ∈ M2 from hb)).1 he
    change _ = (M1.image Prod.snd).card + (M2.image Prod.snd).card
    rw [card_image_of_injOn inj1,card_image_of_injOn inj2]
    simp only [M1,M2,Graph189MatchedRows.credit,Finset.card_filter,Finset.sum_add_distrib]
  have dupl := Graph189MatchedCharging.union_add_credits_le (E x) (E y) (E z) Q D1 D2 qs D1sub D2sub QD
  let cols := M.image Prod.snd
  have cols_size : cols.card = M.card := card_image_of_injOn hsnd
  have cols_sub : cols ⊆ A := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact col_in_A p hp
  have capacity : M.card + rem.card ≤ A.card := by
    by_cases hR : rem.Nonempty
    · obtain ⟨v,hv⟩ := hR
      have hT := (mem_sdiff.mp hv).1
      have hvd := (hrem_props v hv).1
      obtain ⟨a,ha,hav⟩ := predecessor (G:=G) (x:=x) (z:=v) (j:=G.dist x v-1) (by omega)
      have hd := (mem_filter.mp hT).2.2.2.2
      have hea : Even (G.dist x a) := by rw [Nat.even_iff] at hd ⊢; omega
      obtain ⟨hny,hnz⟩ := avoid a v hT hav
      have hA : a ∈ A := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hea⟩,
        fun hs => (mem_union.mp hs).elim (fun hh => hny ((memN _ _).mp hh)) (fun hh => hnz ((memN _ _).mp hh))⟩
      have hnot : a ∉ cols := by
        intro hh
        obtain ⟨p,hp,he⟩ := mem_image.mp hh
        have hcol := (match_props p hp).2.1
        rw [he] at hcol
        omega
      have h := card_le_card (insert_subset hA cols_sub)
      rw [card_insert_of_notMem hnot,cols_size] at h
      omega
    · have h := card_le_card cols_sub
      rw [cols_size] at h
      rw [not_nonempty_iff_eq_empty.mp hR]
      simpa using h
  refine ⟨M.card,rem.card,hrem,?_,?_⟩
  · change M.card + rem.card + U.card ≤ G.degree x + G.distEven x
    omega
  have count := card_le_card all
  rw [card_univ] at count
  have hI := Finset.card_union_le ((E y ∪ E z) ∪ E x) I
  have hT := Finset.card_union_le (((E y ∪ E z) ∪ E x) ∪ I) T
  have hsplit : rem.card + targets.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [hcredits] at row_bound
  have hcx := ecap x
  have hcy := ecap y
  have hcz := ecap z
  change Fintype.card V + U.card + M.card*(M.card+1) ≤ _
  omega
end Graph189MatchedWedge
end

section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MatchedWedge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
theorem wedge_order_graph189 (hc : G.Connected) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : y ≠ z)
    (cap : EvenBound G) :
    let k := G.secondSmallestDegree
    ∃ t ε : ℕ, ε ≤ 1 ∧
      t + ε + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card ≤
        G.degree x + G.distEven x ∧
      Fintype.card V + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card +
        t*(t+1) ≤ 3*k+2 + G.degree y + G.degree z + t*k + ε := by
  dsimp only
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa only [Nat.add_comm 1] using cap v
  refine wedge_order_matched hc hxy hxz hyz cap' ?_
  have hdiam := diameter_le_five hc cap
  have hle (a b : V) : G.dist a b ≤ 5 :=
    (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)).trans hdiam
  have low (a : V) (hdx : 5 ≤ G.dist x a) (hdy : 5 ≤ G.dist y a) :
      G.degree a < G.secondSmallestDegree := by
    have hx5 := le_antisymm (hle x a) hdx
    have hy5 := le_antisymm (hle y a) hdy
    rcases degree_pair (G:=G) x y hxy.ne with hh | hh
    · exact (five_endpoints hc cap' x a hx5).resolve_left (not_lt_of_ge hh)
    · exact (five_endpoints hc cap' y a hy5).resolve_left (not_lt_of_ge hh)
  intro a b ha hb
  by_contra hne
  rcases degree_pair (G:=G) a b hne with h | h
  · exact (not_lt_of_ge h) (low a ha.1 ha.2.1)
  · exact (not_lt_of_ge h) (low b hb.1 hb.2.1)
end Graph189MatchedWedge
end

section
namespace Graph189MatchedPack
def score (k t : ℕ) : ℤ := (t : ℤ) * ((k : ℤ) - t - 1)
def packed (k capacity : ℕ) : ℤ :=
  score k (capacity / 2) + score k (capacity - capacity / 2)
theorem le_packed {k K t₁ t₂ ε₁ ε₂ : ℕ} (hK : K + 3 ≤ k)
    (hsize : t₁ + t₂ + ε₁ + ε₂ ≤ K) :
    score k t₁ + score k t₂ + ε₁ + ε₂ ≤ packed k K := by
  let a := K / 2
  let b := K - a
  change score k t₁ + score k t₂ + ε₁ + ε₂ ≤ score k a + score k b
  have hab : a + b = K := by dsimp [a,b]; omega
  have hab' : a = b ∨ b = a + 1 := by dsimp [a,b]; omega
  have habI : (a : ℤ) + b = (K : ℤ) := by exact_mod_cast hab
  have hsq : ((a : ℤ) - b)^2 ≤ 1 := by
    rcases hab' with h | h
    · have ha : (a : ℤ) = (b : ℤ) := by exact_mod_cast h
      rw [ha,sub_self]
      norm_num
    · have hd : (a : ℤ) - b = -1 := by omega
      rw [hd]
      norm_num
  have hid : 2 * (score k a + score k b - score k t₁ - score k t₂) =
      ((K : ℤ) - (t₁ + t₂ : ℤ)) * (2 * ((k : ℤ) - 1) - K - (t₁ + t₂ : ℤ)) +
      ((t₁ : ℤ) - t₂)^2 - ((a : ℤ) - b)^2 := by
    rw [← habI]
    unfold score
    ring
  by_cases heq : t₁ + t₂ = K
  · have hzero : (K : ℤ) - (t₁ + t₂ : ℤ) = 0 := by omega
    have hε₁ : ε₁ = 0 := by omega
    have hε₂ : ε₂ = 0 := by omega
    have hsmall : ((a : ℤ) - b)^2 ≤ ((t₁ : ℤ) - t₂)^2 := by
      rcases hab' with h | h
      · have ha : (a : ℤ) = (b : ℤ) := by exact_mod_cast h
        rw [ha,sub_self,zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · have hne : t₁ ≠ t₂ := by omega
        have hlarge : 1 ≤ ((t₁ : ℤ) - t₂)^2 := by
          rcases lt_or_gt_of_ne hne with hh | hh
          · have hmult := mul_nonneg
              (show 0 ≤ (t₂ : ℤ) - t₁ - 1 by omega)
              (show 0 ≤ (t₂ : ℤ) - t₁ + 1 by omega)
            nlinarith only [hmult]
          · have hmult := mul_nonneg
              (show 0 ≤ (t₁ : ℤ) - t₂ - 1 by omega)
              (show 0 ≤ (t₁ : ℤ) - t₂ + 1 by omega)
            nlinarith only [hmult]
        exact hsq.trans hlarge
    rw [hzero,zero_mul,zero_add] at hid
    rw [hε₁,hε₂]
    simp only [Nat.cast_zero, add_zero]
    linarith only [hid,hsmall]
  · have hgap : 1 ≤ (K : ℤ) - (t₁ + t₂ : ℤ) := by omega
    have hfactor : 4 ≤ 2 * ((k : ℤ) - 1) - K - (t₁ + t₂ : ℤ) := by omega
    have hε : (ε₁ : ℤ) + ε₂ ≤ (K : ℤ) - (t₁ + t₂ : ℤ) := by omega
    have hprod := mul_nonneg (show 0 ≤ (K : ℤ) - (t₁ + t₂ : ℤ) by omega)
      (sub_nonneg.mpr hfactor)
    nlinarith only [hid,hgap,hε,hprod,hsq,sq_nonneg ((t₁ : ℤ) - t₂)]
end Graph189MatchedPack
end

section
namespace Graph189MatchedRootWidth
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
def admissible (n k d D : ℕ) : Prop :=
  Graph189RootWidth.width n k d ≤ D ∧
    (d ≤ D ∨ (2 + (d-k) ≤ D ∧
      (2*n : ℤ) ≤ 6*k+D+Graph189MatchedPack.packed k (D-2-(d-k))))
instance (n k d D : ℕ) : Decidable (admissible n k d D) := by
  unfold admissible
  infer_instance
def candidates (n k d : ℕ) : Finset ℕ :=
  (range (max (Graph189RootWidth.width n k d) d + 1)).filter (admissible n k d)
theorem max_mem (n k d : ℕ) : max (Graph189RootWidth.width n k d) d ∈ candidates n k d :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),le_max_left _ _,Or.inl (le_max_right _ _)⟩
def width (n k d : ℕ) : ℕ := (candidates n k d).min' ⟨_,max_mem n k d⟩
theorem width_admissible (n k d : ℕ) : admissible n k d (width n k d) :=
  (mem_filter.mp (Finset.min'_mem (candidates n k d) ⟨_,max_mem n k d⟩)).2
theorem width_le_admissible {n k d D : ℕ} (h : admissible n k d D) : width n k d ≤ D := by
  by_cases hlo : D ≤ max (Graph189RootWidth.width n k d) d
  · exact Finset.min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlo),h⟩)
  · exact (Finset.min'_le _ _ (max_mem n k d)).trans (by omega)
theorem linear_width_le {n k d D : ℕ}
    (h : 2*n+k*d ≤ 4*k+k*k+(k+1)*D) : Graph189RootWidth.width n k d ≤ D := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mpr
  have hsub : 2*n+k*d-(4*k+k*k) ≤ (k+1)*D := by omega
  rw [Nat.succ_mul D (k+1), Nat.mul_comm D (k+1)]
  omega
variable {V : Type*} {G : SimpleGraph V}
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem union_lower {a b c : V} (hab : G.Adj b a) (hbc : G.Adj b c)
    (hne : a ≠ c) (hac : ¬G.Adj a c) :
    G.degree a + G.degree c + 2 ≤
      (G.neighborFinset b ∪ (G.neighborFinset a ∪ G.neighborFinset c)).card +
      (G.neighborFinset a ∩ G.neighborFinset c).card := by
  classical
  let S := G.neighborFinset a ∪ G.neighborFinset c
  have ha : a ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp h)
    · exact hac ((G.mem_neighborFinset _ _).mp h).symm
  have hc : c ∉ S := by simp [S, G.mem_neighborFinset, hac]
  have ha' : a ∉ insert c S := by simp [hne, ha]
  have sub : insert a (insert c S) ⊆ G.neighborFinset b ∪ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hab)
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hbc)
    · exact mem_union_right _ hu
  have h := card_le_card sub
  rw [card_insert_of_notMem ha', card_insert_of_notMem hc] at h
  have hh := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset c)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hh
  change S.card + _ = _ at hh
  change _ ≤ (G.neighborFinset b ∪ S).card + _
  omega
def codegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (x i j y : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset j).card + (G.neighborFinset y ∩ G.neighborFinset i).card
variable [Nontrivial V]
theorem geodesic_admissible (hc : G.Connected) {x i j y : V}
    (hxi : G.Adj x i) (hij : G.Adj i j) (hjy : G.Adj j y) (hxy : G.dist x y = 3)
    (hcap : EvenBound G)
    (hhighx : G.secondSmallestDegree ≤ G.degree x)
    (hhighy : G.secondSmallestDegree ≤ G.degree y) :
    admissible (Fintype.card V) G.secondSmallestDegree (G.degree x) (codegreeSum G x i j y) := by
  let k := G.secondSmallestDegree
  let D := codegreeSum G x i j y
  let n := Fintype.card V
  have cap (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm 1] using hcap v
  have dx := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  have dy := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  rw [hxy, dist_eq_one_iff_adj.mpr hxi] at dx
  rw [hxy, dist_eq_one_iff_adj.mpr hjy] at dy
  have nxj : ¬G.Adj x j := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh] at dy
    omega
  have nyi : ¬G.Adj y i := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh.symm] at dx
    omega
  have hxj : x ≠ j := by rintro rfl; simp at dy
  have hyi : y ≠ i := by rintro rfl; simp at dx
  change admissible n k (G.degree x) D
  refine ⟨?_, ?_⟩
  · have hw := Graph189RetainedWidth.geodesic_degree_width hc hxi hij hjy hxy cap
    have hdeg := Nat.mul_le_mul_left k hhighy
    apply linear_width_le
    change 2*n+k*(G.degree x+G.degree y) ≤ 4*k+2*k*k+(k+1)*D at hw
    nlinarith only [hw,hdeg]
  by_cases hD : G.degree x ≤ D
  · exact Or.inl hD
  obtain ⟨t₁,ε₁,_,hcap₁,hord₁⟩ := Graph189MatchedWedge.wedge_order_graph189 hc hxi.symm hij hxj hcap
  obtain ⟨t₂,ε₂,_,hcap₂,hord₂⟩ := Graph189MatchedWedge.wedge_order_graph189 hc hjy hij.symm hyi hcap
  have u₁ := union_lower hxi.symm hij hxj nxj
  have u₂ := union_lower hjy hij.symm hyi nyi
  have ei := cap i
  have ej := cap j
  let K := D-2-(G.degree x-k)
  have hcapacity : t₁+t₂+ε₁+ε₂+2+(G.degree x-k) ≤ D := by
    dsimp [D,codegreeSum]
    change k ≤ G.degree x at hhighx
    change k ≤ G.degree y at hhighy
    omega
  have hsmall : K+3 ≤ k := by
    change k ≤ G.degree x at hhighx
    dsimp only [K]
    omega
  have hfit : t₁+t₂+ε₁+ε₂ ≤ K := by dsimp only [K]; omega
  have horder : 2*n+t₁*(t₁+1)+t₂*(t₂+1) ≤ 6*k+D+t₁*k+t₂*k+ε₁+ε₂ := by
    change Fintype.card V + _ + _ ≤ 3*k+2+_+_+t₁*k+ε₁ at hord₁
    change Fintype.card V + _ + _ ≤ 3*k+2+_+_+t₂*k+ε₂ at hord₂
    dsimp [n,D,codegreeSum]
    omega
  have horderI : (2*n : ℤ)+(t₁ : ℤ)*((t₁ : ℤ)+1)+(t₂ : ℤ)*((t₂ : ℤ)+1) ≤
      6*k+D+(t₁ : ℤ)*k+(t₂ : ℤ)*k+ε₁+ε₂ := by exact_mod_cast horder
  have packed := Graph189MatchedPack.le_packed hsmall hfit
  refine Or.inr ⟨by omega,?_⟩
  change (2*n : ℤ) ≤ 6*k+D+Graph189MatchedPack.packed k K
  unfold Graph189MatchedPack.score at packed
  nlinarith only [horderI,packed]
theorem root_matched_width_all (hc : G.Connected)
    (hcap : MaxEvenBound G) :
    width (Fintype.card V) G.secondSmallestDegree G.maxDegree *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.maxDegree ∧
    (width (Fintype.card V) G.secondSmallestDegree G.maxDegree - G.secondSmallestDegree) *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.secondSmallestDegree ∧
    (width (Fintype.card V) G.secondSmallestDegree G.maxDegree - G.secondSmallestDegree) *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * (2*G.secondSmallestDegree-(G.maxDegree-G.secondSmallestDegree)-1) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  let B := univ.filter (fun b => G.dist x b = 2)
  let C := Graph189HighThirdLayer.highThird G x
  have hmax (a : V) : G.degree a ≤ G.degree x := hx ▸ G.degree_le_maxDegree a
  obtain ⟨p,q,hpq⟩ := exists_pair_ne V
  have large : k ≤ G.degree x := by
    rcases degree_pair (G := G) p q hpq with hp | hq
    · exact hp.trans (hmax p)
    · exact hq.trans (hmax q)
  have cap₀ (a : V) : G.distEven a ≤ 1+k :=
    (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ a))).trans hcap
  have cap (a : V) : G.distEven a ≤ k+1 := by simpa only [Nat.add_comm 1] using cap₀ a
  have hB (b : V) (hb : b ∈ B) : G.dist x b = 2 := (mem_filter.mp hb).2
  have pred (b : V) (hb : b ∈ B) : ∃ i, G.Adj x i ∧ G.Adj i b := by
    obtain ⟨i,hi,hb'⟩ := predecessor (j := 1) (hB b hb)
    exact ⟨i, dist_eq_one_iff_adj.mp hi, hb'⟩
  have hC (y : V) (hy : y ∈ C) : G.dist x y = 3 := (mem_filter.mp hy).2.1
  have w (y : V) (hy : y ∈ C) :
      width n k (G.degree x) ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card := by
    obtain ⟨j,hj,hjy⟩ := predecessor (j := 2) (hC y hy)
    obtain ⟨i,hi,hij⟩ := predecessor (j := 1) hj
    have hxi := dist_eq_one_iff_adj.mp hi
    have hky : k ≤ G.degree y := (mem_filter.mp hy).2.2
    exact (width_le_admissible (geodesic_admissible hc hxi hij hjy (hC y hy) cap₀ large hky)).trans
      (Graph189ColumnCancel.geodesic_cost hc x i j y B
        (fun b hb => mem_filter.mpr ⟨mem_univ b,hb⟩) hxi hij hjy (hC y hy))
  have pay := Graph189ColumnCancel.full_column_cancellation hc x B C hmax large hB pred hC cap w
  have layer := Graph189HighThirdLayer.card_highThird_at_max hc hcap x hx.symm
  change n - G.maxDegree - k - 2 ≤ C.card at layer
  have second := Graph189SecondLayerBudget.bounds hc x B C large hB pred hC cap w
  rw [hx] at layer ⊢
  exact ⟨(Nat.mul_le_mul_left (width n k (G.degree x)) layer).trans pay,
    (Nat.mul_le_mul_left (width n k (G.degree x)-k) layer).trans second.1,
    (Nat.mul_le_mul_left (width n k (G.degree x)-k) layer).trans second.2⟩
theorem root_matched_width_bounds (hc : G.Connected)
    (hcap : MaxEvenBound G) :
    width (Fintype.card V) G.secondSmallestDegree G.maxDegree *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.maxDegree ∧
    (width (Fintype.card V) G.secondSmallestDegree G.maxDegree - G.secondSmallestDegree) *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.secondSmallestDegree := by
  have h := root_matched_width_all hc hcap
  exact ⟨h.1,h.2.1⟩
end Graph189MatchedRootWidth
end

section
namespace Graph189MatchedRooted
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem score_bound {k e t ε : ℕ} (hsmall : 2*e+1 ≤ k) (hfit : t+ε ≤ e) :
    Graph189MatchedPack.score k t + ε ≤ Graph189MatchedPack.score k e := by
  by_cases he : t = e
  · have hz : ε = 0 := by omega
    simp [he,hz]
  · have hm := mul_nonneg (show 0 ≤ (e : ℤ)-t by omega)
      (show 0 ≤ (k : ℤ)-e-t-2 by omega)
    have hε : (ε : ℤ) ≤ (e : ℤ)-t := by omega
    unfold Graph189MatchedPack.score
    nlinarith only [hm,hε]
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
theorem rooted_local_ore_distinct (hc : G.Connected) (z : V)
    (ore : ∀ {u w v : V}, u ≠ z → v ≠ z → u ≠ v → G.Adj u w → G.Adj w v → ¬G.Adj u v →
      (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v).card ≤
        G.degree u + G.degree v) :
    ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  obtain ⟨v,P,hp,longest⟩ := Graph189RootedPath.exists_rooted_longest G z
  refine ⟨v,P,hp.isHamiltonian_iff.mpr ?_⟩
  intro x
  by_contra hx
  obtain ⟨u,hu,hcP⟩ := Graph189RootedPath.exists_exterior_contact P hc ⟨x,hx⟩
  obtain ⟨W,succ,hn,hi,ht,hm,ha,hc',hs,huz⟩ :=
    Graph189RootedPath.successors_of_rooted_longest P hp longest hu hcP
  obtain ⟨w,hw,hbad⟩ := Graph189RootedOreCount.bad_wedge_of_successors u W succ hn hi ht hm ha hc'
  have hne : u ≠ succ w := (hm _ hw).1.symm
  exact (not_lt_of_ge (ore huz (hs _ hw).2 hne (ht _ hw) (hs _ hw).1 (hm _ hw).2)) hbad
theorem of_score_bound (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (bound : ℤ)
    (hscore : ∀ t ε : ℕ, t+ε ≤ G.maxDegree-G.secondSmallestDegree →
      Graph189MatchedPack.score G.secondSmallestDegree t + ε ≤ bound)
    (horder : 3*(G.secondSmallestDegree : ℤ)+1+bound < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  let e := G.maxDegree-k
  let n := Fintype.card V
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (u : V) (hu : u ≠ z) : k ≤ G.degree u := by
    rcases degree_pair (G := G) u z hu with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree u)
  have cap (v : V) : G.distEven v ≤ 1+k :=
    (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ v))).trans hcap
  refine ⟨z,hz.symm,rooted_local_ore_distinct hc z ?_⟩
  intro u w v hu hv hneq huw hwv _
  let U := (G.neighborFinset w ∪ (G.neighborFinset u ∪ G.neighborFinset v)).card
  by_contra hlocal
  have bad : G.degree u + G.degree v + 1 ≤ U := by
    have hp := Nat.lt_of_not_ge hlocal
    have hp' : G.degree u + G.degree v < U := by
      dsimp only [U]
      simpa only [Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using hp
    omega
  obtain ⟨t,ε,_,hbudget,hbound⟩ :=
    Graph189MatchedWedge.wedge_order_graph189 hc huw.symm hwv hneq cap
  change t+ε+U ≤ G.degree w+G.distEven w at hbudget
  change n+U+t*(t+1) ≤ 3*k+2+G.degree u+G.degree v+t*k+ε at hbound
  have hw := G.degree_le_maxDegree w
  have hku := high u hu
  have hkv := high v hv
  have hkmax := hku.trans (G.degree_le_maxDegree u)
  have hcw := cap w
  have hfit : t+ε ≤ e := by dsimp only [e]; omega
  have hs := hscore t ε hfit
  have hboundI : (n : ℤ)+U+(t : ℤ)*((t : ℤ)+1) ≤
      3*k+2+G.degree u+G.degree v+(t : ℤ)*k+ε := by exact_mod_cast hbound
  have hbadI : (G.degree u : ℤ)+G.degree v+1 ≤ U := by exact_mod_cast bad
  change (3*(k : ℤ)+1+bound) < n at horder
  unfold Graph189MatchedPack.score at hs
  nlinarith only [hboundI,hbadI,horder,hs]
theorem of_matched_order (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (hsmall : 2*(G.maxDegree-G.secondSmallestDegree)+1 ≤ G.secondSmallestDegree)
    (horder : 3*(G.secondSmallestDegree : ℤ)+1+
      Graph189MatchedPack.score G.secondSmallestDegree (G.maxDegree-G.secondSmallestDegree) < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian :=
  of_score_bound hc hcap _ (fun _ _ hfit => score_bound hsmall hfit) horder
theorem score_le_linear {k e t ε : ℕ} (hk : 3 ≤ k) (hfit : t+ε ≤ e) :
    Graph189MatchedPack.score k t + ε ≤ ((k : ℤ)-2)*e := by
  have ht : 0 ≤ (t : ℤ)*((t : ℤ)-1) := by
    by_cases h : t = 0
    · simp [h]
    · exact mul_nonneg (by omega) (by omega)
  have he := mul_nonneg (show 0 ≤ (ε : ℤ) by omega) (show 0 ≤ (k : ℤ)-3 by omega)
  have hs := mul_nonneg (show 0 ≤ (k : ℤ)-2 by omega) (show 0 ≤ (e : ℤ)-t-ε by omega)
  unfold Graph189MatchedPack.score
  nlinarith only [ht,he,hs]
theorem of_linear_order (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (hk : 3 ≤ G.secondSmallestDegree)
    (horder : 3*(G.secondSmallestDegree : ℤ)+1+((G.secondSmallestDegree : ℤ)-2)*
      ((G.maxDegree-G.secondSmallestDegree : ℕ) : ℤ) < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian :=
  of_score_bound hc hcap _ (fun _ _ hfit => score_le_linear hk hfit) horder
end Graph189MatchedRooted
end

section
open SimpleGraph Finset
namespace Graph189MatchedFloor
theorem mono {b n k d : ℕ} (hn : b ≤ n) :
    Graph189MatchedRootWidth.width b k d ≤ Graph189MatchedRootWidth.width n k d := by
  apply Graph189MatchedRootWidth.width_le_admissible
  obtain ⟨linear,h⟩ := Graph189MatchedRootWidth.width_admissible n k d
  refine ⟨le_trans ?_ linear,?_⟩
  · unfold Graph189RootWidth.width
    exact Nat.div_le_div_right (by omega)
  rcases h with h|⟨enough,h⟩
  · exact Or.inl h
  exact Or.inr ⟨enough,by omega⟩
def Fits (b k e : ℕ) : Prop :=
  let d := k+e
  let w := Graph189MatchedRootWidth.width b k d
  let L := b-d-k-2
  w*L ≤ k*d ∧ (w-k)*L ≤ k*k ∧
    ((b:ℤ)≤3*(k:ℤ)+1+((k:ℤ)-2)*e) ∧
    (2*e+1 ≤ k → (b:ℤ)≤3*(k:ℤ)+1+Graph189MatchedPack.score k e)
instance (b k e : ℕ) : Decidable (Fits b k e) := by unfold Fits; infer_instance
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem necessary (hc : G.Connected)
    (cap : MaxEvenBound G)
    (bad : ¬∃ a b,∃p : G.Walk a b,p.IsHamiltonian)
    {b : ℕ} (floor : b ≤ Fintype.card V) (hk : 3 ≤ G.secondSmallestDegree) :
    Fits b G.secondSmallestDegree (G.maxDegree-G.secondSmallestDegree) := by
  let k := G.secondSmallestDegree
  let d := G.maxDegree
  let n := Fintype.card V
  let e := d-k
  have min : k ≤ d := by
    obtain ⟨a,v,ne⟩ := exists_pair_ne V
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a v ne with h|h
    · exact h.trans (G.degree_le_maxDegree a)
    · exact h.trans (G.degree_le_maxDegree v)
  have de : k+e=d := by dsimp [e]; omega
  have w := mono (k:=k) (d:=d) floor
  have l : b-d-k-2 ≤ n-d-k-2 := by dsimp [n]; omega
  have bounds := Graph189MatchedRootWidth.root_matched_width_bounds hc cap
  change Graph189MatchedRootWidth.width n k d*(n-d-k-2) ≤ k*d ∧
    (Graph189MatchedRootWidth.width n k d-k)*(n-d-k-2) ≤ k*k at bounds
  change Fits b k e
  unfold Fits
  rw [de]
  refine ⟨(Nat.mul_le_mul w l).trans bounds.1,
    (Nat.mul_le_mul (Nat.sub_le_sub_right w k) l).trans bounds.2,?_,?_⟩
  · by_contra! h
    obtain ⟨x,_,y,p,hp⟩ := Graph189MatchedRooted.of_linear_order hc cap hk
      (by change 3*(k:ℤ)+1+((k:ℤ)-2)*(e:ℤ)<(n:ℤ); dsimp only [n]; omega)
    exact bad ⟨x,y,p,hp⟩
  · intro small
    by_contra! h
    obtain ⟨x,_,y,p,hp⟩ := Graph189MatchedRooted.of_matched_order hc cap small
      (by change 3*(k:ℤ)+1+Graph189MatchedPack.score k e<(n:ℤ); dsimp only [n]; omega)
    exact bad ⟨x,y,p,hp⟩
theorem column (hc : G.Connected)
    (cap : MaxEvenBound G)
    {b : ℕ} (floor : b ≤ Fintype.card V) :
    let k := G.secondSmallestDegree
    let d := G.maxDegree
    (Graph189RootWidth.width b k d-k)*(b-d-k-2) ≤ k*(2*k-(d-k)-1) := by
  have bound := (Graph189MatchedRootWidth.root_matched_width_all hc cap).2.2
  let k := G.secondSmallestDegree
  let d := G.maxDegree
  have w := (Graph189MatchedRootWidth.width_admissible b k d).1.trans (mono floor)
  exact (Nat.mul_le_mul (Nat.sub_le_sub_right w k) (show b-d-k-2 ≤ Fintype.card V-d-k-2 by omega)).trans bound
end Graph189MatchedFloor
end

section
open Finset SimpleGraph
namespace Graph189RootDegreeSavings
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem flip (A B : Finset V) (r : V → V → Prop) [DecidableRel r] :
    (∑ a∈A,(B.filter (fun b => r a b)).card)=∑ b∈B,(A.filter (fun a => r a b)).card := by
  simp only [card_eq_sum_ones,sum_filter]
  exact sum_comm
theorem budget (hc : G.Connected) (x : V) (B C : Finset V) {k w : ℕ}
    (maxd : ∀a,G.degree a ≤ G.degree x) (large : k ≤ G.degree x)
    (hB : ∀b∈B,G.dist x b=2) (pred : ∀b∈B,∃i,G.Adj x i ∧ G.Adj i b)
    (hC : ∀y∈C,G.dist x y=3) (cap : ∀a,G.distEven a ≤ k+1)
    (width : ∀y∈C,w≤((G.neighborFinset x).filter (fun a => G.dist a y=2)).card+
      (B.filter (fun b => G.Adj b y)).card) :
    w*C.card + (G.degree x-k)*B.card + (∑a∈G.neighborFinset x,(G.degree x-G.degree a)) ≤ k*G.degree x := by
  classical
  let A := G.neighborFinset x
  have row (a : V) (ha : a∈A) := Graph189ColumnCancel.row_bound_with_deficit hc x a B C
    ((G.mem_neighborFinset _ _).mp ha) (maxd a) hB hC (cap a)
  have col (b : V) (hb : b∈B) :
      (C.filter (fun y => G.Adj b y)).card+(G.degree x-k)≤(A.filter (fun a => G.dist a b≤2)).card := by
    obtain ⟨i,hi,hb'⟩ := pred b hb
    exact Graph189ColumnCancel.column hc x b i C large hi hb' hC (cap i)
  have wr := sum_le_sum width
  have rr := sum_le_sum row
  have cr := sum_le_sum col
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at wr rr cr
  rw [←flip A C (fun a y => G.dist a y=2),←flip B C G.Adj] at wr
  rw [←flip A B (fun a b => G.dist a b≤2)] at cr
  have finish : C.card*w+B.card*(G.degree x-k)+(∑a∈A,(G.degree x-G.degree a)) ≤ A.card*k := by omega
  simpa only [A,G.card_neighborFinset_eq_degree,Nat.mul_comm] using finish
theorem target_wedge (hc : G.Connected) {i j y x : V} {k : ℕ}
    (ji : G.Adj j i) (jy : G.Adj j y) (iy : i≠y) (miss : ¬G.Adj i y)
    (top : ∀a,G.degree a ≤ G.degree x) (high : k ≤ G.degree y) (cap : ∀a,G.distEven a ≤ k+1) :
    Fintype.card V≤2*k+(k+1)*(G.neighborFinset i∩G.neighborFinset y).card+
      k*(G.degree x-G.degree i) := by
  have wedge := Graph189WedgeOrder.wedge_order hc ji jy miss cap
  have union := Nat.mul_le_mul_left (k+1) (Graph189RetainedWidth.union_lower ji jy iy miss)
  have even := Nat.mul_le_mul_left k (cap j)
  have max := Nat.mul_le_mul_left k (top j)
  have dy := Nat.mul_le_mul_left k high
  have id := congrArg (fun u : ℕ => k*u) (Nat.sub_add_cancel (top i))
  nlinarith only [wedge,union,even,max,dy,id]
theorem charge (hc : G.Connected) (x : V) (B C : Finset V) {k w m t : ℕ}
    (top : ∀a,G.degree a ≤ G.degree x) (cap : ∀a,G.distEven a ≤ k+1)
    (hC : ∀y∈C,G.dist x y=3) (high : ∀y∈C,k ≤ G.degree y)
    (allB : ∀b,G.dist x b=2 → b∈B)
    (pick : ∀y∈C,∃j∈B,G.Adj j y ∧
      w≤(G.neighborFinset x∩G.neighborFinset j).card+(B.filter (fun b => G.Adj b y)).card)
    (col : ∀b∈B,(C.filter (fun y => G.Adj b y)).card ≤ k)
    (row : ∀a∈G.neighborFinset x,(C.filter (fun y => G.dist a y=2)).card ≤ k)
    (space : m+t ≤ w+1) (floor : 2*k+(k+1)*(t-1) < Fintype.card V) :
    m*t*C.card ≤ k*(m*B.card+(∑a∈G.neighborFinset x,(G.degree x-G.degree a))) := by
  classical
  let A := G.neighborFinset x
  let d (a : V) := G.degree x-G.degree a
  let q (y : V) := (B.filter (fun b => G.Adj b y)).card
  let D (y : V) := A.filter (fun a => G.dist a y=2)
  have charge (y : V) (hy : y∈C) : m*t ≤ m*q y+∑a∈D y,d a := by
    by_cases sat : t ≤ q y
    · exact (Nat.mul_le_mul_left m sat).trans (Nat.le_add_right _ _)
    obtain ⟨j,_,jy,width⟩ := pick y hy
    let H := G.neighborFinset x∩G.neighborFinset j
    change w ≤ H.card+q y at width
    have hxy := hC y hy
    have sub : H⊆D y := by
      intro i hi
      obtain ⟨xi,ji⟩ := mem_inter.mp hi
      refine mem_filter.mpr ⟨xi,?_⟩
      have low := hc.dist_triangle (u:=x) (v:=i) (w:=y)
      have up := hc.dist_triangle (u:=i) (v:=j) (w:=y)
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp xi)] at low
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ji).symm,dist_eq_one_iff_adj.mpr jy] at up
      omega
    have short (i : V) (hi : i∈H) : t-q y ≤ d i := by
      have ii := (mem_filter.mp (sub hi)).2
      obtain ⟨xi,ji⟩ := mem_inter.mp hi
      have wedge := target_wedge hc ((G.mem_neighborFinset _ _).mp ji) jy
        (fun eq => by rw [eq,SimpleGraph.dist_self] at ii; contradiction)
        (fun h => by rw [dist_eq_one_iff_adj.mpr h] at ii; contradiction) top (high y hy) cap
      have common : G.neighborFinset i∩G.neighborFinset y⊆B.filter (fun b => G.Adj b y) := by
        intro b hb
        obtain ⟨ib,yb⟩ := mem_inter.mp hb
        have by' := ((G.mem_neighborFinset _ _).mp yb).symm
        apply mem_filter.mpr ⟨allB b ?_,by'⟩
        have low := hc.dist_triangle (u:=x) (v:=b) (w:=y)
        have up := hc.dist_triangle (u:=x) (v:=i) (w:=b)
        rw [dist_eq_one_iff_adj.mpr by'] at low
        rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp xi),dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ib)] at up
        omega
      have cmp := Nat.mul_le_mul_left (k+1) (card_le_card common)
      change _≤(k+1)*q y at cmp
      change _≤2*k+_+k*d i at wedge
      by_contra! fail
      have mul := Nat.mul_le_mul_left (k+1) (show q y+d i ≤ t-1 by omega)
      nlinarith only [mul,wedge,floor,cmp,Nat.zero_le (d i)]
    have bound := sum_le_sum short
    simp only [sum_const,smul_eq_mul] at bound
    have subset := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => Nat.zero_le (d a))
    have many := Nat.mul_le_mul_right (t-q y) (show m ≤ H.card by omega)
    have eq := congrArg (fun u : ℕ => m*u) (Nat.sub_add_cancel (by omega : q y ≤ t))
    nlinarith only [many,bound,subset,eq]
  have totals := sum_le_sum charge
  simp only [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum] at totals
  have qtotal : (∑y∈C,q y) ≤ B.card*k := by
    have h := sum_le_sum col
    simp only [sum_const,smul_eq_mul] at h
    rwa [flip B C G.Adj] at h
  have colD (a : V) (ha : a∈A) : (C.filter (fun y => G.dist a y=2)).card*d a ≤ k*d a :=
    Nat.mul_le_mul_right _ (row a ha)
  have dtotal := sum_le_sum colD
  rw [←mul_sum] at dtotal
  have ex : (∑y∈C,∑a∈D y,d a)=∑a∈A,(C.filter (fun y => G.dist a y=2)).card*d a := by
    simp only [D,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [←sum_filter,sum_const,smul_eq_mul]
  rw [ex] at totals
  have mQ := Nat.mul_le_mul_left m qtotal
  change m*t*C.card ≤ k*(m*B.card+∑a∈A,d a)
  nlinarith only [totals,mQ,dtotal]
end Graph189RootDegreeSavings
end

section
open SimpleGraph Finset OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PaidRootWidth
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bound (hc : G.Connected)
    (cap : MaxEvenBound G)
    {b w t m : ℕ} (order : b ≤ Fintype.card V) (W : w ≤ Graph189RootWidth.width b G.secondSmallestDegree G.maxDegree)
    (fit : m+t ≤ w+1) (spend : m ≤ G.maxDegree-G.secondSmallestDegree)
    (floor : 2*G.secondSmallestDegree+(G.secondSmallestDegree+1)*(t-1) < b) :
    (G.secondSmallestDegree*w+m*t)*(b-G.maxDegree-G.secondSmallestDegree-2)≤
      G.secondSmallestDegree*(G.secondSmallestDegree*G.maxDegree) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset x
  let B := univ.filter (fun j => G.dist x j=2)
  let C := Graph189HighThirdLayer.highThird G x
  have large : k ≤ G.degree x := by
    obtain ⟨p,q,ne⟩ := exists_pair_ne V
    rw [←hx]
    rcases degree_pair (G:=G) p q ne with h|h
    · exact h.trans (G.degree_le_maxDegree p)
    · exact h.trans (G.degree_le_maxDegree q)
  have top (a : V) : G.degree a ≤ G.degree x := hx ▸ G.degree_le_maxDegree a
  have point (a : V) : G.distEven a≤1+k := (le_max' _ _ (mem_image_of_mem _ (mem_univ a))).trans cap
  have cp (a : V) : G.distEven a ≤ k+1 := by simpa only [Nat.add_comm 1] using point a
  have layerB (j : V) (hj : j∈B) : G.dist x j=2 := (mem_filter.mp hj).2
  have allB (j : V) (hj : G.dist x j=2) : j∈B := mem_filter.mpr ⟨mem_univ _,hj⟩
  have pred (j : V) (hj : j∈B) : ∃i,G.Adj x i ∧ G.Adj i j := by
    obtain ⟨i,di,ij⟩ := Graph189MatchedRootWidth.predecessor (j:=1) (layerB j hj)
    exact ⟨i,dist_eq_one_iff_adj.mp di,ij⟩
  have layerC (y : V) (hy : y∈C) : G.dist x y=3 := (mem_filter.mp hy).2.1
  have high (y : V) (hy : y∈C) : k ≤ G.degree y := (mem_filter.mp hy).2.2
  have linear : w ≤ Graph189RootWidth.width n k (G.degree x) := by
    rw [hx] at W
    change w ≤ Graph189RootWidth.width b k (G.degree x) at W
    apply W.trans
    unfold Graph189RootWidth.width
    exact Nat.div_le_div_right (by change b ≤ n at order; omega)
  have paths (y : V) (hy : y∈C) : ∃j∈B,∃i,G.Adj x i ∧ G.Adj i j ∧ G.Adj j y ∧
      w≤(A∩G.neighborFinset j).card+(G.neighborFinset y∩G.neighborFinset i).card := by
    obtain ⟨j,dj,jy⟩ := Graph189MatchedRootWidth.predecessor (j:=2) (layerC y hy)
    obtain ⟨i,xi,ij⟩ := pred j (allB j dj)
    exact ⟨j,allB j dj,i,xi,ij,jy,linear.trans
      (Graph189MatchedRootWidth.geodesic_admissible hc xi ij jy (layerC y hy) point large (high y hy)).1⟩
  have width (y : V) (hy : y∈C) : w≤(A.filter (fun a => G.dist a y=2)).card+
        (B.filter (fun j => G.Adj j y)).card := by
    obtain ⟨j,_,i,xi,ij,jy,h⟩ := paths y hy
    exact h.trans (Graph189ColumnCancel.geodesic_cost hc x i j y B allB xi ij jy (layerC y hy))
  have pick (y : V) (hy : y∈C) : ∃j∈B,G.Adj j y ∧
      w≤(A∩G.neighborFinset j).card+(B.filter (fun j => G.Adj j y)).card := by
    obtain ⟨j,jb,i,xi,ij,jy,h⟩ := paths y hy
    refine ⟨j,jb,jy,h.trans (Nat.add_le_add_left (card_le_card ?_) _)⟩
    intro u hu
    obtain ⟨yu,iu⟩ := mem_inter.mp hu
    have uy := ((G.mem_neighborFinset _ _).mp yu).symm
    apply mem_filter.mpr ⟨allB u ?_,uy⟩
    have low := hc.dist_triangle (u:=x) (v:=u) (w:=y)
    have up := hc.dist_triangle (u:=x) (v:=i) (w:=u)
    rw [dist_eq_one_iff_adj.mpr uy,layerC y hy] at low
    rw [dist_eq_one_iff_adj.mpr xi,dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp iu)] at up
    omega
  have col (j : V) (jb : j∈B) : (C.filter (fun y => G.Adj j y)).card ≤ k := by
    obtain ⟨i,xi,ij⟩ := pred j jb
    have h := Graph189ColumnCancel.column hc x j i C large xi ij layerC (cp i)
    have l := card_le_card (filter_subset (fun a => G.dist a j≤2) (G.neighborFinset x))
    rw [G.card_neighborFinset_eq_degree] at l
    omega
  have row (i : V) (hi : i∈A) : (C.filter (fun y => G.dist i y=2)).card ≤ k := by
    have h := Graph189ColumnCancel.row_bound hc x i B C ((G.mem_neighborFinset _ _).mp hi) (top i) layerB layerC (cp i)
    omega
  have sum := Graph189RootDegreeSavings.budget hc x B C top large layerB pred layerC cp width
  have extra := Graph189RootDegreeSavings.charge hc x B C top cp layerC high allB pick col row fit (floor.trans_le order)
  have cmp := Nat.mul_le_mul_right B.card spend
  rw [hx] at cmp
  change m*B.card≤(G.degree x-k)*B.card at cmp
  let D := ∑a∈A,(G.degree x-G.degree a)
  change w*C.card+(G.degree x-k)*B.card+D ≤ k*G.degree x at sum
  change m*t*C.card ≤ k*(m*B.card+D) at extra
  have balance : w*C.card+(m*B.card+D) ≤ k*G.degree x := by omega
  have paid := Nat.mul_le_mul_left k balance
  have layer := Graph189HighThirdLayer.card_highThird_at_max hc cap x hx.symm
  have L : b-G.maxDegree-k-2 ≤ C.card := (show b-G.maxDegree-k-2 ≤ n-G.maxDegree-k-2 by dsimp [n]; omega).trans layer
  apply (Nat.mul_le_mul_left (k*w+m*t) L).trans
  rw [hx]
  change (k*w+m*t)*C.card ≤ k*(k*G.degree x)
  nlinarith only [paid,extra]
end Graph189PaidRootWidth
end

section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ThirdLayerDegreeCeiling
variable {V : Type*} {G : SimpleGraph V}
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z=j+1) :
    ∃ a, G.dist x a=j ∧ G.Adj a z := by
  have hr : G.dist z x=j+1 := by rwa [dist_comm]
  obtain ⟨walk,len⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist z x≠0)).exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons e tail =>
    rename_i a
    have ht : tail.length=j := by rw [Walk.length_cons,hr] at len; omega
    have le : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := e.diff_dist_adj (u:=x)
    exact ⟨a,by omega,e.symm⟩
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem degree_at_root (x : V) {k : ℕ}
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ k)
    (C : Finset V) (layer : ∀ t∈C, G.dist x t=3) (many : k < C.card) :
    G.degree x+3≤3*k := by
  classical
  let D (v : V) := univ.filter (fun w => G.dist v w=2)
  have pick (t : C) : ∃ j : (D x), G.Adj j.val t.val := by
    obtain ⟨j,dist,edge⟩ := predecessor (j:=2) (layer t.val t.property)
    exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,dist⟩⟩,edge⟩
  choose f edge using pick
  have dup : ∃ t s : C, t≠s ∧ f t=f s := by
    by_contra! distinct
    have inj : Function.Injective f := fun a b eq => by
      by_contra ne
      exact distinct a b ne eq
    have card := card_le_card_of_injective inj
    have := quota x
    change _ ≤ (D x).card at card
    change (D x).card ≤ k at this
    omega
  obtain ⟨t,s,ne,eq⟩ := dup
  let j := (f t).val
  have dj : G.dist x j=2 := (mem_filter.mp (f t).property).2
  obtain ⟨i,di,ij⟩ := predecessor (j:=1) dj
  have xi := dist_eq_one_iff_adj.mp di
  have jt : G.Adj j t.val := edge t
  have js : G.Adj j s.val := by change G.Adj (f t).val s.val; rw [eq]; exact edge s
  have dt := layer t.val t.property
  have ds := layer s.val s.property
  let N := G.neighborFinset x
  let U := (D i ∪ D j) ∪ D t.val
  have front (a : C) (ja : G.Adj j a.val) : a.val∈D i := by
    have da := layer _ a.property
    apply mem_filter.mpr
    refine ⟨mem_univ _,two_step_metric (fun eq => by rw [←eq] at da; omega) (fun e => ?_) ij ja.symm⟩
    have := e.diff_dist_adj (u:=x)
    omega
  have near : N⊆U := by
    intro w hw
    have xw := (G.mem_neighborFinset _ _).mp hw
    have dw := dist_eq_one_iff_adj.mpr xw
    by_cases jw : G.Adj j w
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_univ _,two_step_metric (fun eq => by rw [eq] at dt; omega) (fun e => ?_) jt.symm jw.symm⟩
      have := e.diff_dist_adj (u:=x)
      omega
    by_cases iw : G.Adj i w
    · apply mem_union_left
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _,two_step_metric (fun eq => by rw [eq] at dj; omega) jw ij.symm iw.symm⟩
    apply mem_union_left
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_univ _,two_step_metric (fun eq => by rw [eq] at ij; exact jw ij.symm) iw xi.symm xw.symm⟩
  have root : x∈D j := mem_filter.mpr ⟨mem_univ _,by rwa [SimpleGraph.dist_comm]⟩
  have all : insert x (insert t.val (insert s.val N)) ⊆ U := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_left _ (mem_union_right _ root)
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_left _ (mem_union_left _ (front t jt))
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_left _ (mem_union_left _ (front s js))
    exact near hw
  have nroot : x∉N := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp h)
  have nt : t.val∉N := fun h => by have := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h); omega
  have ns : s.val∉N := fun h => by have := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h); omega
  have xt : x≠t.val := fun e => by rw [←e,SimpleGraph.dist_self] at dt; contradiction
  have xs : x≠s.val := fun e => by rw [←e,SimpleGraph.dist_self] at ds; contradiction
  have ts : t.val≠s.val := fun h => ne (Subtype.ext h)
  have pop := card_le_card all
  rw [card_insert_of_notMem (by simp [xt,xs,nroot]),card_insert_of_notMem (by simp [ts,nt]),card_insert_of_notMem ns] at pop
  have first := card_union_le (D i) (D j)
  have second := card_union_le (D i∪D j) (D t.val)
  have qi : (D i).card ≤ k := quota i
  have qj : (D j).card ≤ k := quota j
  have qt : (D t.val).card ≤ k := quota t.val
  change N.card+1+1+1 ≤ ((D i∪D j)∪D t.val).card at pop
  change N.card+3≤3*k
  omega
theorem max_degree [Nontrivial V] (hc : G.Connected)
    (cap : MaxEvenBound G)
    (large : 5*G.secondSmallestDegree+2 < Fintype.card V) :
    G.maxDegree+3≤3*G.secondSmallestDegree := by
  classical
  let k:=G.secondSmallestDegree
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  have point (v : V) : G.distEven v ≤ 1+k := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have upper := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc point
  let C := Graph189HighThirdLayer.highThird G x
  have count := Graph189HighThirdLayer.card_highThird_at_max hc cap x hx.symm
  change Fintype.card V-G.maxDegree-k-2 ≤ C.card at count
  change G.maxDegree≤3*k at upper
  change 5*k+2 < Fintype.card V at large
  rw [hx]
  apply degree_at_root x (C:=C) _ (fun t ht => (mem_filter.mp ht).2.1) (by omega : k < C.card)
  intro v
  let D := univ.filter (fun w => G.dist v w=2)
  have out : v∉D := by simp [D]
  have incl : insert v D ⊆ univ.filter (fun w => Even (G.dist v w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
  have cmp := card_le_card incl
  rw [card_insert_of_notMem out] at cmp
  change D.card+1 ≤ G.distEven v at cmp
  have := point v
  change D.card ≤ k
  omega
end Graph189ThirdLayerDegreeCeiling
end

section
open SimpleGraph Finset
namespace Graph189SevenIndexTraceable
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_width {k l n e w : ℤ}
    (sector : (l=7 ∧ 15 ≤ k ∧ k≤18) ∨ (l=6 ∧ 17 ≤ k ∧ k≤18))
    (lower : (l+1)*(k-l+2)-1 ≤ n) (room : 5*k+2 < n) (ep : 0 ≤ e) (em : e+3≤2*k)
    (width : 2*(n-2*k)+k*e≤(k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  let b := (l+1)*(k-l+2)-1
  have kpos : 0 < k := by rcases sector with h|h <;> omega
  have wp : 0 ≤ w := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (by omega : 0 < k+1) neg
    have := mul_nonneg kpos.le ep
    omega
  have cap := (mul_le_mul_of_nonneg_left
    (by dsimp [b]; omega : b-2*k-e-2 ≤ n-2*k-e-2) wp).trans budget
  have wit : 2*(b-2*k)+k*e≤(k+1)*w := by dsimp [b]; omega
  dsimp [b] at cap wit
  clear width budget wp lower room b n
  have ehi : e≤2*k-3 := by omega
  rcases sector with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ <;>
    interval_cases k <;> norm_num at ehi cap wit <;> interval_cases e <;> omega
theorem traceable_sector (hc : G.Connected)
    (cap : MaxEvenBound G) {l : ℕ}
    (sector : (l=7 ∧ 15 ≤ G.secondSmallestDegree ∧ G.secondSmallestDegree≤18) ∨
      (l=6 ∧ 17 ≤ G.secondSmallestDegree ∧ G.secondSmallestDegree≤18))
    (conn : l ≤ G.vertexConnectivity) : Traceable G := by
  classical
  by_contra nontrace
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  change (l=7 ∧ 15 ≤ k ∧ k≤18) ∨ (l=6 ∧ 17 ≤ k ∧ k≤18) at sector
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have lower := Graph189RotationLinked.base_order nontrace point (l:=l)
    (by rcases sector with h|h <;> omega) conn (by change 2*l+1 ≤ k; rcases sector with h|h <;> omega)
  change (l+1)*(k-l+2) ≤ n+1 at lower
  have room : 5*k+2 < n := by rcases sector with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega
  have deficit := Graph189ThirdLayerDegreeCeiling.max_degree hc cap room
  change G.maxDegree+3≤3*k at deficit
  have width := Graph189ActualScalarWidth.bounds hc cap nontrace (by change 4*k+2 ≤ n; omega)
  have zsector : (((l:ℤ)=7 ∧ 15≤(k:ℤ) ∧ (k:ℤ)≤18) ∨ ((l:ℤ)=6 ∧ 17≤(k:ℤ) ∧ (k:ℤ)≤18)) := by
    rcases sector with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · left; omega
    · right; omega
  have zn : ((l:ℤ)+1)*((k:ℤ)-l+2)-1≤(n:ℤ) := by
    rcases sector with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> norm_num <;> omega
  exact no_width zsector zn (by exact_mod_cast room) width.1
    (by change ((G.maxDegree-k : ℕ):ℤ)+3≤2*(k:ℤ); omega)
    width.2.2.2.1 width.2.2.2.2
end Graph189SevenIndexTraceable
end

section
namespace Graph189HighExteriorLinked
open SimpleGraph Finset Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
theorem high_cycle (p : G.Walk u v) (high : V → Prop)
    (pair : ∀ a b, a≠b → high a ∨ high b)
    (edge : ∃ a ∉ p.support, ∃ b ∉ p.support, high a ∧ high b ∧ G.Adj a b)
    {l : ℕ} (three : 3 ≤ l)
    (large : ∀ a∉p.support, high a → ∀ b∉p.support, G.Adj a b →
        2*l-2 ≤ (G.neighborFinset a \ p.support.toFinset).card) :
    Graph189LinkedExterior.Linked (G.induce {a | a∉p.support.toFinset}) l := by
  classical
  let F := {a : V | a∉p.support.toFinset ∧ high a}
  let J := G.induce F
  obtain ⟨a,ao,b,bo,ha,hb,adj⟩ := edge
  have aF : a∈F := ⟨fun m => ao (List.mem_toFinset.mp m),ha⟩
  have bF : b∈F := ⟨fun m => bo (List.mem_toFinset.mp m),hb⟩
  have inside : ∃ x y, J.Adj x y := ⟨⟨a,aF⟩,⟨b,bF⟩,adj⟩
  have degree (x y : F) (xy : J.Adj x y) : 2*l-3 ≤ J.degree x := by
    let A := G.neighborFinset x.val \ p.support.toFinset
    let lost := A.filter (fun z => ¬high z)
    have bound : lost.card≤1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      by_contra different
      exact (pair i j different).elim (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have ini := large x.val (fun m => x.property.1 (List.mem_toFinset.mpr m)) x.property.2
      y.val (fun m => y.property.1 (List.mem_toFinset.mpr m)) xy
    change 2*l-2 ≤ A.card at ini
    have clean : (G.neighborFinset x.val).filter (fun z => z∈F) = A.filter high := by
      ext z
      simp [A,F,and_assoc]
    have d := degree_induce_filter (G:=G) F x
    change J.degree x = _ at d
    rw [clean] at d
    have parts := card_filter_add_card_filter_not (s:=A) (p:=high)
    change (A.filter high).card+lost.card=A.card at parts
    omega
  obtain ⟨x,C,hC,len⟩ := cycle_of_nonisolated_degree (G:=J) (d:=2*l-3) (by omega) inside degree
  have linked := Graph189NativeCycleLinked.of_cycle C hC (l:=l) (by omega) (by omega)
  let f : J →g G.induce {a | a∉p.support.toFinset} := {
    toFun := fun z => ⟨z.val,z.property.1⟩
    map_rel' := fun h => h }
  apply Graph189LinkedExterior.map f _ linked
  intro x y eq
  exact Subtype.ext (congrArg (fun z : {a : V | a∉p.support.toFinset} => z.val) eq)
theorem high_neighbor (p : G.Walk u v) (high : V→Prop)
    (pair : ∀ a b, a≠b → high a ∨ high b) (x : V)
    (two : 2≤(G.neighborFinset x \ p.support.toFinset).card) :
    ∃ y ∉ p.support, high y ∧ G.Adj x y := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1<(G.neighborFinset x \ p.support.toFinset).card by omega)
  have use (y : V) (h : y∈G.neighborFinset x \ p.support.toFinset) (good : high y) :
      ∃ y ∉ p.support, high y ∧ G.Adj x y := by
    obtain ⟨adj,off⟩ := mem_sdiff.mp h
    exact ⟨y,fun hh => off (List.mem_toFinset.mpr hh),good,(G.mem_neighborFinset _ _).mp adj⟩
  exact (pair a b ne).elim (use a ha) (use b hb)
end Graph189HighExteriorLinked
end

section
open SimpleGraph Finset
namespace Graph189LinkedRoot
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
def window (P : Finset V) (x : V) : Finset V :=
  insert x (H.neighborFinset x \ P)
theorem window_card (P : Finset V) (x : V) :
    (window H P x).card = (H.neighborFinset x \ P).card+1 := by
  apply card_insert_of_notMem
  exact fun h => (H.notMem_neighborFinset_self _) (mem_sdiff.mp h).1
theorem window_outside (P : Finset V) {x : V} (hx : x∉P) {y : V}
    (hy : y∈window H P x) : y∉P := by
  rcases mem_insert.mp hy with rfl|hy
  · exact hx
  · exact (mem_sdiff.mp hy).2
theorem window_adj (P : Finset V) {x y : V} (hy : y∈window H P x) (ne : y≠x) :
    H.Adj x y :=
  (H.mem_neighborFinset x y).mp (mem_sdiff.mp (mem_insert.mp hy |>.resolve_left ne)).1
theorem center_degree (P : Finset V) (x : V) :
    (H.induce (window H P x : Set V)).degree ⟨x,mem_insert_self _ _⟩ =
      (H.neighborFinset x \ P).card := by
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  congr 1
  ext z
  simp only [window,Finset.mem_filter,Finset.mem_coe,mem_insert,mem_sdiff]
  constructor
  · rintro ⟨hz,rfl|h⟩
    · exact ((H.notMem_neighborFinset_self _) hz).elim
    · exact h
  · exact fun h => ⟨h.1,Or.inr h⟩
theorem adjacent_degree (P : Finset V) (x : V) (y : window H P x)
    (ne : y.val≠x) :
    1+((H.neighborFinset y.val \ P) ∩ H.neighborFinset x).card ≤
      (H.induce (window H P x : Set V)).degree y := by
  let C := (H.neighborFinset y.val \ P) ∩ H.neighborFinset x
  have no : x∉C := fun h => (H.notMem_neighborFinset_self _) (mem_inter.mp h).2
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  have inc : insert x C ⊆ (H.neighborFinset y.val).filter (fun v => v ∈ (window H P x : Set V)) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr
          (window_adj H P y.property ne).symm,mem_insert_self _ _⟩
    · obtain ⟨h1,h2⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨(mem_sdiff.mp h1).1,mem_insert_of_mem (mem_sdiff.mpr ⟨h2,(mem_sdiff.mp h1).2⟩)⟩
  have bound := card_le_card inc
  rw [card_insert_of_notMem no] at bound
  simpa only [C,Nat.add_comm 1] using bound
theorem window_degrees {a b : V} (p : H.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : H.Walk u v, r.IsPath → r.length ≤ p.length)
    (x : V) (outside : x∉p.support) (high : V→Prop) (hx : high x)
    {k δ l : ℕ} (hd : ∀ v, high v → k ≤ H.degree v+1) (md : ∀ v, δ ≤ H.degree v+1)
    (cap : (univ.filter (fun z => H.dist x z=2)).card ≤ k)
    (three : 3 ≤ l) (size : l≤(H.neighborFinset x \ p.support.toFinset).card)
    (highRoom : l-1+(H.neighborFinset x \ p.support.toFinset).card+2 ≤ k)
    (lowRoom : 3+(H.neighborFinset x \ p.support.toFinset).card+2 ≤ δ) :
    ∀ y : window H p.support.toFinset x,
      3≤(H.induce (window H p.support.toFinset x : Set V)).degree y ∧
      (high y.val → l-1≤(H.induce (window H p.support.toFinset x : Set V)).degree y) := by
  intro y
  by_cases eq : y.val=x
  · have same : y=(⟨x,mem_insert_self _ _⟩ : window H p.support.toFinset x) := Subtype.ext eq
    rw [same,center_degree]
    exact ⟨three.trans size,fun _ => by omega⟩
  have adj := window_adj H p.support.toFinset y.property eq
  have out := window_outside H p.support.toFinset (fun h => outside (List.mem_toFinset.mp h)) y.property
  have contact := Graph189ExteriorGap.exterior_contact_degree p hp longest outside
    (fun h => out (List.mem_toFinset.mpr h)) adj cap
  have split := card_sdiff_add_card_inter (H.neighborFinset x) p.support.toFinset
  rw [H.card_neighborFinset_eq_degree] at split
  have inside := adjacent_degree H p.support.toFinset x y eq
  have center := hd x hx
  have base := md y.val
  exact ⟨by omega,fun h => by have := hd y.val h; omega⟩
end Graph189LinkedRoot
end

section
namespace Graph189UniversalLinked
open SimpleGraph Finset Graph189ExteriorDegreeCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cost (T : Finset V) (a : {x : V | x∉T}) :
    G.degree a.val ≤ (G.induce {x : V | x∉T}).degree a + T.card := by
  classical
  rw [degree_induce_filter]
  have eq : (G.neighborFinset a.val).filter (fun x => x∈{v : V | v∉T}) = G.neighborFinset a.val \ T := by
    ext; simp
  rw [eq,←G.card_neighborFinset_eq_degree]
  have := card_sdiff_add_card_inter (G.neighborFinset a.val) T
  have := card_le_card (inter_subset_right (s₁:=G.neighborFinset a.val) (s₂:=T))
  omega
theorem reach_hub (c : V) (hub : ∀ a, a≠c → G.Adj a c) (T : Finset V)
    (inT : c∈T) (a : V) (start : a∉T) {d : ℕ}
    (positive : ∀ v, T.card < G.degree v)
    (pair : ∀ i j : V, i≠j → d+T.card ≤ G.degree i ∨ d+T.card ≤ G.degree j) :
    ∃ q : G.Walk a c, q.IsPath ∧ d+2 ≤ q.support.length ∧ ∀ v∈T, v≠c → v∉q.support := by
  classical
  let S := {v : V | v∉T}
  let H := G.induce S
  let a' : S := ⟨a,start⟩
  have has : ∃ b,H.Adj a' b := by
    have t := cost (G:=G) T a'
    have pos := positive a
    change G.degree a ≤ H.degree a' + T.card at t
    have non : (H.neighborFinset a').Nonempty := card_pos.mp (by
      rw [H.card_neighborFinset_eq_degree]; omega)
    obtain ⟨b,mem⟩ := non
    exact ⟨b,(H.mem_neighborFinset _ _).mp mem⟩
  have high (i j : S) (ne : i≠j) : d ≤ H.degree i ∨ d ≤ H.degree j := by
    have ci := cost (G:=G) T i
    have cj := cost (G:=G) T j
    change G.degree i.val ≤ H.degree i + T.card at ci
    change G.degree j.val ≤ H.degree j + T.card at cj
    rcases pair i.val j.val (fun eq => ne (Subtype.ext eq)) with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨b,P,hp,len⟩ := Graph189RootedOneLow.rooted_path a' has high
  let e := Embedding.induce (G:=G) S
  let Q := P.map e.toHom
  have path : Q.IsPath := hp.map e.injective
  have miss (v : V) (hv : v∈T) : v∉Q.support := by
    intro hh
    change v∈(P.map e.toHom).support at hh
    rw [Walk.support_map] at hh
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hh
    exact w.property hv
  have bc : b.val ≠ c := fun eq => b.property (eq ▸ inT)
  let edge : G.Adj (e.toHom b) c := hub b.val bc
  refine ⟨Q.concat edge,path.concat (miss c inT) edge,?_,?_⟩
  · change d+2 ≤ (Q.concat edge).support.length
    rw [Walk.length_support,Walk.length_concat]
    change d+2 ≤ (P.map e.toHom).length+1+1
    rw [Walk.length_map]
    rw [Walk.length_support] at len
    omega
  · intro v hv ne hit
    change v∈(Q.concat edge).support at hit
    rw [Walk.support_concat] at hit
    rcases List.mem_append.mp hit with h|h
    · exact miss v hv h
    · exact ne (by simpa using h)
theorem universal_paths (c : V) (hub : ∀ a, a≠c → G.Adj a c) {l : ℕ}
    (three : 3 ≤ l) (positive : ∀ v, 3 ≤ G.degree v)
    (pair : ∀ a b : V, a≠b → l-1 ≤ G.degree a ∨ l-1 ≤ G.degree b)
    (a b : V) (ne : a≠b) : ∃ q : G.Walk a b, q.IsPath ∧ l ≤ q.support.length := by
  classical
  have into (u : V) (away : u≠c) : ∃ q : G.Walk u c, q.IsPath ∧ l ≤ q.support.length := by
    obtain ⟨q,hq,len,_⟩ := reach_hub c hub {c} (by simp) u (by simpa using away) (d:=l-2)
      (by intro v; have := positive v; simp; omega)
      (by intro i j diff; have := pair i j diff; simp only [card_singleton]; omega)
    exact ⟨q,hq,by omega⟩
  by_cases bRoot : b=c
  · subst b; exact into a ne
  by_cases aRoot : a=c
  · subst a
    obtain ⟨q,hq,len⟩ := into b bRoot
    exact ⟨q.reverse,hq.reverse,by simpa using len⟩
  let T : Finset V := {c,b}
  have distinct : c≠b := fun eq => bRoot eq.symm
  have ct : T.card=2 := by simp [T,distinct]
  obtain ⟨q,hq,len,avoid⟩ := reach_hub c hub T (by simp [T]) a (by simp [T,aRoot,ne])
    (d:=l-3) (by intro v; have := positive v; omega)
    (by intro i j diff; have := pair i j diff; omega)
  have cb := (hub b bRoot).symm
  refine ⟨q.concat cb,hq.concat (avoid b (by simp [T]) bRoot) cb,?_⟩
  rw [Walk.length_support,Walk.length_concat]
  rw [Walk.length_support] at len
  omega
theorem linked (c : V) (hub : ∀ a, a≠c → G.Adj a c) {l : ℕ}
    (size : l+1 ≤ Fintype.card V) (three : 3 ≤ l) (positive : ∀ v, 3 ≤ G.degree v)
    (pair : ∀ a b : V, a≠b → l-1 ≤ G.degree a ∨ l-1 ≤ G.degree b) :
    Graph189LinkedExterior.Linked G l := by
  classical
  refine ⟨univ,by simpa using size,?_⟩
  intro a _ b _ ne
  obtain ⟨q,hq,len⟩ := universal_paths c hub three positive pair a b ne
  exact ⟨q,hq,len,fun v _ => mem_univ v⟩
end Graph189UniversalLinked
end

section
open SimpleGraph Finset
namespace Graph189LinkedRoot
theorem small_root_linked {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {a b : V} (p : H.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : H.Walk u v, r.IsPath → r.length ≤ p.length)
    (x : V) (outside : x∉p.support) (high : V→Prop) (hx : high x)
    (atMostOne : ∀ i j, i≠j → high i ∨ high j) {k δ l : ℕ}
    (hd : ∀ v, high v → k ≤ H.degree v+1) (md : ∀ v, δ ≤ H.degree v+1)
    (cap : (univ.filter (fun z => H.dist x z=2)).card ≤ k)
    (three : 3 ≤ l) (size : l≤(H.neighborFinset x \ p.support.toFinset).card)
    (highRoom : l-1+(H.neighborFinset x \ p.support.toFinset).card+2 ≤ k)
    (lowRoom : 3+(H.neighborFinset x \ p.support.toFinset).card+2 ≤ δ) :
    Graph189LinkedExterior.Linked (H.induce {z | z∉p.support.toFinset}) l := by
  classical
  let X := window H p.support.toFinset x
  let K := H.induce (X : Set V)
  let c : X := ⟨x,mem_insert_self _ _⟩
  have degs := window_degrees H p hp longest x outside high hx hd md cap three size highRoom lowRoom
  have hub (y : X) (ne : y≠c) : K.Adj y c := by
    exact (window_adj H p.support.toFinset y.property (fun eq => ne (Subtype.ext eq))).symm
  have many : l+1 ≤ Fintype.card X := by
    rw [Fintype.card_coe,window_card]; omega
  have paired (i j : X) (ne : i≠j) : l-1 ≤ K.degree i ∨ l-1 ≤ K.degree j := by
    rcases atMostOne i.val j.val (fun eq => ne (Subtype.ext eq)) with ih|jh
    · exact Or.inl ((degs i).2 ih)
    · exact Or.inr ((degs j).2 jh)
  have linked := Graph189UniversalLinked.linked (G:=K) c hub many three
    (fun v => (degs v).1) paired
  let T := {z : V | z∉p.support.toFinset}
  let embed : K →g H.induce T := {
    toFun := fun y => ⟨y.val,window_outside H p.support.toFinset
      (fun h => outside (List.mem_toFinset.mp h)) y.property⟩
    map_rel' := fun h => h }
  apply Graph189LinkedExterior.map embed _ linked
  intro i j ij
  exact Subtype.ext (congrArg (fun y : T => y.val) ij)
end Graph189LinkedRoot
end

section
namespace Graph189DeletionLinked
open SimpleGraph Finset Graph189ExteriorGap
theorem exterior {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → q.length ≤ p.length)
    (edge : ∃ a ∉ p.support, ∃ b ∉ p.support, G.Adj a b)
    (high : V→Prop) (pair : ∀ i j, i≠j → high i ∨ high j)
    {k d l : ℕ} (hd : ∀ x, high x → k ≤ G.degree x+1) (minimum : ∀ x, d ≤ G.degree x+1)
    (cap : ∀ x, (univ.filter (fun y => G.dist x y=2)).card ≤ k)
    (three : 3 ≤ l) (ratio : 3*l ≤ k+2) (low : 2*l+2 ≤ d) (gap : k+6≤2*d) :
    Graph189LinkedExterior.Linked (G.induce {x | x∉p.support.toFinset}) l := by
  classical
  let q (x : V) := (G.neighborFinset x \ p.support.toFinset).card
  have sum (x y : V) (xo : x∉p.support) (yo : y∉p.support) (xy : G.Adj x y) :
      G.degree x+G.degree y ≤ k+2*q x := by
    have c := cross_contact_degree p hp longest xo yo xy (cap x)
    have s := card_sdiff_add_card_inter (G.neighborFinset x) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree] at s
    dsimp [q]
    omega
  have minTwo (x y : V) (xo : x∉p.support) (yo : y∉p.support) (xy : G.Adj x y) : 2 ≤ q x := by
    have h := sum x y xo yo xy
    have xdeg := minimum x
    have ydeg := minimum y
    omega
  by_cases small : ∃ x ∉ p.support, high x ∧ (∃ y ∉ p.support, G.Adj x y) ∧ q x < 2*l-2
  · obtain ⟨x,xo,hx,⟨y,yo,xy⟩,short⟩ := small
    obtain ⟨z,zo,hz,xz⟩ := Graph189HighExteriorLinked.high_neighbor p high pair x (minTwo x y xo yo xy)
    have cnt := sum x z xo zo xz
    have xd := hd x hx
    have zd := hd z hz
    exact Graph189LinkedRoot.small_root_linked p hp longest x xo high hx pair hd minimum (cap x) three
      (show l ≤ q x by omega) (show l-1+q x+2 ≤ k by omega) (show 3+q x+2 ≤ d by omega)
  · have seeded : ∃ a ∉ p.support, ∃ b ∉ p.support, high a ∧ high b ∧ G.Adj a b := by
      obtain ⟨a,ao,b,bo,ab⟩ := edge
      rcases pair a b ab.ne with ha|hb
      · obtain ⟨z,zo,hz,az⟩ := Graph189HighExteriorLinked.high_neighbor p high pair a (minTwo a b ao bo ab)
        exact ⟨a,ao,z,zo,ha,hz,az⟩
      · obtain ⟨z,zo,hz,bz⟩ := Graph189HighExteriorLinked.high_neighbor p high pair b (minTwo b a bo ao ab.symm)
        exact ⟨b,bo,z,zo,hb,hz,bz⟩
    apply Graph189HighExteriorLinked.high_cycle p high pair seeded three
    intro x xo hx y yo xy
    by_contra! bad
    exact small ⟨x,xo,hx,⟨y,yo,xy⟩,bad⟩
end Graph189DeletionLinked
end
