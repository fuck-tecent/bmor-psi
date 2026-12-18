import Conjectures.Erdos.P813.Group05

section
/- Passing to any smaller order by taking an induced subgraph. The supply
   sizes are a geometric progression, so rounding up costs only a constant
   in the requested big-O estimate. -/
open Filter Asymptotics Finset SimpleGraph
namespace PL567
namespace Upper813

variable {V : Type} {G : SimpleGraph V} {t n : ℕ}

private theorem safe_restrict (s : Safe G) (f : Fin n ↪ V) : Safe (G.comap f) := by
  have lift {x y : Fin n} (h : D (G.comap f) x y) : D G (f x) (f y) := by
    obtain ⟨a,b,p⟩ := h
    exact ⟨f a,f b,p.root,p.xa,p.xb,p.ya,p.yb,f.injective.ne p.ne⟩
  exact ⟨fun _ _ d => s.1 (lift d),fun _ _ _ d e => s.2 (lift d) (lift e)⟩

theorem smaller [Fintype V] (s : Safe G) (r : Sparse G t) (hn : n ≤ Fintype.card V) :
    h813 n ≤ t := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using hn)
  let H := G.comap f
  have seven : EverySevenHasTriangle Hᶜ :=
    fun _ hs => (safe_restrict s f).seven hs
  have bound : h813 n ≤ Hᶜ.cliqueNum := Nat.sInf_le
    (show Hᶜ.cliqueNum ∈ {k : ℕ | ∃ F : SimpleGraph (Fin n), EverySevenHasTriangle F ∧
      F.cliqueNum = k} from ⟨Hᶜ,seven,rfl⟩)
  refine bound.trans ?_
  by_contra! ht
  obtain ⟨T,hT⟩ := exists_isNClique_cliqueNum (G := Hᶜ)
  have hsize : t ≤ (T.image f).card := by
    rw [card_image_of_injective _ f.injective, hT.2]
    exact ht.le
  obtain ⟨x,hx,y,hy,hxy⟩ := r _ hsize
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact ((H.compl_adj a b).mp (hT.1 ha hb (fun e => hxy.ne (congrArg f e)))).2 hxy

private theorem geometric (b : ℕ) (hb : 1 < b) (a : ℝ) (ha : 0 ≤ a)
    (supply : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ b^k →
        (h813 n : ℝ) ≤ 2 * ((b^k : ℕ) : ℝ)^a) :
    (fun n : ℕ => (h813 n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^a) := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp supply
  refine IsBigO.of_bound (2 * (b : ℝ)^a) ?_
  filter_upwards [eventually_gt_atTop (b^k₀)] with n hn
  have lob : StrictMono (fun k : ℕ => b^k) := pow_right_strictMono₀ hb
  have h : ∃ k : ℕ, n ≤ b^k :=
    (lob.tendsto_atTop.eventually (eventually_ge_atTop n)).exists
  let k := Nat.find h
  have cap : n ≤ b^k := Nat.find_spec h
  have gt : k₀ < k := lob.lt_iff_lt.mp (lt_of_lt_of_le hn cap)
  have prev : b^(k-1) < n := lt_of_not_ge (Nat.find_min h (show k-1 < k by omega))
  have lim : b^k ≤ b*n := by
    calc
      b^k = b^(k-1+1) := congrArg (fun i => b^i) (by omega)
      _ = b*b^(k-1) := by rw [pow_succ,mul_comm]
      _ ≤ b*n := Nat.mul_le_mul_left _ prev.le
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ h813 n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]
  apply (hk₀ k gt.le n cap).trans
  rw [mul_assoc,←Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast lim) ha) (by norm_num)

end Upper813

theorem upper813 (supply : ∀ᶠ k : ℕ in atTop,
    let q := (2 : ℕ)^(208*k)
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = Scale.N q ∧ Safe G ∧ Sparse G (Scale.t q)) :
    ∃ c₂ > (0 : ℝ), (fun n : ℕ => (h813 n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 / 2 - c₂ : ℝ)) := by
  let b : ℕ := ((2:ℕ)^208)^672
  have hb : 1 < b := one_lt_pow₀ (one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (by decide : (208:ℕ) ≠ 0)) (by decide : (672:ℕ) ≠ 0)
  refine ⟨Scale.eta/672,by norm_num [Scale.eta],
    Upper813.geometric b hb _ (by norm_num [Scale.eta]) ?_⟩
  filter_upwards [supply] with k h
  let q := (2:ℕ)^(208*k)
  obtain ⟨V,inst,G,card,s,r⟩ := h
  letI : Fintype V := inst
  have hpow : Scale.N q = b^k := by
    unfold q b
    rw [Scale.N_eq,pow_mul,←pow_mul,Nat.mul_comm k 672,pow_mul]
  intro n hn
  have nV : n ≤ Fintype.card V := hn.trans (by rw [card,hpow])
  have small := Upper813.smaller s r nV
  calc
    (h813 n : ℝ) ≤ (Scale.t q : ℝ) := by exact_mod_cast small
    _ ≤ 2 * Scale.x q := Scale.t_le_two (Nat.one_le_pow _ _ (by decide))
    _ = 2 * ((b^k : ℕ) : ℝ)^(1/2 - Scale.eta/672 : ℝ) := by
      rw [←hpow,Scale.N_eq,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      unfold Scale.x
      congr 2
      push_cast
      ring

end PL567
end

section
/- Local triangle condition, lower bound. We work in the complement.
   Instead of choosing an expansion threshold, we count closed
   two-neighbourhoods. A greedy packing supplies the cubic moment. -/
open Finset SimpleGraph
open scoped Classical
namespace PL567.Lower
noncomputable section
variable {V : Type} {G : SimpleGraph V} {a d s : ℕ} {X Y : Finset V}

def Sep (G : SimpleGraph V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y

def Cap (G : SimpleGraph V) (a : ℕ) (X : Finset V) :=
  ∀ I ⊆ X, Sep G I → I.card ≤ a

def Clear (G : SimpleGraph V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, G.Adj x y → G.Adj x z → ¬G.Adj y z

def near (G : SimpleGraph V) (X : Finset V) (x : V) :=
  X.filter (G.Adj x)

def ball (G : SimpleGraph V) (X : Finset V) (x : V) :=
  X.filter fun z => z=x ∨ G.Adj x z ∨ ∃ w ∈ X, G.Adj x w ∧ G.Adj w z

lemma Cap.restrict (u : Cap G a X) (h : Y ⊆ X) : Cap G a Y :=
  fun I i e => u I (i.trans h) e

lemma near_mono (h : Y ⊆ X) (x : V) : near G Y x ⊆ near G X x :=
  fun _ e => mem_filter.mpr ⟨h (mem_filter.mp e).1,(mem_filter.mp e).2⟩

lemma Clear.sep (f : Clear G X) {x : V} (hx : x ∈ X) : Sep G (near G X x) := by
  intro y hy z hz
  obtain ⟨iy,ay⟩ := mem_filter.mp hy
  obtain ⟨iz,az⟩ := mem_filter.mp hz
  exact f x hx y iy z iz ay az

lemma Cap.count (u : Cap G a X) (deg : ∀ x ∈ X, (near G X x).card ≤ d) :
    X.card ≤ a * (d+1) := by
  let L := X.powerset.filter (Sep G)
  have h : L.Nonempty := ⟨∅,by simp [L,Sep]⟩
  obtain ⟨I,hi,best⟩ := L.exists_max_image card h
  obtain ⟨si,ei⟩ := mem_filter.mp hi
  have sub := mem_powerset.mp si
  have cover : X ⊆ I.biUnion (fun x => insert x (near G X x)) := by
    intro y hy
    by_contra hn
    have ny : y ∉ I := fun m => hn (mem_biUnion.mpr ⟨y,m,mem_insert_self ..⟩)
    have na (x : V) (m : x ∈ I) : ¬G.Adj x y :=
      fun e => hn (mem_biUnion.mpr ⟨x,m,mem_insert_of_mem (mem_filter.mpr ⟨hy,e⟩)⟩)
    have ne : Sep G (insert y I) := by
      intro i ii' j jj'
      rcases mem_insert.mp ii' with rfl|ii <;> rcases mem_insert.mp jj' with rfl|jj
      · exact fun e => e.ne rfl
      · exact fun e => na _ jj e.symm
      · exact na _ ii
      · exact ei _ ii _ jj
    have z := best (insert y I)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),ne⟩)
    rw [card_insert_of_notMem ny] at z
    omega
  apply (card_le_card cover).trans
  exact (card_biUnion_le_card_mul I _ (d+1) fun x hx =>
    (card_insert_le ..).trans (Nat.add_le_add_right (deg x (sub hx)) _)).trans
      (Nat.mul_le_mul_right _ (u I sub ei))

lemma Cap.clear (u : Cap G a X) (f : Clear G X) : X.card ≤ a * (a+1) :=
  u.count fun _ hx => u _ (filter_subset ..) (f.sep hx)

lemma cubic_aux (f : Clear G X) (sub : Y ⊆ X) (u : Cap G a Y)
    (h : ∀ x ∈ Y, (ball G X x).card ≤ s) : Y.card^2 ≤ 4 * a^2 * s := by
  induction a using Nat.strong_induction_on generalizing Y with
  | ind a ih =>
    by_cases empty : Y.Nonempty
    · obtain ⟨x,hx,best⟩ := Y.exists_max_image (fun z => (near G Y z).card) empty
      have bound := u.count best
      obtain ⟨I,hi,ci,ne,sep,si⟩ : ∃ I : Finset V, I ⊆ Y ∧
          (near G Y x).card + 1 ≤ 2 * I.card ∧ 0 < I.card ∧ Sep G I ∧
          (∀ y ∈ I, y=x ∨ G.Adj x y) := by
        by_cases e : (near G Y x).card = 0
        · exact ⟨{x},singleton_subset_iff.mpr hx,by simp [e],by simp,by simp [Sep],
            by simp⟩
        · refine ⟨near G Y x, filter_subset ..,by omega, by omega, ?_,
            fun _ m => Or.inr (mem_filter.mp m).2⟩
          exact fun _ m _ l => f.sep (sub hx) _ (near_mono sub x m) _ (near_mono sub x l)
      let R := Y \ ball G X x
      have ry : R ⊆ Y := sdiff_subset
      have na (y : V) (m : y ∈ I) (z : V) (l : z ∈ R) : ¬G.Adj y z := by
        intro e
        apply (mem_sdiff.mp l).2
        refine mem_filter.mpr ⟨sub (ry l),?_⟩
        rcases si y m with rfl|ex
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ⟨y,sub (hi m),ex,e⟩)
      have cr : Cap G (a-I.card) R := by
        intro J sj ej
        have disj : Disjoint I J := by
          apply Finset.disjoint_left.mpr
          intro z iz jz
          apply (mem_sdiff.mp (sj jz)).2
          exact mem_filter.mpr ⟨sub (hi iz),(si z iz).imp_right Or.inl⟩
        have un : Sep G (I ∪ J) := by
          intro y m' z l'
          rcases mem_union.mp m' with m|m <;> rcases mem_union.mp l' with l|l
          · exact sep _ m _ l
          · exact na _ m _ (sj l)
          · exact fun e => na _ l _ (sj m) e.symm
          · exact ej _ m _ l
        have t := u _ (union_subset hi (sj.trans ry)) un
        rw [card_union_of_disjoint disj] at t
        omega
      have ia := u I hi sep
      have r := ih (a-I.card) (by omega) (ry.trans sub) cr (fun y l => h _ (ry l))
      have dy : Y.card ≤ R.card + s := by
        have hh := h x hx
        have hy : Y.card ≤ R.card + (ball G X x).card := card_le_card_sdiff_add_card
        exact hy.trans (Nat.add_le_add_left hh _)
      have rr := card_le_card ry
      have w : Y.card ≤ a * (2 * I.card) := bound.trans (Nat.mul_le_mul_left a ci)
      have t : (a-I.card)^2 + a * I.card ≤ a^2 := by
        have v := Nat.mul_le_mul_left (a-I.card) (show a-I.card ≤ a by omega)
        have e := Nat.mul_sub_left_distrib a a I.card
        have g := Nat.sub_add_cancel ia
        nlinarith
      linarith only [r,Nat.mul_le_mul_right (4*s) t,Nat.mul_le_mul_right (Y.card+R.card) dy,
        Nat.mul_le_mul_right s rr,Nat.mul_le_mul_right (2*s) w]
    · simp [not_nonempty_iff_eq_empty.mp empty]

lemma cubic (f : Clear G X) (u : Cap G a X) (ha : 0 < a) :
    X.card^3 ≤ 32*a^2 * ∑ x ∈ X, (ball G X x).card := by
  let s := X.card^2 / (16*a^2)
  let Y := X.filter (fun x => (ball G X x).card ≤ s)
  have sub : Y ⊆ X := filter_subset ..
  have k := cubic_aux f sub (u.restrict sub) (s := s) (fun _ h => (mem_filter.mp h).2)
  have l : (2*Y.card)^2 ≤ X.card^2 := by
    linarith only [k, show s * (16*a^2) ≤ X.card^2 from Nat.div_mul_le_self ..]
  have j : 2 * Y.card ≤ X.card := by nlinarith
  have t : X.card ≤ 2 * (X \ Y).card := by rw [card_sdiff_of_subset sub]; omega
  have v : ∑ _ ∈ X \ Y, X.card^2 ≤ ∑ x ∈ X \ Y, 16*a^2*(ball G X x).card := by
    apply sum_le_sum
    intro x hx
    have m := mem_sdiff.mp hx
    have p : s < (ball G X x).card :=
      lt_of_not_ge (fun e => m.2 (mem_filter.mpr ⟨m.1,e⟩))
    exact le_of_lt ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 16*a^2)).mp p |>.trans_eq
      (mul_comm ..))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at v
  have w := v.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
    (sdiff_subset : X \ Y ⊆ X)))
  linarith only [w,Nat.mul_le_mul_right (X.card^2) t]

lemma outer (u : Cap G a X) (ha : 0 < a) (nx : 4*a ≤ X.card) :
    X.card^4 ≤ 128*a^3 * ∑ x ∈ X, (near G X x).card^3 := by
  let d := X.card / (4*a)
  let Y := X.filter (fun x => (near G X x).card ≤ d)
  have sub : Y ⊆ X := filter_subset ..
  have k := (u.restrict sub).count (d:=d) fun x hx =>
    (card_le_card (near_mono sub x)).trans (mem_filter.mp hx).2
  have j : 2 * Y.card ≤ X.card := by
    linarith only [k,nx,show d*(4*a) ≤ X.card from Nat.div_mul_le_self ..]
  have t : X.card ≤ 2 * (X \ Y).card := by rw [card_sdiff_of_subset sub]; omega
  have v : ∑ _ ∈ X \ Y, X.card^3 ≤ ∑ x ∈ X \ Y, (near G X x).card^3 * (4*a)^3 := by
    apply sum_le_sum
    intro x hx
    have m := mem_sdiff.mp hx
    have p : d < (near G X x).card :=
      lt_of_not_ge (fun e => m.2 (mem_filter.mpr ⟨m.1,e⟩))
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*a)).mp p).le _
  rw [sum_const,nsmul_eq_mul,← sum_mul] at v
  have w := v.trans (Nat.mul_le_mul_right _ (sum_le_sum_of_subset
    (sdiff_subset : X \ Y ⊆ X)))
  linarith only [w,Nat.mul_le_mul_right (X.card^3) t]

end
end PL567.Lower
end

section
/- The local condition forbids a K4 disjoint from a triangle,
   and forbids the seven-vertex spindle. -/
open SimpleGraph Finset
open scoped Classical
namespace PL567.Lower
noncomputable section
variable {V : Type} {G : SimpleGraph V}

def NoFour (G : SimpleGraph V) :=
  ∀ ⦃a b x y⦄, Pages G a b x y → ¬G.Adj x y

def NoCross (G : SimpleGraph V) :=
  ∀ ⦃a b c d x y v⦄, Pages G a b x v → Pages G c d y v → G.Adj x y →
    a=c ∨ a=d ∨ b=c ∨ b=d

lemma NoFour.clear (f : NoFour G) (X : Finset V) (v : V) : Clear G (near G X v) := by
  intro x hx y hy z hz xy xz yz
  have vx := (mem_filter.mp hx).2
  have vy := (mem_filter.mp hy).2
  have vz := (mem_filter.mp hz).2
  exact f ⟨vx,vy.symm,xy.symm,vz.symm,xz.symm,yz.ne⟩ yz

lemma one_meet [DecidableEq V] {A I : Finset V} (t : Gᶜ.IsNClique 3 I) (p : G.IsClique A) :
    (I ∩ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨ix,ax⟩ := mem_inter.mp hx
  obtain ⟨iy,ay⟩ := mem_inter.mp hy
  by_contra h
  exact (compl_adj .. |>.mp (t.isClique ix iy h)).2 (p ax ay h)

lemma two_meet [DecidableEq V] {A B I : Finset V} (t : Gᶜ.IsNClique 3 I) (p : G.IsClique A)
    (q : G.IsClique B) (s : I ⊆ A ∪ B) : False := by
  have sub : I ⊆ I ∩ A ∪ I ∩ B := by
    intro x hx
    exact mem_union.mpr ((mem_union.mp (s hx)).imp (fun m => mem_inter.mpr ⟨hx,m⟩)
      (fun m => mem_inter.mpr ⟨hx,m⟩))
  have v := (card_le_card sub).trans (card_union_le ..)
  have w := one_meet t p
  have l := one_meet t q
  have u := t.card_eq
  omega

variable {n : ℕ} {Dg : SimpleGraph (Fin n)}

lemma if_four (h : EverySevenHasTriangle Dgᶜ) (f : ¬NoFour Dg) :
    ∃ X : Finset (Fin n), Clear Dg X ∧ n ≤ X.card + 4 := by
  unfold NoFour at f
  push Not at f
  obtain ⟨a,b,x,y,p,xy⟩ := f
  let A : Finset (Fin n) := {x,y,a,b}
  have cA : A.card = 4 := by
    simp [A,xy.ne,p.xa.ne,p.xb.ne,p.ya.ne,p.yb.ne,p.root.ne]
  have q : Dg.IsClique (A : Set _) := by
    have yb := (is3Clique_triple_iff.mpr ⟨p.ya,p.yb,p.root⟩).isClique
    unfold A
    rw [coe_insert,isClique_insert]
    exact ⟨yb, by simp [xy,p.xa,p.xb]⟩
  refine ⟨univ \ A, ?_, by simp [card_sdiff_of_subset (subset_univ A),cA]; omega⟩
  intro i hi j hj k hk ij ik jk
  have cr := is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩
  have ds : Disjoint A ({i,j,k} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl
    · exact (mem_sdiff.mp hi).2 hz
    · exact (mem_sdiff.mp hj).2 hz
    · exact (mem_sdiff.mp hk).2 hz
  obtain ⟨I,s,t⟩ := h (A ∪ {i,j,k})
    (by rw [card_union_of_disjoint ds,cA,cr.card_eq])
  exact two_meet t q cr.isClique s

lemma forbid (h : EverySevenHasTriangle Dgᶜ) (f : NoFour Dg) : NoCross Dg := by
  intro a b c d x y v p q xy
  by_contra! ne
  have xv := f p
  have yv := f q
  let A : Finset (Fin n) := {x,a,b}
  let B : Finset (Fin n) := {y,c,d}
  have tA : Dg.IsNClique 3 A := is3Clique_triple_iff.mpr ⟨p.xa,p.xb,p.root⟩
  have tB : Dg.IsNClique 3 B := is3Clique_triple_iff.mpr ⟨q.xa,q.xb,q.root⟩
  have xc : x ≠ c := fun e => xv (e.symm ▸ q.ya.symm)
  have xd : x ≠ d := fun e => xv (e.symm ▸ q.yb.symm)
  have ay : a ≠ y := fun e => yv (e ▸ p.ya.symm)
  have by' : b ≠ y := fun e => yv (e ▸ p.yb.symm)
  have ds : Disjoint A B := by
    simp [A,B,xy.ne.symm,xc.symm,xd.symm,ay.symm,by'.symm,ne.1.symm,ne.2.1.symm,ne.2.2.1.symm,ne.2.2.2.symm]
  have nv : v ∉ A ∪ B := by
    simp [A,B,p.ne.symm,p.ya.ne,p.yb.ne,q.ne.symm,q.ya.ne,q.yb.ne]
  obtain ⟨I,s,t⟩ := h (insert v (A ∪ B))
    (by rw [card_insert_of_notMem nv,card_union_of_disjoint ds,tA.card_eq,tB.card_eq])
  by_cases vi : v ∈ I
  · have vm (a : Fin n) (e : Dg.Adj v a) : a ∉ I :=
      fun m => (compl_adj .. |>.mp (t.isClique vi m e.ne)).2 e
    have sub : I ⊆ {v,x,y} := by
      intro z hz
      have w := s hz
      simp only [A,B,mem_insert,mem_union,mem_singleton] at w ⊢
      rcases w with h'|((h'|h'|h')|(h'|h'|h'))
      · exact .inl h'
      · exact .inr (.inl h')
      · exact (vm _ p.ya (h' ▸ hz)).elim
      · exact (vm _ p.yb (h' ▸ hz)).elim
      · exact .inr (.inr h')
      · exact (vm _ q.ya (h' ▸ hz)).elim
      · exact (vm _ q.yb (h' ▸ hz)).elim
    have eq := eq_of_subset_of_card_le sub (by rw [t.card_eq]; simp [p.ne.symm,q.ne.symm,xy.ne])
    exact (compl_adj .. |>.mp (t.isClique (by simp [eq]) (by simp [eq]) xy.ne)).2 xy
  · exact two_meet t tA.isClique tB.isClique fun z hz =>
      (mem_insert.mp (s hz)).resolve_left (fun e => vi (e ▸ hz))

end
end PL567.Lower
end

section
/- Extenders and their incident root vertices. The local extension
   method follows Bucić and Sudakov; for the weaker exponent needed here,
   a triangle with three extenders already bounds each support by four. -/
open SimpleGraph Finset
open scoped Classical
namespace PL567.Lower
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a : ℕ} {v x y z i j : V}

def N (G : SimpleGraph V) (v : V) := near G univ v

lemma memN : x ∈ N G v ↔ G.Adj v x := by simp [N,near]

lemma common (f : NoFour G) (cap : Cap G a univ) (e : G.Adj i j) :
    (N G i ∩ N G j).card ≤ a := by
  apply cap _ (subset_univ _)
  intro m hm n hn h
  obtain ⟨mi,mj⟩ := mem_inter.mp hm
  obtain ⟨ni,nj⟩ := mem_inter.mp hn
  exact f ⟨e,(memN.mp mi).symm,(memN.mp mj).symm,
    (memN.mp ni).symm,(memN.mp nj).symm,h.ne⟩ h

def arm (G : SimpleGraph V) (v x : V) :=
  univ.filter (fun i => ∃ j, Pages G i j x v)

lemma mem_arm : i ∈ arm G v x ↔ ∃ j, Pages G i j x v := by simp [arm]

def ext (G : SimpleGraph V) (v : V) :=
  univ.filter (fun x => (arm G v x).Nonempty)

lemma mem_ext : x ∈ ext G v ↔ ∃ i j, Pages G i j x v := by
  simp [ext,Finset.Nonempty,mem_arm]

lemma arm_le (f : NoFour G) (cap : Cap G a univ) (v x : V) :
    (arm G v x).card ≤ a * (a+1) := by
  have sub : arm G v x ⊆ N G v := by
    intro i hi
    obtain ⟨_,p⟩ := mem_arm.mp hi
    exact memN.mpr p.ya
  exact (card_le_card sub).trans ((cap.restrict (subset_univ _)).clear (f.clear univ v))

lemma users (f : NoFour G) (cap : Cap G a univ) (vi : G.Adj v i) :
    (univ.filter (fun x => i ∈ arm G v x)).card ≤ a*a := by
  have sub : univ.filter (fun x => i ∈ arm G v x) ⊆
      (N G i ∩ N G v).biUnion (fun j => N G i ∩ N G j) := by
    intro x hx
    obtain ⟨j,p⟩ := mem_arm.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨memN.mpr p.root,memN.mpr p.yb⟩,
      mem_inter.mpr ⟨memN.mpr p.xa.symm,memN.mpr p.xb.symm⟩⟩
  refine (card_le_card sub).trans ?_
  exact (card_biUnion_le_card_mul (N G i ∩ N G v) (fun j => N G i ∩ N G j) a fun j hj =>
    common f cap (memN.mp (mem_inter.mp hj).1)).trans
      (Nat.mul_le_mul_right _ (common f cap vi.symm))

lemma ext_card (f : NoFour G) (cross : NoCross G) (cap : Cap G a univ) (v : V) :
    (ext G v).card ≤ a * (a*a + a*a + 1) := by
  apply (cap.restrict (subset_univ _)).count
  intro x hx
  obtain ⟨i,j,p⟩ := mem_ext.mp hx
  let U := fun i => univ.filter (fun z => i ∈ arm G v z)
  have sub : near G (ext G v) x ⊆ U i ∪ U j := by
    intro y hy
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    obtain ⟨b,c,q⟩ := mem_ext.mp hy
    have hb : y ∈ U b := mem_filter.mpr ⟨mem_univ _,mem_arm.mpr ⟨c,q⟩⟩
    have hc : y ∈ U c := mem_filter.mpr ⟨mem_univ _,mem_arm.mpr
      ⟨b,⟨q.root.symm,q.xb,q.xa,q.yb,q.ya,q.ne⟩⟩⟩
    apply mem_union.mpr
    rcases cross p q xy with h|h|h|h
    · exact Or.inl (h.symm ▸ hb)
    · exact Or.inl (h.symm ▸ hc)
    · exact Or.inr (h.symm ▸ hb)
    · exact Or.inr (h.symm ▸ hc)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (users f cap p.ya) (users f cap p.yb)))

lemma live (f : NoFour G) (cross : NoCross G) (cap : Cap G a univ)
    (hx : x ∈ ext G v) (xy : G.Adj x y) : (arm G v y).card ≤ 2 * (a+1) := by
  obtain ⟨i,j,p⟩ := mem_ext.mp hx
  let U := fun i => insert i (N G i ∩ N G v)
  have sub : arm G v y ⊆ U i ∪ U j := by
    intro b hb
    obtain ⟨c,q⟩ := mem_arm.mp hb
    have hc : b ∈ U c := mem_insert_of_mem
      (mem_inter.mpr ⟨memN.mpr q.root.symm,memN.mpr q.ya⟩)
    apply mem_union.mpr
    rcases cross p q xy with h|h|h|h
    · exact Or.inl (by rw [h]; exact mem_insert_self ..)
    · exact Or.inl (h.symm ▸ hc)
    · exact Or.inr (by rw [h]; exact mem_insert_self ..)
    · exact Or.inr (h.symm ▸ hc)
  have hi : (U i).card ≤ a+1 := (card_insert_le ..).trans (Nat.add_le_add_right
    (common f cap p.ya.symm) 1)
  have hj : (U j).card ≤ a+1 := (card_insert_le ..).trans (Nat.add_le_add_right
    (common f cap p.yb.symm) 1)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add hi hj))

lemma triangle_arm (f : NoFour G) (cross : NoCross G)
    (hy : y ∈ ext G v) (hz : z ∈ ext G v)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    (arm G v x).card ≤ 4 := by
  obtain ⟨a,b,p⟩ := mem_ext.mp hy
  obtain ⟨c,d,q⟩ := mem_ext.mp hz
  have sub : arm G v x ⊆ {a,b,c,d} := by
    intro i hi
    obtain ⟨j,r⟩ := mem_arm.mp hi
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    have yj : G.Adj y j := by
      rcases cross r p xy with e|e|e|e
      · exact (h.1 e).elim
      · exact (h.2.1 e).elim
      · exact e.symm ▸ p.xa
      · exact e.symm ▸ p.xb
    have zj : G.Adj z j := by
      rcases cross r q xz with e|e|e|e
      · exact (h.2.2.1 e).elim
      · exact (h.2.2.2 e).elim
      · exact e.symm ▸ q.xa
      · exact e.symm ▸ q.xb
    exact f ⟨xy,xz.symm,yz.symm,r.xb.symm,yj.symm,zj.ne⟩ zj
  refine (card_le_card sub).trans ?_
  have i := card_insert_le a ({b,c,d} : Finset V)
  have j := card_insert_le b ({c,d} : Finset V)
  have k := card_insert_le c ({d} : Finset V)
  rw [card_singleton] at k
  omega

end
end PL567.Lower
end

section
open SimpleGraph Finset
open scoped Classical
namespace PL567.Lower
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a : ℕ}

lemma arm_sum (f : NoFour G) (cross : NoCross G) (cap : Cap G a univ)
    (ha : 1 ≤ a) (v : V) : ∑ x, (arm G v x).card ≤ 22*a^3 := by
  let P := ext G v
  let H := P.filter fun x => 5 ≤ (arm G v x).card
  let I := P.filter fun x => ¬∃ y ∈ P, G.Adj y x
  have sep : Sep G I := by
    intro x hx y hy e
    exact (mem_filter.mp hy).2 ⟨x,(mem_filter.mp hx).1,e⟩
  have ci := cap I (subset_univ _) sep
  have tri : Clear G H := by
    intro x hx y hy z hz xy xz yz
    have small := triangle_arm f cross (v:=v) (mem_filter.mp hy).1 (mem_filter.mp hz).1 xy xz yz
    exact (not_le.mpr (show 4 < 5 by decide)) ((mem_filter.mp hx).2.trans small)
  have ch := (cap.restrict (subset_univ H)).clear tri
  have cp : P.card ≤ a * (a*a + a*a + 1) := ext_card f cross cap v
  have count (x : V) (_ : x ∈ (univ : Finset V)) : (arm G v x).card ≤
      (if x ∈ P then 4 else 0) + (if x ∈ H then 2*(a+1) else 0) +
        (if x ∈ I then a*(a+1) else 0) := by
    by_cases xp : x ∈ P
    · by_cases hi : x ∈ I
      · rw [ite_eq_left hi]
        exact (arm_le f cap v x).trans (Nat.le_add_left ..)
      · have ex : ∃ y ∈ P, G.Adj y x := by
          by_contra hn
          exact hi (mem_filter.mpr ⟨xp,hn⟩)
        obtain ⟨y,hy,e⟩ := ex
        have t := live f cross cap hy e
        rw [ite_eq_left xp]
        by_cases hh : 5 ≤ (arm G v x).card
        · rw [ite_eq_left (show x ∈ H from mem_filter.mpr ⟨xp,hh⟩)]
          omega
        · omega
    · have z : (arm G v x).card = 0 := by
        by_contra! m
        exact xp (mem_filter.mpr ⟨mem_univ _,card_pos.mp (Nat.pos_of_ne_zero m)⟩)
      rw [z]; exact Nat.zero_le _
  refine (sum_le_sum count).trans ?_
  simp only [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have t2 : a ≤ a^2 := by nlinarith
  have t3 : a^2 ≤ a^3 := by nlinarith [Nat.mul_le_mul_left (a^2) ha]
  linarith only [Nat.mul_le_mul_right 4 cp,Nat.mul_le_mul_right (2*(a+1)) ch,
    Nat.mul_le_mul_right (a*(a+1)) ci,t2,t3]

lemma ball_sum (f : NoFour G) (cross : NoCross G) (cap : Cap G a univ)
    (ha : 1 ≤ a) (v : V) : ∑ u ∈ N G v, (ball G (N G u) v).card ≤ 26*a^3 := by
  have cover (u : V) (hu : u ∈ N G v) :
      ball G (N G u) v ⊆ insert v (N G v ∩ N G u) ∪ univ.filter (fun z => u ∈ arm G v z) := by
    intro z hz
    obtain ⟨iz,hz⟩ := mem_filter.mp hz
    apply mem_union.mpr
    by_cases h : z = v
    · exact .inl (mem_insert.mpr (.inl h))
    rcases hz with e|e|⟨w,iw,vw,wz⟩
    · exact (h e).elim
    · exact .inl (mem_insert_of_mem (mem_inter.mpr ⟨memN.mpr e,iz⟩))
    · exact .inr (mem_filter.mpr ⟨mem_univ _,mem_arm.mpr
        ⟨w,⟨memN.mp iw,(memN.mp iz).symm,wz.symm,memN.mp hu,vw,h⟩⟩⟩)
  have pts (u : V) (hu : u ∈ N G v) :
      (ball G (N G u) v).card ≤ a+1 + (univ.filter (fun z => u ∈ arm G v z)).card :=
    (card_le_card (cover u hu)).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (Nat.add_le_add_right (common f cap (memN.mp hu)) 1)) _))
  apply (sum_le_sum pts).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have sw : ∑ u : V, (univ.filter (fun z => u ∈ arm G v z)).card = ∑ z, (arm G v z).card := by
    have h (u : V) : (univ.filter (fun z => u ∈ arm G v z)).card =
        ∑ z : V, if u ∈ arm G v z then 1 else 0 := by rw [← sum_filter]; simp
    simp_rw [h]
    rw [sum_comm]
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have c := (cap.restrict (subset_univ (N G v))).clear (f.clear univ v)
  have t := (sum_le_sum_of_subset (subset_univ (N G v))
    (f:=fun u => (univ.filter (fun z => u ∈ arm G v z)).card)).trans
      (sw.le.trans (arm_sum f cross cap ha v))
  have t2 : a ≤ a^2 := by nlinarith
  have t3 : a^2 ≤ a^3 := by nlinarith [Nat.mul_le_mul_left (a^2) ha]
  linarith only [Nat.mul_le_mul_right (a+1) c,t,t2,t3]

lemma total (f : NoFour G) (cross : NoCross G) (cap : Cap G a univ)
    (ha : 1 ≤ a) : ∑ u, (N G u).card^3 ≤ 32*a^2 * (Fintype.card V * (26*a^3)) := by
  have row (u : V) (_ : u ∈ (univ : Finset V)) :
      (N G u).card^3 ≤ 32*a^2 * ∑ v ∈ N G u, (ball G (N G u) v).card :=
    cubic (f.clear univ u) (cap.restrict (subset_univ _)) ha
  apply (sum_le_sum row).trans
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  have swap : (∑ u, ∑ v ∈ N G u, (ball G (N G u) v).card) =
      ∑ v, ∑ u ∈ N G v, (ball G (N G u) v).card := by
    simp only [N,near,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    simp only [show G.Adj u v ↔ G.Adj v u from ⟨Adj.symm,Adj.symm⟩]
  rw [swap]
  simpa using sum_le_sum (s:=univ) (fun v _ => ball_sum f cross cap ha v)

end
end PL567.Lower
end

section
/- Aggregating the two cubic moments gives n^3 ≤ 5^8 α^8.
   Hence the lower exponent can be taken to be 3/8. -/
open Finset SimpleGraph Filter Asymptotics
open scoped Classical
namespace PL567.Lower
noncomputable section

lemma nat_bound {n a : ℕ} {G : SimpleGraph (Fin n)}
    (h : EverySevenHasTriangle Gᶜ) (cap : Cap G a univ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    n^3 ≤ 5^8*a^8 := by
  have easy (w : n ≤ 6*a^2) : n^3 ≤ 5^8*a^8 := by
    calc
      n^3 ≤ (6*a^2)^3 := Nat.pow_le_pow_left w _
      _ = 6^3 * a^6 := by rw [mul_pow,←pow_mul]
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ha (by decide))
  by_cases nf : NoFour G
  · by_cases sz : 4*a ≤ n
    · have u := outer cap ha (by simpa using sz)
      have w := total nf (forbid h nf) cap ha
      rw [card_univ,Fintype.card_fin] at u
      rw [Fintype.card_fin] at w
      have k := u.trans (Nat.mul_le_mul_left (128*a^3) w)
      apply Nat.le_of_mul_le_mul_right _ hn
      calc
        n^3*n = n^4 := by ring
        _ ≤ 128*a^3 * (32*a^2 * (n * (26*a^3))) := k
        _ = (128*32*26) * a^8 * n := by ring
        _ ≤ 5^8 * a^8 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    · apply easy
      nlinarith
  · obtain ⟨X,cl,size⟩ := if_four h nf
    have w := (cap.restrict (subset_univ X)).clear cl
    apply easy
    nlinarith

lemma scale {n a : ℕ} (h : n^3 ≤ 5^8*a^8) :
    (n : ℝ) ^ (1 / 3 + 1 / 24 : ℝ) ≤ 5 * (a : ℝ) := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp ?_
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1 / 3 + 1 / 24 : ℝ) * (8:ℕ) = (3:ℕ) by norm_num,
    Real.rpow_natCast,mul_pow]
  exact_mod_cast h

lemma minimal (n : ℕ) : ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧
    G.cliqueNum = h813 n := by
  unfold h813
  refine Nat.sInf_mem (s := {k : ℕ | ∃ G : SimpleGraph (Fin n),
      EverySevenHasTriangle G ∧ G.cliqueNum = k}) ?_
  refine ⟨_,⊤,?_,rfl⟩
  intro S hs
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
  exact ⟨T,sub,IsClique.top _,ct⟩

theorem bound : ∃ c₁ > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ))
    =O[atTop] (fun n : ℕ ↦ (h813 n : ℝ)) := by
  refine ⟨1 / 24,by norm_num,IsBigO.of_bound 5 ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨G,h,eq⟩ := minimal n
  have cap : Cap Gᶜ (h813 n) univ := by
    intro I _ p
    have t : G.IsClique I := by
      intro x hx y hy e
      by_contra no
      exact p x hx y hy ((G.compl_adj ..).mpr ⟨e,no⟩)
    exact t.card_le_cliqueNum.trans_eq eq
  have ha : 1 ≤ h813 n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    rw [←eq]
    exact (cliqueNum_ne_zero_of_finite G).pos
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ h813 n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact scale (nat_bound (by simpa using h) cap ha hn)

end
end PL567.Lower
end
