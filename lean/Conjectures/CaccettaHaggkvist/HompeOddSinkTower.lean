import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find

/- P. Hompe, https://arxiv.org/abs/1908.02902, Lemmas 1.1, 2.1, 2.2. -/
namespace OddTower
open Finset
open scoped Classical

variable {V : Type} {A : V → V → Prop} {p q i j a m : ℕ} {x y z : V}

def Walk (A : V → V → Prop) (d : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f d = y ∧ ∀ i < d, A (f i) (f (i + 1))

def Cycle (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def IndepLe (A : V → V → Prop) (a : ℕ) : Prop :=
  ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y) → S.card ≤ a

lemma edge (h : A x y) : Walk A 1 x y := by
  refine ⟨fun k => if k = 0 then x else y,by simp,by simp,?_⟩
  intro k hk
  have : k = 0 := by omega
  simpa [this] using h

lemma Walk.join (h : Walk A p x y) (t : Walk A q y z) : Walk A (p+q) x z := by
  obtain ⟨f,f0,fp,fh⟩ := h
  obtain ⟨g,g0,gq,gh⟩ := t
  let u := fun i : ℕ => if i < p then f i else g (i-p)
  have lo : ∀ i ≤ p, u i = f i := by
    intro i h
    by_cases a : i < p
    · exact ite_eq_left a
    · have : i = p := by omega
      simp [u,this,g0,fp]
  have hi : ∀ i, p ≤ i → u i = g (i-p) := fun _ h => ite_eq_right (by omega)
  refine ⟨u,(lo 0 (by omega)).trans f0,by rw [hi _ (by omega),Nat.add_sub_cancel_left,gq],?_⟩
  intro i h
  by_cases a : i < p
  · rw [lo _ (by omega),lo _ (by omega)]
    exact fh _ a
  · rw [hi _ (by omega),hi _ (by omega),show i+1-p=i-p+1 by omega]
    exact gh _ (by omega)

lemma segment {f : ℕ → V} (h : ∀ i < m, A (f i) (f (i+1)))
    (lo : i ≤ j) (hi : j ≤ m) : Walk A (j-i) (f i) (f j) := by
  refine ⟨fun t => f (i+t),by simp,?_,?_⟩
  · change f (i+(j-i)) = f j
    rw [show i+(j-i)=j by omega]
  intro t ht
  change A (f (i+t)) (f (i+(t+1)))
  rw [← Nat.add_assoc]
  exact h _ (by omega)

lemma diff {f : ℕ → V} (h : ∀ i < m, A (f i) (f (i+1)))
    (lo : i < j) (hi : j ≤ m) (e : f i = f j) : Walk A (j-i) (f i) (f i) := by
  have w := segment h lo.le hi
  rw [← e] at w
  exact w

lemma thin {f : ℕ → V} (h : ∀ i < m, A (f i) (f (i+1)))
    (bound : IndepLe A a)
    (back : ∀ x n, 0 < n → n ≤ 2*a+1 → ¬ Walk A n x x)
    (opt : ∀ n, 0 < n → n < m → ¬ Walk A n (f 0) (f m)) :
    m < 2*a := by
  by_contra long
  let g := fun i : ℕ => f (2*i)
  have sep : ∀ i j : ℕ, i < j → j ≤ a → g i ≠ g j ∧ ¬ A (g i) (g j) ∧ ¬ A (g j) (g i) := by
    intro i j ij ja
    dsimp only [g]
    refine ⟨fun e => back _ (2*j-2*i) (by omega) (by omega)
      (diff h (by omega) (by omega) e),?_,?_⟩
    · intro e
      have up := segment (i := 0) (j := 2*i) h (by omega) (by omega)
      have dn := segment (i := 2*j) (j := m) h (by omega) (by omega)
      exact opt (2*i-0+1+(m-2*j)) (by omega) (by omega) ((up.join (edge e)).join dn)
    intro e
    have mid := segment (i := 2*i) (j := 2*j) h (by omega) (by omega)
    exact back _ (2*j-2*i+1) (by omega) (by omega) (mid.join (edge e))
  have inj : Set.InjOn g (range (a+1)) := by
    intro i hi j hj eq
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    rcases lt_trichotomy i j with lt|r|gt
    · exact False.elim ((sep i j lt (by omega)).1 eq)
    · exact r
    · exact False.elim ((sep j i gt (by omega)).1 eq.symm)
  have small : ((range (a+1)).image g).card ≤ a := by
    apply bound
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    rcases lt_trichotomy i j with lt|r|gt
    · exact (sep i j lt (by omega)).2.1
    · exact False.elim (ne (congrArg g r))
    · exact (sep j i gt (by omega)).2.2
  rw [card_image_of_injOn inj,card_range] at small
  omega

lemma extract (free : ∀ x, ¬ A x x)
    (h : ∃ n, 0 < n ∧ ∃ x, Walk A n x x) :
    2 ≤ Nat.find h ∧ Cycle A (Nat.find h) := by
  let m := Nat.find h
  obtain ⟨hm,x,f,hf,fx,hw⟩ := Nat.find_spec h
  change 0 < m at hm
  change f m = x at fx
  change ∀ i < m, A (f i) (f (i+1)) at hw
  have opt : ∀ y n, 0 < n → n < m → ¬ Walk A n y y := by
    intro y n hn hnm w
    have : m ≤ n := Nat.find_min' h ⟨hn,y,w⟩
    omega
  have two : 2 ≤ m := by
    by_contra no
    have t := hw 0 hm
    rw [show 0+1=m by omega,fx,hf] at t
    exact free x t
  have different : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j lo hi eq
    exact opt _ (j-i) (by omega) (by omega) (diff hw lo hi.le eq)
  refine ⟨two,fun i => f i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|r|gt
    · exact False.elim (different _ _ lt j.isLt eq)
    · exact r
    · exact False.elim (different _ _ gt i.isLt eq.symm)
  intro i
  change A (f i.val) (f ((i.val+1) % m))
  have t := hw _ i.isLt
  by_cases b : i.val+1 < m
  · rw [Nat.mod_eq_of_lt b]
    exact t
  have e : i.val+1 = m := by omega
  rw [e,fx] at t
  rw [e,Nat.mod_self,hf]
  exact t

lemma sink [Fintype V] (acyc : ∀ x n, 0 < n → ¬ Walk A n x x) (v : V) :
    ∃ m, ∃ w, Walk A m v w ∧ ∀ u, ¬ A w u := by
  by_contra no
  have grow : ∀ m, ∃ w, Walk A m v w := by
    intro m
    induction m with
    | zero => exact ⟨v,fun _ => v,rfl,rfl,by simp⟩
    | succ m ih =>
      obtain ⟨w,pw⟩ := ih
      have step : ∃ u, A w u := by
        by_contra absent
        exact no ⟨m,w,pw,fun u hu => absent ⟨u,hu⟩⟩
      obtain ⟨u,hu⟩ := step
      exact ⟨u,pw.join (edge hu)⟩
  let n := Fintype.card V
  obtain ⟨_,f,_,_,hw⟩ := grow n
  have neq : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j lo hi eq
    exact acyc _ (j-i) (by omega) (diff hw lo hi eq)
  have inj : Function.Injective (fun i : Fin (n+1) => f i.val) := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|r|gt
    · exact False.elim (neq _ _ lt (by omega) eq)
    · exact r
    · exact False.elim (neq _ _ gt (by omega) eq.symm)
  have sz := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at sz
  change n+1 ≤ n at sz
  omega

lemma smallSink [Fintype V] (bound : IndepLe A a)
    (acyc : ∀ x n, 0 < n → ¬ Walk A n x x) (v : V) :
    ∃ w : V, ∃ m, m ≤ 2*a-1 ∧ Walk A m v w ∧ ∀ u, ¬ A w u := by
  have h := sink acyc v
  let m := Nat.find h
  obtain ⟨w,hw,stop⟩ := Nat.find_spec h
  change Walk A m v w at hw
  refine ⟨w,m,?_,hw,stop⟩
  obtain ⟨f,h0,hm,step⟩ := hw
  have opt : ∀ n, 0 < n → n < m → ¬ Walk A n (f 0) (f m) := by
    rw [h0,hm]
    intro n _ lt p
    have : m ≤ n := Nat.find_min' h ⟨w,p,stop⟩
    omega
  have := thin step bound (fun x n hn _ => acyc x n hn) opt
  omega

lemma none (free : ∀ x, ¬ A x x)
    (no : ∀ m, 2 ≤ m → m ≤ i → ¬ Cycle A m) :
    ∀ x n, 0 < n → n ≤ i → ¬ Walk A n x x := by
  intro x n hn ni nw
  have h : ∃ n, 0 < n ∧ ∃ x, Walk A n x x := ⟨n,hn,x,nw⟩
  have e := extract free h
  exact no _ e.1 ((Nat.find_min' h ⟨hn,x,nw⟩).trans ni) e.2

lemma acyclic (bound : IndepLe A a)
    (no : ∀ x n, 0 < n → n ≤ 2*a+1 → ¬ Walk A n x x) :
    ∀ x n, 0 < n → ¬ Walk A n x x := by
  intro x n hn nw
  have h : ∃ n, 0 < n ∧ ∃ x, Walk A n x x := ⟨n,hn,x,nw⟩
  obtain ⟨hp,y,f,h0,hm,hs⟩ := Nat.find_spec h
  have opt : ∀ m, 0 < m → m < Nat.find h → ¬ Walk A m (f 0) (f (Nat.find h)) := by
    rw [h0,hm]
    intro m pm lt w
    exact (Nat.not_le_of_lt lt) (Nat.find_min' h ⟨pm,y,w⟩)
  have small := thin hs bound no opt
  exact no _ _ hp (by omega) ⟨f,h0,hm,hs⟩

def Ind (A : V → V → Prop) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y

def Quiet (A : V → V → Prop) (T S : Finset V) :=
  Ind A T ∧ ∀ x ∈ T, ∀ y ∈ S, x ≠ y ∧ ¬ A x y ∧ ¬ A y x

variable {S T U : Finset V}
lemma Quiet.fuse (h : Quiet A T S) (sub : U ⊆ S) (p : Ind A U) :
    Ind A (T ∪ U) ∧ (T ∪ U).card = T.card + U.card := by
  constructor
  · intro x hx y hy ne
    rcases mem_union.mp hx with k|k <;> rcases mem_union.mp hy with l|l
    · exact h.1 _ k _ l ne
    · exact (h.2 _ k _ (sub l)).2.1
    · exact (h.2 _ l _ (sub k)).2.2
    · exact p _ k _ l ne
  exact card_union_of_disjoint (disjoint_left.mpr (fun x hx ux => (h.2 x hx x (sub ux)).1 rfl))

lemma single (A : V → V → Prop) (x : V) : Ind A {x} := by
  intro y hy z hz
  obtain rfl := mem_singleton.mp hy
  obtain rfl := mem_singleton.mp hz
  exact fun n => False.elim (n rfl)

lemma Quiet.push (h : Quiet A T S) (hx : x ∈ S) (sub : U ⊆ S)
    (sep : ∀ y ∈ U, x ≠ y ∧ ¬ A x y ∧ ¬ A y x) :
    Quiet A (insert x T) U ∧ (insert x T).card = T.card+1 := by
  obtain ⟨a,b⟩ := h.fuse (singleton_subset_iff.mpr hx) (single A x)
  rw [union_singleton] at a b
  refine ⟨⟨a,?_⟩,by simpa using b⟩
  intro z hz y hy
  rcases mem_insert.mp hz with rfl|t
  · exact sep _ hy
  exact h.2 _ t _ (sub hy)

lemma reach (bound : IndepLe A a) (no : ∀ x n, 0 < n → n ≤ 2*a-1 → ¬ Walk A n x x)
    (h : Quiet A T S) (t : 1 ≤ T.card) (hx : x ∈ S) :
    ∃ y ∈ S, ∃ m, m + 2*T.card < 2*a ∧ Walk A m x y ∧ ∀ u ∈ S, ¬ A y u := by
  let B := fun u v : ↥S => A u.val v.val
  have inc : ∀ (u v : ↥S) (m : ℕ), Walk B m u v → Walk A m u.val v.val := by
    rintro u v m ⟨f,p,q,r⟩
    exact ⟨fun i => (f i).val,congrArg Subtype.val p,congrArg Subtype.val q,r⟩
  have lim : IndepLe B (a-T.card) := by
    intro D indep
    let X := D.image (fun u : ↥S => u.val)
    have sub : X ⊆ S := by
      intro w hw
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      exact u.property
    have ii : Ind A X := by
      intro y hy z hz ne
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact indep _ hw _ hu (fun eq => ne (congrArg Subtype.val eq))
    have c : X.card = D.card := card_image_of_injective D Subtype.val_injective
    obtain ⟨a1,a2⟩ := h.fuse sub ii
    have b := bound _ a1
    omega
  obtain ⟨a1,a2⟩ := h.fuse (singleton_subset_iff.mpr hx) (single A x)
  have b := bound _ a1
  rw [card_singleton] at a2
  have ac := acyclic lim (fun y m hp hm hw => no _ m hp (by omega) (inc y y m hw))
  obtain ⟨y,m,ml,p,s⟩ := smallSink lim ac ⟨x,hx⟩
  exact ⟨y.val,y.property,m,by omega,inc _ _ _ p,fun z hz => s ⟨z,hz⟩⟩

variable [Fintype V] {d k l : ℕ} {u v w : V}

noncomputable def out (A : V → V → Prop) (v : V) := univ.filter (A v)
noncomputable def sphere (A : V → V → Prop) (i : ℕ) (v : V) :=
  univ.filter (fun u => u ≠ v ∧ Walk A i u v ∧ ∀ m, 1 ≤ m → m < i → ¬ Walk A m u v)
noncomputable def rest (A : V → V → Prop) (i : ℕ) (v : V) :=
  univ \ (insert v (out A v ∪ univ.filter (fun u => ∃ m, 1 ≤ m ∧ m ≤ i ∧ Walk A m u v)))

def Leaf (A : V → V → Prop) (i : ℕ) (v u : V) :=
  u ∈ rest A i v ∧ ∀ w ∈ rest A i v, ¬ A u w

structure Setup (A : V → V → Prop) (a d : ℕ) (v : V) : Prop where
  pos : 0 < d
  big : 3 ≤ a
  nl : ∀ x, ¬ A x x
  deg : ∀ x, d ≤ (out A x).card
  eq : (out A v).card = d
  bound : IndepLe A a
  no : ∀ x n, 0 < n → n ≤ 2*a-1 → ¬ Walk A n x x

lemma memO : x ∈ out A v ↔ A v x := by simp [out]

lemma memS : x ∈ sphere A i v ↔ x ≠ v ∧ Walk A i x v ∧ ∀ m, 1 ≤ m → m < i → ¬ Walk A m x v := by
  simp only [sphere, mem_filter, mem_univ, true_and]

lemma memR : x ∈ rest A i v ↔ x ≠ v ∧ ¬ A v x ∧ ∀ m, 1 ≤ m → m ≤ i → ¬ Walk A m x v := by
  simp [rest,out]

lemma mono (h : i ≤ j) : rest A j v ⊆ rest A i v := by
  intro u hu
  obtain ⟨x,y,z⟩ := memR.mp hu
  exact memR.mpr ⟨x,y,fun m hm mi => z m hm (mi.trans h)⟩

lemma edgeOut (h : Setup A a d v) (x : V) : ∃ y, A x y := by
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le h.pos (h.deg x))
  exact ⟨y,memO.mp hy⟩

lemma spread (h : Setup A a d v) (block : ∃ w ∈ out A v, ¬ A u w) : ∃ z, A u z ∧ ¬ A v z := by
  by_contra no
  have sub : out A u ⊆ out A v := by
    intro z hz
    exact memO.mpr (by by_contra bad; exact no ⟨z,memO.mp hz,bad⟩)
  have e := eq_of_subset_of_card_le sub (h.eq.trans_le (h.deg u))
  obtain ⟨w,hw,n⟩ := block
  rw [← e] at hw
  exact n (memO.mp hw)

lemma bridge (h : Setup A a d v) (hi : i+3 ≤ 2*a) (vx : A v x) :
    ∃ y ∈ rest A i v, A x y := by
  obtain ⟨z,xz,n⟩ := spread (u:=x) h ⟨x,memO.mpr vx,h.nl x⟩
  have p := (edge vx).join (edge xz)
  refine ⟨z,memR.mpr ⟨?_,n,?_⟩,xz⟩
  · intro e
    subst z
    exact h.no _ _ (by decide) (by omega) p
  intro j hj ji w
  exact h.no v (1+1+j) (by omega) (by omega) (p.join w)

lemma far (h : Setup A a d v) (hi : i+3 ≤ 2*a) : (rest A i v).Nonempty := by
  obtain ⟨x,vx⟩ := edgeOut h v
  obtain ⟨y,hy,_⟩ := bridge h hi vx
  exact ⟨y,hy⟩

lemma approach (xS : x ∈ rest A i v) (xy : A x y)
    (lo : 1 ≤ i) (ny : y ∉ rest A i v) (vy : ¬ A v y) : y ∈ sphere A i v := by
  have no := (memR.mp xS).2.2
  have ne : y ≠ v := by
    intro e
    subst y
    exact no 1 le_rfl lo (edge xy)
  have late : ∀ m, 1 ≤ m → m < i → ¬ Walk A m y v := by
    intro m pm sm path
    exact no (1+m) (by omega) (by omega) ((edge xy).join path)
  refine memS.mpr ⟨ne,?_,late⟩
  by_contra miss
  apply ny
  refine memR.mpr ⟨ne,vy,?_⟩
  intro m pm sm path
  rcases sm.eq_or_lt with e|e
  · subst m; exact miss path
  exact late _ pm e path

lemma first (i : ℕ) (hi : 1 ≤ i) (v : V) (A : V → V → Prop) : Quiet A {v} (rest A i v) := by
  refine ⟨single _ _,?_⟩
  intro u hu x hx
  obtain rfl := mem_singleton.mp hu
  obtain ⟨n,k,b⟩ := memR.mp hx
  exact ⟨Ne.symm n,k,fun e => b 1 le_rfl hi (edge e)⟩

lemma aim (h : Setup A a d v) (hi : i+3 ≤ 2*a) (lo : 1 ≤ i)
    (seed : Quiet A T (rest A i v)) (size : i+1 ≤ 2*T.card) (leaf : Leaf A i v u) :
    out A u ⊆ sphere A i v := by
  intro x hx
  have ux := memO.mp hx
  apply approach leaf.1 ux lo (fun sm => leaf.2 _ sm ux)
  intro vx
  obtain ⟨y,ys,xy⟩ := bridge h hi vx
  let H := (rest A i v).filter (fun z => z ≠ u ∧ ¬ A z u)
  have yh : y ∈ H := by
    refine mem_filter.mpr ⟨ys,?_,?_⟩
    · intro e
      subst y
      exact h.no _ _ (by decide) (by omega) ((edge ux).join (edge xy))
    intro yu
    exact h.no _ _ (by decide) (by omega) (((edge ux).join (edge xy)).join (edge yu))
  have sub : H ⊆ rest A i v := filter_subset _ _
  have more := seed.push leaf.1 sub (fun z hz =>
    ⟨Ne.symm (mem_filter.mp hz).2.1,leaf.2 z (sub hz),(mem_filter.mp hz).2.2⟩)
  obtain ⟨z,zh,m,ml,path,done⟩ := reach h.bound h.no more.1 (by rw [more.2];omega) yh
  rw [more.2] at ml
  have zx : ¬ A z x := by
    intro e
    exact h.no x (1+m+1) (by omega) (by omega) (((edge xy).join path).join (edge e))
  obtain ⟨w,zw,vw⟩ := spread (u:=z) h ⟨x,memO.mpr vx,zx⟩
  have ret := (((edge ux).join (edge xy)).join path).join (edge zw)
  by_cases ws : w ∈ rest A i v
  · by_cases e : w = u
    · subst w
      exact h.no u (1+1+m+1) (by omega) (by omega) ret
    have wu : ¬ A w u := fun e' =>
      h.no u (1+1+m+1+1) (by omega) (by omega) (ret.join (edge e'))
    exact done w (mem_filter.mpr ⟨ws,e,wu⟩) zw
  have wv := (memS.mp (approach (sub zh) zw lo ws vw)).2.1
  have p := (((edge vx).join (edge xy)).join path).join (edge zw)
  exact h.no v (1+1+m+1+i) (by omega) (by omega) (p.join wv)

lemma leafAway (h : Setup A a d v) (i : ℕ) (u : V)
    (target : out A u ⊆ sphere A i v) :
    ∀ y ∈ rest A (i+2) v, u ≠ y ∧ ¬ A u y ∧ ¬ A y u := by
  obtain ⟨x,ux⟩ := edgeOut h u
  have p := (edge ux).join (memS.mp (target (memO.mpr ux))).2.1
  intro y hy
  have ban := (memR.mp hy).2.2
  refine ⟨?_,?_,?_⟩
  · intro e; subst y; exact ban (1+i) (by omega) (by omega) p
  · intro e
    have z := memS.mp (target (memO.mpr e))
    by_cases c : i = 0
    · subst i
      obtain ⟨_,b,g,_⟩ := z.2.1
      exact z.1 (b.symm.trans g)
    exact ban i (by omega) (by omega) z.2.1
  · intro e; exact ban (1+(1+i)) (by omega) (by omega) ((edge e).join p)

lemma someLeaf (h : Setup A a d v) (hi : i+3 ≤ 2*a)
    (seed : Quiet A T (rest A i v)) (size : i+1 ≤ 2*T.card) : ∃ u, Leaf A i v u := by
  obtain ⟨x,hx⟩ := far h hi
  obtain ⟨y,ys,_,_,_,b⟩ := reach h.bound h.no seed (by omega) hx
  exact ⟨y,ys,b⟩

lemma extend (h : Setup A a d v) (n : ℕ) (hi : k+n+1 ≤ a)
    (seed : Quiet A T (rest A (2*k+1) v)) (size : k+1 ≤ T.card) :
    ∃ U, Quiet A U (rest A (2*(k+n)+1) v) ∧ U.card = T.card+n := by
  induction n with
  | zero => exact ⟨T,seed,rfl⟩
  | succ n ih =>
    obtain ⟨Y,ys,ysiz⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := someLeaf h (by omega) ys (by omega)
    have endpt := aim h (by omega) (by omega) ys (by omega) hx
    have more := ys.push hx.1 (mono (by omega)) (leafAway h _ _ endpt)
    rw [show 2*(k+(n+1))+1 = 2*(k+n)+1+2 by omega]
    exact ⟨_,more.1,by rw [more.2];omega⟩

lemma seedFor (h : Setup A a d v) (hi : k+1 ≤ a) :
    ∃ T, Quiet A T (rest A (2*k+1) v) ∧ T.card = k+1 := by
  obtain ⟨T,ts,size⟩ := extend (k:=0) h k (by omega) (first _ (by decide) v A) (by simp)
  rw [Nat.zero_add] at ts
  rw [card_singleton] at size
  exact ⟨T,ts,by omega⟩

lemma unique (h : Setup A a d v) (hi : k+2 ≤ a) :
    ∃ u, Leaf A (2*k+1) v u ∧ out A u ⊆ sphere A (2*k+1) v ∧
      ∀ y, Leaf A (2*k+1) v y → y = u := by
  obtain ⟨T,ts,size⟩ := seedFor (k:=k) h (by omega)
  obtain ⟨x,hx⟩ := someLeaf h (by omega) ts (by omega)
  have xt := aim h (by omega) (by omega) ts (by omega) hx
  refine ⟨x,hx,xt,?_⟩
  intro y hy
  by_contra ne
  have yt := aim h (by omega) (by omega) ts (by omega) hy
  have xs := leafAway h _ _ xt
  have ys := leafAway h _ _ yt
  have p := ts.push hx.1 (mono (by omega)) xs
  have qt : Quiet A (insert y (insert x T)) (rest A (2*k+1+2) v) := by
    constructor
    · intro u hu w hw neq
      rcases mem_insert.mp hu with rfl|u' <;> rcases mem_insert.mp hw with rfl|w'
      · exact False.elim (neq rfl)
      · rcases mem_insert.mp w' with rfl|w'
        · exact hy.2 _ hx.1
        exact (ts.2 _ w' _ hy.1).2.2
      · rcases mem_insert.mp u' with rfl|u'
        · exact hx.2 _ hy.1
        exact (ts.2 _ u' _ hy.1).2.1
      exact p.1.1 _ u' _ w' neq
    intro u hu w hw
    rcases mem_insert.mp hu with rfl|u'
    · exact ys _ hw
    exact p.1.2 _ u' _ hw
  have yn : y ∉ insert x T := by
    intro e
    rcases mem_insert.mp e with e|e
    · exact ne e
    exact (ts.2 _ e _ hy.1).1 rfl
  have ss := card_insert_of_notMem yn
  rw [p.2,size] at ss
  rw [show 2*k+1+2=2*(k+1)+1 by omega] at qt
  obtain ⟨Z,zt,zsz⟩ := extend (k:=k+1) h (a-(k+2)) (by omega) qt (by omega)
  have := h.bound _ zt.1
  omega

lemma toLeaf (h : Setup A a d v) (hi : k+2 ≤ a) (hu : Leaf A (2*k+1) v u)
    (hx : x ∈ rest A (2*k+1) v) :
    ∃ m, m + 2*(k+1) < 2*a ∧ Walk A m x u := by
  obtain ⟨T,ts,size⟩ := seedFor (k:=k) h (by omega)
  obtain ⟨y,ys,m,b,p,s⟩ := reach h.bound h.no ts (by omega) hx
  obtain ⟨z,_,_,uni⟩ := unique h hi
  have eq := (uni y ⟨ys,s⟩).trans (uni u hu).symm
  subst y
  exact ⟨m,by omega,p⟩

lemma sphereRest (h : Setup A a d v) (hi : i+3 ≤ 2*a) (hx : x ∈ sphere A i v)
    (jl : j < i) : x ∈ rest A j v := by
  obtain ⟨ne,p,late⟩ := memS.mp hx
  exact memR.mpr ⟨ne,fun e => h.no v (1+i) (by omega) (by omega) ((edge e).join p),
    fun m pm mj => late m pm (by omega)⟩

lemma noEntry (h : Setup A a d v) (hi : k+2 ≤ a) (pk : 1 ≤ k)
    (leaf : Leaf A (2*k+1) v u) (ux : A u x) (xy : A x y) :
    y ∉ rest A (2*k+1) v ∧ ¬ A v y := by
  constructor
  · intro hy
    obtain ⟨m,b,p⟩ := toLeaf h hi leaf hy
    exact h.no u (1+1+m) (by omega) (by omega) (((edge ux).join (edge xy)).join p)
  intro vy
  obtain ⟨z,hz,yz⟩ := bridge (i:=2*k+1) h (by omega) vy
  obtain ⟨m,b,p⟩ := toLeaf h hi leaf hz
  exact h.no u (1+1+1+m) (by omega) (by omega) ((((edge ux).join (edge xy)).join (edge yz)).join p)

noncomputable def deleted (A : V → V → Prop) (i : ℕ) (v : V) :=
  univ \ rest A i v

lemma basic (h : Setup A a d v) : 2*d+1 ≤ (deleted A 1 v).card := by
  have big := h.big
  obtain ⟨u,_,target,_⟩ := unique (k:=0) h (by omega)
  have sub : insert v (out A v ∪ out A u) ⊆ deleted A 1 v := by
    intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro t
    obtain ⟨ne,notO,ban⟩ := memR.mp t
    rcases mem_insert.mp hz with e|e
    · exact ne e
    rcases mem_union.mp e with ov|ou
    · exact notO (memO.mp ov)
    exact ban 1 le_rfl le_rfl (memS.mp (target ou)).2.1
  have dis : Disjoint (out A v) (out A u) := by
    apply disjoint_left.mpr
    intro z zo zu
    exact h.no _ 2 (by decide) (by omega) ((edge (memO.mp zo)).join (memS.mp (target zu)).2.1)
  have miss : v ∉ out A v ∪ out A u := by
    intro e
    rcases mem_union.mp e with j|j
    · exact h.nl _ (memO.mp j)
    exact (memS.mp (target j)).1 rfl
  have c := card_le_card sub
  rw [card_insert_of_notMem miss, card_union_of_disjoint dis, h.eq] at c
  have := h.deg u
  omega

lemma step (h : Setup A a d v) (hi : k+2 ≤ a) (pk : 1 ≤ k) :
    (deleted A (2*k-1) v).card + 2*d ≤ (deleted A (2*k+1) v).card := by
  obtain ⟨u,leaf,target,_⟩ := unique h hi
  have sub : out A u ⊆ rest A (2*k-1) v := by
    intro x hx
    exact sphereRest h (by omega) (target hx) (by omega)
  have q := first (2*k-1) (by omega) v A
  have one : Quiet A {v} (out A u) := ⟨q.1,fun _ hu _ hx => q.2 _ hu _ (sub hx)⟩
  obtain ⟨z,uz⟩ := edgeOut h u
  obtain ⟨x,hx,_,_,_,stop⟩ := reach h.bound h.no one (by simp) (memO.mpr uz)
  have dis : Disjoint (out A u) (out A x) := disjoint_left.mpr (fun y yu yx => stop y yu (memO.mp yx))
  have outFine : out A x ⊆ rest A (2*k-1) v := by
    intro y hy
    have vy := (noEntry h hi pk leaf (memO.mp hx) (memO.mp hy)).2
    have old := (memS.mp (target hx)).2.2
    refine memR.mpr ⟨?_,vy,?_⟩
    · intro e
      subst y
      exact old 1 le_rfl (by omega) (edge (memO.mp hy))
    intro m pm sm p
    exact old (1+m) (by omega) (by omega) ((edge (memO.mp hy)).join p)
  have outside : Disjoint (deleted A (2*k-1) v) (out A u ∪ out A x) :=
    disjoint_left.mpr (fun x hdel hw => (mem_sdiff.mp hdel).2 (union_subset sub outFine hw))
  have large : deleted A (2*k-1) v ∪ (out A u ∪ out A x) ⊆ deleted A (2*k+1) v := by
    intro w hw
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro wr
    rcases mem_union.mp hw with old|newPt
    · exact (mem_sdiff.mp old).2 (mono (by omega) wr)
    rcases mem_union.mp newPt with t|t
    · exact leaf.2 _ wr (memO.mp t)
    exact (noEntry h hi pk leaf (memO.mp hx) (memO.mp t)).1 wr
  have c := card_le_card large
  rw [card_union_of_disjoint outside,card_union_of_disjoint dis] at c
  have d1 := h.deg u
  have d2 := h.deg x
  omega

lemma volume (h : Setup A a d v) (hi : k+2 ≤ a) :
    (2*k+2)*d+1 ≤ (deleted A (2*k+1) v).card := by
  induction k with
  | zero => exact basic h
  | succ k ih =>
    have z := step (k:=k+1) h hi (by omega)
    rw [show 2*(k+1)-1 = 2*k+1 by omega] at z
    have p := ih (by omega)
    rw [show 2*(k+1)+2 = 2*k+2+2 by omega,Nat.add_mul _ 2]
    omega

end OddTower
open OddTower

theorem Conjectures.CaccettaHaggkvist.HompeOddSinkTower : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
      ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let IndepSet : Rel → Finset V → Prop := fun A S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
    let IndepEq : Rel → ℕ → Prop := fun A a =>
      (∀ S : Finset V, IndepSet A S → S.card ≤ a) ∧ ∃ S : Finset V, IndepSet A S ∧ S.card = a
    let InBall : Rel → ℕ → V → Finset V := fun A j v =>
      Finset.univ.filter (fun u => ∃ m, 1 ≤ m ∧ m ≤ j ∧ Walk A m u v)
    let InSphere : Rel → ℕ → V → Finset V := fun A j v =>
      Finset.univ.filter (fun u => u ≠ v ∧ Walk A j u v ∧ ∀ m, 1 ≤ m → m < j → ¬ Walk A m u v)
    let RemSet : Rel → ℕ → V → Finset V := fun A j v =>
      Finset.univ \ (insert v (Out A v ∪ InBall A j v))
    let Prem : Rel → ℕ → Prop := fun A d =>
      0 < d ∧ (∀ i, ¬ A i i) ∧ ∀ i, d ≤ (Out A i).card
    ∀ A d a v, Prem A d → 3 ≤ a → IndepEq A a →
      (∀ m, 2 ≤ m → m ≤ 2 * a - 1 → ¬ Cycle A m) → (Out A v).card = d →
      (∀ i, 1 ≤ i → i ≤ 2 * a - 3 → i % 2 = 1 →
        ∃! u : V, u ∈ RemSet A i v ∧ (∀ w ∈ RemSet A i v, ¬ A u w) ∧ Out A u ⊆ InSphere A i v) ∧
      (2 * a - 2) * d + 1 ≤ (Finset.univ \ RemSet A (2 * a - 3) v).card) := by
  classical
  intro V inst ne
  dsimp only
  intro A d a v prem big ind no eg
  have h : Setup A a d v := ⟨prem.1,big,prem.2.1,prem.2.2,eg,ind.1,OddTower.none prem.2.1 no⟩
  constructor
  · intro i lo hi odd
    obtain ⟨k,e⟩ : ∃ k, i = 2*k+1 := ⟨i/2,by omega⟩
    subst i
    obtain ⟨u,leaf,aim,uniq⟩ := OddTower.unique (k:=k) h (by omega)
    exact ⟨u,⟨leaf.1,leaf.2,aim⟩,fun y hy => uniq y ⟨hy.1,hy.2.1⟩⟩
  have vol := OddTower.volume (k:=a-2) h (by omega)
  rw [show 2*(a-2)+2=2*a-2 by omega,show 2*(a-2)+1=2*a-3 by omega] at vol
  exact vol
