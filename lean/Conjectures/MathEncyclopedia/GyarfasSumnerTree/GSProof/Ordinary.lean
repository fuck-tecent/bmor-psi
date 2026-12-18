import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

abbrev O18Rows (g : ℕ → Graph) := ∀ n, Set (g n).V

def O18Rich {g : ℕ → Graph} (X : O18Rows g) : Prop :=
  ∀ m : ℕ, ∃ n, m < χ (g n).G (X n)

def O18Goal (g : ℕ → Graph) : Prop :=
  ∃ β : ℕ → ℕ, ∀ m : ℕ, ∃ (n : ℕ) (S : Set (g n).V),
    m < χ (g n).G S ∧ Sparse ((g n).sub S) β

 

theorem o18Uniform {g : ℕ → Graph} {X : O18Rows g} (hx : O18Rich X)
    (h : ∀ t, ∃ b, ∀ n (C : Set (g n).V), C ⊆ X n →
      χ (g n).G {x | x ∈ X n ∧ x ∉ C ∧ 1 ≤ (C ∩ (g n).G.neighborSet x).ncard ∧
        (C ∩ (g n).G.neighborSet x).ncard ≤ t} ≤ b) : O18Goal g := by
  classical
  choose β bound using h
  refine ⟨β,fun m => ?_⟩
  obtain ⟨n,hn⟩ := hx m
  refine ⟨n,X n,hn,?_⟩
  intro S t
  let f : ((g n).sub (X n)).G ↪g (g n).G := ⟨Function.Embedding.subtype _,Iff.rfl⟩
  have sub : f '' S ⊆ X n := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine le_trans (pullChi (g := (g n).sub (X n)) (j := g n) f ?_)
    (bound t n (f '' S) sub)
  intro x hx'
  have eq : f '' (S ∩ ((g n).sub (X n)).G.neighborSet x) =
      (f '' S) ∩ (g n).G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ ((g n).sub (X n)).G.neighborSet x) f.injective
  rw [eq] at card
  refine ⟨x.property,?_,by rw [card]; exact hx'.2.1,by rw [card]; exact hx'.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx'.1 (f.injective he ▸ hy)

 

theorem o18Next {g : ℕ → Graph} (no : ¬ O18Goal g) (X : O18Rows g) (hx : O18Rich X) :
    ∃ (b : ℕ) (A Y : O18Rows g), A ≤ X ∧ Y ≤ X ∧ O18Rich Y ∧
      ∀ n, ∀ x ∈ Y n, x ∉ A n ∧ 1 ≤ (A n ∩ (g n).G.neighborSet x).ncard ∧
        (A n ∩ (g n).G.neighborSet x).ncard ≤ b := by
  classical
  have fail := mt (o18Uniform hx) no
  push Not at fail
  obtain ⟨b,hb⟩ := fail
  let B := fun n (S : Set (g n).V) =>
    {x | x ∈ X n ∧ x ∉ S ∧ 1 ≤ (S ∩ (g n).G.neighborSet x).ncard ∧
      (S ∩ (g n).G.neighborSet x).ncard ≤ b}
  have maxC (n : ℕ) : ∃ C ⊆ X n, ∀ S ⊆ X n, χ (g n).G (B n S) ≤ χ (g n).G (B n C) := by
    let H := {S | S ⊆ X n}
    have fin : H.Finite := (Set.toFinite (X n)).powerset
    obtain ⟨C,hC,hmax⟩ := fin.toFinset.exists_max_image (fun S => χ (g n).G (B n S))
      ⟨∅,fin.mem_toFinset.mpr (Set.empty_subset _)⟩
    exact ⟨C,fin.mem_toFinset.mp hC,fun S hS => hmax S (fin.mem_toFinset.mpr hS)⟩
  choose A ha maj using maxC
  refine ⟨b,A,fun n => B n (A n),ha,fun n _ h => h.1,?_,fun _ _ h => h.2⟩
  intro m
  obtain ⟨n,C,hc,hn⟩ := hb m
  exact ⟨n,hn.trans_le (maj n C hc)⟩

 

theorem o18Thin {g : ℕ → Graph} {X : O18Rows g} (hx : O18Rich X)
    {α : Type} [Fintype α] (f : ∀ n, (g n).V → α) :
    ∃ a, O18Rich (g := g) (fun n => {x | x ∈ X n ∧ f n x = a}) := by
  classical
  by_contra! h
  unfold O18Rich at h
  push Not at h
  choose b hb using h
  let z := Finset.univ.sup b
  obtain ⟨n,hn⟩ := hx ((Finset.univ : Finset α).card * z : ℕ)
  have cover := chi_cover (g n).G Finset.univ (fun a : α => {x | x ∈ X n ∧ f n x = a}) z
    (fun a ha => (hb a n).trans (Finset.le_sup (f := b) ha))
  refine hn.not_ge (le_trans (chi_mono _ ?_) cover)
  exact fun x hx' => ⟨f n x,Finset.mem_univ _,hx',rfl⟩

 

structure O18Tower (g : ℕ → Graph) where
  X : ℕ → O18Rows g
  A : ℕ → O18Rows g
  b : ℕ → ℕ
  rich : ∀ i, O18Rich (X i)
  nesting : Antitone X
  inside : ∀ i, A i ≤ X i
  layer : ∀ i n, ∀ x ∈ X (i+1) n,
    x ∉ A i n ∧ 1 ≤ (A i n ∩ (g n).G.neighborSet x).ncard ∧
      (A i n ∩ (g n).G.neighborSet x).ncard ≤ b i

 

abbrev O18History (g : ℕ → Graph) := List (O18Rows g × ℕ)

def O18Play (g : ℕ → Graph) : Prop :=
  ∀ rule : O18History g → O18Rows g → Prop,
    (∀ L Y, O18Rich (g := g) Y → ∃ Z ≤ Y, O18Rich Z ∧ rule L Z) →
    ∃ (t : O18Tower g) (L : ℕ → O18History g), L 0 = [] ∧
      ∀ i, L (i+1) = (t.A i,t.b i) :: L i ∧ rule (L (i+1)) (t.X (i+1))

theorem o18Tower {g : ℕ → Graph} (start : ∀ n, n < χ (g n).G Set.univ)
    (no : ¬ O18Goal g) : O18Play g := by
  classical
  intro rule thin
  let D := {X : O18Rows g // O18Rich X} × O18History g
  have step (X : D) :
      ∃ (Z : D) (b : ℕ) (A : O18Rows g), A ≤ X.1.val ∧ Z.1.val ≤ X.1.val ∧
        (Z.2 = (A,b) :: X.2 ∧ rule Z.2 Z.1.val) ∧
        ∀ n, ∀ x ∈ Z.1.val n, x ∉ A n ∧ 1 ≤ (A n ∩ (g n).G.neighborSet x).ncard ∧
          (A n ∩ (g n).G.neighborSet x).ncard ≤ b := by
    obtain ⟨b,A,Y,ha,hy,hY,h⟩ := o18Next no _ X.1.property
    obtain ⟨Z,hz,hZ,r⟩ := thin ((A,b)::X.2) Y hY
    exact ⟨(⟨Z,hZ⟩,(A,b)::X.2),b,A,ha,hz.trans hy,⟨rfl,r⟩,fun n x hx => h n x (hz n hx)⟩
  let base : D := (⟨fun _ => Set.univ,fun n => ⟨n,start n⟩⟩,[])
  let X : ℕ → D := Nat.rec base fun _ x => (step x).choose
  choose b A ha le r h using fun i => (step (X i)).choose_spec
  exact ⟨⟨fun i => (X i).1.val,A,b,fun i => (X i).1.property,
    antitone_nat_of_succ_le le,ha,h⟩,fun i => (X i).2,rfl,r⟩

theorem o18Separated {g : ℕ → Graph} (t : O18Tower g)
    {i j : ℕ} (h : i < j) (n : ℕ) :
    Disjoint (t.A i n) (t.A j n) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (t.layer i n x (t.nesting h n (t.inside j n hy))).1 hx

theorem o18Maps {g : ℕ → Graph} (t : O18Tower g) :
    ∃ f : ∀ (_ : ℕ) (n : ℕ), (g n).V → (g n).V,
      ∀ i n, ∀ x ∈ t.X (i+1) n, f i n x ∈ t.A i n ∧ (g n).G.Adj x (f i n x) := by
  classical
  have ex (i n : ℕ) (x : (g n).V) : ∃ y : (g n).V,
      x ∈ t.X (i+1) n → y ∈ t.A i n ∧ (g n).G.Adj x y := by
    by_cases hx : x ∈ t.X (i+1) n
    · have pos := (t.layer i n x hx).2.1
      obtain ⟨y,ha,he⟩ := Set.nonempty_iff_ne_empty.mpr
        (show t.A i n ∩ (g n).G.neighborSet x ≠ ∅ by
          intro e
          rw [e, Set.ncard_empty] at pos
          omega)
      exact ⟨y,fun _ => ⟨ha,he⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose f hf using ex
  exact ⟨f,hf⟩

 

structure O18Gaps where
  D : ℕ → ℕ → ℕ → Prop
  one : ∀ i j, i < j → D i j 1
  b : ℕ → ℕ
  bounded : ∀ i j, i < j → ∀ P : Finset ℕ, (∀ p ∈ P, D i j p) → P.card ≤ b i

def O18Often (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ j ∈ A, n < j

 


theorem o18Gap (a : O18Gaps) (i : ℕ) (A : Set ℕ) (large : O18Often A) :
    ∃ (p : ℕ) (B : Set ℕ), 0 < p ∧ B ⊆ A ∧ O18Often B ∧
      (∀ j ∈ B, i < j ∧ a.D i j p) ∧
      ∀ q, p < q → ∃ m : ℕ, ∀ j ∈ B, m < j → ¬ a.D i j q := by
  classical
  let V := fun P : Finset ℕ => {j | j ∈ A ∧ i < j ∧ ∀ p ∈ P, a.D i j p}
  let good := fun n => ∃ P : Finset ℕ, P.card = n ∧ O18Often (V P)
  have init : good 1 := by
    refine ⟨{1},rfl,fun n => ?_⟩
    obtain ⟨j,hj,hn⟩ := large (max i n)
    have ij : i < j := by omega
    exact ⟨j,⟨hj,ij,by simpa using a.one i j ij⟩,by omega⟩
  have stop : ∃ n, good n ∧ ¬ good (n+1) ∧ 1 ≤ n := by
    by_contra! cont
    have all (k : ℕ) : good (k+1) := by
      induction k with
      | zero => exact init
      | succ k ih => exact by_contra fun no => (cont _ ih no).not_ge (by omega)
    obtain ⟨P,hp,hh⟩ := all (a.b i)
    obtain ⟨j,⟨_,ij,hj⟩,_⟩ := hh i
    have := a.bounded i j ij P hj
    omega
  obtain ⟨n,⟨P,hp,hh⟩,hn,he⟩ := stop
  have pne : P.Nonempty := Finset.card_pos.mp (by omega)
  let p := P.max' pne
  have high : 1 ≤ p := by
    by_contra! h
    have no : 1 ∉ P := fun h1 => h.not_ge (Finset.le_max' _ _ h1)
    apply hn
    refine ⟨insert 1 P,by rw [Finset.card_insert_of_notMem no,hp],fun m => ?_⟩
    obtain ⟨j,⟨hj,ij,hg⟩,hm⟩ := hh m
    exact ⟨j,⟨hj,ij,by simpa using And.intro (a.one i j ij) hg⟩,hm⟩
  refine ⟨p,V P,high,fun _ h => h.1,hh,fun j h => ⟨h.2.1,h.2.2 p (P.max'_mem pne)⟩,?_⟩
  intro q hq
  by_contra! bad
  have nq : q ∉ P := fun h => hq.not_ge (Finset.le_max' _ _ h)
  apply hn
  refine ⟨insert q P,by rw [Finset.card_insert_of_notMem nq,hp],fun m => ?_⟩
  obtain ⟨j,⟨hj,ij,hg⟩,hm,hd⟩ := bad m
  exact ⟨j,⟨hj,ij,by simpa using And.intro hd hg⟩,hm⟩

 

structure O18Path (a : O18Gaps) (h : ℕ) where
  i : ℕ → ℕ
  j : ℕ → ℕ
  t : ℕ → ℕ
  last : t h = 0
  between : ∀ l, l < h → i l < j l ∧ j l < i (l+1)
  lower : ∀ l m, l < m → m ≤ h → t m < t l
  edges : ∀ l m, l < m → m ≤ h → (a.D (i l) (i m) (t l - t m) ↔ m = l+1)
  aux : ∀ l, l < h → a.D (i l) (j l) (t l - t (l+1))

 

def O18Reservoir {a : O18Gaps} {h : ℕ} (x : O18Path a h) (A : Set ℕ) : Prop :=
  O18Often A ∧ ∀ l, l < h → ∀ q : ℕ, 0 < q → ∃ m, ∀ j ∈ A,
    m < j → ¬ a.D (x.i l) j (x.t l + q)

theorem o18Path (a : O18Gaps) (h : ℕ) : ∃ (x : O18Path a h) (A : Set ℕ),
    O18Reservoir x A := by
  classical
  induction h with
  | zero =>
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,rfl,by omega,by omega,by omega,by omega⟩,
      Set.univ,fun n => ⟨n+1,trivial,Nat.lt_succ_self _⟩,by omega⟩
  | succ h ih =>
    obtain ⟨x,A,ha,old⟩ := ih
    obtain ⟨p,B,hp,sub,hb,hnew,hfin⟩ := o18Gap a (x.i h) A ha
    choose M hm using fun l : Fin h => old l l.isLt p hp
    obtain ⟨u,hu,_⟩ := hb 0
    obtain ⟨v,hv,vbig⟩ := hb (max u (Finset.univ.sup M))
    let i := fun l => if l ≤ h then x.i l else v
    let j := fun l => if l < h then x.j l else u
    let t := fun l => if l ≤ h then x.t l + p else 0
    have last : t (h+1) = 0 := by simp [t]
    have inter (l : ℕ) (hl : l < h+1) : i l < j l ∧ j l < i (l+1) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
      · simpa [i,j,he,he.le,show l+1 ≤ h from he] using x.between l he
      · simp [i,j,(hnew u hu).1,show u < v by omega]
    have lower (l m : ℕ) (hl : l < m) (hm' : m ≤ h+1) : t m < t l := by
      by_cases low : m ≤ h
      · simpa [t,low,hl.le.trans low] using x.lower l m hl low
      · have em : m = h+1 := by omega
        rw [em,last]
        simp only [t,ite_eq_left (show l ≤ h by omega)]
        omega
    have edges (l m : ℕ) (hl : l < m) (hm' : m ≤ h+1) :
        a.D (i l) (i m) (t l - t m) ↔ m = l+1 := by
      by_cases low : m ≤ h
      · simp only [i,t,ite_eq_left low,ite_eq_left (hl.le.trans low),Nat.add_sub_add_right]
        exact x.edges l m hl low
      · have em : m = h+1 := by omega
        rw [em,last,Nat.sub_zero]
        simp only [i,t,ite_eq_left (show l ≤ h by omega),ite_eq_right (Nat.not_succ_le_self h)]
        rcases Nat.lt_or_eq_of_le (show l ≤ h by omega) with he | rfl
        · have bound : M ⟨l,he⟩ ≤ Finset.univ.sup M := Finset.le_sup (f := M) (Finset.mem_univ _)
          exact iff_of_false (hm ⟨l,he⟩ v (sub hv) (by omega)) (by omega)
        · simp [x.last,(hnew v hv).2]
    have aux (l : ℕ) (hl : l < h+1) : a.D (i l) (j l) (t l - t (l+1)) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
      · simp only [i,j,t,ite_eq_left he.le,ite_eq_left he,ite_eq_left (show l+1 ≤ h from he),
          Nat.add_sub_add_right]
        exact x.aux l he
      · simp [i,j,t,x.last,(hnew u hu).2]
    refine ⟨⟨i,j,t,last,inter,lower,edges,aux⟩,B,hb,?_⟩
    intro l hl q hq
    change ∃ m, ∀ z ∈ B, m < z → ¬ a.D (i l) z (t l + q)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
    · obtain ⟨m,em⟩ := old l he (p+q) (by omega)
      refine ⟨m,fun z hz hm' => ?_⟩
      simpa only [i,t,ite_eq_left he.le,Nat.add_assoc] using em z (sub hz) hm'
    · simpa [i,t,x.last] using hfin (p+q) (by omega)

 










structure O18Words (k h : ℕ) where
  V : Type
  G : SimpleGraph V
  clique : G.CliqueFree (k+1)
  c : ℕ → ℕ → V
  distinct : ∀ i j t u, c i t = c j u → i = j
  f : ℕ → V → V
  arrow : ∀ i j t, i < j → G.Adj (c j t) (f i (c j t))
  step : ∀ i j t, i < j → f i (c j t) = c i (t+1)
  shiftEq : ∀ i t u, c i t = c i u → c i (t+1) = c i (u+1)
  shiftAdj : ∀ i j t u, G.Adj (c j t) (c i u) ↔ G.Adj (c j (t+1)) (c i (u+1))
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ i t, c i t ≠ c i (t+1) → ord (c i t) (c i (t+1)) ∨ ord (c i (t+1)) (c i t)
  shiftOrd : ∀ i t u, ord (c i t) (c i u) → ord (c i (t+1)) (c i (u+1))
  b : ℕ → ℕ
  cap : ∀ i j, i < j → ∀ P : Finset ℕ, Set.InjOn (c i) P →
    (∀ p ∈ P, G.Adj (c j 0) (c i p)) → P.card ≤ b i
  forced : ∀ i t : ℕ → ℕ,
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l m, l < m → m ≤ h → t m < t l) →
    (∀ l m, l < m → m ≤ h → (G.Adj (c (i m) (t m)) (c (i l) (t l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      G.Adj (c j (t (l+1))) (c (i l) (t l)) →
      f j (c (i (l+1)) (t (l+1))) = c j (t (l+1)+1) →
      c j (t (l+1)) = c j (t (l+1)+1)

 

theorem o18Rotate {k h : ℕ} (w : O18Words k h) (i t u : ℕ)
    (lt : t < u) (eq : w.c i t = w.c i u) : w.c i t = w.c i (t+1) := by
  by_contra ne
  rcases w.compare i t ne with up | down
  · have rise (s : ℕ) (hs : t < s) : w.ord (w.c i t) (w.c i s) := by
      induction hs with
      | refl => exact up
      | @step s _ ih => exact w.trans _ _ _ up (w.shiftOrd i t s ih)
    exact w.ltNe _ _ (rise u lt) eq
  · have fall (s : ℕ) (hs : t < s) : w.ord (w.c i s) (w.c i t) := by
      induction hs with
      | refl => exact down
      | @step s _ ih => exact w.trans _ _ _ (w.shiftOrd i s t ih) down
    exact w.ltNe _ _ (fall u lt) eq.symm

theorem o18Stable {k h : ℕ} (w : O18Words k h) (i t u : ℕ)
    (lt : t < u) (eq : w.c i t = w.c i u) :
    ∀ s, t ≤ s → w.c i s = w.c i (s+1) := by
  intro s hs
  induction hs with
  | refl => exact o18Rotate w i t u lt eq
  | step _ ih => exact w.shiftEq i _ _ ih

 

theorem o18DistinctTail {k h : ℕ} (w : O18Words k h) :
    ∃ N, ∀ i : ℕ, N ≤ i → Function.Injective (w.c i) := by
  classical
  let B := {i | ¬ Function.Injective (w.c i)}
  have bound : B.Finite := by
    by_contra bad
    obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq bad (k+1)
    have stage (i : S) : ∃ t, ∀ s, t ≤ s → w.c i s = w.c i (s+1) := by
      have nb : ¬ Function.Injective (w.c i) := sub i.property
      unfold Function.Injective at nb
      push Not at nb
      obtain ⟨x,y,e,ne⟩ := nb
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨x,o18Stable w i x y lt e⟩
      · exact ⟨y,o18Stable w i y x gt e.symm⟩
    choose start stable using stage
    let t := Finset.univ.sup start
    let c := fun i => w.c i t
    have inject : Function.Injective c := fun _ _ e => w.distinct _ _ _ _ e
    have edge (i j : ℕ) (hi : i ∈ S) (ij : i < j) : w.G.Adj (c j) (c i) := by
      have step := w.arrow i j t ij
      rw [w.step _ _ _ ij,← stable ⟨i,hi⟩ t (Finset.le_sup (f := start) (Finset.mem_univ _))] at step
      exact step
    apply w.clique (S.image c)
    refine ⟨?_,by rw [Finset.card_image_of_injective _ inject,card]⟩
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg c e)) with lt | gt
    · exact (edge i j hi lt).symm
    · exact edge j i hj gt
  let M := bound.toFinset.sup id
  refine ⟨M+1,fun i hi => ?_⟩
  by_contra b
  have le : i ≤ M := Finset.le_sup (f := id) (bound.mem_toFinset.mpr b)
  omega

theorem o18Translate {k h : ℕ} (w : O18Words k h) (i j s t : ℕ) (le : s ≤ t) :
    w.G.Adj (w.c j s) (w.c i t) ↔ w.G.Adj (w.c j 0) (w.c i (t-s)) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [← w.shiftAdj, Nat.succ_sub_succ_eq_sub]
      exact ih t (by omega)

 

theorem o18Impossible {k h : ℕ} (w : O18Words k h) : False := by
  obtain ⟨N,tail⟩ := o18DistinctTail w
  let a : O18Gaps := {
    D := fun i j p => w.G.Adj (w.c (N+j) 0) (w.c (N+i) p)
    one := by
      intro i j ij
      have lt : N+i < N+j := by omega
      have edge := w.arrow (N+i) (N+j) 0 lt
      rw [w.step _ _ _ lt] at edge
      exact edge
    b := fun i => w.b (N+i)
    bounded := fun i j ij P mem => w.cap _ _ (by omega) P
      (tail (N+i) (by omega)).injOn mem }
  obtain ⟨x,_,_⟩ := o18Path a h
  let i := fun l => N + x.i l
  have mono (l : ℕ) (hl : l < h) : i l < i (l+1) :=
    Nat.add_lt_add_left ((x.between l hl).1.trans (x.between l hl).2) _
  have edges (l m : ℕ) (hl : l < m) (hm : m ≤ h) :
      w.G.Adj (w.c (i m) (x.t m)) (w.c (i l) (x.t l)) ↔ m = l+1 :=
    (o18Translate w _ _ _ _ (x.lower l m hl hm).le).trans (x.edges l m hl hm)
  obtain ⟨l,hl,force⟩ := w.forced i x.t mono x.lower edges
  have left : i l < N + x.j l := Nat.add_lt_add_left (x.between l hl).1 _
  have right : N + x.j l < i (l+1) := Nat.add_lt_add_left (x.between l hl).2 _
  have e := (o18Translate w (i l) (N+x.j l) _ _
    (x.lower l (l+1) (Nat.lt_succ_self _) hl).le).mpr (x.aux l hl)
  have collapse := force _ left right e (w.step _ _ _ right)
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (tail _ (Nat.le_add_right _ _) collapse)

 



def O18Middle {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ h : ℕ, Nonempty (O18Words k h)

theorem ordinary18FromMiddle {W : Type} {T : SimpleGraph W} {k : ℕ}
    (middle : O18Middle T k) : Ordinary18 T k := by
  intro g free clique large
  change O18Goal g
  by_contra bad
  obtain ⟨h,⟨w⟩⟩ := middle g free clique (o18Tower large bad)
  exact o18Impossible w


 



theorem o18PlayTests {g : ℕ → Graph} (play : O18Play g)
    (colors : O18History g → Type) [∀ L, Fintype (colors L)]
    (tests : ∀ L n, (g n).V → colors L) :
    ∃ (t : O18Tower g) (L : ℕ → O18History g), L 0 = [] ∧ ∀ i,
      L (i+1) = (t.A i,t.b i) :: L i ∧
      ∃ a : colors (L (i+1)), ∀ n, ∀ x ∈ t.X (i+1) n, tests (L (i+1)) n x = a := by
  apply play (fun L X => ∃ a : colors L, ∀ n, ∀ x ∈ X n, tests L n x = a)
  intro L Y hY
  obtain ⟨a,r⟩ := o18Thin hY (tests L)
  exact ⟨fun n => {x | x ∈ Y n ∧ tests L n x = a},fun n _ h => h.1,r,a,fun _ _ h => h.2⟩

end GS
