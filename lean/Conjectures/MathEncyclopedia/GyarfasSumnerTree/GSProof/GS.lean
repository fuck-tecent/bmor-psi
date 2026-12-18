import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.
-- Copyright 2026 The Formal Conjectures Authors.

namespace GS
open SimpleGraph

def Bound {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c

def Paper : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ k : ℕ, 0 < k → Bound T k

def ByFunction {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

def Registry : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → ∃ f : ℕ → ℕ, ByFunction T f

theorem compatibility : Paper ↔ Registry := by
  classical
  constructor
  · intro hp W _ _ T _ ht
    have hb := fun n : ℕ => hp T ht (n+1) (Nat.succ_pos n)
    refine ⟨fun n => Classical.choose (hb n), ?_⟩
    intro V _ _ G _ hG
    exact (Classical.choose_spec (hb G.cliqueNum) G (Nat.le_succ _) hG).chromaticNumber_le
  · intro hr W _ T ht k _
    let := Fintype.ofFinite W
    obtain ⟨f,hf⟩ := hr T ht
    refine ⟨(Finset.range (k+1)).sup f, ?_⟩
    intro V _ G hk hG
    let := Fintype.ofFinite V
    exact (chromaticNumber_le_iff_colorable.mp (hf G hG)).mono
      (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem clique_iff {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.cliqueNum ≤ k ↔ G.CliqueFree (k+1) := by
  constructor
  · intro h s hs
    have hle := IsClique.card_le_cliqueNum (tc := hs.isClique)
    rw [hs.card_eq] at hle
    exact Nat.not_succ_le_self k (hle.trans h)
  · intro h
    by_contra! hlt
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hlt s hs

 
def Forcing : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
    ∀ t : ℕ, 0 < t → ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.CliqueFree t → ¬ G.Colorable c → T ⊴ G

theorem forcing_iff : Forcing ↔ Paper := by
  classical
  constructor
  · intro h W _ T ht k _
    obtain ⟨c,hc⟩ := h T ht (k+1) (Nat.succ_pos _)
    exact ⟨c, fun G hk hf => by_contra fun hn => hf (hc G ((clique_iff G k).mp hk) hn)⟩
  · intro h W _ T ht t hpos
    obtain ⟨c,hc⟩ := h T ht t hpos
    refine ⟨c, ?_⟩
    intro V _ G hf hn
    exact by_contra fun he => hn (hc G ((clique_iff G t).mpr (hf.mono (Nat.le_succ t))) he)

 
abbrev Addr (d h : ℕ) := {l : List (Fin d) // l.length ≤ h}

def Full (d h : ℕ) : SimpleGraph (Addr d h) where
  Adj x y := (∃ a, x.val = a :: y.val) ∨ (∃ a, y.val = a :: x.val)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x hx
    rcases hx with ⟨a,e⟩ | ⟨a,e⟩ <;>
      have h := congrArg List.length e <;> simp at h

section Paths
variable {W : Type} {T : SimpleGraph W} {r x y : W}

theorem sameHead (p : T.Walk x r) (q : T.Walk y r) (e : p.support = q.support) :
    x = y := by
  cases p <;> cases q <;> simp at e <;> simp_all

theorem stepAdj (p : T.Walk x r) (q : T.Walk y r) (a : W)
    (e : p.support = a :: q.support) : T.Adj x y := by
  cases p with
  | nil => simp at e
  | cons h t =>
    have he := sameHead t q (List.cons.inj e).2
    exact he ▸ h

theorem adjStep (ht : T.IsTree) (p : T.Walk x r) (q : T.Walk y r)
    (hp : p.IsPath) (hq : q.IsPath) (h : T.Adj x y) :
    p.support = x :: q.support ∨ q.support = y :: p.support := by
  by_cases hy : y ∈ p.support
  · left
    have he := ht.isAcyclic.eq_snd_of_adj_start hp h hy
    cases p with
    | nil => exact (h.ne (by simpa using he.symm)).elim
    | @cons _ z _ hx t =>
      have hz : y = z := by simpa using he
      subst z
      have et := (ht.existsUnique_path _ _).unique
        ((Walk.cons_isPath_iff _ _).mp hp).1 hq
      rw [Walk.support_cons, et]
  · right
    have eq := (ht.existsUnique_path _ _).unique hq (hp.cons (h := h.symm) hy)
    rw [eq, Walk.support_cons]

theorem universal [Fintype W] (ht : T.IsTree) {d : ℕ} (f : W ↪ Fin d) :
    T ⊴ Full d (Fintype.card W) := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp using fun x => ht.connected.exists_isPath x r
  let g : W → Addr d (Fintype.card W) := fun x =>
    ⟨(p x).support.map f, by
      rw [List.length_map]
      exact (hp x).support_nodup.length_le_card⟩
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y e
    exact sameHead _ _ (List.map_injective_iff.mpr f.injective (congrArg Subtype.val e) :
      (p x).support = (p y).support)
  · intro x y
    change ((∃ a, (p x).support.map f = a :: (p y).support.map f) ∨
      (∃ a, (p y).support.map f = a :: (p x).support.map f)) ↔ T.Adj x y
    have reflect : ∀ x y a, (p x).support.map f = a :: (p y).support.map f →
        T.Adj x y := by
      intro u v a e
      obtain ⟨b,l,el⟩ := List.exists_cons_of_ne_nil (p u).support_ne_nil
      rw [el,List.map_cons] at e
      have et := List.map_injective_iff.mpr f.injective (List.cons.inj e).2
      exact stepAdj _ _ b (by rw [el, et] : (p u).support = b :: (p v).support)
    constructor
    · rintro (⟨a,e⟩ | ⟨a,e⟩)
      · exact reflect x y a e
      · exact (reflect y x a e).symm
    · intro h
      rcases adjStep ht _ _ (hp x) (hp y) h with e | e
      · exact Or.inl ⟨f x, by rw [e,List.map_cons]⟩
      · exact Or.inr ⟨f y, by rw [e,List.map_cons]⟩
end Paths

theorem reduceFull
    (full : ∀ d h : ℕ, 2 ≤ d → ∀ k : ℕ, 0 < k → Bound (Full d h) k) : Paper := by
  classical
  intro W _ T ht k hk
  let := Fintype.ofFinite W
  let d := Fintype.card W + 2
  let f : W ↪ Fin d := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by unfold d; omega))
  obtain ⟨c,hc⟩ := full d (Fintype.card W) (by unfold d; omega) k hk
  refine ⟨c, ?_⟩
  intro V _ G hG hn
  exact hc G hG fun he => hn ((universal ht f).trans he)

 
theorem heights (V C : ℕ → Prop) (v0 : V 0) (v1 : V 1) (c0 : C 0)
    (c1 : V 1 → C 0 → C 1)
    (vertex : ∀ h, C (h+1) → V (h+2))
    (cover : ∀ h, V (h+2) → V h → C (h+1) → C h → C (h+2)) :
    ∀ h, V h ∧ C h := by
  suffices ∀ h, (V h ∧ C h) ∧ (V (h+1) ∧ C (h+1)) from fun h => (this h).1
  intro h
  induction h with
  | zero => exact ⟨⟨v0,c0⟩,v1,c1 v1 c0⟩
  | succ h ih =>
    have v := vertex h ih.2.2
    exact ⟨ih.2,v,cover h v ih.1.1 ih.2.2 ih.1.2⟩

 

theorem eraseCommon {I : Type*} {X A : I → Type}
    (L : ∀ i, X i → Finset (A i)) (μ : ∀ i, Set (X i) → ℕ)
    (zero : ∀ i, μ i ∅ = 0) (r : ℕ) (width : ∀ i x, (L i x).card ≤ r)
    (large : ∀ n, ∃ i, n < μ i Set.univ) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
      n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧
      ∀ a ∉ D, μ i {x | x ∈ U ∧ a ∈ L i x} ≤ b := by
  classical
  let P := fun j : ℕ => ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
    n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧ D.card = j
  have p0 : P 0 := by
    intro n
    obtain ⟨i,hi⟩ := large n
    exact ⟨i,Set.univ,∅,hi,fun _ _ => Finset.empty_subset _,rfl⟩
  have bounded : ∀ j, P j → j ≤ r := by
    intro j hj
    obtain ⟨i,U,D,hu,hd,rfl⟩ := hj 0
    have hu' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,zero] at hu; exact Nat.lt_irrefl _ hu)
    obtain ⟨x,hx⟩ := hu'
    exact (Finset.card_le_card (hd x hx)).trans (width i x)
  obtain ⟨j,pj,pnext⟩ : ∃ j, P j ∧ ¬ P (j+1) := by
    by_contra! h
    have all : ∀ j, P j := fun j => Nat.rec p0 h j
    exact Nat.not_succ_le_self r (bounded _ (all (r+1)))
  by_contra! bad
  apply pnext
  intro b
  obtain ⟨n,hn⟩ := bad b
  obtain ⟨i,U,D,hu,hd,hj⟩ := pj n
  obtain ⟨a,ha,hm⟩ := hn i U D hu hd
  refine ⟨i,{x | x ∈ U ∧ a ∈ L i x},insert a D,hm,?_,by rw [Finset.card_insert_of_notMem ha,hj]⟩
  exact fun x hx => Finset.insert_subset hx.2 (hd x hx.1)

 

section Selection
variable {I : Type} [Preorder I]

def LargeClosed (size : I → ℕ) (S : Set I) : Prop :=
  (∀ n, ∃ x ∈ S, n < size x) ∧ ∀ ⦃x y⦄, x ∈ S → y ≤ x → y ∈ S

def Unavoidable (size : I → ℕ) (S : Set I) (out : I → ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ m, ∃ n, ∀ x ∈ S, n < size x → m < out x b

theorem selection (size : I → ℕ) (out : I → ℕ → ℕ)
    (restrict : ∀ {x y}, x ≤ y → ∀ b, out x b ≤ out y b)
    (large : ∀ n, ∃ x, n < size x)
    (supply : ∀ S, LargeClosed size S → ∃ b, ∀ m, ∃ x ∈ S, m < out x b) :
    ∃ S, LargeClosed size S ∧ ∃ b, Unavoidable size S out b := by
  classical
  by_contra! bad
  let Family := {S : Set I // LargeClosed size S}
  have step (b : ℕ) (S : Family) :
      ∃ R : Family, R.val ⊆ S.val ∧ ∃ m, ∀ x ∈ R.val, out x b ≤ m := by
    have h := bad S.val S.property b
    unfold Unavoidable at h
    push Not at h
    obtain ⟨m,hm⟩ := h
    let R := {x | x ∈ S.val ∧ out x b ≤ m}
    have hr : LargeClosed size R := by
      constructor
      · intro n
        obtain ⟨x,hx,hn,ho⟩ := hm n
        exact ⟨x,⟨hx,ho⟩,hn⟩
      · intro x y hx hy
        exact ⟨S.property.2 hx.1 hy, (restrict hy b).trans hx.2⟩
    exact ⟨⟨R,hr⟩, fun _ hx => hx.1,m,fun _ hx => hx.2⟩
  let first : Family := ⟨Set.univ,fun n => by
    obtain ⟨x,hx⟩ := large n
    exact ⟨x,Set.mem_univ _,hx⟩,fun _ _ _ _ => Set.mem_univ _⟩
  let S : ℕ → Family := Nat.rec first (fun b s => (step b s).choose)
  have down (n : ℕ) : (S (n+1)).val ⊆ (S n).val := (step n (S n)).choose_spec.1
  have nested : Antitone (fun n => (S n).val) := antitone_nat_of_succ_le down
  choose x hx hsize using fun n => (S n).property.1 n
  let D := {y | ∃ n, y ≤ x n}
  have hd : LargeClosed size D := by
    refine ⟨fun n => ⟨x n,⟨n,le_rfl⟩,hsize n⟩,?_⟩
    rintro y z ⟨n,hn⟩ hzy
    exact ⟨n,hzy.trans hn⟩
  obtain ⟨b,hb⟩ := supply D hd
  obtain ⟨m,hm⟩ : ∃ m, ∀ y ∈ (S (b+1)).val, out y b ≤ m := (step b (S b)).choose_spec.2
  let M := (Finset.range (b+1)).sup (fun n => out (x n) b)
  obtain ⟨y,⟨n,hn⟩,hy⟩ := hb (max m M)
  apply hy.not_ge
  apply (restrict hn b).trans
  by_cases he : n < b+1
  · exact le_max_of_le_right (Finset.le_sup (f := fun j => out (x j) b)
      (Finset.mem_range.mpr he))
  · exact le_max_of_le_left (hm _ (nested (le_of_not_gt he) (hx n)))
end Selection

 
section Size
variable {V : Type} (G : SimpleGraph V)
def Paint (S : Set V) (n : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

theorem paint_iff (S : Set V) (n : ℕ) :
    Paint G S n ↔ (G.induce S).Colorable n := by
  classical
  constructor
  · rintro ⟨f,h,p⟩
    exact ⟨Coloring.mk (fun x => ⟨f x, h x x.property⟩) fun {x y} e eq =>
      p x x.property y y.property e (congrArg Fin.val eq)⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if h : x ∈ S then (c ⟨x,h⟩).val else 0,?_,?_⟩
    · intro x hx; simp [hx]
    · intro x hx y hy e
      simp only [dite_eq_left hx,dite_eq_left hy]
      exact fun eq => c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)

theorem paintUnion {S U : Set V} {n m : ℕ} (p : Paint G S n) (q : Paint G U m) :
    Paint G (S ∪ U) (n+m) := by
  classical
  obtain ⟨f,hf,pf⟩ := p
  obtain ⟨g,hg,pg⟩ := q
  refine ⟨fun x => if x ∈ S then f x else n + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact lt_of_lt_of_le (hf _ ‹_›) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (hg x (hx.resolve_left ‹_›)) n
  · intro x hx y hy e
    dsimp only
    split <;> split
    · exact pf x ‹_› y ‹_› e
    · exact ne_of_lt (lt_of_lt_of_le (hf x ‹_›) (Nat.le_add_right _ _))
    · exact ne_of_gt (lt_of_lt_of_le (hf y ‹_›) (Nat.le_add_right _ _))
    · exact fun he => pg x (hx.resolve_left ‹_›) y (hy.resolve_left ‹_›) e (Nat.add_left_cancel he)

variable [Finite V]
theorem paintExists (S : Set V) : ∃ n, Paint G S n := by
  classical
  let := Fintype.ofFinite S
  exact ⟨_, (paint_iff G S _).mpr (colorable_of_fintype _)⟩

noncomputable def χ (S : Set V) : ℕ := by
  classical
  exact Nat.find (paintExists G S)

theorem chi_le (S : Set V) (n : ℕ) : χ G S ≤ n ↔ Paint G S n := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf,pf⟩ := Nat.find_spec (paintExists G S)
    exact ⟨f,fun x hx => lt_of_lt_of_le (hf x hx) h,pf⟩
  · exact Nat.find_min' (paintExists G S)

theorem chi_zero : χ G ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((chi_le G _ _).mpr ⟨fun _ => 0,by simp,by simp⟩)

theorem chi_mono {S U : Set V} (h : S ⊆ U) : χ G S ≤ χ G U := by
  obtain ⟨f,hf,pf⟩ := (chi_le G U _).mp le_rfl
  exact (chi_le G _ _).mpr ⟨f,fun x hx => hf x (h hx),fun x hx y hy => pf x (h hx) y (h hy)⟩

theorem chi_union (S U : Set V) : χ G (S ∪ U) ≤ χ G S + χ G U :=
  (chi_le G _ _).mpr (paintUnion G ((chi_le G S _).mp le_rfl) ((chi_le G U _).mp le_rfl))

theorem chi_cover {A : Type} (D : Finset A) (S : A → Set V) (b : ℕ)
    (h : ∀ a ∈ D, χ G (S a) ≤ b) :
    χ G {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    refine le_trans (chi_mono G (U := {x | ∃ i ∈ D, x ∈ S i} ∪ S a) ?_)
      ((chi_union G _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
end Size

section Star
variable {V A : Type} (G : SimpleGraph V) (L : V → Finset A)

def Star (x : V) (d : ℕ) : Prop :=
  ∃ y : Fin d → V, Function.Injective y ∧
    (∀ i, G.Adj x (y i) ∧ Disjoint (L x) (L (y i))) ∧
    ∀ i j, i ≠ j → ¬ G.Adj (y i) (y j) ∧ Disjoint (L (y i)) (L (y j))

 
theorem greedy (x : V) (U : Set V) (adj : ∀ y ∈ U, G.Adj x y)
    (indep : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z)
    (r : ℕ) (width : ∀ y, (L y).card ≤ r) (ne : ∀ y, (L y).Nonempty)
    (d : ℕ) (no : ¬ Star G L x d) :
    ∃ H : Finset A, H.card ≤ (d+1)*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y) := by
  classical
  have aux (n : ℕ) (D : Finset A) :
      (∃ H : Finset A, H.card ≤ D.card + n*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y)) ∨
      (∃ f : Fin n → V, (∀ i, f i ∈ U ∧ Disjoint D (L (f i))) ∧
        ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j))) := by
    induction n generalizing D with
    | zero => exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      by_cases hit : ∀ y ∈ U, ¬ Disjoint D (L y)
      · exact Or.inl ⟨D,Nat.le_add_right _ _,hit⟩
      push Not at hit
      obtain ⟨y,hy,dy⟩ := hit
      rcases ih (D ∪ L y) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
      · left
        refine ⟨H,?_,hh⟩
        rw [Nat.succ_mul]
        have := Finset.card_union_le D (L y)
        have := width y
        omega
      · right
        simp only [Finset.disjoint_union_left] at hf
        refine ⟨Fin.cons y f,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨hy,dy⟩
          | succ i => exact ⟨(hf i).1,(hf i).2.1⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact (hij rfl).elim
          · exact (hf _).2.2
          · exact (hf _).2.2.symm
          · exact pf _ _ fun e => hij (congrArg Fin.succ e)
  rcases aux d (L x) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
  · exact ⟨H,by rw [Nat.succ_mul]; have := width x; omega,hh⟩
  · exfalso
    refine no ⟨f,?_,fun i => ⟨adj _ (hf i).1,(hf i).2⟩,
      fun i j ij => ⟨indep _ (hf i).1 _ (hf j).1,pf i j ij⟩⟩
    intro i j e
    by_contra h
    obtain ⟨a,ha⟩ := ne (f i)
    exact Finset.disjoint_left.mp (pf i j h) ha (e ▸ ha)

 
theorem hitting (r b d : ℕ) (width : ∀ y, (L y).card ≤ r)
    (ne : ∀ y, (L y).Nonempty) (localBound : ∀ x, Paint G {y | G.Adj x y} b)
    (no : ∀ x, ¬ Star G L x d) :
    ∃ H : V → Finset A, (∀ x, (H x).card ≤ b*((d+1)*r)) ∧
      ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y) := by
  classical
  suffices ∀ x, ∃ H : Finset A, H.card ≤ b*((d+1)*r) ∧
      ∀ y, G.Adj x y → ¬ Disjoint H (L y) by
    choose H hs hh using this
    exact ⟨H,hs,hh⟩
  intro x
  obtain ⟨c,hc,pc⟩ := localBound x
  let U := fun i : ℕ => {y | G.Adj x y ∧ c y = i}
  have h (i : ℕ) := greedy G L x (U i) (fun _ hy => hy.1)
    (fun y hy z hz e => pc y hy.1 z hz.1 e (hy.2.trans hz.2.symm)) r width ne d (no x)
  choose B hb hit using h
  refine ⟨(Finset.range b).biUnion B, ?_, ?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans
      (by simp))
  · intro y hy e
    exact hit (c y) y ⟨hy,rfl⟩ (Disjoint.mono_left
      (Finset.subset_biUnion_of_mem B (Finset.mem_range.mpr (hc y hy))) e)
end Star

 
def ListBound {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ r b : ℕ, ∃ c : ℕ, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
    ¬ T ⊴ G → (∀ x, (L x).card ≤ r) →
    (∀ a, χ G {x | a ∈ L x} ≤ b) →
    (∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y)) → G.Colorable c

theorem restrictLists {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b : ℕ) (U : Set V) (L : V → Finset A)
    (width : ∀ x, (L x).card ≤ r)
    (traces : ∀ a, χ G {x | x ∈ U ∧ a ∈ L x} ≤ b)
    (hit : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ Disjoint (L x) (L y)) :
    χ G U ≤ (lb r b).choose := by
  classical
  rw [chi_le, paint_iff]
  apply (lb r b).choose_spec (G.induce U) (fun x => L x.val)
  · intro he
    exact free (he.trans ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩)
  · exact fun x => width x
  · intro a
    obtain ⟨f,hf,pf⟩ := (chi_le G _ _).mp (traces a)
    exact (chi_le _ _ _).mpr ⟨fun x => f x,fun x hx => hf x ⟨x.property,hx⟩,
      fun x hx y hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
  · exact fun x y => hit x x.property y y.property

 

theorem afterErasure {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b s t : ℕ) (L H : V → Finset A)
    (width : ∀ x, (L x).card ≤ r) (short : ∀ x, (H x).card ≤ s)
    (traces : ∀ a, χ G {x | a ∈ L x} ≤ b)
    (hits : ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y))
    (U : Set V) (D : Finset A) (common : ∀ x ∈ U, D ⊆ H x)
    (remTraces : ∀ a ∉ D, χ G {x | x ∈ U ∧ a ∈ H x} ≤ t) :
    χ G U ≤ (lb (s+r) (t+b)).choose + s*b := by
  classical
  by_cases empty : U = ∅
  · simp [empty,chi_zero]
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let B := {y | ∃ a ∈ D, a ∈ L y}
  have small : χ G B ≤ s*b := (chi_cover G D (fun a => {y | a ∈ L y}) b
    (fun a _ => traces a)).trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
      (common x hx)).trans (short x)))
  refine (chi_mono G (show U ⊆ (U \ B) ∪ B from fun y hy =>
    or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩)).trans ((chi_union G _ _).trans
      (Nat.add_le_add ?_ small))
  apply restrictLists lb G free (s+r) (t+b) (U \ B) (fun y => (H y \ D) ∪ L y)
  · intro y
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (short y)) (width y))
  · intro a
    let P := {y | y ∈ U ∧ a ∈ H y \ D}
    have hp : χ G P ≤ t := by
      by_cases ha : a ∈ D
      · have ep : P = ∅ := by ext; simp [P,ha]
        simp [ep,chi_zero]
      · exact (chi_mono G (S := P) (U := {y | y ∈ U ∧ a ∈ H y}) fun y hy => ⟨hy.1,(Finset.mem_sdiff.mp hy.2).1⟩).trans (remTraces a ha)
    refine (chi_mono G (U := P ∪ {y | a ∈ L y}) ?_).trans
      ((chi_union G _ _).trans (Nat.add_le_add hp (traces a)))
    rintro y ⟨hy,he⟩
    exact (Finset.mem_union.mp he).imp_left fun hm => ⟨hy.1,hm⟩
  · intro y _ z hz e
    obtain ⟨a,ha,hz'⟩ := Finset.not_disjoint_iff.mp (hits y z e)
    exact Finset.not_disjoint_iff.mpr ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨ha,fun h => hz.2 ⟨a,h,hz'⟩⟩),Finset.mem_union_right _ hz'⟩

 

theorem starFromLists {W : Type} {I : Type*} {T : SimpleGraph W} (lb : ListBound T)
    {V A : I → Type} [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i))
    (L : ∀ i, V i → Finset (A i)) (r b q d : ℕ)
    (free : ∀ i, ¬ T ⊴ G i)
    (width : ∀ i x, (L i x).card ≤ r) (ne : ∀ i x, (L i x).Nonempty)
    (traces : ∀ i a, χ (G i) {x | a ∈ L i x} ≤ b)
    (localBound : ∀ i x, Paint (G i) {y | (G i).Adj x y} q)
    (large : ∀ n, ∃ i, n < χ (G i) Set.univ) :
    ∃ i x, Star (G i) (L i) x d := by
  classical
  by_contra! no
  choose H short hits using fun i =>
    hitting (G i) (L i) r q d (width i) (ne i) (localBound i) (no i)
  let s := q*((d+1)*r)
  obtain ⟨t,ht⟩ := eraseCommon H (fun i => χ (G i)) (fun i => chi_zero _) s short large
  obtain ⟨i,U,D,hu,hd,hr⟩ := ht ((lb (s+r) (t+b)).choose + s*b)
  exact hu.not_ge (afterErasure lb (G i) (free i) r b s t (L i) (H i)
    (width i) (short i) (traces i) (hits i) U D hd hr)

 
structure Graph where
  V : Type
  fin : Finite V
  G : SimpleGraph V

instance (g : Graph) : Finite g.V := g.fin

def Graph.sub (g : Graph) (S : Set g.V) : Graph := ⟨S,inferInstance,g.G.induce S⟩

def Many (F : Graph → Prop) := ∀ n, ∃ g, F g ∧ n < χ g.G Set.univ

structure Normal {W : Type} (T : SimpleGraph W) (k : ℕ) (F : Graph → Prop)
    (β : ℕ → ℕ) : Prop where
  many : Many F
  hereditary : ∀ g, F g → ∀ S, F (g.sub S)
  free : ∀ g, F g → ¬ T ⊴ g.G
  clique : ∀ g, F g → g.G.cliqueNum ≤ k
  sparse : ∀ g, F g → ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t

theorem localFromM {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (g : Graph) (hg : F g) (x : g.V) : Paint g.G {y | g.G.Adj x y} (β 1) := by
  apply (chi_le _ _ _).mp
  refine le_trans (chi_mono _ ?_) (a.sparse g hg {x} 1)
  intro y hy
  have h : g.G.Adj x y := hy
  have e : ({x} : Set g.V) ∩ g.G.neighborSet y = {x} :=
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h.symm)
  exact ⟨h.ne.symm,by simp [e],by simp [e]⟩

def Private {V A : Type} (G : SimpleGraph V) (L : V → Finset A) (d h : ℕ) : Prop :=
  ∃ f : Full d h ↪g G, ∀ x : Addr d h, x.val.length = h →
    ∀ y, x ≠ y → Disjoint (L (f x)) (L (f y))

def Vertex (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r b : ℕ, ∃ n : ℕ, ∀ g, F g → n < χ g.G Set.univ →
    ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ r) →
      (∀ a, χ g.G {x | a ∈ L x} ≤ b) → Private g.G L d h

theorem addressZero {d : ℕ} (x : Addr d 0) : x.val = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.property)

theorem point {V : Type} (G : SimpleGraph V) (v : V) (d : ℕ) :
    ∃ f : Full d 0 ↪g G, ∀ x, f x = v := by
  have all (x y : Addr d 0) : x = y :=
    Subtype.ext ((addressZero x).trans (addressZero y).symm)
  refine ⟨⟨⟨fun _ => v, fun {x y} _ => all x y⟩,?_⟩,fun _ => rfl⟩
  intro x y
  rw [all x y]
  exact iff_of_false (G.loopless.irrefl _) ((Full d 0).loopless.irrefl _)

theorem vertexZero (F : Graph → Prop) : Vertex F 0 := by
  intro d _ r b
  refine ⟨0,?_⟩
  intro g _ h A L _ _
  have hv : Nonempty g.V := by
    by_contra! he
    have e : (Set.univ : Set g.V) = ∅ := Set.eq_empty_of_forall_notMem (fun x => isEmptyElim x)
    simp [e,chi_zero] at h
  obtain ⟨v⟩ := hv
  obtain ⟨f,_⟩ := point g.G v d
  exact ⟨f,fun x _ y he => (he (Subtype.ext ((addressZero x).trans (addressZero y).symm))).elim⟩

def root (d : ℕ) : Addr d 1 := ⟨[],by simp⟩
def tip {d : ℕ} (i : Fin d) : Addr d 1 := ⟨[i],by simp⟩

theorem heightOneCases {d : ℕ} (x : Addr d 1) : x = root d ∨ ∃ i, x = tip i := by
  rcases x with ⟨_ | ⟨i,_ | ⟨j,l⟩⟩,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
  · simp at h

theorem starPrivate {V A : Type} {G : SimpleGraph V} {L : V → Finset A}
    {d : ℕ} {x : V} (h : Star G L x d) : Private G L d 1 := by
  obtain ⟨y,inj,cen,pair⟩ := h
  let f : Addr d 1 → V := fun a => a.val.head?.elim x y
  have yn (i j : Fin d) : ¬ G.Adj (y i) (y j) := by
    by_cases e : i = j
    · subst j; simp
    · exact (pair i j e).1
  have fi : Function.Injective f := by
    intro a b e
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · rfl
    · exact ((cen j).1.ne e).elim
    · exact ((cen i).1.ne e.symm).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b}, G.Adj (f a) (f b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · simp
    · exact iff_of_true (cen j).1 (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (cen i).1.symm (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (yn i j) (by simp [Full,tip])
  refine ⟨⟨⟨f,fi⟩,fa⟩,?_⟩
  intro a ha b ne
  change Disjoint (L (f a)) (L (f b))
  rcases heightOneCases a with rfl | ⟨i,rfl⟩
  · simp [root] at ha
  rcases heightOneCases b with rfl | ⟨j,rfl⟩
  · exact (cen i).2.symm
  · exact (pair i j (fun e => ne (congrArg tip e))).2

section Names
variable {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A)

noncomputable def named (x : V) : Finset (A ⊕ V) := by
  classical
  exact insert (.inr x) ((L x).map (Function.Embedding.inl))

omit [Finite V] in
theorem namedWidth {r : ℕ} (w : ∀ x, (L x).card ≤ r) (x : V) :
    (named L x).card ≤ r+1 := by
  classical
  unfold named
  exact (Finset.card_insert_le _ _).trans (by simpa using w x)

theorem nameTrace (x : V) : χ G {y | y = x} ≤ 1 := by
  refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
  intro y hy z hz e
  exact (e.ne ((show y = x from hy).trans (show z = x from hz).symm)).elim

omit [Finite V] in
theorem inlValue (a : A) : (Function.Embedding.inl : A ↪ A ⊕ V) a = Sum.inl a := rfl
omit [Finite V] in
theorem inrValue (v : V) : (Function.Embedding.inr : V ↪ A ⊕ V) v = Sum.inr v := rfl

theorem namedTrace {b : ℕ} (h : ∀ a, χ G {x | a ∈ L x} ≤ b) (a : A ⊕ V) :
    χ G {x | a ∈ named L x} ≤ b+1 := by
  classical
  cases a with
  | inl a =>
    simpa [named, inlValue] using (h a).trans (Nat.le_succ b)
  | inr v =>
    simpa [named, inlValue,eq_comm] using
      (nameTrace G v).trans (Nat.le_add_left 1 b)

omit [Finite V] in
theorem forgetNames {d h : ℕ} (p : Private G (named L) d h) : Private G L d h := by
  classical
  obtain ⟨f,hf⟩ := p
  refine ⟨f,fun x hx y ne => Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  have hm : Sum.inl a ∈ named L (f x) := by simp [named,ha]
  exact Finset.disjoint_left.mp (hf x hx y ne) hm (by simp [named,hb])
end Names

theorem vertexOne {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (lb : ListBound T) : Vertex F 1 := by
  classical
  intro d _ r b
  by_contra! h
  choose g hg hn A L hw ht hp using h
  obtain ⟨i,x,p⟩ := starFromLists lb (fun i => (g i).G) (fun i => named (L i))
    (r+1) (b+1) (β 1) d (fun i => a.free _ (hg i)) (fun i => namedWidth _ (hw i))
    (fun i x => ⟨Sum.inr x,by simp [named]⟩)
    (fun i => namedTrace _ _ (ht i)) (fun i => localFromM a _ (hg i))
    (fun n => ⟨n,hn n⟩)
  exact hp i (forgetNames _ _ (starPrivate p))

 

structure Blocks (g : Graph) (r : ℕ) where
  X : Set g.V
  B : Type
  fin : Finite B
  pos : B × Fin r ↪ g.V
  outside : ∀ p, pos p ∉ X
  independent : ∀ i a b, ¬ g.G.Adj (pos (a,i)) (pos (b,i))
  ρ : Set B → ℕ
  mono : Monotone ρ
  subadd : ∀ U W, ρ (U ∪ W) ≤ ρ U + ρ W
  card : ∀ U, ρ U ≤ U.ncard

namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

def support (x : g.V) : Set p.B := {b | ∃ i, g.G.Adj x (p.pos (b,i))}
def rows (U : Set p.B) : Set g.V := {x | x ∈ p.X ∧ ∃ b ∈ U, b ∈ p.support x}
def rowsAt (U : Set p.B) (i : Fin r) : Set g.V :=
  {x | x ∈ p.X ∧ ∃ b ∈ U, g.G.Adj x (p.pos (b,i))}

def Regular (σ : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ x ∈ p.X, χ g.G (p.rows (p.support x)) ≤ σ) ∧
  (∀ U i, χ g.G (p.rows U \ p.rowsAt U i) ≤ σ) ∧
  ∀ t U, t < p.ρ U → ∃ D ⊆ U, Set.ncard D ≤ w t ∧ t < p.ρ D

def kept (S : Set g.V) (x : g.V) : Set p.B :=
  {b | b ∈ p.support x ∧ ∀ y ∈ S, y ≠ x → b ∉ p.support y}

def Result (d h K : ℕ) : Prop :=
  ∃ (i : Fin r) (f : Full d h ↪g g.G),
    (∀ u, f u ∈ p.X ∨ ∃ b, f u = p.pos (b,i)) ∧
    ∀ u : Addr d h, u.val.length = h →
      f u ∈ p.X ∧ K < p.ρ (p.kept (Set.range f ∩ p.X) (f u))
end Blocks

def Cover (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ (σ K : ℕ) (w : ℕ → ℕ),
    ∃ n : ℕ, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w →
      n < χ g.G p.X → (∀ x ∈ p.X, n < p.ρ (p.support x)) → p.Result d h K

theorem coverZero (F : Graph → Prop) : Cover F 0 := by
  intro d _ r hr σ K w
  refine ⟨K,?_⟩
  intro g _ p _ hx hρ
  have hne : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,chi_zero] at hx; omega)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hf⟩ := point g.G x d
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (by rw [hf]; exact hx),?_⟩
  intro u _
  rw [hf]
  refine ⟨hx,lt_of_lt_of_le (hρ x hx) (p.mono ?_)⟩
  intro b hb
  refine ⟨hb,?_⟩
  rintro y ⟨⟨z,rfl⟩,_⟩ ne
  exact (ne (hf z)).elim

theorem chi_univ {V : Type} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    χ G Set.univ ≤ n ↔ G.Colorable n := by
  rw [chi_le]
  constructor
  · rintro ⟨f,hf,pf⟩
    exact ⟨Coloring.mk (fun x => ⟨f x,hf x trivial⟩) fun {x y} e he =>
      pf x trivial y trivial e (congrArg Fin.val he)⟩
  · rintro ⟨c⟩
    exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,fun x _ y _ e he => c.valid e (Fin.ext he)⟩

 
theorem finish {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    {k F β} (a : Normal T k F β) (all : ∀ h, Vertex F h) : False := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W + 2
  let f : W ↪ Fin d := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by unfold d; omega))
  obtain ⟨n,hn⟩ := all (Fintype.card W) d (by unfold d; omega) 1 1
  obtain ⟨g,hg,he⟩ := a.many n
  obtain ⟨e,_⟩ := hn g hg he (fun x => {x} : g.V → Finset g.V) (by simp)
    (fun x => by simpa [eq_comm] using nameTrace g.G x)
  exact a.free g hg ((universal ht f).trans ⟨e⟩)

 
def Normalization {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  Many (fun g => ¬ T ⊴ g.G ∧ g.G.cliqueNum ≤ k) → ∃ F β, Normal T k F β

structure Steps (F : Graph → Prop) : Prop where
  vertex : ∀ h, Cover F (h+1) → Vertex F (h+2)
  first : Vertex F 1 → Cover F 0 → Cover F 1
  cover : ∀ h, Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h → Cover F (h+2)

theorem conditionalBound {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (k : ℕ) (norm : Normalization T k) (lists : ListBound T)
    (steps : ∀ F β, Normal T k F β → Steps F) : Bound T k := by
  classical
  by_contra failure
  unfold Bound at failure
  push Not at failure
  have many : Many (fun g => ¬ T ⊴ g.G ∧ g.G.cliqueNum ≤ k) := by
    intro n
    obtain ⟨V,fin,G,hk,hf,hc⟩ := failure n
    exact ⟨⟨V,fin,G⟩,⟨fun ⟨e⟩ => hf.false e,hk⟩,lt_of_not_ge (fun h => hc ((chi_univ G n).mp h))⟩
  obtain ⟨F,β,a⟩ := norm many
  have s := steps F β a
  exact finish ht a fun h => (heights (Vertex F) (Cover F) (vertexZero F)
    (vertexOne a lists) (coverZero F) s.first s.vertex s.cover h).1

theorem conditionalRegistry
    (norm : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → Normalization T k)
    (lists : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ListBound T)
    (steps : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → ∀ F β, Normal T k F β → Steps F) : Registry := by
  apply compatibility.mp
  intro W _ T ht k hk
  exact conditionalBound ht k (norm T ht k hk) (lists T ht) (steps T ht k hk)

theorem chi_sub (g : Graph) (S : Set g.V) :
    χ (g.sub S).G Set.univ = χ g.G S := by
  apply Nat.le_antisymm
  · apply (chi_univ _ _).mpr
    exact (paint_iff _ _ _).mp ((chi_le _ _ _).mp le_rfl)
  · apply (chi_le _ _ _).mpr
    exact (paint_iff _ _ _).mpr ((chi_univ _ _).mp le_rfl)

theorem chi_trace_sub (g : Graph) (S U : Set g.V) :
    χ (g.sub S).G {x : S | x.val ∈ U} ≤ χ g.G (S ∩ U) := by
  obtain ⟨f,hf,pf⟩ := (chi_le g.G (S ∩ U) _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x : S => f x,fun (x : S) hx => hf x ⟨x.property,hx⟩,
    fun (x : S) hx (y : S) hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩

 

theorem crossTree {I : Type*} {A : I → Type} {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (g : I → Graph) (hg : ∀ i, F (g i)) (U : ∀ i, Set (g i).V)
    (L R : ∀ i, (g i).V → Finset (A i)) (r t e : ℕ)
    (wl : ∀ i x, (L i x).card ≤ r) (wr : ∀ i x, (R i x).card ≤ t)
    (tr : ∀ i a, χ (g i).G {x | x ∈ U i ∧ a ∈ R i x} ≤ e)
    (large : ∀ n, ∃ i, n < χ (g i).G (U i)) :
    ∃ i, ∃ f : Full d h ↪g (g i).G, (∀ u, f u ∈ U i) ∧
      ∀ u : Addr d h, u.val.length = h → ∀ z, u ≠ z → Disjoint (L i (f u)) (R i (f z)) := by
  classical
  obtain ⟨b,hb⟩ := eraseCommon L (fun i S => χ (g i).G (S ∩ U i))
    (fun i => by simp [chi_zero]) r wl (by simpa using large)
  obtain ⟨n,hn⟩ := v d hd (r+t) (b+e)
  obtain ⟨i,Y,D,hy,com,rem⟩ := hb (n+r*e)
  have ny : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl; simp [chi_zero] at hy)
  obtain ⟨x,hx⟩ := ny
  let B := {y | ∃ a ∈ D, y ∈ U i ∧ a ∈ R i y}
  have small : χ (g i).G B ≤ r*e := (chi_cover _ D
    (fun a => {y | y ∈ U i ∧ a ∈ R i y}) e (fun a _ => tr i a)).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com x hx)).trans (wl i x)))
  let S := (Y ∩ U i) \ B
  have big : n < χ (g i).G S := by
    have sub : Y ∩ U i ⊆ S ∪ B := fun y hy => or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩
    have := (chi_mono _ sub).trans (chi_union (g i).G S B)
    omega
  let J := fun y => (L i y \ D) ∪ R i y
  have wj (y : S) : (J y).card ≤ r+t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (wl i y)) (wr i y))
  have tj (a : A i) : χ ((g i).sub S).G {y : S | a ∈ J y} ≤ b+e := by
    apply (chi_trace_sub (g i) S {y | a ∈ J y}).trans
    let P := {y | y ∈ Y ∧ a ∈ L i y \ D} ∩ U i
    have hp : χ (g i).G P ≤ b := by
      by_cases ha : a ∈ D
      · simp [P,ha,chi_zero]
      · apply le_trans _ (rem a ha)
        exact chi_mono _ fun y h => ⟨⟨h.1.1,(Finset.mem_sdiff.mp h.1.2).1⟩,h.2⟩
    refine le_trans (chi_mono _ (U := P ∪ {y | y ∈ U i ∧ a ∈ R i y}) ?_)
      ((chi_union _ _ _).trans (Nat.add_le_add hp (tr i a)))
    rintro y ⟨hs,hj⟩
    exact (Finset.mem_union.mp hj).imp (fun ha => ⟨⟨hs.1.1,ha⟩,hs.1.2⟩) (fun ha => ⟨hs.1.2,ha⟩)
  obtain ⟨f,hf⟩ := hn _ (her _ (hg i) S) (by rw [chi_sub]; exact big)
    (fun y : S => J y) wj tj
  let inc : ((g i).sub S).G ↪g (g i).G := ⟨Function.Embedding.subtype _,Iff.rfl⟩
  refine ⟨i,inc.comp f,fun u => (f u).property.1.2,?_⟩
  intro u hu z ne
  apply Finset.disjoint_left.mpr
  intro a ha hz
  have nad : a ∉ D := fun ad => (f z).property.2 ⟨a,ad,(f z).property.1.2,hz⟩
  exact Finset.disjoint_left.mp (hf u hu z ne)
    (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,nad⟩)) (Finset.mem_union_right _ hz)

instance addrFinite (d h : ℕ) : Finite (Addr d h) := (List.finite_length_le (Fin d) h).to_subtype

namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

theorem rhoCover {A : Type} (D : Finset A) (S : A → Set p.B) (b : ℕ)
    (h : ∀ a ∈ D, p.ρ (S a) ≤ b) :
    p.ρ {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have := p.card ∅
    simpa using this
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    refine le_trans (p.mono (show _ ⊆ {x | ∃ i ∈ D, x ∈ S i} ∪ S a from ?_))
      ((p.subadd _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩

 
def small (W : Set p.B) (U : Set g.V) (e : ℕ) : Prop :=
  χ g.G {x | x ∈ U ∧ e < p.ρ (W ∩ p.support x)} ≤ e

theorem small_mono {W W' : Set p.B} {U U' : Set g.V} {e e' : ℕ}
    (hs : p.small W U e) (hw : W' ⊆ W) (hu : U' ⊆ U) (he : e ≤ e') :
    p.small W' U' e' := by
  unfold small at *
  exact le_trans (chi_mono g.G (S := {x | x ∈ U' ∧ e' < p.ρ (W' ∩ p.support x)}) (U := {x | x ∈ U ∧ e < p.ρ (W ∩ p.support x)}) fun x hx =>
    ⟨hu hx.1,lt_of_le_of_lt he (lt_of_lt_of_le hx.2 (p.mono (Set.inter_subset_inter hw (Set.Subset.refl _))))⟩)
    (hs.trans he)

theorem small_add {W W' : Set p.B} {U : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W' U b) : p.small (W ∪ W') U (a+b) := by
  let S := {x | x ∈ U ∧ a < p.ρ (W ∩ p.support x)}
  let S' := {x | x ∈ U ∧ b < p.ρ (W' ∩ p.support x)}
  unfold small
  refine (chi_mono _ (U := S ∪ S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx,hx'⟩
  rw [Set.union_inter_distrib_right] at hx'
  by_cases ht : a < p.ρ (W ∩ p.support x)
  · exact Or.inl ⟨hx,ht⟩
  · exact Or.inr ⟨hx,by have := p.subadd (W ∩ p.support x) (W' ∩ p.support x); omega⟩

theorem small_add_rows {W : Set p.B} {U U' : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W U' b) : p.small W (U ∪ U') (a+b) := by
  let S := {x | x ∈ U ∧ a < p.ρ (W ∩ p.support x)}
  let S' := {x | x ∈ U' ∧ b < p.ρ (W ∩ p.support x)}
  unfold small
  refine (chi_mono _ (U := S ∪ S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx|hx,he⟩
  · exact Or.inl ⟨hx,by omega⟩
  · exact Or.inr ⟨hx,by omega⟩

theorem privacy {d h K c : ℕ} (hr : 0 < r) (f : Full d h ↪g g.G)
    (rowsOnly : ∀ u, f u ∈ p.X) (D : g.V → Set p.B)
    (sub : ∀ u, D (f u) ⊆ p.support (f u))
    (big : ∀ u, K + Nat.card (Addr d h)*c < p.ρ (D (f u)))
    (bound : ∀ u : Addr d h, u.val.length = h → ∀ z, u ≠ z →
      p.ρ (D (f u) ∩ p.support (f z)) ≤ c) : p.Result d h K := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (rowsOnly u),?_⟩
  intro u hu
  refine ⟨rowsOnly u,?_⟩
  let S := Set.range f ∩ p.X
  let J := Finset.univ.erase u
  let A := fun z => D (f u) ∩ p.support (f z)
  let E := {b | ∃ z ∈ J, b ∈ A z}
  have he : p.ρ E ≤ Nat.card (Addr d h)*c := by
    apply (p.rhoCover J A c (fun z hz => bound u hu z (Finset.ne_of_mem_erase hz).symm)).trans
    rw [Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right c (Finset.card_le_univ J)
  have inc : D (f u) ⊆ p.kept S (f u) ∪ E := by
    intro b hb
    apply or_iff_not_imp_right.mpr
    intro hn
    refine ⟨sub u hb,?_⟩
    rintro y ⟨⟨z,rfl⟩,_⟩ ne hy
    exact hn ⟨z,Finset.mem_erase.mpr ⟨fun e => ne (congrArg f e),Finset.mem_univ _⟩,hb,hy⟩
  exact lt_of_not_ge fun hn =>
    (big u).not_ge ((p.mono inc).trans ((p.subadd _ _).trans (Nat.add_le_add hn he)))
end Blocks

 
structure Description (F : Graph → Prop) (r s t e E : ℕ) where
  g : Graph
  member : F g
  p : Blocks g r
  U : Set g.V
  sub : U ⊆ p.X
  W : Set p.B
  A : Type
  I : p.B → Finset A
  R : g.V → Finset A
  wi : ∀ b, (I b).card ≤ s
  wr : ∀ x, (R x).card ≤ t
  traces : ∀ a, p.small {b | b ∈ W ∧ a ∈ I b} U e ∨
    χ g.G {x | x ∈ U ∧ a ∈ R x} ≤ e
  error : ∀ y ∈ U, p.ρ {b | b ∈ W ∩ p.support y ∧ Disjoint (I b) (R y)} ≤ E

namespace Description
variable {F : Graph → Prop} {r s t e E : ℕ} (j : Description F r s t e E)

def trace (a : j.A) := {b | b ∈ j.W ∧ a ∈ j.I b}
def retain (x : j.g.V) (a : j.A) :=
  j.p.small (j.trace a) j.U e → e < j.p.ρ (j.trace a ∩ j.p.support x)

noncomputable def right (x : j.g.V) : Finset j.A := by
  classical
  exact (j.R x).filter (j.retain x)

noncomputable def left (D : j.g.V → Finset j.p.B) (x : j.g.V) : Finset j.A := by
  classical
  exact ((D x).biUnion j.I).filter (j.retain x)

theorem rightWidth (x : j.g.V) : (j.right x).card ≤ t := by
  classical
  exact (Finset.card_filter_le _ _).trans (j.wr x)

theorem leftWidth (D : j.g.V → Finset j.p.B) {m : ℕ} (w : ∀ x, (D x).card ≤ m)
    (x : j.g.V) : (j.left D x).card ≤ m*s := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun b _ => j.wi b)).trans
      (by simpa using Nat.mul_le_mul_right s (w x))))

theorem rightTrace {Y : Set j.g.V} (hy : Y ⊆ j.U) (a : j.A) :
    χ j.g.G {x | x ∈ Y ∧ a ∈ j.right x} ≤ e := by
  classical
  rcases j.traces a with h | h
  · unfold Blocks.small at h
    apply le_trans _ h
    apply chi_mono
    rintro x ⟨hx,ha⟩
    exact ⟨hy hx,(Finset.mem_filter.mp ha).2 h⟩
  · apply le_trans _ h
    apply chi_mono
    rintro x ⟨hx,ha⟩
    exact ⟨hy hx,(Finset.mem_filter.mp ha).1⟩

 
theorem overlap (D : j.g.V → Finset j.p.B) {x y : j.g.V} (hy : y ∈ j.U)
    (sub : ↑(D x) ⊆ j.W ∩ j.p.support x)
    (dis : Disjoint (j.left D x) (j.right y)) :
    j.p.ρ ((D x : Set j.p.B) ∩ j.p.support y) ≤ E + t*e := by
  classical
  let B := {b | b ∈ j.W ∩ j.p.support y ∧ Disjoint (j.I b) (j.R y)}
  let A := fun a => {b | b ∈ D x ∧ b ∈ j.p.support y ∧ a ∈ j.I b}
  have low : ∀ a ∈ j.R y, j.p.ρ (A a) ≤ e := by
    intro a ha
    by_contra! h
    have ht (z : j.g.V) (hz : A a ⊆ j.trace a ∩ j.p.support z) : j.retain z a :=
      fun _ => lt_of_lt_of_le h (j.p.mono hz)
    have tx : j.retain x a := ht x fun b hb =>
      ⟨⟨(sub hb.1).1,hb.2.2⟩,(sub hb.1).2⟩
    have ty : j.retain y a := ht y fun b hb =>
      ⟨⟨(sub hb.1).1,hb.2.2⟩,hb.2.1⟩
    have ne : (A a).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro he
      have hc := j.p.card (A a)
      rw [he,Set.ncard_empty] at hc
      rw [he] at h
      omega)
    obtain ⟨b,hb⟩ := ne
    have al : a ∈ j.left D x := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨b,hb.1,hb.2.2⟩,tx⟩
    exact Finset.disjoint_left.mp dis al (Finset.mem_filter.mpr ⟨ha,ty⟩)
  let C := {b | ∃ a ∈ j.R y, b ∈ A a}
  have inc : (D x : Set j.p.B) ∩ j.p.support y ⊆ B ∪ C := by
    rintro b ⟨hb,hby⟩
    by_cases h : Disjoint (j.I b) (j.R y)
    · exact Or.inl ⟨⟨(sub hb).1,hby⟩,h⟩
    obtain ⟨a,hb',ha⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inr ⟨a,ha,hb,hby,hb'⟩
  exact (j.p.mono inc).trans ((j.p.subadd B C).trans (Nat.add_le_add (j.error y hy)
    ((j.p.rhoCover _ _ _ low).trans (Nat.mul_le_mul_right _ (j.wr y)))))
end Description

 

theorem lemma8 {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ → ℕ) :
    ∃ n, ∀ j : Description F r s t e E, j.p.Regular σ w →
      ¬ j.p.Result d h K → j.p.small j.W j.U n := by
  classical
  let m := K + Nat.card (Addr d h) * (E + t*e)
  by_contra! bad
  choose j reg fail big using fun n => bad (n+m)
  let Y := fun n => {x | x ∈ (j n).U ∧ n+m < (j n).p.ρ ((j n).W ∩ (j n).p.support x)}
  have large (n : ℕ) : n < χ (j n).g.G (Y n) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_not_ge (big n))
  have sub (n : ℕ) : Y n ⊆ (j n).U := fun _ h => h.1
  have wit (n : ℕ) (x : (j n).g.V) :
      ∃ D : Finset (j n).p.B, D.card ≤ w m ∧
        (x ∈ Y n → ↑D ⊆ (j n).W ∩ (j n).p.support x ∧ m < (j n).p.ρ D) := by
    by_cases hx : x ∈ Y n
    · let : Finite (j n).p.B := (j n).p.fin
      obtain ⟨S,hS,hs,hm⟩ := (reg n).2.2 m _ (lt_of_le_of_lt (Nat.le_add_left m n) hx.2)
      have fin := Set.toFinite S
      refine ⟨fin.toFinset,?_,fun _ => ?_⟩
      · simpa [Set.ncard_eq_toFinset_card S fin] using hs
      · rw [Set.Finite.coe_toFinset]
        exact ⟨hS,hm⟩
    exact ⟨∅,by simp,fun hy => (hx hy).elim⟩
  choose D dw dh using wit
  obtain ⟨n,f,fy,fd⟩ := crossTree her v hd (fun n => (j n).g) (fun n => (j n).member) Y
    (fun n => (j n).left (D n)) (fun n => (j n).right) (w m*s) t e
    (fun n => (j n).leftWidth _ (dw n)) (fun n => (j n).rightWidth)
    (fun n => (j n).rightTrace (sub n)) (fun n => ⟨n,large n⟩)
  apply fail n
  exact (j n).p.privacy (c := E+t*e) hr f (fun u => (j n).sub (sub n (fy u)))
    (fun x => ↑(D n x)) (fun u _ hb => ((dh n _ (fy u)).1 hb).2)
    (fun u => (dh n _ (fy u)).2)
    (fun u hu z ne => (j n).overlap (D n) (sub n (fy z)) (dh n _ (fy u)).1 (fd u hu z ne))

namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

theorem small_exists (W : Set p.B) (U : Set g.V) : ∃ n, p.small W U n :=
  ⟨χ g.G U, chi_mono _ fun _ h => h.1⟩

 
noncomputable def κ (W : Set p.B) (U : Set g.V) : ℕ := by
  classical
  exact Nat.find (p.small_exists W U)

theorem kappa_le (W : Set p.B) (U : Set g.V) (n : ℕ) :
    p.κ W U ≤ n ↔ p.small W U n := by
  classical
  exact ⟨fun h => p.small_mono (Nat.find_spec (p.small_exists W U))
    (Set.Subset.refl _) (Set.Subset.refl _) h, Nat.find_min' (p.small_exists W U)⟩

theorem kappa_mono {W W' : Set p.B} {U U' : Set g.V} (hw : W ⊆ W') (hu : U ⊆ U') :
    p.κ W U ≤ p.κ W' U' :=
  (p.kappa_le _ _ _).mpr (p.small_mono ((p.kappa_le W' U' _).mp le_rfl) hw hu le_rfl)

theorem kappa_subadd (W W' : Set p.B) (U : Set g.V) :
    p.κ (W ∪ W') U ≤ p.κ W U + p.κ W' U :=
  (p.kappa_le _ _ _).mpr (p.small_add ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W' U _).mp le_rfl))

theorem kappa_subadd_rows (W : Set p.B) (U U' : Set g.V) :
    p.κ W (U ∪ U') ≤ p.κ W U + p.κ W U' :=
  (p.kappa_le _ _ _).mpr (p.small_add_rows ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W U' _).mp le_rfl))

theorem kappa_rows (W : Set p.B) (U : Set g.V) :
    p.κ W U ≤ χ g.G {x | x ∈ U ∧ ∃ b ∈ W, b ∈ p.support x} := by
  apply (p.kappa_le _ _ _).mpr
  apply chi_mono
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  have hs : (W ∩ p.support x).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro h
    have hc := p.card (W ∩ p.support x)
    rw [h,Set.ncard_empty] at hc
    rw [h] at hx'
    omega)
  obtain ⟨b,hb,hb'⟩ := hs
  exact ⟨b,hb,hb'⟩

theorem kappa_large (W : Set p.B) (U : Set g.V) (n : ℕ) :
    n < p.κ W U ↔ ∃ Y ⊆ U, n < χ g.G Y ∧ ∀ y ∈ Y, n < p.ρ (W ∩ p.support y) := by
  rw [← not_le,p.kappa_le]
  unfold small
  constructor
  · intro h
    exact ⟨{x | x ∈ U ∧ n < p.ρ (W ∩ p.support x)},fun _ hx => hx.1,lt_of_not_ge h,fun _ hx => hx.2⟩
  · rintro ⟨Y,hy,hn,hρ⟩ h
    exact hn.not_ge ((chi_mono _ (S := Y) (U := {x | x ∈ U ∧ n < p.ρ (W ∩ p.support x)})
      fun x hx => ⟨hy hx,hρ x hx⟩).trans h)
end Blocks

 


theorem avoidance {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ → ℕ) :
    ∃ n, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w → ¬ p.Result d h K →
    ∀ (W : Set p.B) (U : Set g.V), U ⊆ p.X →
    (∀ x ∈ U, n < p.ρ (W ∩ p.support x)) →
    ∀ {A : Type} (J : p.B → Finset A), (∀ b, (J b).card ≤ s) →
    (∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e) →
    χ g.G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
      p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E} ≤ n := by
  classical
  obtain ⟨n,hn⟩ := lemma8 her v hd r s t e E σ K hr w
  refine ⟨n,?_⟩
  intro g hg p reg fail W U sub big A J width trace
  let Y := {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
    p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E}
  have select (x : g.V) : ∃ D : Finset A, D.card ≤ t ∧ (x ∈ Y →
      p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose R wr err using select
  let j : Description F r s t e E :=
    ⟨g,hg,p,Y,fun _ hx => sub hx.1,W,A,J,R,width,wr,
      fun a => Or.inl ((p.kappa_le _ _ _).mp
        ((p.kappa_mono (Set.Subset.refl _) (show Y ⊆ U from fun _ hx => hx.1)).trans
          (trace a))),err⟩
  have le := (p.kappa_le W Y n).mpr (hn j reg fail)
  exact le_of_not_gt fun h => le.not_gt ((p.kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,h,fun x hx => big x hx.1⟩)

 

theorem ramsey {V : Type} (G : SimpleGraph V) (S : Finset V) (k h : ℕ)
    (size : (k+h).choose k ≤ S.card) :
    (∃ A ⊆ S, G.IsNClique (k+1) A) ∨
    (∃ A ⊆ S, A.card = h+1 ∧ G.IsIndepSet A) := by
  classical
  induction k generalizing h S with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
    exact Or.inl ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp⟩
  | succ k ih =>
    induction h generalizing S with
    | zero =>
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
      exact Or.inr ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ h jh =>
      have pos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) size
      obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
      let U := (S.erase x).filter (G.Adj x)
      let D := (S.erase x).filter (fun y => ¬ G.Adj x y)
      have split : U.card + D.card = S.card - 1 :=
        (Finset.card_filter_add_card_filter_not (G.Adj x)).trans (Finset.card_erase_of_mem hx)
      have up : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have down : D ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases q : (k+(h+1)).choose k ≤ U.card
      · rcases ih U (h+1) q with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨insert x A, Finset.insert_subset hx (ha.trans up),
            hc.insert fun y hy => (Finset.mem_filter.mp (ha hy)).2⟩
        · exact Or.inr ⟨A,ha.trans up,hs,hc⟩
      · rw [show k+1+(h+1) = k+(h+1)+1 by omega,Nat.choose_succ_succ] at size
        have q' : (k+1+h).choose (k+1) ≤ D.card := by
          rw [show k+1+h = k+(h+1) by omega]
          change (k+(h+1)).choose k.succ ≤ D.card
          omega
        rcases jh D q' with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨A,ha.trans down,hc⟩
        · have hn : x ∉ A := fun he =>
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp (ha he)).1) rfl
          refine Or.inr ⟨insert x A,Finset.insert_subset hx (ha.trans down),
            by rw [Finset.card_insert_of_notMem hn,hs],?_⟩
          rw [Finset.coe_insert,SimpleGraph.isIndepSet_iff]
          let : Std.Symm (fun x y => ¬ G.Adj x y) := ⟨fun _ _ h e => h e.symm⟩
          exact (G.isIndepSet_iff.mp hc).insert_of_symm fun y hy _ => (Finset.mem_filter.mp (ha hy)).2

theorem paint_of_degree {V : Type} (G : SimpleGraph V) (S : Finset V) (n : ℕ)
    [DecidableRel G.Adj] (degree : ∀ x, (S.filter (G.Adj x)).card < n) :
    Paint G S n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert x S hx ih =>
    have deg (y : V) : (S.filter (G.Adj y)).card < n :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_insert x S))) (degree y)
    obtain ⟨f,hf,pf⟩ := ih deg
    let B := (S.filter (G.Adj x)).image f
    have small : B.card < n := lt_of_le_of_lt Finset.card_image_le (deg x)
    obtain ⟨c,hc,hc'⟩ : ∃ c ∈ Finset.range n, c ∉ B := by
      by_contra! h
      have := Finset.card_le_card (show Finset.range n ⊆ B from fun y hy => h y hy)
      rw [Finset.card_range] at this
      omega
    have avoid (y : V) (hy : y ∈ S) (e : G.Adj x y) : c ≠ f y :=
      fun eq => hc' (eq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hy,e⟩))
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact Finset.mem_range.mp hc
      · exact hf y ((Finset.mem_insert.mp hy).resolve_left ‹_›)
    · intro y hy z hz e
      dsimp only
      split <;> split
      · exact (e.ne (by subst_vars; rfl)).elim
      · subst y; exact avoid z ((Finset.mem_insert.mp hz).resolve_left ‹_›) e
      · subst z; exact (avoid y ((Finset.mem_insert.mp hy).resolve_left ‹_›) e.symm).symm
      · exact pf y ((Finset.mem_insert.mp hy).resolve_left ‹_›) z
          ((Finset.mem_insert.mp hz).resolve_left ‹_›) e

 

theorem stars (h k : ℕ) : Bound (Full (h+1) 1) k := by
  classical
  refine ⟨(k+h).choose k,?_⟩
  intro V _ G hk free
  let := Fintype.ofFinite V
  apply (chi_univ G _).mp
  apply (chi_le G _ _).mpr
  rw [← Finset.coe_univ]
  apply paint_of_degree
  intro x
  by_contra! ge
  rcases ramsey G _ k h ge with ⟨A,_,hc⟩ | ⟨A,ha,hs,hi⟩
  · exact ((clique_iff G k).mp hk) A hc
  let e : A ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by simpa using hs)
  let y := fun i => (e.symm i).val
  have inj : Function.Injective y := fun i j he => e.symm.injective (Subtype.ext he)
  have ht : Star G (fun _ => (∅ : Finset ℕ)) x (h+1) := by
    refine ⟨y,inj,fun i => ⟨(Finset.mem_filter.mp (ha (e.symm i).property)).2,by simp⟩,?_⟩
    intro i j ne
    exact ⟨(G.isIndepSet_iff.mp hi) (e.symm i).property (e.symm j).property (inj.ne ne),by simp⟩
  obtain ⟨f,_⟩ := starPrivate ht
  exact free ⟨f⟩

 

theorem countHits {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (hit : ∀ i ∈ S, ¬ Disjoint (L i) D) : S.card ≤ D.card := by
  classical
  have h (i : S) : ∃ a : D, a.val ∈ L i := by
    obtain ⟨a,ha,hd⟩ := Finset.not_disjoint_iff.mp (hit i i.property)
    exact ⟨⟨a,hd⟩,ha⟩
  choose f hf using h
  apply Finset.card_le_card_of_injective (f := f)
  intro i j e
  by_contra ne
  have hne : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact Finset.disjoint_left.mp (dis i i.property j j.property hne) (hf i) (by rw [e]; exact hf j)

 
theorem avoidUsed {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (d : ℕ) (room : D.card + d ≤ S.card) :
    ∃ B ⊆ S, B.card = d ∧ ∀ i ∈ B, Disjoint (L i) D := by
  classical
  let P := fun i => Disjoint (L i) D
  have h := countHits L (S.filter fun i => ¬ P i) D
    (fun i hi j hj => dis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have split := S.card_filter_add_card_filter_not P
  obtain ⟨B,hb,he⟩ := Finset.exists_subset_card_eq (s := S.filter P)
    (show d ≤ (S.filter P).card by omega)
  exact ⟨B,hb.trans (Finset.filter_subset _ _),he,fun i hi => (Finset.mem_filter.mp (hb hi)).2⟩

 


theorem inequality25 {A I : Type} (S : Finset I) (L : I → Finset A) (c : I → A)
    (C E : Finset A) (R : Finset (Finset A)) (a : A) (ha : a ∈ C)
    (missing : ∀ B ∈ R, a ∉ B) (size : ∀ B ∈ R, C.card ≤ B.card)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≠ c j)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ b ∈ L i, b ∈ L j → b ∈ C)
    (rep : ∀ i ∈ S, c i ∈ E ∨ ∃ B ∈ R, B ⊆ L i) :
    S.card ≤ R.card + E.card := by
  classical
  let P := fun i => c i ∈ E
  have exc : (S.filter P).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn c
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · intro i hi j hj eq
      exact by_contra fun ne => distinct i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 ne eq
  let Q := S.filter fun i => ¬ P i
  have get (i : Q) : ∃ B : R, B.val ⊆ L i := by
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp i.property
    obtain ⟨B,hb,h⟩ := (rep i hi).resolve_left hn
    exact ⟨⟨B,hb⟩,h⟩
  choose f hf using get
  have other : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro i j eq
    by_contra ne
    have sub : (f i).val ⊆ C := by
      intro b hb
      exact dis i (Finset.mem_filter.mp i.property).1 j (Finset.mem_filter.mp j.property).1
        (fun e => ne (Subtype.ext e)) b (hf i hb) (hf j (by rw [← eq]; exact hb))
    have e := Finset.eq_of_subset_of_card_le sub (size _ (f i).property)
    exact missing _ (f i).property (by rw [e]; exact ha)
  have split := S.card_filter_add_card_filter_not P
  unfold Q at other
  omega

 

def Sparse (g : Graph) (β : ℕ → ℕ) : Prop :=
  ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t

theorem pullChi {g j : Graph} (f : g.G ↪g j.G) {S : Set g.V} {U : Set j.V}
    (maps : ∀ x ∈ S, f x ∈ U) : χ g.G S ≤ χ j.G U := by
  obtain ⟨c,hc,pc⟩ := (chi_le j.G U _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x => c (f x),fun x hx => hc _ (maps x hx),
    fun x hx y hy e => pc _ (maps x hx) _ (maps y hy) (f.map_rel_iff.mpr e)⟩

theorem pullSparse {g j : Graph} (f : g.G ↪g j.G) {β : ℕ → ℕ}
    (a : Sparse j β) : Sparse g β := by
  intro S t
  refine le_trans (pullChi f ?_) (a (f '' S) t)
  intro x hx
  have e : f '' (S ∩ g.G.neighborSet x) = (f '' S) ∩ j.G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ g.G.neighborSet x) f.injective
  rw [e] at card
  refine ⟨?_,by rw [card]; exact hx.2.1,by rw [card]; exact hx.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx.1 (f.injective he ▸ hy)

 
def Ordinary18 {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    (∀ n, n < χ (g n).G Set.univ) → ∃ β : ℕ → ℕ, ∀ m, ∃ (n : ℕ) (S : Set (g n).V),
      m < χ (g n).G S ∧ Sparse ((g n).sub S) β

theorem subContained (g : Graph) (S : Set g.V) : (g.sub S).G ⊴ g.G :=
  ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩

theorem pullClique {g j : Graph} {k : ℕ} (h : g.G ⊴ j.G)
    (b : j.G.cliqueNum ≤ k) : g.G.cliqueNum ≤ k :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp b).comap h.isContained)

theorem lemma2 {W : Type} {T : SimpleGraph W} {k : ℕ}
    (ordinary : Ordinary18 T k) : Normalization T k := by
  classical
  intro large
  unfold Many at large
  choose g hg hn using large
  obtain ⟨β,hβ⟩ := ordinary g (fun i => (hg i).1) (fun i => (hg i).2) hn
  let F := fun j : Graph => (¬ T ⊴ j.G) ∧ j.G.cliqueNum ≤ k ∧ Sparse j β
  refine ⟨F,β,?_,?_,fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2⟩
  · intro m
    obtain ⟨n,S,hm,hs⟩ := hβ m
    have inc := subContained (g n) S
    exact ⟨(g n).sub S,⟨fun he => (hg n).1 (he.trans inc),
      pullClique inc (hg n).2,hs⟩,by rw [chi_sub]; exact hm⟩
  · intro j hj S
    have inc := subContained j S
    exact ⟨fun he => hj.1 (he.trans inc),pullClique inc hj.2.1,
      pullSparse (Classical.choice inc) hj.2.2⟩
end GS

namespace GS
open SimpleGraph

 


theorem fromOrdinary18
    (ordinary : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → Ordinary18 T k)
    (lists : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ListBound T)
    (steps : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → ∀ F β, Normal T k F β → Steps F) : Paper ∧ Registry ∧ Forcing := by
  have reg : Registry := conditionalRegistry (fun T ht k hk => lemma2 (ordinary T ht k hk)) lists steps
  have pap : Paper := compatibility.mpr reg
  exact ⟨pap,reg,forcing_iff.mpr pap⟩
end GS
