import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Rounds
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Bipartite

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Positions
open SimpleGraph
open scoped Classical
noncomputable section

variable {g : Graph} {r d h k σ K : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
    {F : Graph → Prop}

def good (p : Blocks g r) (L : Finset (Fin r)) (x : g.V) : Set p.B :=
  {b | ∃ i ∈ L, b ∈ p.slice i x}

def TwoLists (p : Blocks g r) (W : Set p.B) (U : Set g.V)
    (R : p.B → g.V → Prop) (t : ℕ) : Prop :=
  ∃ (A : Type) (I : p.B → Finset A) (D : g.V → Finset A),
    (∀ b, (I b).card ≤ t) ∧ (∀ x, (D x).card ≤ t) ∧
    (∀ a, p.κ {b | b ∈ W ∧ a ∈ I b} U ≤ t ∨ χ g.G {x | x ∈ U ∧ a ∈ D x} ≤ t) ∧
    ∀ b ∈ W, ∀ x ∈ U, R b x → ¬ Disjoint (I b) (D x)

variable {W : Set p.B} {U : Set g.V} {R S : p.B → g.V → Prop} {t v : ℕ}

theorem restrictLists (a : TwoLists p W U R t) {W' : Set p.B} {U' : Set g.V}
    (sw : W' ⊆ W) (su : U' ⊆ U) : TwoLists p W' U' R t := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  refine ⟨A,I,D,wi,wd,?_,fun b hb x hx => hit b (sw hb) x (su hx)⟩
  intro z
  rcases tr z with h|h
  · left
    exact le_trans (p.kappa_mono (show {b | b ∈ W' ∧ z ∈ I b} ⊆ {b | b ∈ W ∧ z ∈ I b}
      from fun b hb => ⟨sw hb.1,hb.2⟩) su) h
  · right
    exact le_trans (chi_mono _ (show {x | x ∈ U' ∧ z ∈ D x} ⊆ {x | x ∈ U ∧ z ∈ D x}
      from fun x hx => ⟨su hx.1,hx.2⟩)) h

theorem joint (a : TwoLists p W U R t) (b : TwoLists p W U S v) :
    TwoLists p W U (fun b x => R b x ∨ S b x) (t+v) := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  obtain ⟨B,J,E,wj,we,tr',hit'⟩ := b
  let plus : Finset A → Finset B → Finset (A ⊕ B) := fun (L : Finset A) (M : Finset B) =>
    L.map Function.Embedding.inl ∪ M.map Function.Embedding.inr
  refine ⟨A ⊕ B,fun b => plus (I b) (J b),fun x => plus (D x) (E x),?_,?_,?_,?_⟩
  · intro u
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (wi u) (wj u))
  · intro x
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (wd x) (we x))
  · rintro (z|z)
    · simpa [plus,GS.inlValue,GS.inrValue] using
        (tr z).imp (fun e => e.trans (Nat.le_add_right t v)) (fun e => e.trans (Nat.le_add_right t v))
    · simpa [plus,GS.inlValue,GS.inrValue] using
        (tr' z).imp (fun e => e.trans (Nat.le_add_left v t)) (fun e => e.trans (Nat.le_add_left v t))
  · rintro u hu x hx (hr|hs)
    · obtain ⟨z,hi,hd⟩ := Finset.not_disjoint_iff.mp (hit _ hu _ hx hr)
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inl z,by simp [plus,hi],
        by simp [plus,hd]⟩
    · obtain ⟨z,hj,he⟩ := Finset.not_disjoint_iff.mp (hit' _ hu _ hx hs)
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr z,by simp [plus,hj],
        by simp [plus,he]⟩

theorem weaken (a : TwoLists p W U R t)
    (inc : ∀ b ∈ W, ∀ x ∈ U, S b x → R b x) : TwoLists p W U S t := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  exact ⟨A,I,D,wi,wd,tr,fun b hb x hx h => hit b hb x hx (inc b hb x hx h)⟩

theorem emptyRelation (p : Blocks g r) (W : Set p.B) (U : Set g.V) :
    TwoLists p W U (fun _ _ => False) 0 :=
  ⟨Empty,fun _ => ∅,fun _ => ∅,by simp,by simp,by simp,by simp⟩

def lost (p : Blocks g r) (L : Finset (Fin r)) (b : p.B) (x : g.V) :=
  b ∈ p.support x ∧ b ∉ good p L x

theorem removePosition [Finite p.B] {A : Type} (L : Finset (Fin r)) (i : Fin r)
    (a : TwoLists p W U (lost p L) t) (J : p.B → Finset A)
    (width : ∀ b, (J b).card ≤ v) (ne : ∀ b ∈ W, (J b).Nonempty)
    (trace : ∀ z, p.κ {b | b ∈ W ∧ z ∈ J b} U ≤ v)
    (n : ℕ) (short : ∀ x ∈ U, mat J (W ∩ p.slice i x) ≤ n) :
    TwoLists p W U (lost p (L.erase i)) (t+(v+n*v)) := by
  have lists : TwoLists p W U (fun b x => b ∈ p.slice i x) (v+n*v) := by
    have aux (x : g.V) : ∃ D : Finset A, D.card ≤ n*v ∧
        (x ∈ U → ∀ b ∈ W ∩ p.slice i x, ¬ Disjoint (J b) D) := by
      by_cases hx : x ∈ U
      · obtain ⟨D,hd,eq⟩ := matWitness J (W ∩ p.slice i x)
        refine ⟨D.biUnion J,(RoundData.sizeUnion D J _ width).trans
          (Nat.mul_le_mul_right _ (eq.le.trans (short x hx))),?_⟩
        intro _ b hb dis
        have nmem : b ∉ D := by
          intro mem
          obtain ⟨z,hz⟩ := ne b hb.1
          exact Finset.disjoint_left.mp dis hz (Finset.mem_biUnion.mpr ⟨b,mem,hz⟩)
        have valid : Eligible J (W ∩ p.slice i x) (insert b D) := by
          constructor
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl|hu
            · exact hb
            · exact hd.1 hu
          · intro s hs l hl sl
            rcases Finset.mem_insert.mp hs with rfl|ms <;>
              rcases Finset.mem_insert.mp hl with rfl|ml
            · exact (sl rfl).elim
            · exact dis.mono_right (Finset.subset_biUnion_of_mem J ml)
            · exact (dis.mono_right (Finset.subset_biUnion_of_mem J ms)).symm
            · exact hd.2 s ms l ml sl
        have bound := matBound J valid
        rw [Finset.card_insert_of_notMem nmem,eq] at bound
        omega
      · exact ⟨∅,by simp,fun h => (hx h).elim⟩
    choose D wd sd using aux
    exact ⟨A,J,D,fun b => (width b).trans (Nat.le_add_right _ _),
      fun x => (wd x).trans (Nat.le_add_left _ _),
      fun z => Or.inl ((trace z).trans (Nat.le_add_right _ _)),
      fun b hb x hx he => sd x hx b ⟨hb,he⟩⟩
  apply weaken (joint a lists)
  rintro b hb x hx ⟨hs,hg⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  exact ⟨hs,fun h => by
    obtain ⟨j,hj,hadj⟩ := h
    by_cases he : j = i
    · subst j; exact hn hadj
    exact hg ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,hadj⟩⟩

variable (s : FailedC F d h r σ K w)

def BoundedDescriptions : Prop :=
  ∀ t E, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    ∀ R, TwoLists (s.p i) W U R t →
    (∀ x ∈ U, (s.p i).ρ {b | b ∈ W ∩ (s.p i).support x ∧ ¬ R b x} ≤ E) →
    (s.p i).κ W U ≤ n

theorem boundedDescriptions (her : ∀ g, F g → ∀ S, F (g.sub S))
    (ver : Vertex F h) (hd : 2 ≤ d) (hr : 0 < r) : BoundedDescriptions s := by
  intro t E
  obtain ⟨n,bd⟩ := lemma8 her ver hd r t t t E σ K hr w
  refine ⟨n,?_⟩
  rintro i W U sub R ⟨A,I,D,wi,wd,tr,hit⟩ err
  apply ((s.p i).kappa_le _ _ _).mpr
  have rem : ∀ x ∈ U, (s.p i).ρ
      {b | b ∈ W ∩ (s.p i).support x ∧ Disjoint (I b) (D x)} ≤ E := by
    intro x hx
    refine le_trans ((s.p i).mono ?_) (err x hx)
    exact fun b hb => ⟨hb.1,fun e => hit b hb.1.1 x hx e hb.2⟩
  exact bd ⟨_,s.member i,s.p i,U,sub,W,A,I,D,wi,wd,
    fun z => (tr z).imp_left (((s.p i).kappa_le _ _ _).mp),rem⟩ (s.reg i) (s.fails i)

def Rich (L : Finset (Fin r)) (t : ℕ) :=
  ∀ n, ∃ i, ∃ W : Set (s.p i).B, ∃ U : Set (s.g i).V, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U

theorem richInitial : Rich s Finset.univ 0 := by
  intro i
  refine ⟨i,Set.univ,(s.p i).X,Set.Subset.refl _,weaken (emptyRelation _ _ _) ?_,?_⟩
  · rintro b _ x _ ⟨⟨j,hj⟩,hn⟩
    exact hn ⟨j,Finset.mem_univ j,hj⟩
  · apply ((s.p i).kappa_large _ _ _).mpr
    refine ⟨_,Set.Subset.refl _,s.large i,?_⟩
    intro x hx
    rw [Set.univ_inter]
    exact s.support i x hx

theorem richNonempty (bd : BoundedDescriptions s) {L : Finset (Fin r)}
    (rich : Rich s L t) : L.Nonempty := by
  obtain ⟨n,hn⟩ := bd t 0
  obtain ⟨i,W,U,sub,ls,big⟩ := rich n
  by_contra hem
  apply big.not_ge
  apply hn i W U sub _ ls
  intro x _
  refine ((s.p i).card _).trans ?_
  have no : {b | b ∈ W ∩ (s.p i).support x ∧ ¬ lost (s.p i) L b x} = ∅ := by
    ext b
    exact iff_of_false (fun hb => hb.2 ⟨hb.1.2,fun ⟨j,hj,_⟩ => hem ⟨j,hj⟩⟩) id
  rw [no,Set.ncard_empty]

def GoodBounds (L : Finset (Fin r)) (t v n b : ℕ) : Prop :=
  ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    ∀ j ∈ L, ∀ {A : Type} (J : (s.p i).B → Finset A), (∀ u, (J u).card ≤ v) →
    (∀ u ∈ W, (J u).Nonempty) → (∀ z, (s.p i).κ {u | u ∈ W ∧ z ∈ J u} U ≤ v) →
    letI := (s.p i).fin
    (s.p i).κ W {x | x ∈ U ∧ mat J (W ∩ (s.p i).slice j x) ≤ n} ≤ b

def GoodEscape (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ v E, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    (∀ x ∈ U, n < (s.p i).ρ (W ∩ (s.p i).support x)) →
    ∀ {A : Type} (J : (s.p i).B → Finset A), (∀ b, (J b).card ≤ v) →
    (∀ z, (s.p i).κ {b | b ∈ W ∧ z ∈ J b} U ≤ v) →
    χ (s.g i).G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ v ∧
      (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧ Disjoint (J b) D} ≤ E} ≤ n

theorem goodEscape (bd : BoundedDescriptions s) (L : Finset (Fin r)) (t : ℕ) :
    GoodEscape s L t := by
  intro v E
  obtain ⟨n,bound⟩ := bd (t+v) E
  refine ⟨n,?_⟩
  intro i W U sub ls big A J width tr
  let Y := {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ v ∧
    (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧ Disjoint (J b) D} ≤ E}
  have sy : Y ⊆ U := fun _ hx => hx.1
  have aux (x : (s.g i).V) : ∃ D : Finset A, D.card ≤ v ∧ (x ∈ Y →
      (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧ Disjoint (J b) D} ≤ E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose D wd err using aux
  have neu : TwoLists (s.p i) W U (fun b x => ¬ Disjoint (J b) (D x)) v :=
    ⟨A,J,D,width,wd,fun z => Or.inl (tr z),fun _ _ _ _ e => e⟩
  have joined := restrictLists (joint ls neu) (Set.Subset.refl _) sy
  have small : (s.p i).κ W Y ≤ n := by
    apply bound i W Y (sy.trans sub) _ joined
    intro x hx
    refine le_trans ((s.p i).mono ?_) (err x hx)
    intro b hb
    exact ⟨⟨hb.1.1,Classical.byContradiction fun no => hb.2 (.inl ⟨hb.1.2,no⟩)⟩,
      Classical.byContradiction fun no => hb.2 (.inr no)⟩
  exact le_of_not_gt fun gt => small.not_gt (((s.p i).kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,gt,fun x hx => big x hx.1⟩)

structure GoodSet (L : Finset (Fin r)) (t : ℕ) : Prop where
  ne : L.Nonempty
  rich : Rich s L t
  bound : ∀ v n, ∃ b, GoodBounds s L t v n b
  escape : GoodEscape s L t

theorem chooseGood (bd : BoundedDescriptions s) : ∃ L t, GoodSet s L t := by
  let Q := Finset.univ.filter (fun L : Finset (Fin r) => ∃ t, Rich s L t)
  have all : Finset.univ ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,richInitial s⟩
  obtain ⟨L,hl,mn⟩ := Q.exists_min_image Finset.card ⟨_,all⟩
  obtain ⟨t,rich⟩ := (Finset.mem_filter.mp hl).2
  refine ⟨L,t,richNonempty s bd rich,rich,?_,goodEscape s bd L t⟩
  intro v n
  let u := t+(v+n*v)
  have one (j : Fin r) : ∃ b, j ∈ L → ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),
      U ⊆ (s.p i).X → TwoLists (s.p i) W U (lost (s.p i) (L.erase j)) u →
      (s.p i).κ W U ≤ b := by
    by_cases hj : j ∈ L
    · have nope : ¬ Rich s (L.erase j) u := by
        intro h
        exact (Finset.card_erase_lt_of_mem hj).not_ge
          (mn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,h⟩))
      unfold Rich at nope
      push Not at nope
      obtain ⟨b,hb⟩ := nope
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose b hb using one
  refine ⟨L.sup b,?_⟩
  intro i W U sub ls j hj A J width ne tr
  let := (s.p i).fin
  let Y := {x | x ∈ U ∧ mat J (W ∩ (s.p i).slice j x) ≤ n}
  have sy : Y ⊆ U := fun _ hx => hx.1
  refine le_trans (hb j hj i W Y (sy.trans sub) ?_) (Finset.le_sup hj)
  exact removePosition L j (restrictLists ls (Set.Subset.refl _) sy) J width ne
    (fun z => ((s.p i).kappa_mono (Set.Subset.refl _) sy).trans (tr z)) n (fun _ hx => hx.2)

 

def pre {A : Type} {Y : Set g.V} (S : Set A) (f : A → g.V) (D : Set Y) : Set A :=
  {a | a ∈ S ∧ ∃ h : f a ∈ Y, (⟨f a,h⟩ : Y) ∈ D}

theorem preMono {A : Type} {Y : Set g.V} {S : Set A} {f : A → g.V} {D E : Set Y}
    (sub : D ⊆ E) : pre (g := g) S f D ⊆ pre S f E :=
  fun _ ha => ⟨ha.1,ha.2.imp fun _ h => sub h⟩

theorem preUnion {A : Type} {Y : Set g.V} (S : Set A) (f : A → g.V) (D E : Set Y) :
    pre (g := g) S f (D ∪ E) = pre S f D ∪ pre S f E := by
  ext x
  simp only [pre,Set.mem_ofPred_eq,Set.mem_union,exists_or,and_or_left]

variable {V : Type} {T : SimpleGraph V} {β : ℕ → ℕ}

set_option maxHeartbeats 700000 in
theorem oneSlot (norm : Normal T k F β) (hg : F g)
    {a c : ℕ} (bound : ∀ q, BipFamily T (max a σ) q → q.meets q.all c)
    (sub : U ⊆ p.X) (reg : p.Regular σ w) (i : Fin r)
    (f : g.V → g.V) (inside : ∀ x ∈ U, f x ∈ p.X)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ g.G.Adj (f x) (f y))
    (limited : ∀ b ∈ W, χ g.G {x | x ∈ U ∧ g.G.Adj (f x) (p.pos (b,i))} ≤ a) :
    TwoLists p W U (fun b x => g.G.Adj (f x) (p.pos (b,i))) c := by
  let z := fun b => p.pos (b,i)
  let Y := f '' U ∪ z '' W
  let side := fun y : Y => decide (y.val ∈ p.X)
  have sideF (x : g.V) (hx : x ∈ U) (h : f x ∈ Y) : side ⟨f x,h⟩ = true :=
    decide_eq_true (inside x hx)
  have sideZ (b : p.B) (h : z b ∈ Y) : side ⟨z b,h⟩ = false :=
    decide_eq_false (p.outside _)
  have split : ∀ {x y : Y}, (g.sub Y).G.Adj x y → side x ≠ side y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    change g.G.Adj x y at e
    obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
    · obtain ⟨v,hv,rfl⟩|⟨b,hb,rfl⟩ := hy
      · exact (ind u hu v hv e).elim
      · rw [sideF u hu (.inl ⟨u,hu,rfl⟩),sideZ b (.inr ⟨b,hb,rfl⟩)]
        decide
    · obtain ⟨v,hv,rfl⟩|⟨c,hc,rfl⟩ := hy
      · rw [sideZ b (.inr ⟨b,hb,rfl⟩),sideF v hv (.inl ⟨v,hv,rfl⟩)]
        decide
      · exact (p.independent i b c e).elim
  let mass := fun (d : Bool) (D : Set Y) =>
    if d then χ g.G (pre (g := g) U f D) else p.κ (pre (g := g) W z D) U
  let q : BipHost :=
    ⟨g.sub Y,side,split,mass,by
      intro d
      change mass d (∅ : Set Y) = 0
      cases d
      · apply Nat.eq_zero_of_le_zero
        exact (p.kappa_rows _ _).trans (by simp [pre,chi_zero])
      · simp [mass,pre,chi_zero],
    by
      intro d D E sub'
      cases d
      · exact p.kappa_mono (preMono (g := g) sub') (Set.Subset.refl _)
      · exact chi_mono _ (preMono (g := g) sub'),
    by
      intro d D E
      change mass d ((D : Set Y) ∪ E) ≤ _
      cases d
      · change p.κ (pre (g := g) W z (D ∪ E)) U ≤ _
        rw [preUnion (g := g) W z D E]
        exact p.kappa_subadd _ _ _
      · change χ g.G (pre (g := g) U f (D ∪ E)) ≤ _
        rw [preUnion (g := g) U f D E]
        exact chi_union _ _ _⟩
  have lim : q.limited (max a σ) := by
    intro d x
    cases d
    · change p.κ (pre (g := g) W z {y : Y | side y = false ∧ g.G.Adj x.val y.val}) U ≤ _
      refine le_trans (p.kappa_rows _ _) ?_
      rcases x with ⟨x,hx⟩
      change g.V at x
      change x ∈ Y at hx
      obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
      · refine (chi_mono _ ?_).trans ((reg.1 _ (inside _ hu)).trans (le_max_right a σ))
        rintro y ⟨hy,c,⟨_,_,_,e⟩,hc⟩
        exact ⟨sub hy,c,⟨i,e⟩,hc⟩
      · refine le_trans (chi_mono _ (U := ∅) ?_) (by simp [chi_zero])
        rintro y ⟨hy,c,⟨_,_,_,e⟩,hc⟩
        exact (p.independent i b c e).elim
    · change χ g.G (pre (g := g) U f {y : Y | side y = true ∧ g.G.Adj x.val y.val}) ≤ _
      rcases x with ⟨x,hx⟩
      change g.V at x
      change x ∈ Y at hx
      obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
      · refine le_trans (chi_mono _ (U := ∅) ?_) (by simp [chi_zero])
        rintro y ⟨hy,_,_,e⟩
        exact (ind _ hu _ hy e).elim
      · refine (chi_mono _ ?_).trans ((limited b hb).trans (le_max_left a σ))
        rintro y ⟨hy,_,_,e⟩
        exact ⟨hy,e.symm⟩
  obtain ⟨A,L,wl,tr,hit⟩ := bound q ⟨norm.free _ (norm.hereditary _ hg Y),lim⟩
  have zy (b : p.B) (hb : b ∈ W) : z b ∈ Y := Or.inr ⟨b,hb,rfl⟩
  have fy (x : g.V) (hx : x ∈ U) : f x ∈ Y := Or.inl ⟨x,hx,rfl⟩
  let I := fun b => if h : b ∈ W then L ⟨z b,zy b h⟩ else ∅
  let D := fun x => if h : x ∈ U then L ⟨f x,fy x h⟩ else ∅
  refine ⟨A,I,D,?_,?_,?_,?_⟩
  · intro b
    dsimp only [I]
    split
    · exact wl _
    · simp
  · intro x
    dsimp only [D]
    split
    · exact wl _
    · simp
  · intro a
    obtain ⟨d,hd⟩ := tr a
    cases d
    · left
      refine le_trans (p.kappa_mono ?_ (Set.Subset.refl _)) hd
      rintro b ⟨hb,ha⟩
      simp only [I,dite_eq_left hb] at ha
      exact ⟨hb,zy b hb,sideZ _ _,ha⟩
    · right
      refine le_trans (chi_mono _ ?_) hd
      rintro x ⟨hx,ha⟩
      simp only [D,dite_eq_left hx] at ha
      exact ⟨hx,fy x hx,sideF x hx _,ha⟩
  · intro b hb x hx e
    simp only [I,D,dite_eq_left hb,dite_eq_left hx]
    exact hit (⟨z b,zy b hb⟩,⟨f x,fy x hx⟩) e.symm

theorem manyLists {A : Type} (D : Finset A) (R : A → p.B → g.V → Prop)
    (ls : ∀ a ∈ D, TwoLists p W U (R a) t) :
    TwoLists p W U (fun b x => ∃ a ∈ D, R a b x) (D.card*t) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    exact weaken (emptyRelation _ _ _) (by simp)
  | @insert u D hu ih =>
    rw [Finset.card_insert_of_notMem hu,Nat.succ_mul]
    apply weaken (joint (ih fun a ha => ls _ (Finset.mem_insert_of_mem ha))
      (ls _ (Finset.mem_insert_self _ _)))
    rintro b _ x _ ⟨a,ha,e⟩
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Or.inr e
    · exact Or.inl ⟨a,h,e⟩

 


def BoundedSlots (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ m a E : ℕ, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),
    U ⊆ (s.p i).X → TwoLists (s.p i) W U (lost (s.p i) L) t →
    ∀ f : Fin m → (s.g i).V → (s.g i).V,
      (∀ j, ∀ x ∈ U, f j x ∈ (s.p i).X) →
      (∀ j, ∀ x ∈ U, ∀ y ∈ U, ¬ (s.g i).G.Adj (f j x) (f j y)) →
      (∀ j l, ∀ b ∈ W, χ (s.g i).G
        {x | x ∈ U ∧ (s.g i).G.Adj (f j x) ((s.p i).pos (b,l))} ≤ a) →
      (∀ x ∈ U, (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧
        ∀ j, b ∉ (s.p i).support (f j x)} ≤ E) →
      (s.p i).κ W U ≤ n

theorem boundedSlots (norm : Normal T k F β) (lists : ∀ a, BipartiteLists T a)
    (bd : BoundedDescriptions s) (L : Finset (Fin r)) (t : ℕ) : BoundedSlots s L t := by
  intro m a E
  obtain ⟨c,ap⟩ := lists (max a σ)
  let D : Finset (Fin m × Fin r) := Finset.univ
  obtain ⟨n,hn⟩ := bd (t+D.card*c) E
  refine ⟨n,?_⟩
  intro i W U sub ls f fs ind lim rem
  let R := fun (z : Fin m × Fin r) b x =>
    (s.g i).G.Adj (f z.1 x) ((s.p i).pos (b,z.2))
  have sets : ∀ z ∈ D, TwoLists (s.p i) W U (R z) c := fun z _ =>
    oneSlot norm (s.member i) ap sub (s.reg i) z.2 (f z.1) (fs z.1) (ind z.1) (lim z.1 z.2)
  apply hn i W U sub _ (joint ls (manyLists D R sets))
  intro x hx
  refine le_trans ((s.p i).mono ?_) (rem x hx)
  intro b hb
  refine ⟨⟨hb.1.1,Classical.byContradiction fun hg =>
    hb.2 (Or.inl ⟨hb.1.2,hg⟩)⟩,?_⟩
  rintro j ⟨l,e⟩
  exact hb.2 (Or.inr ⟨(j,l),Finset.mem_univ _,e⟩)

 
structure PendingHigh (q : FailedC F d (h+2) r σ K w)
    (L : Finset (Fin r)) (t M n v b : ℕ) where
  j : ℕ
  m : ℕ
  rounds : r*2*d^(h+2) ≤ m
  W : Set (q.p j).B
  U : Set (q.g j).V
  sub : U ⊆ (q.p j).X
  stage : TwoLists (q.p j) W U (lost (q.p j) L) t
  A : Type
  J : (q.p j).B → Finset A
  label : (q.p j).B → Fin m → Fin r × Bool
  uses : ∀ u ∈ W, ∀ l, (label u l).1 ∈ L
  width : ∀ u, (J u).card ≤ v
  names : ∀ u ∈ W, (J u).Nonempty
  traces : ∀ a, (q.p j).κ {u | u ∈ W ∧ a ∈ J u} U ≤ v
  large : Fintype.card (ChoiceLabel r m)*(n+b) < (q.p j).κ W U
  assemble : ∀ W' ⊆ W, ∀ Y ⊆ U, ∀ (z : Fin r × Bool) (D : Finset (Fin m)),
    d^(h+2) ≤ D.card → Homogeneous (q.p j) label W' z D →
    ∀ top : TopPools (q.p j) Y W' z.1 J d h M,
      ∃ u m, ∃ a : RoundData (q.p j) u m K, a.position = z.1 ∧ a.top = top.top ∧
        a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
        ∀ l l', a.leaf l → ∀ b ∈ a.pool (a.owner l), ∀ c ∈ a.pool (a.owner l'),
          ¬ (q.g j).G.Adj (a.value l b) (a.value l' c)

theorem prepareHigh {q : FailedC F d (h+2) r σ K w} {L : Finset (Fin r)}
    {M n b : ℕ} (hd : 2 ≤ d) (bound : GoodBounds q L t v n b)
    (a : PendingHigh q L t M n v b) : Nonempty (HighSurvivors q M n) := by
  refine ⟨⟨a.j,a.m,a.rounds,a.W,a.U,a.sub,a.A,a.J,a.label,b,a.large,?_,a.assemble⟩⟩
  intro W' sub z D card same
  rcases W'.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · exact ((q.p a.j).kappa_rows _ _).trans (by simp [chi_zero])
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by omega : 0 < d) _) card)
  have ok := a.uses u (sub hu) l
  rw [same _ hu _ hl] at ok
  refine bound a.j W' a.U a.sub (restrictLists a.stage sub (Set.Subset.refl _)) z.1 ok
    a.J a.width (fun u hu => a.names _ (sub hu)) ?_
  intro x
  exact le_trans ((q.p a.j).kappa_mono
    (show {u | u ∈ W' ∧ x ∈ a.J u} ⊆ {u | u ∈ a.W ∧ x ∈ a.J u}
      from fun u hu => ⟨sub hu.1,hu.2⟩) (Set.Subset.refl _)) (a.traces x)

structure BeforeSelection (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Rich s Finset.univ 0 → GoodEscape s Finset.univ 0 → BoundedSlots s Finset.univ 0 →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∀ L t, GoodSet s L t → BoundedSlots s L t →
        ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b)

theorem recordsFromSelection (norm : Normal T k F β) (lists : ∀ a, BipartiteLists T a)
    (pending : BeforeSelection F k) : RecordConstruction F k := by
  constructor
  · intro d hd r hr σ K w s esc v c
    have bd := boundedDescriptions s norm.hereditary v hd hr
    exact pending.low d hd r hr σ K w s esc v c (richInitial s) (goodEscape s bd _ _)
      (boundedSlots s norm lists bd _ _)
  · intro h d hd r hr σ K w s esc ver ver' c c'
    have bd := boundedDescriptions s norm.hereditary ver hd hr
    obtain ⟨L,t,good⟩ := chooseGood s bd
    obtain ⟨M,req⟩ := pending.high h d hd r hr σ K w s esc ver ver' c c' L t good
      (boundedSlots s norm lists bd _ _)
    refine ⟨M,?_⟩
    intro n
    obtain ⟨v,req'⟩ := req n
    obtain ⟨b,hb⟩ := good.bound v n
    exact (req' b).elim (prepareHigh hd hb)
end
end Positions
end GS
