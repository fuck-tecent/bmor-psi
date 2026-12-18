import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
open scoped Classical
noncomputable section

structure BipHost where
  g : Graph
  side : g.V → Bool
  split : ∀ {x y}, g.G.Adj x y → side x ≠ side y
  mass : Bool → Set g.V → ℕ
  empty : ∀ d, mass d ∅ = 0
  mono : ∀ d, Monotone (mass d)
  subadd : ∀ d X Y, mass d (X ∪ Y) ≤ mass d X + mass d Y

abbrev BipHost.V (p : BipHost) := p.g.V
abbrev BipHost.Edges (p : BipHost) := Set (p.V × p.V)
def BipHost.all (p : BipHost) : p.Edges := {z | p.g.G.Adj z.1 z.2}
def BipHost.limited (p : BipHost) (a : ℕ) :=
  ∀ d x, p.mass d {y | p.side y = d ∧ p.g.G.Adj x y} ≤ a

def BipHost.meets (p : BipHost) (F : p.Edges) (r : ℕ) :=
  ∃ (A : Type) (L : p.V → Finset A), (∀ x, (L x).card ≤ r) ∧
    (∀ a, ∃ d, p.mass d {x | p.side x = d ∧ a ∈ L x} ≤ r) ∧
    (∀ z ∈ F, ¬ Disjoint (L z.1) (L z.2))

variable {p : BipHost}
theorem meetsExists (p : BipHost) (F : p.Edges) : ∃ n, p.meets F n := by
  refine ⟨p.mass true Set.univ + 1,Unit,fun _ => {()},by simp,?_,?_⟩
  · exact fun _ => ⟨true,(p.mono true (Set.subset_univ _)).trans (Nat.le_succ _)⟩
  · exact fun z _ => Finset.not_disjoint_iff.mpr ⟨(),by simp,by simp⟩

noncomputable def BipHost.η (p : BipHost) (F : p.Edges) : ℕ := Nat.find (meetsExists p F)
theorem eta_le (p : BipHost) (F : p.Edges) (n : ℕ) :
    p.η F ≤ n ↔ p.meets F n := by
  constructor
  · intro h
    obtain ⟨A,L,hw,ht,he⟩ := Nat.find_spec (meetsExists p F)
    refine ⟨A,L,fun x => (hw x).trans h,?_,he⟩
    intro a
    obtain ⟨d,hd⟩ := ht a
    exact ⟨d,hd.trans h⟩
  · exact Nat.find_min' (meetsExists p F)

theorem eta_empty (p : BipHost) : p.η ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (eta_le _ _ _).mpr ⟨Empty,fun _ => ∅,by simp,by simp,by simp⟩

theorem eta_mono {F P : p.Edges} (sub : F ⊆ P) : p.η F ≤ p.η P := by
  obtain ⟨A,L,hw,ht,he⟩ := (eta_le p P _).mp le_rfl
  exact (eta_le p F _).mpr ⟨A,L,hw,ht,fun z hz => he z (sub hz)⟩

theorem eta_subadd (p : BipHost) (F P : p.Edges) : p.η (F ∪ P) ≤ p.η F + p.η P := by
  obtain ⟨A,L,hw,ht,he⟩ := (eta_le p F _).mp le_rfl
  obtain ⟨B,R,hw',ht',he'⟩ := (eta_le p P _).mp le_rfl
  let J := fun x => ((L x).map (Function.Embedding.inl (β := B))) ∪
    ((R x).map Function.Embedding.inr)
  refine (eta_le p _ _).mpr ⟨A ⊕ B,J,?_,?_,?_⟩
  · intro x
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (hw x) (hw' x))
  · rintro (a | b)
    · obtain ⟨d,hd⟩ := ht a
      exact ⟨d,by simpa [J,GS.inlValue,GS.inrValue] using (
        hd.trans (Nat.le_add_right _ (p.η P)))⟩
    · obtain ⟨d,hd⟩ := ht' b
      exact ⟨d,by simpa [J,GS.inlValue,GS.inrValue] using (
        hd.trans (Nat.le_add_left _ (p.η F)))⟩
  · rintro z (hz|hz)
    · obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (he z hz)
      exact Finset.not_disjoint_iff.mpr ⟨.inl a,by simp [J,hx],
        by simp [J,hy]⟩
    · obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (he' z hz)
      exact Finset.not_disjoint_iff.mpr ⟨.inr a,by simp [J,hx],
        by simp [J,hy]⟩

def BipHost.touch (p : BipHost) (F : p.Edges) (Z : Set p.V) :=
  {z | z ∈ F ∧ (z.1 ∈ Z ∨ z.2 ∈ Z)}

def BipHost.μ (p : BipHost) (F : p.Edges) (Z : Set p.V) := p.η (p.touch F Z)

theorem mu_mono {F P : p.Edges} {Z U : Set p.V} (sub : F ⊆ P) (h : Z ⊆ U) :
    p.μ F Z ≤ p.μ P U :=
  eta_mono fun _ hz => ⟨sub hz.1,hz.2.imp (@h _) (@h _)⟩

theorem mu_empty (p : BipHost) (F : p.Edges) : p.μ F ∅ = 0 := by
  simp [BipHost.μ,BipHost.touch,eta_empty]

theorem mu_subadd (p : BipHost) (F : p.Edges) (Z U : Set p.V) :
    p.μ F (Z ∪ U) ≤ p.μ F Z + p.μ F U := by
  refine le_trans (eta_mono ?_) (eta_subadd p (p.touch F Z) (p.touch F U))
  rintro z ⟨hz,(a|a)|(a|a)⟩
  · exact Or.inl ⟨hz,.inl a⟩
  · exact Or.inr ⟨hz,.inl a⟩
  · exact Or.inl ⟨hz,.inr a⟩
  · exact Or.inr ⟨hz,.inr a⟩

theorem mu_point (p : BipHost) {F : p.Edges} (sub : F ⊆ p.all) {a : ℕ}
    (h : p.limited a) (x : p.V) : p.μ F {x} ≤ a+1 := by
  let L := fun y : p.V => if y = x ∨ p.g.G.Adj x y then ({()} : Finset Unit) else ∅
  refine (eta_le _ _ _).mpr ⟨Unit,L,?_,?_,?_⟩
  · intro y; unfold L; split <;> simp
  · intro u
    refine ⟨!p.side x,le_trans (p.mono _ ?_) ((h (!p.side x) x).trans (Nat.le_succ a))⟩
    rintro y ⟨hy,hmem⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have ne : y ≠ x := by rintro rfl; simp at hy
    simp [L,hn,ne] at hmem
  · rintro ⟨u,v⟩ ⟨hz,ht⟩
    have e : p.g.G.Adj u v := sub hz
    change u = x ∨ v = x at ht
    apply Finset.not_disjoint_iff.mpr
    rcases ht with rfl|rfl
    · exact ⟨(),by simp [L],by simp [L,e]⟩
    · exact ⟨(),by simp [L,e.symm],by simp [L]⟩

theorem boolMatch {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

 
theorem eta_composition {F P : p.Edges} (sub : P ⊆ F) (gr : F ⊆ p.all) {A : Type}
    (s : ℕ) (R : p.V → Finset A) (w : ∀ x, (R x).card ≤ s)
    (small : ∀ a, ∃ d, p.μ F {x | p.side x = d ∧ a ∈ R x} ≤ s)
    (hit : ∀ z ∈ P, ¬ Disjoint (R z.1) (R z.2)) : p.η P ≤ s*s := by
  choose d hd using small
  let Z := fun a => {x | p.side x = d a ∧ a ∈ R x}
  choose B J width trace cross using fun a => (eta_le p (p.touch F (Z a)) s).mp (hd a)
  let inc := fun a => (⟨Sigma.mk a,fun _ _ h => by simpa using h⟩ : B a ↪ Sigma B)
  let L := fun x => (R x).biUnion fun a => (J a x).map (inc a)
  refine (eta_le p _ _).mpr ⟨Sigma B,L,?_,?_,?_⟩
  · intro x
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ s (fun a _ => by simpa using width a x)).trans
    exact Nat.mul_le_mul_right s (w x)
  · rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := trace a b
    refine ⟨c,le_trans (p.mono _ ?_) (hc.trans (Nat.le_mul_self s))⟩
    rintro x ⟨hx,hmem⟩
    obtain ⟨a',ha,he⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨b',hb,eq⟩ := Finset.mem_map.mp he
    change Sigma.mk a' b' = Sigma.mk a b at eq
    cases eq
    exact ⟨hx,hb⟩
  · intro z hz
    obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (hit z hz)
    have ht : z ∈ p.touch F (Z a) := by
      refine ⟨sub hz,?_⟩
      by_cases h : p.side z.1 = d a
      · exact Or.inl ⟨h,hx⟩
      · have ne := p.split (show p.g.G.Adj z.1 z.2 from gr (sub hz))
        exact Or.inr ⟨boolMatch ne h,hy⟩
    obtain ⟨b,h1,h2⟩ := Finset.not_disjoint_iff.mp (cross a z ht)
    exact Finset.not_disjoint_iff.mpr ⟨inc a b,
      Finset.mem_biUnion.mpr ⟨a,hx,Finset.mem_map_of_mem _ h1⟩,
      Finset.mem_biUnion.mpr ⟨a,hy,Finset.mem_map_of_mem _ h2⟩⟩

 

structure Stage (p : BipHost) where
  F : p.Edges
  sub : F ⊆ p.all
  A : Type
  J : p.V → Finset A

def Stage.ends (j : Stage p) : Set p.V :=
  {x | ∃ z ∈ j.F, z.1 = x ∨ z.2 = x}

def Stage.ok (j : Stage p) (s : ℕ) :=
  (∀ x, (j.J x).card ≤ s) ∧ (∀ a, p.μ j.F {x | a ∈ j.J x} ≤ s) ∧
  ∀ x ∈ j.ends, (j.J x).Nonempty

def Stage.thin (j : Stage p) : Stage p :=
  {j with F := {z | z ∈ j.F ∧ Disjoint (j.J z.1) (j.J z.2)}, sub := fun _ h => j.sub h.1}

theorem thin_ok {j : Stage p} {s : ℕ} (h : j.ok s) : j.thin.ok s := by
  refine ⟨h.1,fun a => (mu_mono (F := j.thin.F) (fun _ hz => hz.1) (Set.Subset.refl _)).trans (h.2.1 a),?_⟩
  rintro x ⟨z,hz,he⟩
  exact h.2.2 x ⟨z,hz.1,he⟩

theorem thin_cost {j : Stage p} {s : ℕ} (h : j.ok s) :
    p.η j.F ≤ p.η j.thin.F + s*s := by
  let P := {z | z ∈ j.F ∧ ¬ Disjoint (j.J z.1) (j.J z.2)}
  have hP : p.η P ≤ s*s := eta_composition (P := P) (fun _ hz => hz.1) j.sub s j.J h.1
    (fun a => ⟨true,(mu_mono (Z := {x | p.side x = true ∧ a ∈ j.J x}) (Set.Subset.refl _) (fun _ hx => hx.2)).trans (h.2.1 a)⟩)
    (fun _ hz => hz.2)
  have sub : j.F ⊆ j.thin.F ∪ P := fun z hz =>
    (em (Disjoint (j.J z.1) (j.J z.2))).imp (fun e => ⟨hz,e⟩) (fun e => ⟨hz,e⟩)
  exact (eta_mono sub).trans ((eta_subadd p _ _).trans (Nat.add_le_add_left hP _))

def Stage.copy {W : Type} (j : Stage p) (T : SimpleGraph W) (c : W → Bool) :=
  ∃ f : T ↪g p.g.G, (∀ x, f x ∈ j.ends ∧ p.side (f x) = c x) ∧
    ∀ x y, x ≠ y → Disjoint (j.J (f x)) (j.J (f y))

 
structure AddBack (d : Bool) (j k : Stage p) : Prop where
  subset : k.ends ⊆ j.ends
  old : ∀ x ∈ k.ends, ∀ y ∈ k.ends, Disjoint (k.J x) (k.J y) → Disjoint (j.J x) (j.J y)
  lift : ∀ x ∈ k.ends, p.side x = d →
    ∃ u ∈ j.ends, u ∉ k.ends ∧ p.g.G.Adj u x ∧ Disjoint (j.J u) (j.J x) ∧
      ∀ y ∈ k.ends, Disjoint (k.J x) (k.J y) →
        ¬ p.g.G.Adj u y ∧ Disjoint (j.J u) (j.J y)

theorem addLeaf {j k : Stage p} {W : Type} {T : SimpleGraph W} {c : W → Bool}
    (v w : W) (e : T.Adj v w) (uniq : ∀ y, T.Adj v y → y = w)
    (cw : c v ≠ c w) (step : AddBack (c w) j k)
    (copy : k.copy (T.induce {v}ᶜ) (fun x => c x.val)) :
    j.copy T c := by
  obtain ⟨f,hf,pf⟩ := copy
  let a : ({v}ᶜ : Set W) := ⟨w,e.ne.symm⟩
  obtain ⟨u,hu,hout,ea,da,miss⟩ := step.lift (f a) (hf a).1 (hf a).2
  have su : p.side u = c v := by
    have hne := p.split ea
    have he : p.side (f a) = c w := (hf a).2
    exact boolMatch (he ▸ hne : p.side u ≠ c w).symm cw.symm
  let g := fun x => if hx : x = v then u else f ⟨x,hx⟩
  have gv : g v = u := by simp [g]
  have gx (x : W) (hx : x ≠ v) : g x = f ⟨x,hx⟩ := by simp [g,hx]
  have main (y : W) (hy : y ≠ v) :
      (p.g.G.Adj u (g y) ↔ T.Adj v y) ∧ Disjoint (j.J u) (j.J (g y)) := by
    rw [gx y hy]
    by_cases h : y = w
    · subst y; exact ⟨iff_of_true ea e,da⟩
    · let b : ({v}ᶜ : Set W) := ⟨y,hy⟩
      have ne : a ≠ b := fun eq => h (congrArg Subtype.val eq.symm)
      obtain ⟨m,d⟩ := miss (f b) (hf b).1 (pf a b ne)
      exact ⟨iff_of_false m (fun h' => h (uniq _ h')),d⟩
  have inj : Function.Injective g := by
    intro x y eq
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · rw [hx,gv,gx y hy] at eq
      exact (hout (eq.symm ▸ (hf ⟨y,hy⟩).1)).elim
    · rw [hy,gv,gx x hx] at eq
      exact (hout (eq ▸ (hf ⟨x,hx⟩).1)).elim
    · rw [gx x hx,gx y hy] at eq
      exact congrArg Subtype.val (f.injective eq)
  have emb : ∀ {x y}, p.g.G.Adj (g x) (g y) ↔ T.Adj x y := by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx,hy]
    · rw [hx,gv]; exact (main y hy).1
    · rw [hy,gv,adj_comm, T.adj_comm]
      exact (main x hx).1
    · rw [gx x hx,gx y hy]
      exact f.map_rel_iff
  refine ⟨⟨⟨g,inj⟩,emb⟩,?_,?_⟩
  · intro x
    change g x ∈ j.ends ∧ p.side (g x) = c x
    by_cases h : x = v
    · rw [h,gv]; exact ⟨hu,su⟩
    · rw [gx x h]
      exact ⟨step.subset (hf _).1,(hf _).2⟩
  · intro x y ne
    change Disjoint (j.J (g x)) (j.J (g y))
    by_cases hx : x = v
    · subst x; rw [gv]; exact (main y ne.symm).2
    by_cases hy : y = v
    · subst y; rw [gv]; exact (main x ne).2.symm
    rw [gx x hx,gx y hy]
    exact step.old _ (hf _).1 _ (hf _).1 (pf _ _ fun eq => ne (congrArg Subtype.val eq))

def Backwards (allowed : BipHost → Prop) :=
  ∀ d s, ∀ (g : ℕ → BipHost) (f : ∀ i, Stage (g i)), (∀ i, allowed (g i)) →
    (∀ i, (f i).ok s) → (∀ i, i < (g i).η (f i).F) →
    ∃ r, ∀ n, ∃ i, ∃ k : Stage (g i), k.ok r ∧ n < (g i).η k.F ∧ AddBack d (f i) k

theorem stagePoint (j : Stage p) (h : 0 < p.η j.F) (d : Bool) :
    ∃ x ∈ j.ends, p.side x = d := by
  obtain ⟨z,hz⟩ : j.F.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,eta_empty] at h; omega)
  by_cases e : p.side z.1 = d
  · exact ⟨z.1,⟨z,hz,Or.inl rfl⟩,e⟩
  · exact ⟨z.2,⟨z,hz,Or.inr rfl⟩,boolMatch
      (p.split (show p.g.G.Adj z.1 z.2 from j.sub hz)) e⟩

theorem runBackwards {allowed : BipHost → Prop} (back : Backwards allowed)
    (n : ℕ) {W : Type} [Fintype W] (hn : Fintype.card W ≤ n) (T : SimpleGraph W)
    (ht : T.IsTree) (c : W → Bool) (proper : ∀ x y, T.Adj x y → c x ≠ c y)
    (s : ℕ) : ∃ m, ∀ p, allowed p → ∀ j : Stage p, j.ok s → m < p.η j.F → j.copy T c := by
  induction n generalizing W s with
  | zero =>
    have := ht.connected.nonempty
    have := Fintype.card_pos (α := W)
    omega
  | succ n ih =>
    cases subsingleton_or_nontrivial W with
    | inl h =>
      obtain ⟨w⟩ := ht.connected.nonempty
      refine ⟨0,?_⟩
      intro p _ j _ hη
      obtain ⟨u,hu,du⟩ := stagePoint j hη (c w)
      refine ⟨⟨⟨fun _ => u,fun {x y} _ => h.elim x y⟩,?_⟩,?_,?_⟩
      · intro x y
        rw [h.elim x y]
        exact iff_of_false (p.g.G.loopless.irrefl _) (T.loopless.irrefl _)
      · intro x; rw [h.elim x w]; exact ⟨hu,du⟩
      · exact fun x y ne => (ne (h.elim x y)).elim
    | inr h =>
      obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
      obtain ⟨w,e,hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have ht' : (T.induce {v}ᶜ).IsTree :=
        ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
      have small : Fintype.card ({v}ᶜ : Set W) ≤ n := by
        rw [Fintype.card_compl_set]
        have : 0 < Fintype.card ({v} : Set W) := Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
        omega
      by_contra! fail
      choose g hg f ok big no using fail
      obtain ⟨r,hr⟩ := back (c w) s g f hg ok big
      obtain ⟨t,hts⟩ := ih small _ ht' (fun x => c x.val) (fun x y => proper x y) r
      obtain ⟨i,k,hk,kg,step⟩ := hr t
      exact no i (addLeaf v w e hw (proper v w e) step (hts _ (hg i) k hk kg))

def BipFamily {W : Type} (T : SimpleGraph W) (a : ℕ) (p : BipHost) :=
  (¬ T ⊴ p.g.G) ∧ p.limited a

def BipartiteLists {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ b, ∀ p, BipFamily T a p → p.meets p.all b

theorem theorem9_of_backwards {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (a : ℕ) (back : Backwards (BipFamily T a)) : BipartiteLists T a := by
  let _ := Fintype.ofFinite W
  let c := fun x => decide (ht.coloringTwo x = 0)
  have proper : ∀ x y, T.Adj x y → c x ≠ c y := by
    intro x y e
    have hne := ht.coloringTwo.valid e
    unfold c
    simp only [ne_eq,decide_eq_decide]
    omega
  obtain ⟨m,hm⟩ := runBackwards back _ le_rfl T ht c proper (a+1)
  refine ⟨m,?_⟩
  intro p hp
  apply (eta_le _ _ _).mp
  by_contra! h
  let j : Stage p := ⟨p.all,Set.Subset.refl _,p.V,fun x => {x}⟩
  have hj : j.ok (a+1) := by
    refine ⟨by simp [j],?_,by simp [j]⟩
    intro x
    have eq : {y | x ∈ j.J y} = ({x} : Set p.V) := by ext; simp [j,eq_comm]
    rw [eq]
    exact mu_point _ j.sub hp.2 x
  obtain ⟨f,_⟩ := hm p hp j hj h
  exact hp.1 ⟨f⟩

 

structure Capture {p : BipHost} (j : Stage p) (d : Bool) (t : ℕ) where
  P : p.Edges
  sub : P ⊆ j.F
  u : p.V → p.V
  B : Type
  I : p.V → Finset B
  width : ∀ x, (I x).card ≤ t
  trace : ∀ b, p.μ P {x | b ∈ I x} ≤ t
  lift : ∀ x, (∃ z ∈ P, z.1 = x ∨ z.2 = x) → p.side x = d →
    u x ∈ j.ends ∧ (¬∃ z ∈ P, z.1 = u x ∨ z.2 = u x) ∧ p.g.G.Adj (u x) x ∧
    Disjoint (j.J (u x)) (j.J x) ∧
    ∀ y, (∃ z ∈ P, z.1 = y ∨ z.2 = y) → p.side y = d →
      Disjoint (I x) (I y) → ¬ p.g.G.Adj (u x) y

variable {j : Stage p} {d : Bool} {t : ℕ} (c : Capture j d t)

def targets (p : BipHost) (d : Bool) (U : Set p.V) := {x | p.side x = d ∧ x ∈ U}

def Capture.cost (c : Capture j d t) (U : Set p.V) := p.μ c.P (targets p d U)
def Stage.bad (j : Stage p) (Q : Finset j.A) := {x | ∃ a ∈ Q, a ∈ j.J x}

theorem badCost {s : ℕ} (ok : j.ok s) (Q : Finset j.A) :
    p.μ j.F (j.bad Q) ≤ Q.card * s := by
  induction Q using Finset.induction_on with
  | empty => simp [Stage.bad,mu_empty]
  | @insert a Q ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    have sub : j.bad (insert a Q) ⊆ j.bad Q ∪ {x | a ∈ j.J x} := by
      rintro x ⟨b,hb,hx⟩
      rcases Finset.mem_insert.mp hb with rfl | hm
      · exact Or.inr hx
      · exact Or.inl ⟨b,hm,hx⟩
    exact (mu_mono (Set.Subset.refl _) sub).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add ih (ok.2.1 a)))

def Capture.kept (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) : p.Edges :=
  p.touch c.P (targets p d U) \ p.touch j.F (j.bad Q)

theorem keptCost {s : ℕ} (ok : j.ok s) (U : Set p.V) (Q : Finset j.A) :
    c.cost U ≤ p.η (c.kept U Q) + Q.card * s := by
  have sub : p.touch c.P (targets p d U) ⊆ c.kept U Q ∪ p.touch j.F (j.bad Q) :=
    fun _ h => or_iff_not_imp_right.mpr fun h' => ⟨h,h'⟩
  exact (eta_mono sub).trans ((eta_subadd p _ _).trans
    (Nat.add_le_add le_rfl (badCost ok Q)))

def Capture.pass (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) (x : p.V) :=
  if x ∈ targets p d U then j.J (c.u x) \ Q else ∅

def Capture.next (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) : Stage p where
  F := c.kept U Q
  sub := fun _ hz => j.sub (c.sub hz.1.1)
  A := j.A ⊕ c.B
  J x := ((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪
    (c.I x).map Function.Embedding.inr

theorem next_inl (U : Set p.V) (Q : Finset j.A) (x : p.V) (a : j.A) :
    Sum.inl a ∈ (c.next U Q).J x ↔ a ∈ j.J x ∨ a ∈ c.pass U Q x := by
  change Sum.inl a ∈ (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)) ↔ _
  simp

theorem next_inr (U : Set p.V) (Q : Finset j.A) (x : p.V) (b : c.B) :
    Sum.inr b ∈ (c.next U Q).J x ↔ b ∈ c.I x := by
  change Sum.inr b ∈ (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)) ↔ _
  simp

theorem nextEnd (U : Set p.V) (Q : Finset j.A) (x : p.V) (hx : x ∈ (c.next U Q).ends) :
    (∃ z ∈ c.P, z.1 = x ∨ z.2 = x) ∧ x ∈ j.ends ∧ x ∉ j.bad Q ∧ (p.side x = d → x ∈ U) := by
  obtain ⟨z,hz,eq⟩ := hx
  have hj := c.sub hz.1.1
  refine ⟨⟨z,hz.1.1,eq⟩,⟨z,hj,eq⟩,?_,?_⟩
  · intro hb
    apply hz.2
    refine ⟨hj,?_⟩
    rcases eq with rfl|rfl
    · exact Or.inl hb
    · exact Or.inr hb
  · have hh := p.split (show p.g.G.Adj z.1 z.2 from j.sub hj)
    rcases eq with rfl | rfl <;> intro h <;> rcases hz.1.2 with h1 | h2
    · exact h1.2
    · exact (hh (h.trans h2.1.symm)).elim
    · exact (hh (h1.1.trans h.symm)).elim
    · exact h2.2

theorem nextOk (U : Set p.V) (Q : Finset j.A) {s b : ℕ} (ok : j.ok s)
    (rem : ∀ a ∉ Q, c.cost {x | x ∈ U ∧ a ∈ j.J (c.u x)} ≤ b) :
    (c.next U Q).ok (s+s+t+b) := by
  have sub : (c.next U Q).F ⊆ c.P := fun _ h => h.1.1
  refine ⟨?_,?_,?_⟩
  · intro x
    have h : (c.pass U Q x).card ≤ s := by
      unfold Capture.pass
      split
      · exact (Finset.card_le_card Finset.sdiff_subset).trans (ok.1 _)
      · simp
    change (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)).card ≤ _
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_map,Finset.card_map]
    have := c.width x
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add (ok.1 x) h)
    omega
  · rintro (a|i)
    · have hp : p.μ c.P {x | a ∈ c.pass U Q x} ≤ b := by
        by_cases ha : a ∈ Q
        · have emp : {x | a ∈ c.pass U Q x} = ∅ := by
            ext x; by_cases hh : x ∈ targets p d U <;> simp [Capture.pass,ha,hh]
          rw [emp,mu_empty]; omega
        apply le_trans _ (rem a ha)
        apply mu_mono (Set.Subset.refl _)
        intro x hx
        change a ∈ c.pass U Q x at hx
        unfold Capture.pass at hx
        split at hx
        · rename_i hy; exact ⟨hy.1,hy.2,(Finset.mem_sdiff.mp hx).1⟩
        · simp at hx
      have low := mu_subadd p c.P {x | a ∈ j.J x} {x | a ∈ c.pass U Q x}
      refine le_trans (mu_mono sub (fun x hx => (next_inl c U Q x a).mp hx)) (low.trans ?_)
      have old := (mu_mono c.sub (Set.Subset.refl _)).trans (ok.2.1 a)
      omega
    · exact (mu_mono sub (fun x hx => (next_inr c U Q x i).mp hx)).trans
        ((c.trace i).trans (by omega))
  · intro x hx
    obtain ⟨a,ha⟩ := ok.2.2 x (nextEnd c U Q x hx).2.1
    exact ⟨.inl a,(next_inl c U Q x a).mpr (.inl ha)⟩

theorem transferStep (U : Set p.V) (Q : Finset j.A) : AddBack d j (c.next U Q) := by
  refine ⟨fun x hx => (nextEnd c U Q x hx).2.1,?_,?_⟩
  · intro x _ y _ dis
    exact Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp dis
      ((next_inl c U Q x a).mpr (Or.inl ha)) ((next_inl c U Q y a).mpr (Or.inl hb))
  · intro x hx hxd
    obtain ⟨hux,hout,adj,old,miss⟩ := c.lift x (nextEnd c U Q x hx).1 hxd
    refine ⟨c.u x,hux,fun hn => hout (nextEnd c U Q _ hn).1,adj,old,?_⟩
    intro y hy dis
    constructor
    · intro e
      have ey := boolMatch (p.split adj) (p.split e)
      refine miss y (nextEnd c U Q y hy).1 (ey.symm.trans hxd) ?_ e
      exact Finset.disjoint_left.mpr fun b ha hb => Finset.disjoint_left.mp dis
        ((next_inr c U Q x b).mpr ha) ((next_inr c U Q y b).mpr hb)
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      have nq : a ∉ Q := fun h => (nextEnd c U Q y hy).2.2.1 ⟨a,h,hb⟩
      have tgt : x ∈ targets p d U := ⟨hxd,(nextEnd c U Q x hx).2.2.2 hxd⟩
      have mem : a ∈ c.pass U Q x := by
        rw [Capture.pass,ite_eq_left tgt]; exact Finset.mem_sdiff.mpr ⟨ha,nq⟩
      exact Finset.disjoint_left.mp dis ((next_inl c U Q x a).mpr (Or.inr mem))
        ((next_inl c U Q y a).mpr (Or.inl hb))

 


def CaptureSelection (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i)),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i z, z ∈ (f i).F → Disjoint ((f i).J z.1) ((f i).J z.2)) →
    (∀ i, i < (g i).η (f i).F) → ∃ t, ∀ n, ∃ i, ∃ c : Capture (f i) d t,
      n < (g i).η c.P

theorem costAll : c.cost Set.univ = p.η c.P := by
  have eq : p.touch c.P (targets p d Set.univ) = c.P := by
    ext z
    refine ⟨fun h => h.1,fun hz => ⟨hz,?_⟩⟩
    by_cases hd : p.side z.1 = d
    · exact Or.inl ⟨hd,trivial⟩
    exact Or.inr ⟨boolMatch (p.split (show p.g.G.Adj z.1 z.2 from j.sub (c.sub hz))) hd,trivial⟩
  rw [Capture.cost,BipHost.μ,eq]

theorem undoThin {k : Stage p} (a : AddBack d j.thin k) : AddBack d j k := by
  have sub : j.thin.ends ⊆ j.ends := by
    rintro x ⟨z,hz,e⟩
    exact ⟨z,hz.1,e⟩
  refine ⟨a.subset.trans sub,a.old,?_⟩
  intro x hx hxd
  obtain ⟨u,hu,h⟩ := a.lift x hx hxd
  exact ⟨u,sub hu,h⟩

theorem ok_mono {k : Stage p} {a b : ℕ} (h : k.ok a) (ab : a ≤ b) : k.ok b :=
  ⟨fun x => (h.1 x).trans ab,fun i => (h.2.1 i).trans ab,h.2.2⟩

theorem backwardsOfCapture {allowed : BipHost → Prop} (sel : CaptureSelection allowed) :
    Backwards allowed := by
  intro side s g f hg ok size
  have size' (i : ℕ) : i < (g (i+s*s)).η (f (i+s*s)).thin.F := by
    have h := thin_cost (ok (i+s*s))
    have := size (i+s*s)
    omega
  obtain ⟨t,ht⟩ := sel side s (fun i => g (i+s*s)) (fun i => (f (i+s*s)).thin)
    (fun i => hg _) (fun i => thin_ok (ok _)) (fun _ _ hz => hz.2) size'
  choose ix pick hp using ht
  let i := fun n => ix n + s*s
  have large (m : ℕ) : ∃ q, m < (pick q).cost Set.univ :=
    ⟨m,by rw [costAll]; exact hp m⟩
  have zero (q : ℕ) : (pick q).cost ∅ = 0 := by simp [Capture.cost,targets,mu_empty]
  obtain ⟨b,hb⟩ := eraseCommon (fun q x => (f (i q)).J ((pick q).u x))
    (fun q => (pick q).cost) zero s (fun q x => (ok (i q)).1 _) large
  refine ⟨s+s+t+b,?_⟩
  intro n
  obtain ⟨q,U,Q,hU,com,rem⟩ := hb (n+s*s)
  have ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,zero] at hU; omega)
  obtain ⟨x,hx⟩ := ne
  have card := (Finset.card_le_card (com x hx)).trans ((ok (i q)).1 _)
  have loss := (keptCost (pick q) (thin_ok (ok (i q))) U Q).trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right s card))
  refine ⟨i q,(pick q).next U Q,nextOk (pick q) U Q (thin_ok (ok (i q))) rem,?_,
    undoThin (transferStep (pick q) U Q)⟩
  exact Nat.lt_of_add_lt_add_right (hU.trans_le loss)

theorem theorem9_of_capture {W : Type} [Finite W] {T : SimpleGraph W}
    (ht : T.IsTree) (a : ℕ) (sel : CaptureSelection (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_backwards ht a (backwardsOfCapture sel)

end
end GS
