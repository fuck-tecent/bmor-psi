import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Capture

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {p : BipHost} {j : Stage p} {s t : ℕ} {d : Bool} {q : Pair p.g.G}
  {P : p.Edges}

 
def Packed {A : Type} (j : Stage p) (K : p.V → Finset A) (M : Set p.V)
    (y : p.V) (B : Finset p.V) : Prop :=
  (∀ x ∈ B, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)) ∧
  ∀ x ∈ B, ∀ z ∈ B, x ≠ z → Disjoint (K x) (K z)

theorem packed_max {A : Type} (j : Stage p) (K : p.V → Finset A) (M : Set p.V)
    (y : p.V) (hne : ∀ x ∈ M, (K x).Nonempty) :
    ∃ B, Packed j K M y B ∧ ∀ x ∈ M, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
      ∃ z ∈ B, ¬ Disjoint (K x) (K z) := by
  let _ := Fintype.ofFinite p.g.V
  let F := Finset.univ.filter (Packed j K M y)
  have hF : F.Nonempty := ⟨∅,by simp [F,Packed]⟩
  obtain ⟨B,hB,mx⟩ := Finset.exists_max_image F Finset.card hF
  have hb := (Finset.mem_filter.mp hB).2
  refine ⟨B,hb,?_⟩
  intro x hx e hx'
  by_contra! bad
  have xn : x ∉ B := by
    intro h
    obtain ⟨a,ha⟩ := hne x hx
    exact Finset.disjoint_left.mp (bad x h) ha ha
  have h : Packed j K M y (insert x B) := by
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨hx,e,hx'⟩
      · exact hb.1 z hz
    · intro u hu v hv ne
      rcases Finset.mem_insert.mp hu with rfl|huB
      · exact bad v ((Finset.mem_insert.mp hv).resolve_left ne.symm)
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact (bad u huB).symm
      exact hb.2 u huB v hv ne
  have le := mx (insert x B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Finset.card_insert_of_notMem xn] at le
  omega

def Safe {A : Type} (j : Stage p) (K : p.V → Finset A) (H : ℕ)
    (M U : Set p.V) : Prop :=
  ∀ y ∈ U, ∀ B, Packed j K M y B → B.card ≤ H

 

theorem maximalMarked {A : Type} (j : Stage p) (K : p.V → Finset A) (H : ℕ)
    (W U : Set p.V) :
    ∃ M ⊆ W, Safe j K H M U ∧
      ∀ x ∈ W \ M, ∃ y ∈ U, p.g.G.Adj x y ∧
        ∃ B, Packed j K M y B ∧ H ≤ B.card := by
  let _ := Fintype.ofFinite p.g.V
  let F := Finset.univ.filter (fun B : Finset p.V => ↑B ⊆ W ∧ Safe j K H B U)
  have hF : F.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩⟩
    intro y _ B h
    have e : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Finset.notMem_empty x) (h.1 x hx).1
    simp [e]
  obtain ⟨M,hM,mx⟩ := F.exists_max_image Finset.card hF
  obtain ⟨mw,cap⟩ := (Finset.mem_filter.mp hM).2
  refine ⟨M,mw,cap,?_⟩
  rintro x ⟨hx,hn⟩
  have bad : ¬ Safe j K H (↑(insert x M : Finset p.V)) U := by
    intro h
    have inc : ↑(insert x M : Finset p.V) ⊆ W := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hx mw
    have le := mx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc,h⟩)
    rw [Finset.card_insert_of_notMem hn] at le
    omega
  unfold Safe at bad
  push Not at bad
  obtain ⟨y,hy,B,hB,big⟩ := bad
  have xb : x ∈ B := by
    by_contra nx
    apply big.not_ge
    exact cap y hy B ⟨fun z hz => ⟨(Finset.mem_insert.mp (hB.1 z hz).1).resolve_left
      (fun e => nx (e ▸ hz)),(hB.1 z hz).2⟩, hB.2⟩
  refine ⟨y,hy,(hB.1 x xb).2.1,B.erase x,⟨?_,?_⟩,?_⟩
  · intro z hz
    have h := hB.1 z (Finset.mem_of_mem_erase hz)
    exact ⟨(Finset.mem_insert.mp h.1).resolve_left (Finset.ne_of_mem_erase hz),h.2⟩
  · exact fun u hu v hv => hB.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  · rw [Finset.card_erase_of_mem xb]; omega

 

structure MarkInput (j : Stage p) (d : Bool) (q : Pair p.g.G) (s : ℕ) where
  Cside : ∀ x ∈ q.C, p.side x ≠ d
  Dside : ∀ y ∈ q.D, p.side y = d
  Cbound : ∀ y ∈ q.D, q.mu (q.C ∩ p.g.G.neighborSet y) q.D ≤ s
  Dbound : ∀ x ∈ q.C, q.mu q.C (q.D ∩ p.g.G.neighborSet x) ≤ s
  Cpoint : ∀ x ∈ q.C, q.mu {x} q.D ≤ s
  Dpoint : ∀ y ∈ q.D, q.mu q.C {y} ≤ s
  A : Type
  D : p.V → Finset A
  L : p.V → Finset A
  widthD : ∀ x, (D x).card ≤ s
  widthL : ∀ y, (L y).card ≤ s
  traceD : ∀ a, q.mu {x | x ∈ q.C ∧ a ∈ D x} q.D ≤ s
  traceL : ∀ a, q.mu q.C {y | y ∈ q.D ∧ a ∈ L y} ≤ s
  hit : ∀ x ∈ q.C, ∀ y ∈ q.D, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (D x) (L y)

 

structure MarkOutput (j : Stage p) (q : Pair p.g.G) (t : ℕ) where
  W : Set p.V
  U : Set p.V
  wc : W ⊆ q.C
  ud : U ⊆ q.D
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  ne : ∀ x ∈ W, (K x).Nonempty
  trK : ∀ a, q.mu {x | x ∈ W ∧ a ∈ K x} U ≤ t
  trL : ∀ a, q.mu W {y | y ∈ U ∧ a ∈ L y} ≤ t
  hit : ∀ x ∈ W, ∀ y ∈ U, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (K x) (L y)
  H : ℕ
  pos : 0 < H
  le : H ≤ t
  residual : ∀ M ⊆ W, ∀ S ⊆ U, S ⊆ j.reach M →
    (∀ y ∈ S, ∃ B, Packed j K M y B ∧ H ≤ B.card) →
    (∀ x ∈ W \ M, ∃ y ∈ S, p.g.G.Adj x y) →
    q.mu (W \ M) (U \ j.reach M) ≤ t

def BipartiteMarking (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G),
    (∀ i, allowed (g i)) → (∀ i, MarkInput (f i) d (q i) s) →
    (∀ i, i < (q i).total) → ∃ t, ∀ m, ∃ i, ∃ h : MarkOutput (f i) (q i) t,
      m < (q i).mu h.W h.U

structure Trim (j : Stage p) (q : Pair p.g.G) (t : ℕ) (h : MarkOutput j q t) where
  M : Set p.V
  mw : M ⊆ h.W
  B : p.V → Finset p.V
  count : ∀ y, (B y).card ≤ t
  valid : ∀ y ∈ h.U, ∀ x ∈ B y, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)
  maximal : ∀ x ∈ M, ∀ y ∈ h.U, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
    ∃ z ∈ B y, ¬ Disjoint (h.K x) (h.K z)
  residual : q.mu (h.W \ M) (h.U \ j.reach M) ≤ t

theorem trimMarked (h : MarkOutput j q t) : Nonempty (Trim j q t h) := by
  obtain ⟨M,mw,cap,sat⟩ := maximalMarked j h.K h.H h.W h.U
  let S := {y | y ∈ h.U ∧ ∃ B, Packed j h.K M y B ∧ h.H ≤ B.card}
  have tr : S ⊆ j.reach M := by
    rintro y ⟨_,B,hB,lb⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (h.pos.trans_le lb)
    exact ⟨x,hB.1 x hx⟩
  have res := h.residual M mw S (fun _ h => h.1) tr (fun _ h => h.2) (by
    intro x hx
    obtain ⟨y,hy,e,bt⟩ := sat _ hx
    exact ⟨y,⟨hy,bt⟩,e⟩)
  choose B hb mx using fun y => packed_max j h.K M y (fun x hx => h.ne x (mw hx))
  let B' := fun y => if y ∈ h.U then B y else ∅
  refine ⟨⟨M,mw,B',?_,?_,?_,res⟩⟩
  · intro y
    unfold B'; split
    · exact (cap y ‹_› (B y) (hb y)).trans h.le
    · simp
  · intro y hy
    rw [show B' y = B y by simp [B',hy]]
    exact (hb y).1
  · intro x hx y hy
    rw [show B' y = B y by simp [B',hy]]
    exact mx y x hx

def BipHost.crossing (p : BipHost) (P : p.Edges) (X Y : Set p.V) :=
  p.touch P X ∩ p.touch P Y

def edgePair (p : BipHost) (P : p.Edges) (d : Bool) : Pair p.g.G where
  C := {x | x ∈ p.ends P ∧ p.side x ≠ d}
  D := {x | x ∈ p.ends P ∧ p.side x = d}
  mu X Y := p.η (p.crossing P X Y)
  empty := by intro; simp [BipHost.crossing,BipHost.touch,eta_empty]
  empty' := by intro; simp [BipHost.crossing,BipHost.touch,eta_empty]
  mono := by
    intro Q Q' U U' hQ hU
    apply eta_mono
    rintro z ⟨⟨hz,hx⟩,_,hy⟩
    exact ⟨⟨hz,hx.imp (@hQ _) (@hQ _)⟩,hz,hy.imp (@hU _) (@hU _)⟩
  sub := by
    intro X Y Z
    refine le_trans (eta_mono ?_) (eta_subadd p _ _)
    rintro z ⟨hx,hz,(a|a)|(a|a)⟩
    · exact Or.inl ⟨hx,hz,Or.inl a⟩
    · exact Or.inr ⟨hx,hz,Or.inl a⟩
    · exact Or.inl ⟨hx,hz,Or.inr a⟩
    · exact Or.inr ⟨hx,hz,Or.inr a⟩
  sub' := by
    intro X Y Z
    refine le_trans (eta_mono ?_) (eta_subadd p _ _)
    rintro z ⟨⟨hz,(a|a)|(a|a)⟩,hy⟩
    · exact Or.inl ⟨⟨hz,Or.inl a⟩,hy⟩
    · exact Or.inr ⟨⟨hz,Or.inl a⟩,hy⟩
    · exact Or.inl ⟨⟨hz,Or.inr a⟩,hy⟩
    · exact Or.inr ⟨⟨hz,Or.inr a⟩,hy⟩
  sep := Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  indep := p.g.G.isIndepSet_iff.mpr fun _ hx _ hy _ e =>
    p.split e (boolMatch hx.2.symm hy.2.symm)

theorem edgeTotal (sub : P ⊆ p.all) (d : Bool) : p.η P ≤ (edgePair p P d).total := by
  apply eta_mono
  intro z hz
  have ne := p.split (show p.g.G.Adj z.1 z.2 from sub hz)
  have fst : z.1 ∈ p.ends P := ⟨z,hz,Or.inl rfl⟩
  have snd : z.2 ∈ p.ends P := ⟨z,hz,Or.inr rfl⟩
  by_cases e : p.side z.1 = d
  · exact ⟨⟨hz,.inr ⟨snd,fun h => ne (e.trans h.symm)⟩⟩,hz,.inl ⟨fst,e⟩⟩
  · exact ⟨⟨hz,.inl ⟨fst,e⟩⟩,hz,.inr ⟨snd,boolMatch ne e⟩⟩

def edgeInput (sub : P ⊆ j.F) {a : ℕ} (mass : p.limited a)
    (ok : j.ok s) (d : Bool) : MarkInput j d (edgePair p P d) (a+1+s) where
  Cside _ hx := hx.2
  Dside _ hy := hy.2
  Cbound y _ := by
    refine le_trans (eta_mono ?_) ((side_cost p (sub.trans j.sub) mass y).trans (Nat.le_add_right _ _))
    exact fun _ h => ⟨h.1.1,h.1.2.imp And.right And.right⟩
  Dbound x _ := by
    refine le_trans (eta_mono ?_) ((side_cost p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
    exact fun _ h => ⟨h.2.1,h.2.2.imp And.right And.right⟩
  Cpoint x _ := le_trans (eta_mono (fun _ h => h.1))
    ((mu_point p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
  Dpoint x _ := le_trans (eta_mono (fun _ h => h.2))
    ((mu_point p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
  A := j.A
  D := j.J
  L := j.J
  widthD x := (ok.1 x).trans (Nat.le_add_left _ _)
  widthL x := (ok.1 x).trans (Nat.le_add_left _ _)
  traceD a := by
    refine le_trans (eta_mono ?_) ((ok.2.1 a).trans (Nat.le_add_left _ _))
    exact fun _ h => ⟨sub h.1.1,h.1.2.imp And.right And.right⟩
  traceL a := by
    refine le_trans (eta_mono ?_) ((ok.2.1 a).trans (Nat.le_add_left _ _))
    exact fun _ h => ⟨sub h.2.1,h.2.2.imp And.right And.right⟩
  hit _ _ _ _ _ h := h

theorem edgeOutput (sub : P ⊆ j.F) (elig : StageEligible j)
    (h : MarkOutput j (edgePair p P d) t) :
    ∃ b : EdgeMarks j d P (t + t*t), b.R = p.crossing P h.W h.U := by
  obtain ⟨k⟩ := trimMarked h
  let J := fun x => if x ∈ k.M then h.K x else
    (if x ∈ h.U then (k.B x).biUnion h.K else ∅)
  let R := p.crossing P h.W h.U
  have wu : ∀ x ∈ h.W, p.side x ≠ d := fun _ hx => (h.wc hx).2
  have ud : ∀ y ∈ h.U, p.side y = d := fun _ hy => (h.ud hy).2
  have meet (x y) (hx : x ∈ k.M) (hy : y ∈ h.U) (e : p.g.G.Adj x y)
      (dis : Disjoint (j.J x) (j.J y)) : ¬ Disjoint (J x) (J y) := by
    obtain ⟨z,hz,hn⟩ := k.maximal x hx y hy e dis
    have ym : y ∉ k.M := fun h' => wu y (k.mw h') (ud y hy)
    rw [show J x = h.K x by simp [J,hx],
      show J y = (k.B y).biUnion h.K by simp [J,ym,hy]]
    exact fun h' => hn (h'.mono_right (Finset.subset_biUnion_of_mem h.K hz))
  refine ⟨⟨R,fun _ hz => hz.1.1,k.M,fun _ hx => h.wc (k.mw hx),h.A,J,?_,?_,?_,?_⟩,rfl⟩
  · intro x
    unfold J
    split
    · exact (h.wK x).trans (Nat.le_add_right _ _)
    split
    · apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_card_nsmul _ _ _ (fun z _ => h.wK z)).trans
      exact (Nat.mul_le_mul_right _ (k.count x)).trans (Nat.le_add_left _ _)
    · simp
  · intro a
    have key (x) (hx : p.side x = !d ∧ a ∈ J x) : x ∈ h.W ∧ a ∈ h.K x := by
      have hn : x ∉ h.U := by intro hy; have := (ud x hy).symm.trans hx.1; simp at this
      by_cases hm : x ∈ k.M
      · exact ⟨k.mw hm,by simpa [J,hm] using hx.2⟩
      · simp [J,hm,hn] at hx
    refine le_trans (eta_mono ?_) ((h.trK a).trans (Nat.le_add_right _ _))
    exact fun z hz => ⟨⟨hz.1.1.1,hz.2.imp (key _) (key _)⟩,hz.1.2⟩
  · rintro z ⟨hz,hmem⟩
    have e : p.g.G.Adj z.1 z.2 := j.sub (sub hz.1.1)
    have dis := elig z (sub hz.1.1)
    rcases hmem with hx | hy
    · exact meet _ _ hx (hz.2.2.resolve_left (fun h' => wu _ (k.mw hx) (ud _ h'))) e dis
    · exact fun bad => meet _ _ hy (hz.2.2.resolve_right
        (fun h' => wu _ (k.mw hy) (ud _ h'))) e.symm dis.symm bad.symm
  · refine le_trans (eta_mono ?_) (k.residual.trans (Nat.le_add_right _ _))
    rintro z ⟨hz,hn⟩
    refine ⟨⟨hz.1.1,?_⟩,hz.1.1,?_⟩
    · exact hz.1.2.imp (fun h' => ⟨h',fun h'' => hn (.inl ⟨hz,.inl h''⟩)⟩)
        (fun h' => ⟨h',fun h'' => hn (.inl ⟨hz,.inr h''⟩)⟩)
    · exact hz.2.2.imp (fun h' => ⟨h',fun h'' => hn (.inr ⟨hz,.inl ⟨ud _ h',h''⟩⟩)⟩)
        (fun h' => ⟨h',fun h'' => hn (.inr ⟨hz,.inr ⟨ud _ h',h''⟩⟩)⟩)

theorem edgeOfBipartiteMarking {W : Type} {T : SimpleGraph W} {a : ℕ}
    (mark : BipartiteMarking (BipFamily T a)) : EdgeMarking (BipFamily T a) := by
  intro d s g f P hg ok elig sub big
  obtain ⟨t,ht⟩ := mark d (a+1+s) g f (fun i => edgePair (g i) (P i) d) hg
    (fun i => edgeInput (sub i) (hg i).2 (ok i) d)
    (fun i => (big i).trans_le (edgeTotal ((sub i).trans (f i).sub) d))
  refine ⟨t+t*t,?_⟩
  intro m
  obtain ⟨i,h,hm⟩ := ht m
  obtain ⟨b,eq⟩ := edgeOutput (sub i) (elig i) h
  exact ⟨i,b,by rw [eq]; exact hm⟩

theorem shadowOutput (br : Bridge j d P q) (h : MarkOutput j q t) {m : ℕ}
    (big : m+t < q.mu h.W h.U) :
    ∃ b : ShadowMarks j d P q.C q.D t, m < p.μ P b.Y := by
  obtain ⟨k⟩ := trimMarked h
  let Y := h.U ∩ j.reach k.M
  have large : m < p.μ P Y := by
    have res := k.residual
    rw [br.val] at big res
    have inc : h.U ∩ j.reach h.W ⊆ Y ∪ ((h.U \ j.reach k.M) ∩ j.reach (h.W \ k.M)) := by
      rintro y ⟨hy,x,hx,e,el⟩
      by_cases hn : y ∈ j.reach k.M
      · exact Or.inl ⟨hy,hn⟩
      exact Or.inr ⟨⟨hy,hn⟩,x,⟨hx,fun hm => hn ⟨x,hm,e,el⟩⟩,e,el⟩
    have le := (mu_mono (Set.Subset.refl P) inc).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add le_rfl res))
    omega
  refine ⟨⟨k.M,Y,k.mw.trans h.wc,fun _ hy => h.ud hy.1,fun _ hy => hy.2,h.A,h.K,h.L,
    h.wK,h.wL,?_,?_,fun x hx y hy => h.hit x (k.mw hx) y hy.1,
    k.B,k.count,fun y hy => k.valid y hy.1,fun x hx y hy => k.maximal x hx y hy.1⟩,large⟩
  · intro a
    have le := h.trK a
    rw [br.val] at le
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) le
    rintro y ⟨hy,x,⟨hx,ha⟩,e,el⟩
    exact ⟨hy.1,x,⟨k.mw hx,ha⟩,e,el⟩
  · intro a
    have le := h.trL a
    rw [br.val] at le
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) le
    rintro y ⟨⟨hy,x,hx,e,el⟩,ha⟩
    exact ⟨⟨hy,ha⟩,x,k.mw hx,e,el⟩

variable {a b r n : ℕ}

def erasedPair (j : Stage p) (q : Pair p.g.G) (U : Set p.V) (Q : Finset j.A) :=
  q.trim (q.C ∩ U) (q.D \ j.bad Q) (fun _ h => h.1) (fun _ h => h.1)

theorem erasedBridge (br : Bridge j d P q) (U : Set p.V) (Q : Finset j.A) :
    Bridge j d P (erasedPair j q U Q) :=
  ⟨br.sub,fun x hx => br.source x hx.1,fun x hx => br.target x hx.1,br.val⟩

theorem erasedLarge (br : Bridge j d P q) (ok : j.ok s) {U : Set p.V} {Q : Finset j.A}
    (big : n+s*s < q.mu (q.C ∩ U) q.D) (com : ∀ x ∈ U, Q ⊆ j.J x) :
    n < (erasedPair j q U Q).total := by
  have ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    simp [q.empty] at big)
  obtain ⟨x,hx⟩ := ne
  have le : q.mu (q.C ∩ U) (j.bad Q) ≤ s*s := by
    rw [br.val]
    exact (mu_mono br.sub (by exact fun _ h => h.1)).trans ((badCost ok Q).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com _ hx)).trans (ok.1 x))))
  have cov : q.D ⊆ (q.D \ j.bad Q) ∪ j.bad Q :=
    fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
  have le' := (q.mono (Set.Subset.refl (q.C ∩ U)) cov).trans ((q.sub _ _ _).trans
    (Nat.add_le_add le_rfl le))
  change n < q.mu (q.C ∩ U) (q.D \ j.bad Q)
  omega

def shadowInput (br : Bridge j d P q) (ok : j.ok s) (mass : p.limited a)
    (low : ∀ y ∈ q.D, q.value y ≤ b) (U : Set p.V) (Q : Finset j.A)
    (rem : ∀ c ∉ Q, q.mu (q.C ∩ {x | x ∈ U ∧ c ∈ j.J x}) q.D ≤ r) :
    MarkInput j d (erasedPair j q U Q) (a+1+s+b+r) where
  Cside x hx := (br.source x hx.1).2.1
  Dside x hx := br.target x hx.1
  Cbound y hy := by
    refine (q.mono ?_ (by exact fun _ h => h.1)).trans ((low y hy.1).trans (by omega))
    exact fun _ h => ⟨h.1.1,h.2⟩
  Dbound x _ := by
    rw [(erasedBridge br U Q).val]
    refine (mu_mono (Set.Subset.refl _) ?_).trans
      ((side_cost p (br.sub.trans j.sub) mass x).trans (by omega))
    exact fun _ h => h.1.2
  Cpoint x _ := by
    rw [(erasedBridge br U Q).val]
    refine (mu_mono (Set.Subset.refl _) ?_).trans
      ((side_cost p (br.sub.trans j.sub) mass x).trans (by omega))
    rintro y ⟨_,z,hz,e,_⟩
    change z = x at hz
    subst z
    exact e
  Dpoint y _ := by
    rw [(erasedBridge br U Q).val]
    exact (mu_mono (Set.Subset.refl _) (by exact fun _ h => h.1)).trans
      ((mu_point p (br.sub.trans j.sub) mass y).trans (by omega))
  A := j.A
  D x := j.J x \ Q
  L := j.J
  widthD x := (Finset.card_le_card Finset.sdiff_subset).trans ((ok.1 x).trans (by omega))
  widthL x := (ok.1 x).trans (by omega)
  traceD c := by
    by_cases hc : c ∈ Q
    · simp [hc,(erasedPair j q U Q).empty]
    · refine (q.mono ?_ (by exact fun _ h => h.1)).trans ((rem c hc).trans (by omega))
      exact fun _ h => ⟨h.1.1,h.1.2,(Finset.mem_sdiff.mp h.2).1⟩
  traceL c := by
    rw [(erasedBridge br U Q).val]
    exact (mu_mono br.sub (by exact fun _ h => h.1.2)).trans ((ok.2.1 c).trans (by omega))
  hit x _ y hy _ h := by
    obtain ⟨c,hx,hc⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.not_disjoint_iff.mpr ⟨c,Finset.mem_sdiff.mpr ⟨hx,fun h => hy.2 ⟨c,h,hc⟩⟩,hc⟩

theorem shadowOfBipartiteMarking {W : Type} {T : SimpleGraph W} {a : ℕ}
    (mark : BipartiteMarking (BipFamily T a)) : ShadowMarking (BipFamily T a) := by
  intro s b d g f q P hg ok br big low
  obtain ⟨r,small⟩ := eraseCommon (fun i => (f i).J)
    (fun i X => (q i).mu ((q i).C ∩ X) (q i).D)
    (fun i => by simp [(q i).empty]) s (fun i => (ok i).1)
    (fun n => ⟨n,by simpa [Pair.total] using big n⟩)
  choose i U Q large com rem using fun n => small (n+s*s)
  obtain ⟨t,ht⟩ := mark d (a+1+s+b+r) (fun n => g (i n)) (fun n => f (i n))
    (fun n => erasedPair (f (i n)) (q (i n)) (U n) (Q n)) (fun n => hg (i n))
    (fun n => shadowInput (br (i n)) (ok (i n)) (hg (i n)).2 (low (i n)) (U n) (Q n) (rem n))
    (fun n => erasedLarge (br (i n)) (ok (i n)) (large n) (com n))
  refine ⟨t,?_⟩
  intro m
  obtain ⟨n,h,hm⟩ := ht (m+t)
  obtain ⟨piece,le⟩ := shadowOutput (erasedBridge (br (i n)) (U n) (Q n)) h hm
  exact ⟨i n,{piece with
    sub := fun _ hx => (piece.sub hx).1
    st := fun _ hy => (piece.st hy).1},le⟩

 
theorem theorem9_of_bipartite_marking {W : Type} [Finite W] {T : SimpleGraph W}
    {a : ℕ} (ht : T.IsTree) (mark : BipartiteMarking (BipFamily T a)) :
    BipartiteLists T a :=
  theorem9_remaining ht epsilonNet (edgeOfBipartiteMarking mark) (shadowOfBipartiteMarking mark)

end
end GS
