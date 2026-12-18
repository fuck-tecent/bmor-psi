import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Positions
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Block

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace Positions

open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {g : Graph} {r d h k σ K m t c E : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
    {F : Graph → Prop} {Z : Type} {T : SimpleGraph Z} {β : ℕ → ℕ}

variable (s : FailedC F d h r σ K w)

 
def Lemma10 (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ m c E : ℕ, ∀ P : ∀ i, Set (s.p i).B → Set (s.g i).V → Prop,
    (∀ i W U, P i W U → ∀ D ⊆ W, ∀ V ⊆ U, P i D V) →
    (∀ n, ∃ i W U, P i W U ∧ U ⊆ (s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U) →
    ∃ b, ∀ n, ∃ i W U, P i W U ∧ U ⊆ (s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U ∧
      ∀ W' ⊆ W, ∀ U' ⊆ U, ∀ D ⊆ W', ∀ V ⊆ U', ∀ A : (s.g i).V → Set (s.g i).V,
        (∀ x ∈ V, A x ⊆ U' ∧ (A x).ncard ≤ m) →
        χ (s.g i).G {y | ∃ x ∈ V, y ∈ A x} ≤ c →
        (∀ x ∈ V, (s.p i).ρ {b | b ∈ D ∩ good (s.p i) L x ∧
          ∀ y ∈ A x, b ∉ (s.p i).support y} ≤ E) →
        (s.p i).κ D V ≤ b

namespace Rep

structure Offer (p : Blocks g r) (W : Set p.B) (U : Set g.V) (L : Finset (Fin r))
    (m E : ℕ) (J : Finset (Fin m × Fin r)) (a : ℕ) where
  D : Set p.B
  V : Set g.V
  f : Fin m → g.V → g.V
  sw : D ⊆ W
  su : V ⊆ U
  rows : ∀ j, ∀ x ∈ V, f j x ∈ U ∧ f j x ∉ V
  share : ∀ j, ∀ x ∈ V, ∃ b ∈ p.support x, b ∈ p.support (f j x)
  ind : ∀ j, ∀ x ∈ V, ∀ y ∈ V, ¬ g.G.Adj (f j x) (f j y)
  err : ∀ x ∈ V, p.ρ {b | b ∈ D ∩ good p L x ∧ ∀ j, b ∉ p.support (f j x)} ≤ E
  cost : ∀ z ∈ J, ∀ b ∈ D, χ g.G {x | x ∈ V ∧ g.G.Adj (f z.1 x) (p.pos (b,z.2))} ≤ a

variable {W : Set p.B} {U : Set g.V} {L : Finset (Fin r)}
  {J : Finset (Fin m × Fin r)} {a : ℕ}

def Offer.extend (o : Offer p W U L m E J a) {W' : Set p.B} {U' : Set g.V}
    (dw : W ⊆ W') (du : U ⊆ U') : Offer p W' U' L m E J a :=
  {o with
    sw := o.sw.trans dw
    su := o.su.trans du
    rows := fun j x hx => ⟨du (o.rows j x hx).1,(o.rows j x hx).2⟩}

structure Input (s : FailedC F d h r σ K w) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V

namespace Input
variable {s}
inductive Smaller : Input s → Input s → Prop
  | sub {i W U D V} (dw : D ⊆ W) (vu : V ⊆ U) :
    Smaller ⟨i,D,V⟩ ⟨i,W,U⟩

instance : Preorder (Input s) where
  le := Smaller
  le_refl x := .sub (Set.Subset.refl _) (Set.Subset.refl _)
  le_trans := by
    intro x y z h h'
    cases h with | sub a b =>
      cases h' with | sub c d => exact .sub (a.trans c) (b.trans d)

def size (x : Input s) := (s.p x.i).κ x.W x.U

def out (L : Finset (Fin r)) (E : ℕ) (J : Finset (Fin m × Fin r)) (x : Input s) (a : ℕ) :=
  sSup {n : ℕ | ∃ o : Offer (s.p x.i) x.W x.U L m E J a, n = (s.p x.i).κ o.D o.V}

theorem exceeds {x : Input s} {n : ℕ} : n < out L E J x a ↔
    ∃ o : Offer (s.p x.i) x.W x.U L m E J a, n < (s.p x.i).κ o.D o.V := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨o,rfl⟩; exact bad o
  · rintro ⟨o,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ o : Offer (s.p x.i) x.W x.U L m E J a,
      n = (s.p x.i).κ o.D o.V}) ?_ ⟨o,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (s.p _).kappa_mono q.sw q.su

theorem out_mono (L : Finset (Fin r)) (E : ℕ) (J : Finset (Fin m × Fin r))
    {x y : Input s} (h : x ≤ y) (a : ℕ) : out L E J x a ≤ out L E J y a := by
  rcases y with ⟨i,W,U⟩
  cases h with
  | sub dw du =>
    by_contra! bad
    obtain ⟨o,gt⟩ := exceeds.mp bad
    exact (lt_irrefl _ ((exceeds (x := ⟨i,W,U⟩) (s := s) (J:=J) (a:=a) (L:=L) (E:=E)).mpr ⟨o.extend dw du,gt⟩))

end Input

def host (p : Blocks g r) (i : Fin r) := p.X ∪ Set.range (fun b => p.pos (b,i))

def col (p : Blocks g r) (i : Fin r) (b : p.B) : host p i := ⟨p.pos (b,i),Or.inr ⟨b,rfl⟩⟩

def pulled (p : Blocks g r) (i : Fin r) (D : Set p.B) (Q : Set (host p i)) :=
  {b | b ∈ D ∧ col p i b ∈ Q}

def chosen (p : Blocks g r) (i : Fin r) (V : Set g.V) (f : g.V → g.V)
    (Q : Set (host p i)) := {x | x ∈ V ∧ ∃ y ∈ Q, y.val = f x}

def Offer.row (o : Offer p W U L m E J a) (sub : U ⊆ p.X)
    (z : Fin m × Fin r) (x : o.V) : host p z.2 :=
  ⟨o.f z.1 x.val,Or.inl (sub (o.rows _ _ x.property).1)⟩

def Offer.toPair (o : Offer p W U L m E J a) (sub : U ⊆ p.X)
    (z : Fin m × Fin r) : Pair (g.sub (host p z.2)).G where
  C := Set.range (o.row sub z)
  D := col p z.2 '' o.D
  mu Q Z := p.κ (pulled p z.2 o.D Z) (chosen p z.2 o.V (o.f z.1) Q)
  empty Z := by
    refine Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans
      ((chi_mono _ (U := ∅) ?_).trans (chi_zero _).le))
    rintro x ⟨⟨_,y,hy,_⟩,_⟩
    exact False.elim hy
  empty' Q := by
    refine Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans
      ((chi_mono _ (U := ∅) ?_).trans (chi_zero _).le))
    rintro x ⟨_,b,⟨_,hb⟩,_⟩
    exact False.elim hb
  mono hq hz := by
    refine p.kappa_mono (fun _ h => ⟨h.1,hz h.2⟩) ?_
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (p.kappa_mono ?_ (Set.Subset.refl _)) (p.kappa_subadd _ _ _)
    exact fun b hb => hb.2.imp (fun h => ⟨hb.1,h⟩) (fun h => ⟨hb.1,h⟩)
  sub' A B Z := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨b,_,eq⟩
    have mem := sub (o.rows z.1 x.val x.property).1
    exact p.outside _ ((congrArg Subtype.val eq).symm ▸
      (show (o.row sub z x).val ∈ p.X from mem))
  indep := by
    apply (g.sub (host p z.2)).G.isIndepSet_iff.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact o.ind _ _ x.property _ y.property

theorem Offer.mass (o : Offer p W U L m E J a) (sub : U ⊆ p.X) (z : Fin m × Fin r) :
    p.κ o.D o.V ≤ (o.toPair sub z).total :=
  p.kappa_mono (fun b hb => ⟨hb,b,hb,rfl⟩)
    (fun x hx => ⟨hx,o.row sub z ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩)


def visible (p : Blocks g r) (i : Fin r) (y : host p i) :=
  {x | x ∈ p.X ∧ ∃ b ∈ p.support x, Near (g.sub (host p i)).G y (col p i b)}

theorem visible_cost (reg : p.Regular σ w) (i : Fin r) (y : host p i) :
    χ g.G (visible p i y) ≤ σ := by
  rcases y with ⟨y,h|⟨b,rfl⟩⟩
  · refine le_trans (chi_mono _ ?_) (reg.1 y h)
    rintro x ⟨hx,b,hb,hit⟩
    refine ⟨hx,b,⟨i,?_⟩,hb⟩
    rcases hit with e|e
    · exact (p.outside (b,i) ((show y = p.pos (b,i) from congrArg Subtype.val e) ▸ h)).elim
    exact e
  rcases (visible p i ⟨_,Or.inr ⟨b,rfl⟩⟩).eq_empty_or_nonempty with emp|⟨x,hx⟩
  · rw [emp,chi_zero]; exact Nat.zero_le _
  have block : ∀ z ∈ visible p i ⟨_,Or.inr ⟨b,rfl⟩⟩, b ∈ p.support z := by
    rintro z ⟨_,c,hc,e|e⟩
    · have eq : b = c := congrArg Prod.fst (p.pos.injective (congrArg Subtype.val e))
      exact eq.symm ▸ hc
    exact (p.independent _ _ _ e).elim
  refine le_trans (chi_mono _ ?_) (reg.1 x hx.1)
  exact fun z hz => ⟨hz.1,b,block x hx,block z hz⟩

def world (reg : p.Regular σ w) (sub : U ⊆ p.X) (W : Set p.B) (L : Finset (Fin r))
    (E : ℕ) (J : Finset (Fin m × Fin r)) (a : ℕ) (z : Fin m × Fin r) :
    World (g.sub (host p z.2)).G σ where
  ok q := ∃ o : Offer p W U L m E J a,
    q.C ⊆ (o.toPair sub z).C ∧ q.D ⊆ (o.toPair sub z).D ∧
    ∀ Q Z, q.mu Q Z = (o.toPair sub z).mu Q Z
  trim := by
    rintro q ⟨o,hc,hd,hm⟩ Q Z hq hz
    exact ⟨o,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨o,hc,hd,hm⟩ y hy
    rw [hm]
    obtain ⟨v,rfl⟩ := hc hy
    refine le_trans (p.kappa_rows _ _ |>.trans (chi_mono _ ?_))
      (reg.1 _ (sub (o.rows z.1 v.val v.property).1))
    rintro x ⟨⟨hx,y,rfl,e⟩,_⟩
    obtain ⟨b,hb,hb'⟩ := o.share z.1 x hx
    exact ⟨sub (o.su hx),b,(show o.f z.1 x = o.f z.1 v.val from e.symm) ▸ hb',hb⟩
  cost := by
    rintro q ⟨o,hc,hd,hm⟩ D
    rw [hm]
    let := Fintype.ofFinite D
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_))
      ((chi_cover _ D.toFinset (visible p z.2) σ (fun y _ => visible_cost reg z.2 y)).trans
        (by simp))
    rintro x ⟨hx,b,hb,hxb⟩
    by_contra no
    apply hb.2.2
    intro y hy near
    exact no ⟨y,Set.mem_toFinset.mpr hy,sub (o.su hx.1),b,hxb,near⟩

theorem improve {z : Fin m × Fin r} {b n : ℕ} {sub : U ⊆ p.X}
    (q : Pair (g.sub (host p z.2)).G) (o : Offer p W U L m E J a)
    (hm : ∀ Q Z, q.mu Q Z = (o.toPair sub z).mu Q Z)
    (gt : max n b < q.total) (low : ∀ x ∈ q.D, q.value x ≤ b) :
    ∃ u : Offer p W U L m E (insert z J) (max b a), n < p.κ u.D u.V := by
  let D := pulled p z.2 o.D q.D
  let V := chosen p z.2 o.V (o.f z.1) q.C
  have size : max n b < p.κ D V := by
    unfold Pair.total at gt
    rw [hm] at gt; exact gt
  obtain ⟨Y,sy,big,heavy⟩ := (p.kappa_large _ _ _).mp size
  have inc : Y ⊆ o.V := fun _ h => (sy h).1
  refine ⟨⟨D,Y,o.f,fun _ h => o.sw h.1,inc.trans o.su,
    fun j x h => ⟨(o.rows j _ (inc h)).1,fun e => (o.rows j _ (inc h)).2 (inc e)⟩,
    fun j _ h => o.share j _ (inc h),
    fun j _ h _ h' => o.ind j _ (inc h) _ (inc h'),?_,?_⟩,?_⟩
  · intro x hx
    apply le_trans _ (o.err x (inc hx))
    exact p.mono (fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)
  · intro j hj v hv
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have val := low (col p j.2 v) hv.2
      unfold Pair.value at val
      rw [hm] at val
      have small : p.small D (chosen p j.2 o.V (o.f j.1) (q.atRow (col p j.2 v))) b :=
        (p.kappa_le _ _ _).mp val
      apply le_max_of_le_left
      refine le_trans (chi_mono _ ?_) small
      rintro x ⟨hx,e⟩
      obtain ⟨_,y,hy,eq⟩ := sy hx
      refine ⟨⟨inc hx,y,⟨hy,?_⟩,eq⟩,(le_max_right _ _).trans_lt (heavy x hx)⟩
      change g.G.Adj (p.pos (v,j.2)) y.val
      rw [eq]; exact e.symm
    refine le_max_of_le_right (le_trans (chi_mono _ ?_) (o.cost j hj v hv.1))
    exact fun _ h => ⟨inc h.1,h.2⟩
  · exact (p.kappa_large _ _ _).mpr ⟨Y,Set.Subset.refl _,(le_max_left _ _).trans_lt big,
      fun x hx => (le_max_left _ _).trans_lt (heavy x hx)⟩


open Input

variable {s}
variable (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)

include norm lemma6 in
theorem supply {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S, x.U ⊆ (s.p x.i).X)
    (un : Unavoidable size S (out L E J) a) (z : Fin m × Fin r) :
    ∃ b, ∀ n, ∃ x ∈ S, n < out L E (insert z J) x b := by
  let X := fun x : S => host (s.p x.val.i) z.2
  let G := fun x : S => (s.g x.val.i).sub (X x)
  have mem (x : S) : F (G x) := norm.hereditary _ (s.member x.val.i) _
  let v := fun x : S => world (s.reg x.val.i) (ok x.val x.property) x.val.W L E J a z
  have large : ∀ n, ∃ x : S, ∃ q, (v x).ok q ∧ n < q.total := by
    intro n
    obtain ⟨l,hl⟩ := un n
    obtain ⟨x,hx,gt⟩ := hs.1 l
    obtain ⟨o,ho⟩ := exceeds.mp (hl x hx gt)
    exact ⟨⟨x,hx⟩,o.toPair (ok x hx) z,⟨o,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,
      ho.trans_le (o.mass _ _)⟩
  have ex : ∃ R : Shadow.RecordSystem T σ, ((∀ i, (R.g i).G.cliqueNum ≤ k) ∧
      (Shadow.Conclusion R → ∃ b, ∀ n, ∃ x ∈ S, n < out L E (insert z J) x b)) := by
    refine ⟨⟨S,G,fun x => norm.free _ (mem x),v,large,?_⟩,
      (fun x => norm.clique _ (mem x)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un l
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨o,hc,hd,hm⟩ big B hb
      let p := s.p x.val.i
      let D := pulled p z.2 o.D q.D
      let V := chosen p z.2 o.V (o.f z.1) q.C
      let Y := {y | y ∈ V ∧ Far (s.g x.val.i).G (Subtype.val '' B) y}
      have sy : Y ⊆ x.val.U := fun _ hy => o.su hy.1.1
      have sd : D ⊆ x.val.W := fun _ h => o.sw h.1
      have ylarge : n < p.κ D Y := by
        let H := {y | ¬ Far (s.g x.val.i).G (Subtype.val '' B) y}
        have inc : V ⊆ Y ∪ H := fun y hy =>
          (em (Far _ (Subtype.val '' B) y)).imp_left (fun h => ⟨hy,h⟩)
        have cost : p.κ D H ≤ t*(β 1+1) := by
          refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ (Set.sep_subset _ _))) ?_
          exact (Layer.costFar norm (s.member x.val.i) _).trans
            (Nat.mul_le_mul_right _ ((Set.ncard_image_le (s := B) (f := Subtype.val)).trans hb))
        have bound : q.total ≤ p.κ D Y + t*(β 1+1) := by
          unfold Pair.total
          rw [hm]
          exact (p.kappa_mono (Set.Subset.refl D) inc).trans
            ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le_rfl cost))
        exact Nat.lt_of_add_lt_add_right (big.trans_le bound)
      let y : Input s := ⟨x.val.i,D,Y⟩
      have hy := hs.2 x.property (show y ≤ x.val from Input.Smaller.sub sd sy)
      obtain ⟨u,hu⟩ := exceeds.mp (hn y hy ylarge)
      let u' := u.extend sd sy
      refine ⟨u'.toPair (ok _ x.property) z,
        ⟨u',Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,
        hu.trans_le (u'.mass _ _),?_,?_,?_⟩
      · rintro _ ⟨b,hb,rfl⟩
        exact (u.sw hb).2
      · rintro _ ⟨b,rfl⟩
        have hy' := (u.rows z.1 b.val b.property).1
        constructor
        · intro h
          obtain ⟨w,eq⟩ := hc h
          have same : o.f z.1 w.val = u.f z.1 b.val := congrArg Subtype.val eq
          exact (o.rows _ _ w.property).2 (same.symm ▸ hy'.1.1)
        · exact fun t ht e => hy'.2 _ ⟨t,ht,rfl⟩ (e.imp (congrArg Subtype.val) id)
      · intro Z hz
        rw [hm]
        refine p.kappa_mono (fun b h => ⟨(u.sw h.1).1,h.2⟩) ?_
        exact fun _ h => (u.su h.1).1
    · rintro ⟨b,low⟩
      refine ⟨max b a,?_⟩
      intro n
      obtain ⟨x,q,⟨o,_,_,hm⟩,gt,hq⟩ := low (max n b)
      exact ⟨x.val,x.property,exceeds.mpr (improve q o hm gt hq)⟩
  obtain ⟨R,hr,final⟩ := ex
  exact final (lemma6 _ R hr)

include norm lemma6 in
theorem impose (J : Finset (Fin m × Fin r)) {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S, x.U ⊆ (s.p x.i).X)
    (un : Unavoidable size S (out L E (∅ : Finset (Fin m × Fin r))) 0) :
    ∃ R ⊆ S, LargeClosed size R ∧ ∃ b, Unavoidable size R (out L E J) b := by
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L E (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D, n < out' x w := by
      have sub' : Subtype.val '' D ⊆ R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L E J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply norm lemma6 (lift D hd) (fun x hx => ok x (sub (sub' hx))) hu i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out'
      (fun {x y} h => out_mono L E (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx

theorem impossible (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S, x.U ⊆ (s.p x.i).X)
    (ls : ∀ x ∈ S, TwoLists (s.p x.i) x.W x.U (lost (s.p x.i) L) t)
    (bd : BoundedSlots s L t)
    (un : Unavoidable size S (out L E (∅ : Finset (Fin m × Fin r))) 0) : False := by
  obtain ⟨R,sub,hr,b,hb⟩ := impose norm lemma6 Finset.univ hs ok un
  obtain ⟨n,hn⟩ := bd m b E
  obtain ⟨l,hl⟩ := hb n
  obtain ⟨x,hx,gt⟩ := hr.1 l
  obtain ⟨o,ho⟩ := exceeds.mp (hl x hx gt)
  exact ho.not_ge (hn x.i o.D o.V (o.su.trans (ok x (sub hx)))
    (restrictLists (ls x (sub hx)) o.sw o.su) o.f
    (fun j y h => ok x (sub hx) (o.rows j y h).1) o.ind
    (fun j l => o.cost (j,l) (Finset.mem_univ _)) o.err)



theorem rowsPartition {I : Type} [Fintype I] (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (label : g.V → I) (b : ℕ)
    (big : Fintype.card I*b < p.κ W U) :
    ∃ i : I, b < p.κ W {z | z ∈ U ∧ label z = i} := by
  by_contra! low
  let S := fun D : Finset I => {z | z ∈ U ∧ label z ∈ D}
  have bound (D : Finset I) : p.κ W (S D) ≤ D.card*b := by
    induction D using Finset.induction_on with
    | empty =>
      have e : S ∅ = ∅ := by ext; simp [S]
      rw [e]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert i D hi ih =>
      have inc : S (insert i D) ⊆ S D ∪ {z | z ∈ U ∧ label z = i} := by
        rintro z ⟨hz,hl⟩
        rcases Finset.mem_insert.mp hl with e|mem
        · exact Or.inr ⟨hz,e⟩
        · exact Or.inl ⟨hz,mem⟩
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (p.kappa_mono (Set.Subset.refl _) inc).trans
        ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add ih (low i)))
  have e : S Finset.univ = U := by ext; simp [S]
  have h := bound Finset.univ
  rw [e,Finset.card_univ] at h
  exact big.not_ge h

theorem enumerate (V : Set g.V) (R : g.V → Set g.V)
    (bounds : ∀ x ∈ V, (R x).Nonempty ∧ (R x).ncard ≤ m) :
    ∃ f : Fin m → g.V → g.V, ∀ x ∈ V, (∀ j, f j x ∈ R x) ∧
      ∀ y ∈ R x, ∃ j, f j x = y := by
  have one (x : g.V) : ∃ f : Fin m → g.V, x ∈ V →
      (∀ j, f j ∈ R x) ∧ ∀ y ∈ R x, ∃ j, f j = y := by
    by_cases hx : x ∈ V
    · let := Fintype.ofFinite (R x)
      let : Nonempty (R x) := (bounds x hx).1.to_subtype
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (R x) ≤ Fintype.card (Fin m) by simpa using (bounds x hx).2)
      refine ⟨fun j => (Function.invFun e j).val,fun _ => ⟨fun j => (Function.invFun e j).property,?_⟩⟩
      intro y hy
      exact ⟨e ⟨y,hy⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨y,hy⟩)⟩
    exact ⟨fun _ => x,fun h => (hx h).elim⟩
  choose f hf using one
  exact ⟨fun j x => f x j,hf⟩

def Output (p : Blocks g r) (W : Set p.B) (U : Set g.V) (L : Finset (Fin r))
    (m c E n : ℕ) : Prop :=
  ∃ D ⊆ W, ∃ V ⊆ U, ∃ A : g.V → Set g.V,
    (∀ x ∈ V, A x ⊆ U ∧ (A x).ncard ≤ m) ∧
    χ g.G {y | ∃ x ∈ V, y ∈ A x} ≤ c ∧
    (∀ x ∈ V, p.ρ {b | b ∈ D ∩ good p L x ∧ ∀ y ∈ A x, b ∉ p.support y} ≤ E) ∧
    n < p.κ D V

theorem prep {l n : ℕ}
    (empty : ∀ D ⊆ W, ∀ V ⊆ U, (∀ x ∈ V, p.ρ (D ∩ good p L x) ≤ E) → p.κ D V ≤ l)
    (large : Output p W U L m c E (Fintype.card (Fin m → Fin (c+1))*n+(c+l))) :
    ∃ o : Offer p W U L m E ∅ 0, n < p.κ o.D o.V := by
  obtain ⟨D,sd,V,sv,A,card,color,err,big⟩ := large
  let H := {y | ∃ x ∈ V, y ∈ A x}
  let R := fun x => {y | y ∈ A x ∧ ∃ b ∈ p.support x, b ∈ p.support y}
  let N := {x | x ∈ V ∧ ¬ (R x).Nonempty}
  have small : p.κ D N ≤ l := by
    apply empty D sd N (fun _ h => sv h.1)
    intro x hx
    refine le_trans (p.mono ?_) (err x hx.1)
    intro b hb
    refine ⟨hb,?_⟩
    intro y hy by'
    obtain ⟨i,_,hi⟩ := hb.2
    exact hx.2 ⟨y,hy,b,⟨i,hi⟩,by'⟩
  let Y := {x | x ∈ V ∧ x ∉ H ∧ (R x).Nonempty}
  have inc : V ⊆ Y ∪ (H ∪ N) := by
    intro x hx
    by_cases h : x ∈ H
    · exact Or.inr (Or.inl h)
    by_cases a : (R x).Nonempty
    · exact Or.inl ⟨hx,h,a⟩
    exact Or.inr (Or.inr ⟨hx,a⟩)
  have cost : p.κ D (H ∪ N) ≤ c+l :=
    (p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add
      ((p.kappa_rows _ _).trans ((chi_mono _ (Set.sep_subset _ _)).trans color)) small)
  have gt := Nat.lt_of_add_lt_add_right (big.trans_le
    ((p.kappa_mono (Set.Subset.refl _) inc).trans ((p.kappa_subadd_rows _ _ _).trans
      (Nat.add_le_add le_rfl cost))))
  obtain ⟨f,hf⟩ := enumerate (g:=g) Y R (m:=m) (fun x hx =>
    ⟨hx.2.2,(Set.ncard_le_ncard (Set.sep_subset _ _)).trans (card x hx.1).2⟩)
  obtain ⟨clr,bound,proper⟩ := (chi_le _ _ _).mp color
  let label := fun x j => (⟨min (clr (f j x)) c, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (c+1))
  obtain ⟨pat,hpat⟩ := rowsPartition p D Y label n gt
  let Z := {x | x ∈ Y ∧ label x = pat}
  have inH (j) (x) (hx : x ∈ Z) : f j x ∈ H := ⟨x,hx.1.1,((hf x hx.1).1 j).1⟩
  have eq (j) (x) (hx : x ∈ Z) : clr (f j x) = (pat j).val := by
    rw [← hx.2]; exact (min_eq_left (bound _ (inH j x hx)).le).symm
  refine ⟨⟨D,Z,f,sd,fun _ h => sv h.1.1,
    fun j x h => ⟨(card x h.1.1).1 ((hf x h.1).1 j).1,fun e => e.1.2.1 (inH j x h)⟩,
    fun j x h => ((hf x h.1).1 j).2,
    fun j x hx y hy e => proper _ (inH j x hx) _ (inH j y hy) e
      ((eq j x hx).trans (eq j y hy).symm),?_,by simp⟩,hpat⟩
  intro x hx
  refine le_trans (p.mono ?_) (err x hx.1.1)
  intro b hb
  refine ⟨hb.1,?_⟩
  intro y hy mem
  obtain ⟨i,_,hi⟩ := hb.1.2
  obtain ⟨j,e⟩ := (hf _ hx.1).2 y ⟨hy,b,⟨i,hi⟩,mem⟩
  exact hb.2 j (e.symm ▸ mem)


end Rep

open Rep Rep.Input

theorem lemma10 (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.RecordSystem T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    {L : Finset (Fin r)} {t : ℕ} (bd : BoundedSlots s L t) : Lemma10 s L t := by
  intro m c E P closed large
  let S := {x : Input s | P x.i x.W x.U ∧ x.U ⊆ (s.p x.i).X ∧
    TwoLists (s.p x.i) x.W x.U (lost (s.p x.i) L) t}
  have hs : LargeClosed size S := by
    constructor
    · intro n
      obtain ⟨i,W,U,hp,sub,ls,gt⟩ := large n
      exact ⟨⟨i,W,U⟩,⟨hp,sub,ls⟩,gt⟩
    · intro x y hx hy
      cases hy with
      | sub dw vu =>
        exact ⟨closed _ _ _ hx.1 _ dw _ vu,vu.trans hx.2.1,restrictLists hx.2.2 dw vu⟩
  have bound : ∃ b, ∀ n, ∃ x ∈ S, n < size x ∧
      ¬ Output (s.p x.i) x.W x.U L m c E b := by
    by_contra! bad
    apply impossible (m:=m) (E:=E) norm lemma6 hs (fun _ h => h.2.1) (fun _ h => h.2.2) bd
    intro n
    obtain ⟨l,hl⟩ := bd 0 0 E
    obtain ⟨j,hj⟩ := bad (Fintype.card (Fin m → Fin (c+1))*n+(c+l))
    refine ⟨j,?_⟩
    intro x hx big
    apply exceeds.mpr
    apply prep (l:=l) (c:=c) _ (hj x hx big)
    intro D sd V sv small
    let f : Fin 0 → (s.g x.i).V → (s.g x.i).V := Fin.elim0
    refine hl x.i D V (sv.trans hx.2.1) (restrictLists hx.2.2 sd sv) f
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro y hy
    exact ((s.p x.i).mono (Set.sep_subset _ _)).trans (small y hy)
  obtain ⟨b,hb⟩ := bound
  refine ⟨b,?_⟩
  intro n
  obtain ⟨x,hx,big,no⟩ := hb n
  refine ⟨x.i,x.W,x.U,hx.1,hx.2.1,hx.2.2,big,?_⟩
  intro W' sw U' su D sd V sv A valid color err
  exact le_of_not_gt (fun gt => no ⟨D,sd.trans sw,V,sv.trans su,A,
    fun y hy => ⟨(valid y hy).1.trans su,(valid y hy).2⟩,color,err,gt⟩)

end
end Positions
end GS
