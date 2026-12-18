import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Marking

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Mark
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {W : Type} {T : SimpleGraph W} {p : BipHost} {d : Bool} {s t b h H : ℕ}

def nb (p : BipHost) (X : Set p.V) := {y | ∃ x ∈ X, p.g.G.Adj x y}

structure Cover (p : BipHost) (d : Bool) (b : ℕ) where
  C : Set p.V
  D : Set p.V
  sc : ∀ x ∈ C, p.side x = d
  sd : ∀ x ∈ D, p.side x ≠ d
  ν : Set p.V → ℕ
  zero : ν ∅ = 0
  mono : Monotone ν
  sub : ∀ X Y, ν (X ∪ Y) ≤ ν X + ν Y
  cov : D ⊆ nb p C
  shadow : ∀ x ∈ D, ν (D ∩ nb p (C ∩ p.g.G.neighborSet x)) ≤ b

structure Thin (c : Cover p d b) (t : ℕ) where
  U : Set p.V
  V : Set p.V
  uc : U ⊆ c.C
  vd : V ⊆ c.D
  cov : V ⊆ nb p U
  A : Type
  K : p.V → Finset A
  I : p.V → Finset A
  widthK : ∀ x, (K x).card ≤ t
  widthI : ∀ y, (I y).card ≤ t
  cross : ∀ x ∈ U, ∀ y ∈ V, p.g.G.Adj x y → ¬ Disjoint (K x) (I y)
  trK : ∀ a, c.ν (V ∩ nb p {x | x ∈ U ∧ a ∈ K x}) ≤ t
  trI : ∀ a, c.ν {y | y ∈ V ∧ a ∈ I y} ≤ t

abbrev Family := ∀ (p : BipHost), Set p.V → Set p.V → Prop

def Fair (T : SimpleGraph W) (d : Bool) (R : Family) : Prop :=
  ∀ b (g : ℕ → BipHost) (c : ∀ i, Cover (g i) d b),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (c i).D (c i).C) →
    (∀ i, i < (c i).ν (c i).D) →
    ∃ t, ∀ m, ∃ i, ∃ u : Thin (c i) t, m < (c i).ν u.V

def Her (R : Family) := ∀ {p X Y X' Y'}, R p X Y → X' ⊆ X → Y' ⊆ Y → R p X' Y'

def Goal (T : SimpleGraph W) (d : Bool) (R : Family) :=
  ∀ s (g : ℕ → BipHost) (j : ∀ i, Stage (g i)) (q : ∀ i, Pair (g i).g.G),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (q i).C (q i).D) →
    (∀ i, MarkInput (j i) d (q i) s) → (∀ i, i < (q i).total) →
    ∃ t, ∀ m, ∃ i, ∃ h : MarkOutput (j i) (q i) t, m < (q i).mu h.W h.U

structure Job (p : BipHost) (d : Bool) (s : ℕ) where
  j : Stage p
  q : Pair p.g.G
  l : MarkInput j d q s
  ne : ∀ x ∈ q.C, (l.D x).Nonempty

variable (w : Job p d s)

def mask : SimpleGraph p.V where
  Adj x y := p.g.G.Adj x y ∧ x ∈ w.q.C ∪ w.q.D ∧ y ∈ w.q.C ∪ w.q.D
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem masked [Finite W] (ht : T.IsTree) (free : ¬ T ⊴ p.g.G) : ¬ T ⊴ mask w := by
  rintro ⟨f⟩
  apply free
  refine ⟨⟨f.toEmbedding,?_⟩⟩
  intro x y
  change p.g.G.Adj (f x) (f y) ↔ T.Adj x y
  by_cases eq : x = y
  · simp [eq]
  have inside (a b : W) (ne : a ≠ b) : f a ∈ w.q.C ∪ w.q.D := by
    obtain ⟨u⟩ := ht.connected a b
    cases u with
    | nil => exact (ne rfl).elim
    | cons e _ => exact (f.map_rel_iff.mpr e).2.1
  exact ⟨fun e => f.map_rel_iff.mp ⟨e,inside x y eq,inside y x (Ne.symm eq)⟩,
    fun e => (f.map_rel_iff.mpr e).1⟩

def maskedHost : BipHost :=
  {p with g := ⟨p.g.V,p.g.fin,mask w⟩,split := fun h => p.split h.1}

structure Zone (H : ℕ) (u : Pair (mask w)) where
  M : Set p.V
  Y : Set p.V
  mc : M ⊆ w.q.C
  yd : Y ⊆ w.q.D
  split : u.C ⊆ w.q.D \ Y
  dc : u.D ⊆ w.q.C \ M
  away : ∀ y ∈ Y, y ∉ w.j.reach M
  sat : ∀ y ∈ u.C, ∃ B, Packed w.j w.l.D M y B ∧ H ≤ B.card
  val : ∀ A B, u.mu A B = w.q.mu (B ∩ nb p A) Y

def zonePair (U V Y : Set p.V) (uc : U ⊆ w.q.D) (vc : V ⊆ w.q.C) : Pair (mask w) where
  C := U
  D := V
  mu A B := w.q.mu (B ∩ nb p A) Y
  empty := by intro; simp [nb,w.q.empty]
  empty' := by intro; simp [w.q.empty]
  mono := by
    intro A A' B B' hA hB
    apply w.q.mono _ (Set.Subset.refl _)
    rintro y ⟨hy,x,hx,e⟩
    exact ⟨hB hy,x,hA hx,e⟩
  sub := by
    intro A B C
    rw [Set.union_inter_distrib_right]
    exact w.q.sub' _ _ _
  sub' := by
    intro A B C
    rw [show nb p (A ∪ B) = nb p A ∪ nb p B by ext; simp [nb,or_and_right,exists_or],
      Set.inter_union_distrib_left]
    exact w.q.sub' _ _ _
  sep := w.q.sep.symm.mono uc vc
  indep := (mask w).isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e.1 ((w.l.Dside x (uc hx)).trans (w.l.Dside y (uc hy)).symm)

theorem maskCost (X : Set p.V) (xc : X ⊆ w.q.C) (F : Set p.V) :
    w.q.mu {x | x ∈ X ∧ ¬ Far (mask w) F x} w.q.D ≤ F.ncard * (s+s) := by
  have hf := Set.toFinite F
  induction F,hf using Set.Finite.induction_on with
  | empty => simp [Far,w.q.empty]
  | @insert v F hv _ ih =>
    let Z := X ∩ (mask w).neighborSet v
    have small : w.q.mu Z w.q.D ≤ s := by
      by_cases hd : v ∈ w.q.D
      · refine (w.q.mono ?_ (Set.Subset.refl _)).trans (w.l.Cbound v hd)
        exact fun _ h => ⟨xc h.1,h.2.1⟩
      have e : Z = ∅ := by
        ext x
        refine iff_of_false (fun h => ?_) (by simp)
        exact p.split h.2.1 (boolMatch (w.l.Cside v (h.2.2.1.resolve_right hd)).symm
          (w.l.Cside x (xc h.1)).symm)
      rw [e,w.q.empty]; omega
    have pt : w.q.mu (X ∩ {v}) w.q.D ≤ s := by
      by_cases h : v ∈ X
      · exact (w.q.mono Set.inter_subset_right (Set.Subset.refl _)).trans (w.l.Cpoint v (xc h))
      simp [show X ∩ {v} = ∅ by ext; simp; grind,w.q.empty]
    let A := {x | x ∈ X ∧ ¬ Far (mask w) F x}
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    refine (w.q.mono ?_ (Set.Subset.refl _)).trans ((w.q.sub' A (X ∩ {v} ∪ Z) _).trans
      (Nat.add_le_add ih ((w.q.sub' _ _ _).trans (Nat.add_le_add pt small))))
    rintro x ⟨hx,hn⟩
    by_contra hc
    apply hn
    rintro y (rfl|hy)
    · rintro (rfl|e)
      · exact hc (.inr (.inl ⟨hx,rfl⟩))
      · exact hc (.inr (.inr ⟨hx,e⟩))
    · exact fun e => hc (.inl ⟨hx,fun f => f _ hy e⟩)

def zoneWorld (H : ℕ) : World (mask w) (s+s) where
  ok u := Nonempty (Zone w H u)
  trim := by
    rintro u ⟨z⟩ A B hA hB
    exact ⟨⟨z.M,z.Y,z.mc,z.yd,hA.trans z.split,hB.trans z.dc,z.away,
      fun x hx => z.sat x (hA hx),z.val⟩⟩
  point := by
    rintro u ⟨z⟩ x hx
    rw [z.val]
    refine (w.q.mono ?_ z.yd).trans ((w.l.Cbound x (z.split hx).1).trans (by omega))
    rintro y ⟨hy,a,(rfl : a = x),e⟩
    exact ⟨(z.dc hy).1,e⟩
  cost := by
    rintro u ⟨z⟩ F
    rw [z.val]
    exact (w.q.mono (by exact fun _ h => h.1) z.yd).trans (maskCost w u.D (fun _ h => (z.dc h).1) F)

theorem rowCost (X : Set p.V) (xd : X ⊆ w.q.D) (F : Set p.V) :
    w.q.mu w.q.C {x | x ∈ X ∧ ¬ Far (mask w) F x} ≤ F.ncard * (s+s) := by
  have hf := Set.toFinite F
  induction F,hf using Set.Finite.induction_on with
  | empty => simp [Far,w.q.empty']
  | @insert v F hv _ ih =>
    let Z := X ∩ (mask w).neighborSet v
    have small : w.q.mu w.q.C Z ≤ s := by
      by_cases hc : v ∈ w.q.C
      · refine (w.q.mono (Set.Subset.refl _) ?_).trans (w.l.Dbound v hc)
        exact fun _ h => ⟨xd h.1,h.2.1⟩
      have e : Z = ∅ := by
        ext x
        refine iff_of_false (fun h => ?_) (by simp)
        exact p.split h.2.1 ((w.l.Dside v (h.2.2.1.resolve_left hc)).trans
          (w.l.Dside x (xd h.1)).symm)
      rw [e,w.q.empty']; omega
    have pt : w.q.mu w.q.C (X ∩ {v}) ≤ s := by
      by_cases h : v ∈ X
      · exact (w.q.mono (Set.Subset.refl _) Set.inter_subset_right).trans (w.l.Dpoint v (xd h))
      simp [show X ∩ {v} = ∅ by ext; simp; grind,w.q.empty']
    let A := {x | x ∈ X ∧ ¬ Far (mask w) F x}
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    refine (w.q.mono (Set.Subset.refl _) ?_).trans ((w.q.sub _ A (X ∩ {v} ∪ Z)).trans
      (Nat.add_le_add ih ((w.q.sub _ _ _).trans (Nat.add_le_add pt small))))
    rintro x ⟨hx,hn⟩
    by_contra hc
    apply hn
    rintro y (rfl|hy)
    · rintro (rfl|e)
      · exact hc (.inr (.inl ⟨hx,rfl⟩))
      · exact hc (.inr (.inr ⟨hx,e⟩))
    · exact fun e => hc (.inl ⟨hx,fun f => f _ hy e⟩)

def Failed (m n : ℕ) :=
  ∀ h : MarkOutput w.j w.q m, w.q.mu h.W h.U ≤ n

theorem extractZone {m n : ℕ} (pos : 0 < H) (fail : Failed w (m+H+s) n)
    (X Y : Set p.V) (xc : X ⊆ w.q.C) (yd : Y ⊆ w.q.D) (large : n < w.q.mu X Y) :
    ∃ u : Pair (mask w), ∃ z : Zone w H u,
      m < u.total ∧ u.C ⊆ Y ∧ u.D ⊆ X ∧ z.Y ⊆ Y := by
  have bad : ¬ (∀ M ⊆ X, ∀ S ⊆ Y, S ⊆ w.j.reach M →
      (∀ y ∈ S, ∃ B, Packed w.j w.l.D M y B ∧ H ≤ B.card) →
      (∀ x ∈ X \ M, ∃ y ∈ S, p.g.G.Adj x y) →
      w.q.mu (X \ M) (Y \ w.j.reach M) ≤ m+H+s) := by
    intro good
    refine large.not_ge (fail ⟨X,Y,xc,yd,w.l.A,w.l.D,w.l.L,
      fun x => (w.l.widthD x).trans (by omega),fun x => (w.l.widthL x).trans (by omega),
      fun x hx => w.ne x (xc hx),?_,?_,fun x hx y hy => w.l.hit x (xc hx) y (yd hy),
      H,pos,by omega,good⟩)
    · intro a
      refine (w.q.mono ?_ yd).trans ((w.l.traceD a).trans (by omega))
      exact fun _ h => ⟨xc h.1,h.2⟩
    · intro a
      refine (w.q.mono xc ?_).trans ((w.l.traceL a).trans (by omega))
      exact fun _ h => ⟨yd h.1,h.2⟩
  push Not at bad
  obtain ⟨M,mx,S,sy,reach,sat,cov,gt⟩ := bad
  let V := X \ M
  let A := Y \ w.j.reach M
  have vc : V ⊆ w.q.C := fun _ h => xc h.1
  have ad : A ⊆ w.q.D := fun _ h => yd h.1
  refine ⟨zonePair w S V A (sy.trans yd) vc,
    ⟨M,A,mx.trans xc,ad,fun _ h => ⟨yd (sy h),fun a => a.2 (reach h)⟩,
      fun _ h => ⟨xc h.1,h.2⟩,fun _ h => h.2,sat,fun _ _ => rfl⟩,?_,sy,
      fun _ h => h.1,fun _ h => h.1⟩
  change m < w.q.mu (V ∩ nb p S) A
  have h : V ⊆ nb p S := by
    intro x hx
    obtain ⟨y,hy,e⟩ := cov x hx
    exact ⟨y,hy,e.symm⟩
  rw [Set.inter_eq_left.mpr h]
  exact (Nat.le_add_right m _).trans_lt ((Nat.le_add_right _ s).trans_lt gt)

variable {g : ℕ → BipHost} (f : ∀ i, Job (g i) d s)
def Fails := ∀ t, ∃ n, ∀ i, Failed (f i) t n

def zones (free : ∀ i, ¬ T ⊴ (g i).g.G) [Finite W] (ht : T.IsTree)
    (big : ∀ i, i < (f i).q.total) (fail : Fails f) (pos : 0 < H) :
    RecordSystem T (s+s) where
  I := ℕ
  g i := (maskedHost (f i)).g
  free i := masked _ ht (free i)
  w i := zoneWorld (f i) H
  large := by
    intro m
    obtain ⟨n,hn⟩ := fail (m+H+s)
    obtain ⟨u,z,gt,_⟩ := extractZone (f n) pos (hn n) _ _
      (Set.Subset.refl _) (Set.Subset.refl _) (big n)
    exact ⟨n,u,⟨z⟩,gt⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := fail (m+H+s)
    refine ⟨n+b*(s+s),?_⟩
    rintro i u ⟨z⟩ gt F hf
    let X := u.D ∩ nb (g i) u.C
    let A := {y | y ∈ z.Y ∧ Far (mask (f i)) F y}
    let B := {y | y ∈ z.Y ∧ ¬ Far (mask (f i)) F y}
    have xc : X ⊆ (f i).q.C := fun _ h => (z.dc h.1).1
    have le : u.total ≤ (f i).q.mu X A + b*(s+s) := by
      erw [Pair.total,z.val]
      have cov : z.Y ⊆ A ∪ B := fun y hy => (em _).imp (And.intro hy) (And.intro hy)
      exact ((f i).q.mono (Set.Subset.refl _) cov).trans (((f i).q.sub _ _ _).trans
        (Nat.add_le_add le_rfl (((f i).q.mono xc (Set.Subset.refl _)).trans
          ((rowCost _ _ z.yd F).trans (Nat.mul_le_mul_right _ hf)))))
    obtain ⟨v,l,hv,va,vx,la⟩ := extractZone (f i) pos (hn i) X A xc (fun _ h => z.yd h.1)
      (by omega)
    refine ⟨v,⟨l⟩,hv,fun _ h => (vx h).1,
      fun _ h => ⟨fun h' => (z.split h').2 (va h).1,(va h).2⟩,?_⟩
    intro Z hz
    erw [l.val,z.val]
    exact (f i).q.mono (fun _ h => ⟨h.1,(vx (hz h.1)).2⟩) (fun _ h => (la h).1)

variable {w} {u : Pair (mask w)} (z : Zone w H u)

def cover (low : ∀ x ∈ u.D, u.value x ≤ b) : Cover p d b where
  C := u.C
  D := u.D ∩ nb p u.C
  sc x hx := w.l.Dside x (z.split hx).1
  sd x hx := w.l.Cside x (z.dc hx.1).1
  ν X := w.q.mu X z.Y
  zero := w.q.empty _
  mono _ _ h := w.q.mono h (Set.Subset.refl _)
  sub X Y := w.q.sub' X Y z.Y
  cov _ h := h.2
  shadow x hx := by
    have le := low x hx.1
    rw [Pair.value,z.val] at le
    refine (w.q.mono ?_ (Set.Subset.refl _)).trans le
    rintro y ⟨hy,a,⟨ha,e⟩,e'⟩
    exact ⟨hy.1,a,⟨ha,e,Or.inl (z.dc hx.1).1,Or.inr (z.split ha).1⟩,e'⟩

structure Reverse (w : Job p d s) (v : Job p d t) (H : ℕ) : Prop where
  src : v.q.C ⊆ w.q.C
  tgt : v.q.D ⊆ w.q.D
  fail : ∀ m n, Failed w m n → Failed v m n
  old : ∀ x y, Disjoint (v.l.D x) (v.l.D y) → Disjoint (w.l.D x) (w.l.D y)
  lift : ∀ x ∈ v.q.C, ∃ a ∈ w.q.D, a ∉ v.q.D ∧ p.g.G.Adj a x ∧
    (∀ y ∈ v.q.C, Disjoint (v.l.D x) (v.l.D y) → ¬ p.g.G.Adj a y) ∧
    ∃ M ⊆ w.q.C, ∃ B, Packed w.j w.l.D M a B ∧ H ≤ B.card ∧
      ∀ y ∈ v.q.D, y ∉ w.j.reach M

theorem advance {low : ∀ x ∈ u.D, u.value x ≤ b} (a : Thin (cover z low) t) :
    ∃ v : Job p d (s+(t+t)), Reverse w v H ∧ v.q.total = (cover z low).ν a.V := by
  have get : ∀ x, x ∈ a.V → ∃ y ∈ a.U, p.g.G.Adj y x := fun _ h => a.cov h
  let r := fun x => if hx : x ∈ a.V then (get x hx).choose else x
  have hr (x) (hx : x ∈ a.V) : r x ∈ a.U ∧ p.g.G.Adj (r x) x := by
    simp only [r,dite_eq_left hx]
    exact (get x hx).choose_spec
  let L := fun x => a.I x ∪ a.K (r x)
  let D := fun x => ((w.l.D x).map (Function.Embedding.inl (β := a.A))) ∪
    ((L x).map Function.Embedding.inr)
  let E := fun x => (w.l.L x).map (Function.Embedding.inl (β := a.A))
  have xc : a.V ⊆ w.q.C := fun _ h => (z.dc (a.vd h).1).1
  let q := w.q.trim a.V z.Y xc z.yd
  let l : MarkInput w.j d q (s+(t+t)) := by
    refine ⟨fun _ hx => w.l.Cside _ (xc hx),fun _ hy => w.l.Dside _ (z.yd hy),
      ?_,?_,?_,?_,w.l.A ⊕ a.A,D,E,?_,?_,?_,?_,?_⟩
    · intro y hy
      refine (w.q.mono ?_ z.yd).trans ((w.l.Cbound y (z.yd hy)).trans (by omega))
      exact fun _ h => ⟨xc h.1,h.2⟩
    · intro x hx
      refine (w.q.mono xc ?_).trans ((w.l.Dbound x (xc hx)).trans (by omega))
      exact fun _ h => ⟨z.yd h.1,h.2⟩
    · exact fun x hx => (w.q.mono (Set.Subset.refl _) z.yd).trans
        ((w.l.Cpoint x (xc hx)).trans (by omega))
    · exact fun y hy => (w.q.mono xc (Set.Subset.refl _)).trans
        ((w.l.Dpoint y (z.yd hy)).trans (by omega))
    · intro x
      exact (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (w.l.widthD x)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a.widthI x) (a.widthK (r x)))))
    · intro x
      simpa [E] using (w.l.widthL x).trans (Nat.le_add_right s (t+t))
    · rintro (c|c)
      · refine (w.q.mono ?_ z.yd).trans ((w.l.traceD c).trans (by omega))
        exact fun _ h => ⟨xc h.1,by simpa [D,GS.inlValue,GS.inrValue] using h.2⟩
      · refine (w.q.mono ?_ (Set.Subset.refl _)).trans ((w.q.sub' _ _ _).trans
          ((Nat.add_le_add (a.trI c) (a.trK c)).trans (by omega)))
        rintro x ⟨hx,hc⟩
        simp only [D,L] at hc
        have hh : c ∈ L x := by simpa [L] using hc
        exact (Finset.mem_union.mp hh).imp (And.intro hx) (fun h =>
          ⟨hx,r x,⟨(hr x hx).1,h⟩,(hr x hx).2⟩)
    · rintro (c|c)
      · refine (w.q.mono xc ?_).trans ((w.l.traceL c).trans (by omega))
        exact fun _ h => ⟨z.yd h.1,by simpa [E,GS.inlValue] using h.2⟩
      · change w.q.mu a.V {y | y ∈ z.Y ∧ Sum.inr c ∈ E y} ≤ _
        simp [E,w.q.empty']
    · intro x hx y hy e bad
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (w.l.hit x (xc hx) y (z.yd hy) e bad)
      exact Finset.not_disjoint_iff.mpr ⟨.inl c,by simp [D,hc],
        by simp [E,hc']⟩
  have ne : ∀ x ∈ q.C, (l.D x).Nonempty := by
    intro x hx
    obtain ⟨c,hc⟩ := w.ne x (xc hx)
    exact ⟨Sum.inl c,show Sum.inl c ∈ D x by simp [D,hc]⟩
  let v : Job p d (s+(t+t)) := ⟨w.j,q,l,ne⟩
  refine ⟨v,⟨xc,z.yd,?_,?_,?_⟩,rfl⟩
  · intro m n hn out
    exact hn {out with wc := out.wc.trans xc,ud := out.ud.trans z.yd}
  · intro x y dis
    change Disjoint (D x) (D y) at dis
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp dis
      (show Sum.inl c ∈ D x by simp [D,hx])
      (by simp [D,hy])
  · intro x hx
    have hc : r x ∈ u.C := a.uc (hr x hx).1
    obtain ⟨B,hB,le⟩ := z.sat _ hc
    refine ⟨r x,(z.split hc).1,(z.split hc).2,(hr x hx).2,?_,z.M,z.mc,B,hB,le,z.away⟩
    intro y hy dis e
    obtain ⟨c,hl,hr'⟩ := Finset.not_disjoint_iff.mp (a.cross _ (hr x hx).1 y hy e)
    change Disjoint (D x) (D y) at dis
    exact Finset.disjoint_left.mp dis
      (show Sum.inr c ∈ D x by simp [D,L,hl])
      (by simp [D,L,hr'])

variable {R : Family}
theorem round [Finite W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R)
    (free : ∀ i, ¬ T ⊴ (g i).g.G) (rel : ∀ i, R (g i) (f i).q.C (f i).q.D)
    (big : ∀ i, i < (f i).q.total) (fail : Fails f) (pos : 0 < H) :
    ∃ t, ∀ m, ∃ i, ∃ v : Job (g i) d t, Reverse (f i) v H ∧ m < v.q.total := by
  let L := zones f free ht big fail pos
  obtain ⟨b,hb⟩ := lemma6 ht L 2 (fun i => bipClique (maskedHost (f i))) epsilonNet
  have pick (m : ℕ) : ∃ i, ∃ u : Pair (mask (f i)), ∃ _ : Zone (f i) H u,
      m < u.total ∧ ∀ x ∈ u.D, u.value x ≤ b := by
    obtain ⟨i,u,⟨z⟩,hu,low⟩ := hb m
    exact ⟨i,u,z,hu,low⟩
  choose i u z hu low using pick
  let c := fun m => cover (z m) (low m)
  have large m : m < (c m).ν (c m).D := by
    have gt := hu m
    rw [Pair.total,(z m).val] at gt
    exact gt
  obtain ⟨t,thin⟩ := fair b (fun m => g (i m)) c (fun m => free (i m))
    (fun m => her (rel _) (fun _ h => ((z m).dc h.1).1) (fun _ h => ((z m).split h).1)) large
  refine ⟨s+(t+t),?_⟩
  intro m
  obtain ⟨n,a,ha⟩ := thin m
  obtain ⟨v,rev,eq⟩ := advance (z n) a
  exact ⟨i n,v,rev,by rw [eq]; exact ha⟩

structure Start (T : SimpleGraph W) (E O : Set W) : Prop where
  ne : E.Nonempty
  dis : Disjoint E O
  even : ∀ x ∈ E, ∀ y ∈ E, ¬ T.Adj x y
  odd : ∀ x ∈ O, ∀ y ∈ O, ¬ T.Adj x y
  closed : ∀ x ∈ O, ∀ y, T.Adj x y → y ∈ E
  conn : ∀ A : Set W, ∀ x ∈ E ∪ O, x ∈ A →
    (∀ y ∈ E ∪ O, y ∈ A → ∀ z ∈ E ∪ O, T.Adj y z → z ∈ A) → E ∪ O ⊆ A

structure Grow (T : SimpleGraph W) (E O : Set W) (x y : W) (K : Set W) : Prop where
  xe : x ∈ E
  out : y ∉ E ∪ O
  leaf : ∀ u ∈ E, T.Adj y u ↔ u = x
  fresh : ∀ v ∈ K, v ∉ E ∪ O
  att : ∀ v ∈ K, T.Adj y v
  avoid : ∀ v ∈ K, ∀ u ∈ O, ¬ T.Adj u v

variable {E O K : Set W} {x y : W}
theorem grow (ht : T.IsTree) (st : Start T E O) (sub : E ∪ O ≠ Set.univ) :
    ∃ x y K, Grow T E O x y K ∧ Start T (E ∪ K) (insert y O) := by
  have pick : ∃ x ∈ E, ∃ y ∉ E ∪ O, T.Adj x y := by
    by_contra! no
    obtain ⟨a,ha⟩ := st.ne
    have aux {b c : W} (u : T.Walk b c) (hb : b ∈ E ∪ O) : c ∈ E ∪ O := by
      induction u with
      | nil => exact hb
      | cons e _ ih =>
        apply ih
        rcases hb with hb|hb
        · exact by_contra fun hn => no _ hb _ hn e
        exact Or.inl (st.closed _ hb _ e)
    exact sub (Set.eq_univ_of_forall fun b => (ht.connected a b).elim fun u => aux u (.inl ha))
  obtain ⟨x,hx,y,hy,edge⟩ := pick
  obtain ⟨A,ax,ay,cross⟩ := cut ht.isAcyclic edge
  have sa : E ∪ O ⊆ A := st.conn A _ (Or.inl hx) ax (by
    intro u _ hu v hv e
    exact by_contra fun hn => hy (((cross u hu v hn).mp e).2 ▸ hv))
  let K := T.neighborSet y \ {x}
  have ka (v) (hv : v ∈ K) : v ∉ A := by
    intro av
    exact hv.2 ((cross v av y ay).mp hv.1.symm).1
  have miss (u) (hu : u ∈ E ∪ O) (v) (hv : v ∈ K) : ¬ T.Adj u v := by
    intro e
    exact hv.1.ne ((cross _ (sa hu) v (ka v hv)).mp e).2.symm
  have gr : Grow T E O x y K := ⟨hx,hy,fun u hu =>
    ⟨fun e => ((cross u (sa (.inl hu)) y ay).mp e.symm).1,by rintro rfl; exact edge.symm⟩,
    fun v hv h => ka v hv (sa h),fun _ h => h.1,fun _ hv _ hu => miss _ (.inr hu) _ hv⟩
  refine ⟨x,y,K,gr,⟨⟨x,.inl hx⟩,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro v (he|hk) (rfl|ho)
    · exact hy (.inl he)
    · exact Set.disjoint_left.mp st.dis he ho
    · exact hk.1.ne rfl
    · exact gr.fresh _ hk (.inr ho)
  · rintro u (hu|hu) v (hv|hv)
    · exact st.even u hu v hv
    · exact miss u (.inl hu) v hv
    · exact fun e => miss v (.inl hv) u hu e.symm
    · intro e
      have k := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e
      obtain ⟨B,bu,bv,c⟩ := cut ht.isAcyclic e
      by_cases h : y ∈ B
      · exact hu.1.ne ((c y h v bv).mp hv.1).1
      exact hv.1.ne ((c u bu y h).mp hu.1.symm).2
  · rintro u (rfl|hu) v (rfl|hv)
    · exact T.loopless.irrefl _
    · exact fun e => hy (.inl (st.closed _ hv _ e.symm))
    · exact fun e => hy (.inl (st.closed _ hu _ e))
    · exact st.odd u hu v hv
  · rintro u (rfl|hu) v e
    · by_cases h : v = x
      · exact Or.inl (h.symm ▸ hx)
      · exact Or.inr ⟨e,h⟩
    · exact Or.inl (st.closed _ hu _ e)
  · intro B v hv bv step
    have inc : E ∪ O ⊆ (E ∪ K) ∪ insert y O :=
      fun _ h => h.imp Or.inl Or.inr
    have yn : y ∈ (E ∪ K) ∪ insert y O := .inr (.inl rfl)
    have old : ∃ u ∈ E ∪ O, u ∈ B := by
      rcases hv with (he|hk)|(rfl|ho)
      · exact ⟨_,.inl he,bv⟩
      · exact ⟨x,.inl hx,step y yn (step v (.inl (.inr hk)) bv y yn hk.1.symm)
          x (inc (.inl hx)) edge.symm⟩
      · exact ⟨x,.inl hx,step _ yn bv x (inc (.inl hx)) edge.symm⟩
      · exact ⟨_,.inr ho,bv⟩
    obtain ⟨u,hu,hb⟩ := old
    have old' := st.conn B u hu hb (fun _ hi h _ hj => step _ (inc hi) h _ (inc hj))
    have yb := step x (inc (.inl hx)) (old' (.inl hx)) y yn edge
    rintro z ((he|hk)|(rfl|ho))
    · exact old' (.inl he)
    · exact step _ yn yb _ (.inl (.inr hk)) hk.1
    · exact yb
    · exact old' (.inr ho)

structure Placed (w : Job p d s) (T : SimpleGraph W) (E O : Set W) where
  e : W → p.V
  o : W → p.V
  src : ∀ x ∈ E, e x ∈ w.q.C
  tgt : ∀ y ∈ O, o y ∈ w.q.D
  dis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (w.l.D (e x)) (w.l.D (e y))
  inj : Set.InjOn o O
  adj : ∀ x ∈ E, ∀ y ∈ O, p.g.G.Adj (o y) (e x) ↔ T.Adj y x

theorem complete (st : Start T E O) (eq : E ∪ O = Set.univ) (u : Placed w T E O) :
    T ⊴ p.g.G := by
  let j := fun x => if x ∈ E then u.e x else u.o x
  have eo (x) (hx : x ∉ E) : x ∈ O :=
    Or.resolve_left (show x ∈ E ∪ O by simp [eq]) hx
  have ne (x) (hx : x ∈ E) (y) (hy : y ∈ O) : u.e x ≠ u.o y := fun e =>
    w.l.Cside _ (u.src x hx) ((congrArg p.side e).trans (w.l.Dside _ (u.tgt y hy)))
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro x y e
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false] at e
    · by_contra h
      obtain ⟨a,ha⟩ := w.ne _ (u.src x hx)
      exact Finset.disjoint_left.mp (u.dis x hx y hy h) ha (e ▸ ha)
    · exact (ne x hx y (eo y hy) e).elim
    · exact (ne y hy x (eo x hx) e.symm).elim
    · exact u.inj (eo x hx) (eo y hy) e
  · intro x y
    change p.g.G.Adj (j x) (j y) ↔ _
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false]
    · exact iff_of_false (fun e => p.split e (boolMatch (w.l.Cside _ (u.src x hx)).symm
        (w.l.Cside _ (u.src y hy)).symm)) (st.even x hx y hy)
    · rw [p.g.G.adj_comm,T.adj_comm]; exact u.adj x hx y (eo y hy)
    · exact u.adj y hy x (eo x hx)
    · exact iff_of_false (fun e => p.split e ((w.l.Dside _ (u.tgt x (eo x hx))).trans
        (w.l.Dside _ (u.tgt y (eo y hy))).symm)) (st.odd x (eo x hx) y (eo y hy))

def cap (n s : ℕ) := n*s + n*s + n + 1

theorem lift [Fintype W] {v : Job p d t} (gr : Grow T E O x y K)
    (step : Reverse w v (cap (Fintype.card W) s)) (u : Placed v T E O) :
    Nonempty (Placed w T (E ∪ K) (insert y O)) := by
  obtain ⟨a,ha,na,ea,miss,M,mc,B,hB,big,away⟩ := step.lift _ (u.src x gr.xe)
  let D := Finset.univ.biUnion fun i => w.l.D (u.e i)
  let L := Finset.univ.biUnion fun i => w.l.L (u.o i)
  let n := Fintype.card W
  have width : (D ∪ L).card + n ≤ B.card := by
    refine le_trans ?_ big
    unfold cap
    refine le_trans ?_ (Nat.le_succ _)
    refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) _
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ s (fun i _ => w.l.widthD _))
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ s (fun i _ => w.l.widthL _))
  obtain ⟨A,ab,cnt,good⟩ := avoidUsed w.l.D B (D ∪ L) hB.2 n width
  let r := (Fintype.equivOfCardEq (α := W) (β := A) (by simpa [n] using cnt.symm))
  let k := fun i => (r i).val
  have kb i : k i ∈ B := ab (r i).property
  have kd i j : Disjoint (w.l.D (k i)) (w.l.D (u.e j)) :=
    (good _ (r i).property).mono_right ((Finset.subset_biUnion_of_mem
      (fun i => w.l.D (u.e i)) (Finset.mem_univ j)).trans Finset.subset_union_left)
  have ok i j (hj : j ∈ O) : ¬ p.g.G.Adj (u.o j) (k i) := by
    intro e
    have h' := hB.1 _ (kb i)
    have tgt := u.tgt j hj
    have hit := w.l.hit _ (mc h'.1) _ (step.tgt tgt) e.symm
      (fun dis => away _ tgt ⟨k i,h'.1,e.symm,dis⟩)
    exact hit ((good _ (r i).property).mono_right ((Finset.subset_biUnion_of_mem
      (fun i => w.l.L (u.o i)) (Finset.mem_univ j)).trans Finset.subset_union_right))
  let e := fun i => if i ∈ E then u.e i else k i
  let o := fun i => if i = y then a else u.o i
  have ek (i) (hi : i ∈ K) : e i = k i := ite_eq_right fun h => gr.fresh _ hi (.inl h)
  have oo (i) (hi : i ∈ O) : o i = u.o i := ite_eq_right fun (h : i = y) => gr.out (.inr (h ▸ hi))
  refine ⟨⟨e,o,?_,?_,?_,?_,?_⟩⟩
  · rintro i (hi|hi)
    · rw [show e i = u.e i from ite_eq_left hi]; exact step.src (u.src i hi)
    · rw [ek i hi]; exact mc (hB.1 _ (kb i)).1
  · rintro i (rfl|hi)
    · simpa [o] using ha
    · rw [oo _ hi]; exact step.tgt (u.tgt _ hi)
  · rintro i (hi|hi) j (hj|hj) hn
    · simp only [e,hi,hj,ite_true]; exact step.old _ _ (u.dis i hi j hj hn)
    · rw [ek j hj,show e i = u.e i from ite_eq_left hi]; exact (kd j i).symm
    · rw [ek i hi,show e j = u.e j from ite_eq_left hj]; exact kd i j
    · rw [ek i hi,ek j hj]
      exact hB.2 _ (kb i) _ (kb j) (fun h => hn (r.injective (Subtype.ext h)))
  · rintro i (rfl|hi) j (rfl|hj) he
    · rfl
    · rw [oo _ hj,show o _ = a from ite_eq_left rfl] at he
      exact (na (he.symm ▸ u.tgt _ hj)).elim
    · rw [oo _ hi,show o _ = a from ite_eq_left rfl] at he
      exact (na (he ▸ u.tgt _ hi)).elim
    · rw [oo _ hi,oo _ hj] at he; exact u.inj hi hj he
  · rintro i (hi|hi) j (rfl|hj)
    · rw [show e i = u.e i from ite_eq_left hi,show o _ = a from ite_eq_left rfl,gr.leaf i hi]
      exact ⟨fun h => by_contra fun hn => miss _ (u.src i hi) (u.dis x gr.xe i hi (Ne.symm hn)) h,
        by rintro rfl; exact ea⟩
    · rw [show e i = u.e i from ite_eq_left hi,oo _ hj]; exact u.adj i hi _ hj
    · rw [ek i hi,show o _ = a from ite_eq_left rfl]
      exact iff_of_true (hB.1 _ (kb i)).2.1.symm (gr.att _ hi)
    · rw [ek i hi,oo _ hj]; exact iff_of_false (ok i j hj) (gr.avoid i hi j hj)

def Force (T : SimpleGraph W) (d : Bool) (R : Family) (E O : Set W) :=
  ∀ s (g : ℕ → BipHost) (f : ∀ i, Job (g i) d s),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (f i).q.C (f i).q.D) →
    (∀ i, i < (f i).q.total) → Fails f →
    ∃ i, Nonempty (Placed (f i) T E O)

theorem one (T : SimpleGraph W) (d : Bool) (R : Family) (x : W) :
    Force T d R {x} ∅ := by
  intro s g f _ _ big _
  have ne : (f 0).q.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    have h := big 0
    rw [Pair.total,e,(f 0).q.empty] at h
    omega)
  obtain ⟨a,ha⟩ := ne
  exact ⟨0,⟨⟨fun _ => a,fun _ => a,fun _ _ => ha,by simp,by simp,by simp [Set.InjOn],by simp⟩⟩⟩

theorem more [Fintype W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R)
    (gr : Grow T E O x y K) (ih : Force T d R E O) : Force T d R (E ∪ K) (insert y O) := by
  intro s g f free rel big fail
  obtain ⟨t,h⟩ := round f ht her fair free rel big fail
    (show 0 < cap (Fintype.card W) s by unfold cap; omega)
  choose i v rev large using h
  have bad : Fails v := by
    intro t
    obtain ⟨n,hn⟩ := fail t
    exact ⟨n,fun m => (rev m).fail _ _ (hn _)⟩
  obtain ⟨m,⟨u⟩⟩ := ih t (fun m => g (i m)) v (fun _ => free _)
    (fun m => her (rel _) (rev m).src (rev m).tgt) large bad
  exact ⟨i m,lift gr (rev m) u⟩

theorem all [Fintype W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R) :
    ∃ E O, Start T E O ∧ E ∪ O = Set.univ ∧ Force T d R E O := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let S := Finset.univ.filter fun O : Finset W => ∃ E, Start T E O ∧ Force T d R E O
  have st : Start T {x} ∅ :=
    ⟨⟨x,rfl⟩,by simp,by simp,by simp,by simp,by simp⟩
  have ns : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (show ∃ E, Start T E ∅ ∧ Force T d R E ∅ from ⟨_,st,one _ _ _ x⟩)⟩⟩
  obtain ⟨O,hO,mx⟩ := S.exists_max_image Finset.card ns
  obtain ⟨E,st,force⟩ := (Finset.mem_filter.mp hO).2
  refine ⟨E,O,st,?_,force⟩
  by_contra hn
  obtain ⟨x,y,K,gr,st'⟩ := grow ht st hn
  have le := mx (insert y O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Finset.coe_insert]
    exact ⟨_,st',more ht her fair gr force⟩⟩)
  rw [Finset.card_insert_of_notMem (show y ∉ O from fun h => gr.out (.inr h))] at le
  omega

def init {j : Stage p} {q : Pair p.g.G} (a : MarkInput j d q s) : Job p d (s+1) where
  j := j
  q := q
  l := by
    let L := fun x => (a.L x).map (Function.Embedding.inl (β := p.V))
    refine ⟨a.Cside,a.Dside,fun x hx => (a.Cbound x hx).trans (by omega),
      fun x hx => (a.Dbound x hx).trans (by omega),fun x hx => (a.Cpoint x hx).trans (by omega),
      fun x hx => (a.Dpoint x hx).trans (by omega),a.A ⊕ p.V,named a.D,L,namedWidth _ a.widthD,
      fun x => by simpa [L] using (a.widthL x).trans (Nat.le_succ _),?_,?_,?_⟩
    · rintro (c|x)
      · simpa [named,GS.inlValue] using (a.traceD c).trans (Nat.le_succ _)
      · by_cases hx : x ∈ q.C
        · have he : {y | y ∈ q.C ∧ Sum.inr x ∈ named a.D y} = {x} := by
            ext; simp [named]; grind
          rw [he]; exact (a.Cpoint x hx).trans (Nat.le_succ _)
        · have he : {y | y ∈ q.C ∧ Sum.inr x ∈ named a.D y} = ∅ := by
            ext; simp [named]; grind
          rw [he,q.empty]; omega
    · rintro (c|x)
      · simpa [L,GS.inlValue] using (a.traceL c).trans (Nat.le_succ _)
      · simp [L,q.empty']
    · intro x hx y hy e bad
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (a.hit _ hx _ hy e bad)
      exact Finset.not_disjoint_iff.mpr ⟨.inl c,by simp [named,hc],
        by simp [L,hc']⟩
  ne := fun x _ => ⟨Sum.inr x,Finset.mem_insert_self _ _⟩

theorem claim20 [Finite W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R) :
    Goal T d R := by
  let _ := Fintype.ofFinite W
  obtain ⟨E,O,st,eq,force⟩ := all ht her fair
  intro s g j q free rel l big
  by_contra! fail
  obtain ⟨i,⟨u⟩⟩ := force (s+1) g (fun i => init (l i)) free rel big fail
  exact free i (complete st eq u)

 

structure Grove (T : SimpleGraph W) (k : ℕ) (p : BipHost) (C D : Set p.V) where
  F : p.V → Set p.V
  root : ∀ x ∈ C, x ∈ F x
  quiet : ∀ x ∈ C, ∀ y ∈ F x, y ≠ x → Far p.g.G D y
  sep : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → ∀ u ∈ F x, ∀ v ∈ F z, ¬ Near p.g.G u v
  tree : ∀ x ∈ C, ∀ a S, Plan T a S → S.ncard ≤ k →
    ∃ f, CopyOn T p.g.G S f ∧ f a = x ∧ ∀ i ∈ S, f i ∈ F x

def Trees (T : SimpleGraph W) (k : ℕ) : Family := fun p C D => Nonempty (Grove T k p C D)
variable {k m : ℕ} {c : Cover p d b} {U V : Set p.V}

theorem treesHer (T : SimpleGraph W) (k : ℕ) : Her (Trees T k) := by
  rintro p X Y X' Y' ⟨a⟩ hx hy
  exact ⟨⟨a.F,fun _ h => a.root _ (hx h),fun _ h _ hv ne _ hu =>
    a.quiet _ (hx h) _ hv ne _ (hy hu),fun _ h _ g => a.sep _ (hx h) _ (hx g),
    fun _ h => a.tree _ (hx h)⟩⟩

structure Saved (c : Cover p d b) (k : ℕ) (U V : Set p.V) where
  uc : U ⊆ c.C
  vd : V ⊆ c.D
  cov : V ⊆ nb p U
  S : p.V → Set p.V
  many : ∀ x ∈ U, k ≤ (S x).ncard
  sub : ∀ x ∈ U, S x ⊆ c.D \ V
  hit : ∀ x ∈ U, ∀ z ∈ S x, ∀ y ∈ U, p.g.G.Adj y z ↔ y = x

theorem revNear {u v : p.V} (h : Near p.g.G u v) : Near p.g.G v u :=
  h.imp Eq.symm Adj.symm

theorem nextTrees [Finite W] (a : Grove T k p c.D c.C)
    (r : Saved c (k+2) U V) : Trees T (k+1) p U V := by
  let Y := fun x => {v | ∃ z ∈ r.S x, v ∈ a.F z}
  let F := fun x => insert x (Y x)
  have sub (x) (hx : x ∈ U) (z) (hz : z ∈ r.S x) := (r.sub x hx hz).1
  have miss (x) (hx : x ∈ U) (z) (hz : z ∈ r.S x)
      (y) (hy : y ∈ U) (ne : y ≠ x) (v) (hv : v ∈ a.F z) : ¬ Near p.g.G y v := by
    by_cases e : v = z
    · subst v
      rintro (rfl|h)
      · exact c.sd _ (sub _ hx _ hz) (c.sc _ (r.uc hy))
      · exact ne ((r.hit _ hx _ hz _ hy).mp h)
    exact a.quiet _ (sub _ hx _ hz) _ hv e _ (r.uc hy)
  refine ⟨⟨F,fun _ _ => .inl rfl,?_,?_,?_⟩⟩
  · rintro x hx v (rfl|⟨z,hz,hv⟩) ne y hy
    · exact (ne rfl).elim
    exact a.sep y (r.vd hy) z (sub _ hx _ hz) (fun e => (r.sub _ hx hz).2 (e ▸ hy))
      y (a.root y (r.vd hy)) v hv
  · rintro x hx y hy ne u (rfl|⟨z,hz,hu⟩) v (rfl|⟨w,hw,hv⟩)
    · exact fun h => h.elim ne fun e => p.split e
        ((c.sc _ (r.uc hx)).trans (c.sc _ (r.uc hy)).symm)
    · exact miss _ hy _ hw _ hx ne v hv
    · exact fun h => miss _ hx _ hz _ hy ne.symm u hu (revNear h)
    · have zw : z ≠ w := by
        intro e; subst w
        exact ne ((r.hit _ hy _ hw _ hx).mp ((r.hit _ hx _ hz _ hx).mpr rfl))
      exact a.sep _ (sub _ hx _ hz) _ (sub _ hy _ hw) zw _ hu _ hv
  · intro x hx i A plan bound
    have put : ∀ j B, Plan T j B → B.ncard < A.ncard →
        ∀ D : Set p.V, D.ncard ≤ k+1 → (∀ v ∈ D, v ∈ Y x) →
        ∃ f, CopyOn T p.g.G B f ∧ p.g.G.Adj x (f j) ∧
          (∀ i ∈ B, f i ∈ Y x ∧ Far p.g.G D (f i)) ∧
          ∀ i ∈ B, i ≠ j → ¬ Near p.g.G x (f i) := by
      intro j B t small D hd good
      let own := fun v => if hv : v ∈ D then (good v hv).choose else x
      have ho (v) (hv : v ∈ D) : own v ∈ r.S x ∧ v ∈ a.F (own v) := by
        simp only [own,dite_eq_left hv]
        exact (good v hv).choose_spec
      have big := r.many x hx
      have ex : ¬ r.S x ⊆ own '' D := fun h => by
        have := (Set.ncard_le_ncard h).trans Set.ncard_image_le
        omega
      obtain ⟨z,hz,hn⟩ := Set.not_subset.mp ex
      obtain ⟨f,hf,eq,mem⟩ := a.tree z (sub _ hx _ hz) j B t (by omega)
      refine ⟨f,hf,by rw [eq]; exact (r.hit _ hx _ hz _ hx).mpr rfl,?_,?_⟩
      · intro i hi
        refine ⟨⟨z,hz,mem i hi⟩,?_⟩
        intro v hv
        exact a.sep _ (sub _ hx _ (ho v hv).1) z (sub _ hx _ hz)
          (fun e => hn ⟨v,hv,e⟩) v (ho v hv).2 _ (mem i hi)
      · intro i hi ne
        exact a.quiet z (sub _ hx _ hz) _ (mem i hi)
          (fun e => ne (hf.inj hi (root_mem t) (e.trans eq.symm))) _ (r.uc hx)
    obtain ⟨f,hf,he,mem⟩ := assemble plan x (fun v => v ∈ Y x) ∅ (k+1)
      (by simpa using bound) put (by simp)
    refine ⟨f,hf,he,?_⟩
    intro j hj
    by_cases h : j = i
    · exact Or.inl (h ▸ he)
    exact Or.inr (mem j hj h).1

theorem singleton (y : p.V) (hy : y ∈ c.D) : c.ν {y} ≤ b := by
  obtain ⟨x,hx,e⟩ := c.cov hy
  refine (c.mono ?_).trans (c.shadow y hy)
  rintro _ (rfl : _ = y)
  exact ⟨hy,x,⟨hx,e.symm⟩,e⟩

theorem minimal (uc : U ⊆ c.C) (vd : V ⊆ c.D) (cov : V ⊆ nb p U) :
    ∃ X ⊆ U, V ⊆ nb p X ∧ ∃ a : Thin c (b+1), a.U = X ∧ a.V ⊆ V ∧
      ∀ x ∈ X, ∃ z ∈ a.V, ∀ y ∈ X, p.g.G.Adj y z ↔ y = x := by
  let _ := Fintype.ofFinite p.g.V
  let G := Finset.univ.filter fun A : Finset p.V => ↑A ⊆ U ∧ V ⊆ nb p ↑A
  have ng : G.Nonempty := ⟨U.toFinset,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa⟩⟩
  obtain ⟨A,hA,mn⟩ := G.exists_min_image Finset.card ng
  obtain ⟨au,va⟩ := (Finset.mem_filter.mp hA).2
  have ex (x : p.V) (hx : x ∈ A) : ∃ z ∈ V, ∀ y ∈ A, p.g.G.Adj y z ↔ y = x := by
    have hn : ¬ V ⊆ nb p ↑(A.erase x) := by
      intro h
      have le := mn (A.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ h => au (Finset.mem_of_mem_erase h),h⟩)
      rw [Finset.card_erase_of_mem hx] at le
      have := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    obtain ⟨z,hz,nz⟩ := Set.not_subset.mp hn
    have one (y) (hy : y ∈ A) (e : p.g.G.Adj y z) : y = x :=
      by_contra fun ne => nz ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,e⟩
    obtain ⟨y,hy,e⟩ := va hz
    exact ⟨z,hz,fun u hu => ⟨one u hu,fun eq => (show y = u from
      (one y hy e).trans eq.symm) ▸ e⟩⟩
  let z := fun x => if h : x ∈ A then (ex x h).choose else x
  have hz (x) (hx : x ∈ A) : z x ∈ V ∧ ∀ y ∈ A, p.g.G.Adj y (z x) ↔ y = x := by
    simp only [z,dite_eq_left hx]
    exact (ex x hx).choose_spec
  let Z := z '' (A : Set p.V)
  have zv : Z ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact (hz x hx).1
  let own := fun y => if h : y ∈ Z then h.choose else y
  have owner (x) (hx : x ∈ A) : own (z x) = x := by
    have h : z x ∈ Z := ⟨x,hx,rfl⟩
    have h' := h.choose_spec
    simp only [own,dite_eq_left h]
    apply ((hz x hx).2 _ h'.1).mp
    have ee := ((hz _ h'.1).2 _ h'.1).mpr rfl
    rw [h'.2] at ee
    exact ee
  have bound (x : p.V) (B : Set p.V) (sub : B ⊆ Z)
      (unique : ∀ y ∈ B, own y = x) : c.ν B ≤ b+1 := by
    rcases B.eq_empty_or_nonempty with e|⟨y,hy⟩
    · rw [e,c.zero]; omega
    obtain ⟨i,hi,he⟩ := sub hy
    have e : B ⊆ {y} := by
      intro u hu
      obtain ⟨j,hj,hj'⟩ := sub hu
      have ij : i = j := by
        rw [← owner i hi,he,← owner j hj,hj',unique _ hy,unique _ hu]
      exact hj'.symm.trans ((congrArg z ij.symm).trans he)
    exact (c.mono e).trans ((singleton _ (vd (zv (sub hy)))).trans (by omega))
  refine ⟨A,au,va,⟨A,Z,au.trans uc,zv.trans vd,zv.trans va,p.V,fun x => {x},fun y => {own y},
    by simp,by simp,?_,?_,?_⟩,rfl,zv,fun x hx => ⟨z x,⟨x,hx,rfl⟩,(hz x hx).2⟩⟩
  · rintro x hx _ ⟨y,hy,rfl⟩ e
    simp [owner _ hy,((hz _ hy).2 x hx).mp e]
  · intro x
    refine bound x _ (fun _ h => h.1) ?_
    rintro _ ⟨⟨y,hy,rfl⟩,i,⟨hi,hm⟩,e⟩
    exact (owner _ hy).trans ((((hz y hy).2 i hi).mp e).symm.trans (Finset.mem_singleton.mp hm).symm)
  · exact fun x => bound x _ (fun _ h => h.1) (fun _ h => (Finset.mem_singleton.mp h.2).symm)

theorem save (bad : ∀ u : Thin c (b+1), c.ν u.V ≤ m) (k : ℕ) :
    ∃ U V, Nonempty (Saved c k U V) ∧ c.ν c.D ≤ c.ν V + k*m := by
  induction k with
  | zero =>
    exact ⟨_,_,⟨⟨Set.Subset.refl _,Set.Subset.refl _,c.cov,fun _ => ∅,
      by simp,by simp,by simp⟩⟩,by simp⟩
  | succ k ih =>
    obtain ⟨U,V,⟨r⟩,le⟩ := ih
    obtain ⟨X,xu,cov,a,_,av,pick⟩ := minimal r.uc r.vd r.cov
    let S := fun x => r.S x ∪ {z | z ∈ a.V ∧ ∀ y ∈ X, p.g.G.Adj y z ↔ y = x}
    refine ⟨X,V \ a.V,⟨⟨xu.trans r.uc,fun _ h => r.vd h.1,fun _ h => cov h.1,S,?_,?_,?_⟩⟩,?_⟩
    · intro x hx
      obtain ⟨z,hz,hp⟩ := pick x hx
      have h : z ∉ r.S x := fun h => (r.sub _ (xu hx) h).2 (av hz)
      refine (Nat.succ_le_succ (r.many _ (xu hx))).trans ?_
      rw [Nat.succ_eq_add_one,← Set.ncard_insert_of_notMem h]
      exact Set.ncard_le_ncard (Set.insert_subset (.inr ⟨hz,hp⟩) Set.subset_union_left)
    · rintro x hx z (h|h)
      · exact ⟨(r.sub _ (xu hx) h).1,fun e => (r.sub _ (xu hx) h).2 e.1⟩
      · exact ⟨a.vd h.1,fun e => e.2 h.1⟩
    · rintro x hx z (h|h) y hy
      · exact r.hit x (xu hx) z h y (xu hy)
      exact h.2 _ hy
    · have u : V ⊆ (V \ a.V) ∪ a.V := fun _ h =>
        or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
      have := (c.mono u).trans (c.sub _ _)
      have := bad a
      rw [Nat.succ_mul]
      omega

def ordinary (p : BipHost) : Stage p := ⟨∅,Set.empty_subset _,Unit,fun _ => ∅⟩

def ordinaryPair (r : Saved c k U V) : Pair p.g.G where
  C := U
  D := V
  mu A B := c.ν (B ∩ nb p A)
  empty := by intro; simp [nb,c.zero]
  empty' := by intro; simp [c.zero]
  mono := by
    intro A A' B B' hA hB
    apply c.mono
    rintro y ⟨hy,x,hx,e⟩
    exact ⟨hB hy,x,hA hx,e⟩
  sub := by
    intro A B C
    rw [Set.union_inter_distrib_right]
    exact c.sub _ _
  sub' := by
    intro A B C
    rw [show nb p (A ∪ B) = nb p A ∪ nb p B by ext; simp [nb,or_and_right,exists_or],
      Set.inter_union_distrib_left]
    exact c.sub _ _
  sep := Set.disjoint_left.mpr fun x hx hy => c.sd x (r.vd hy) (c.sc x (r.uc hx))
  indep := p.g.G.isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e ((c.sc x (r.uc hx)).trans (c.sc y (r.uc hy)).symm)

theorem hood (x) (hx : x ∈ c.C) : c.ν (c.D ∩ p.g.G.neighborSet x) ≤ b := by
  rcases (c.D ∩ p.g.G.neighborSet x).eq_empty_or_nonempty with h|⟨y,hy,e⟩
  · rw [h,c.zero]; omega
  refine (c.mono ?_).trans (c.shadow y hy)
  exact fun _ h => ⟨h.1,x,⟨hx,e.symm⟩,h.2⟩

def ordinaryInput (r : Saved c k U V) :
    MarkInput (ordinary p) (!d) (ordinaryPair r) b where
  Cside x hx := by rw [c.sc x (r.uc hx)]; simp
  Dside y hy := boolMatch (c.sd y (r.vd hy)).symm (by simp)
  Cbound y hy := by
    refine (c.mono ?_).trans (c.shadow y (r.vd hy))
    rintro z ⟨hz,x,⟨hx,e⟩,e'⟩
    exact ⟨r.vd hz,x,⟨r.uc hx,e⟩,e'⟩
  Dbound x hx := by
    refine (c.mono ?_).trans (hood x (r.uc hx))
    exact fun _ h => ⟨r.vd h.1.1,h.1.2⟩
  Cpoint x hx := by
    refine (c.mono ?_).trans (hood x (r.uc hx))
    rintro y ⟨hy,z,(rfl : z = x),e⟩
    exact ⟨r.vd hy,e⟩
  Dpoint y hy := (c.mono Set.inter_subset_left).trans (singleton _ (r.vd hy))
  A := Empty
  D _ := ∅
  L _ := ∅
  widthD := by simp
  widthL := by simp
  traceD a := nomatch a
  traceL a := nomatch a
  hit _ _ _ _ _ bad := (bad (Finset.disjoint_left.mpr fun _ h => (Finset.notMem_empty _ h).elim)).elim

theorem getThin {r : Saved c k U V} (h : MarkOutput (ordinary p) (ordinaryPair r) t)
    (large : m+t < (ordinaryPair r).mu h.W h.U) :
    ∃ a : Thin c (t+t*t), m < c.ν a.V := by
  obtain ⟨z⟩ := trimMarked h
  let Y := h.U ∩ nb p z.M
  have big : m < c.ν Y := by
    have inc : h.U ∩ nb p h.W ⊆ Y ∪ ((h.U \ (ordinary p).reach z.M) ∩ nb p (h.W \ z.M)) := by
      rintro y ⟨hy,x,hx,e⟩
      by_cases hn : y ∈ nb p z.M
      · exact Or.inl ⟨hy,hn⟩
      refine Or.inr ⟨⟨hy,?_⟩,x,⟨hx,fun h => hn ⟨x,h,e⟩⟩,e⟩
      rintro ⟨w,hw,e,_⟩; exact hn ⟨w,hw,e⟩
    have le : (ordinaryPair r).mu h.W h.U ≤ c.ν Y + t :=
      (c.mono inc).trans ((c.sub _ _).trans (Nat.add_le_add le_rfl z.residual))
    omega
  let I := fun y => (z.B y).biUnion h.K
  have tr (a) : c.ν (Y ∩ nb p {x | x ∈ z.M ∧ a ∈ h.K x}) ≤ t+t*t := by
    refine (c.mono ?_).trans ((h.trK a).trans (by omega))
    rintro y ⟨hy,x,⟨hx,ha⟩,e⟩
    exact ⟨hy.1,x,⟨z.mw hx,ha⟩,e⟩
  refine ⟨⟨z.M,Y,z.mw.trans (h.wc.trans r.uc),fun _ hy => r.vd (h.ud hy.1),
    fun _ h => h.2,h.A,h.K,I,fun x => (h.wK x).trans (by omega),?_,?_,tr,?_⟩,big⟩
  · intro y
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h.wK x)).trans
    exact (Nat.mul_le_mul_right _ (z.count y)).trans (Nat.le_add_left _ _)
  · intro x hx y hy e
    obtain ⟨w,hw,hn⟩ := z.maximal x hx y hy.1 e (Finset.disjoint_left.mpr fun _ bad => (Finset.notMem_empty _ bad).elim)
    exact fun bad => hn (bad.mono_right (Finset.subset_biUnion_of_mem _ hw))
  · intro a
    refine (c.mono ?_).trans (tr a)
    rintro y ⟨hy,ha⟩
    obtain ⟨x,hx,hc⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hm,e,_⟩ := z.valid _ hy.1 _ hx
    exact ⟨hy,x,⟨hm,hc⟩,e⟩

theorem fairNext (goal : Goal T (!d) (Trees T (k+1))) [Finite W] :
    Fair T d (Trees T k) := by
  intro b g c free trees big
  by_contra! bad
  obtain ⟨m,hm⟩ := bad (b+1)
  let i := fun n => n+(k+2)*m
  have pick (n : ℕ) : ∃ U V, ∃ r : Saved (c (i n)) (k+2) U V, n < (ordinaryPair r).total := by
    obtain ⟨U,V,⟨r⟩,le⟩ := save (hm (i n)) (k+2)
    refine ⟨U,V,r,?_⟩
    have h := big (i n)
    change n + (k+2)*m < _ at h
    change n < (c (i n)).ν (V ∩ nb _ U)
    rw [Set.inter_eq_left.mpr r.cov]
    omega
  choose U V r large using pick
  obtain ⟨t,ht⟩ := goal b (fun n => g (i n)) (fun n => ordinary (g (i n)))
    (fun n => ordinaryPair (r n)) (fun n => free _)
    (fun n => nextTrees (Classical.choice (trees (i n))) (r n))
    (fun n => ordinaryInput (r n)) large
  obtain ⟨m',hm'⟩ := bad (t+t*t)
  obtain ⟨n,h,le⟩ := ht (m'+t)
  obtain ⟨a,gt⟩ := getThin h le
  exact gt.not_ge (hm' (i n) a)

theorem inductionMark [Finite W] (ht : T.IsTree) (n k : ℕ)
    (room : (Set.univ : Set W).ncard ≤ k+n) (d : Bool) : Goal T d (Trees T k) := by
  induction n generalizing k d with
  | succ n ih =>
    exact claim20 ht (treesHer T k) (fairNext (ih (k+1) (by omega) (!d)))
  | zero =>
    intro s g j q free trees _ big
    obtain ⟨a⟩ := trees 0
    have ne : (q 0).C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e
      have h := big 0
      rw [Pair.total,e,(q 0).empty] at h
      omega)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y⟩ := ht.connected.nonempty
    obtain ⟨f,hf,_⟩ := a.tree x hx y _ (plan_all ht y) room
    exact (free 0 ⟨⟨⟨f,fun _ _ eq => hf.inj trivial trivial eq⟩,
      fun {_ _} => hf.adj _ trivial _ trivial⟩⟩).elim

theorem bipartiteMarking [Finite W] (ht : T.IsTree) (a : ℕ) :
    BipartiteMarking (BipFamily T a) := by
  intro d s g j q hg l big
  apply inductionMark ht (Set.univ : Set W).ncard 0 (by omega) d
    s g j q (fun i => (hg i).1) _ l big
  intro i
  refine ⟨⟨fun x => {x},fun _ _ => rfl,fun _ _ _ h ne => (ne h).elim,?_,?_⟩⟩
  · rintro x hx y hy ne _ (rfl : _ = x) _ (rfl : _ = y)
    exact fun h => h.elim ne fun e => (g i).split e (boolMatch ((l i).Cside _ hx).symm ((l i).Cside _ hy).symm)
  · intro x hx y S t h
    have := Set.ncard_lt_ncard (show ∅ ⊂ S from ⟨Set.empty_subset _,fun e => e (root_mem t)⟩)
    omega

theorem theorem9 [Finite W] (ht : T.IsTree) (a : ℕ) : BipartiteLists T a :=
  theorem9_of_bipartite_marking ht (bipartiteMarking ht a)

end
end GS.Mark
