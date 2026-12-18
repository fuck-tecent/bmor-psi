import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Restrictions
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Mark

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Records
namespace Drain
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {Z : Type} {T : SimpleGraph Z} {F : Graph → Prop} {β w : ℕ → ℕ}
  {g : Graph} {r d h k σ K b H a m n : ℕ} {p : Blocks g r}
  {i : Fin r} {I : Finset (Fin r)}

def fence (g : Graph) (S : Set g.V) : SimpleGraph g.V where
  Adj x y := g.G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem free (ht : T.IsTree) (fr : ¬ T ⊴ g.G) (S : Set g.V) : ¬ T ⊴ fence g S := by
  rintro ⟨f⟩
  apply fr
  refine ⟨⟨f.toEmbedding,?_⟩⟩
  intro x y
  change g.G.Adj (f x) (f y) ↔ T.Adj x y
  by_cases eq : x = y
  · simp [eq]
  have inside (x y : Z) (ne : x ≠ y) : f x ∈ S := by
    obtain ⟨u⟩ := ht.connected x y
    cases u with
    | nil => exact (ne rfl).elim
    | cons e _ => exact (f.map_rel_iff.mpr e).2.1
  exact ⟨fun e => f.map_rel_iff.mp ⟨e,inside x y eq,inside y x (Ne.symm eq)⟩,
    fun e => (f.map_rel_iff.mpr e).1⟩

theorem cl (le : g.G.cliqueNum ≤ k) (S : Set g.V) : (fence g S).cliqueNum ≤ k := by
  apply (clique_iff _ _).mpr
  intro s hs
  exact (clique_iff _ _).mp le s ⟨fun _ ha _ hb ne => (hs.isClique ha hb ne).1,hs.card_eq⟩

def v (p : Blocks g r) (i : Fin r) (u : p.B) := p.pos (u,i)
theorem vinj (p : Blocks g r) (i : Fin r) : Function.Injective (v p i) :=
  fun _ _ e => congrArg Prod.fst (p.pos.injective e)

def board (p : Blocks g r) (i : Fin r) := p.X ∪ Set.range (v p i)
def arena (p : Blocks g r) (i : Fin r) := fence g (board p i)

theorem single (p : Blocks g r) (u : p.B) (Y : Set g.V) : p.κ {u} Y ≤ 1 := by
  apply (p.kappa_le _ _ _).mpr
  unfold Blocks.small
  have h (x) : p.ρ ({u} ∩ p.support x) ≤ 1 :=
    (p.card _).trans ((Set.ncard_le_ncard Set.inter_subset_left).trans (by simp))
  simp [not_lt.mpr (h _),chi_zero]

theorem zero (p : Blocks g r) (Y : Set g.V) : p.κ ∅ Y = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [chi_zero]))

theorem localBlock (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y ⊆ p.X)
    (x : g.V) : p.κ {u | (arena p i).Adj x (v p i u)} Y ≤ σ := by
  by_cases hx : x ∈ p.X
  · refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.1 x hx))
    rintro y ⟨hy,u,hu,e⟩
    exact ⟨sy hy,u,⟨i,hu.1⟩,e⟩
  have eq : {u | (arena p i).Adj x (v p i u)} = ∅ := by
    ext u
    refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨z,rfl⟩ := h.2.1.resolve_left hx
    exact p.independent i z u h.1
  rw [eq,zero]; omega

set_option maxHeartbeats 1000000 in
theorem localClosed (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y ⊆ p.X)
    (x : g.V) : p.κ {u | Near (arena p i) x (v p i u)} Y ≤ 1+σ := by
  have eq : p.κ {u | x = v p i u} Y ≤ 1 := by
    rcases ({u | x = v p i u} : Set p.B).eq_empty_or_nonempty with e|⟨u,hu⟩
    · rw [e,zero]; omega
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (single p u Y)
    exact fun _ h => vinj _ _ ((Eq.symm h).trans hu)
  exact (p.kappa_subadd _ _ _).trans (Nat.add_le_add eq (localBlock reg i sy x))

theorem farBlock (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y ⊆ p.X)
    (E : Set g.V) : p.κ {u | ¬ Far (arena p i) E (v p i u)} Y ≤ E.ncard * (1+σ) := by
  have hf := Set.toFinite E
  induction E,hf using Set.Finite.induction_on with
  | empty => simp [Far,zero]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      (Nat.add_le_add ih (localClosed reg i sy x)))
    intro u hu
    by_contra hn
    apply hu
    rintro y (rfl|hy)
    · exact fun e => hn (.inr e)
    · exact fun e => hn (.inl fun h => h y hy e)

theorem farRow (norm : Normal T k F β) (hg : F g) (p : Blocks g r) (i : Fin r)
    (E : Set g.V) : χ g.G {y | ¬ Far (arena p i) E y} ≤ E.ncard * (1+β 1) := by
  have hf := Set.toFinite E
  induction E,hf using Set.Finite.induction_on with
  | empty => simp [Far,chi_zero]
  | @insert x E hx _ ih =>
    have low := (chi_le _ _ _).mpr (localFromM norm _ hg x)
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add ih ((chi_union _ _ _).trans (Nat.add_le_add (nameTrace g.G x) low))))
    intro u hu
    by_contra hn
    apply hu
    rintro y (rfl|hy)
    · rintro (e|e)
      · exact hn (.inr (.inl e.symm))
      · exact hn (.inr (.inr e.1))
    · exact fun e => hn (.inl fun h => h y hy e)

theorem restore (reg : p.Regular σ w)
    (i : Fin r) (M : Set p.B) {Y : Set g.V} (sy : Y ⊆ p.X) :
    p.κ M (Y \ reached p i Y M) ≤ σ := by
  refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.2.1 M i))
  rintro x ⟨⟨hx,no⟩,u,hu,e⟩
  exact ⟨⟨sy hx,u,hu,e⟩,fun h => no ⟨hx,h.2⟩⟩

variable (q : On p I H a)
def domain (p : Blocks g r) (i : Fin r) (A B : Set g.V) :=
  {u | v p i u ∈ B ∧ ∃ y ∈ A, u ∈ p.slice i y}

structure Zone (i : Fin r) (L : ℕ) (u : Pair (arena p i)) where
  X : Set p.B
  Y : Set g.V
  M : Set p.B
  sub : X ⊆ q.W
  vu : u.D = v p i '' X
  rows : u.C ⊆ q.Y
  yd : Y ⊆ q.Y
  mc : M ⊆ q.W
  away : ∀ y ∈ Y, ∀ z ∈ u.C, y ≠ z ∧ ¬ g.G.Adj y z
  miss : ∀ y ∈ Y, ∀ b ∈ M, b ∉ p.slice i y
  sat : ∀ z ∈ u.C, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L
  val : ∀ A B, u.mu A B = p.κ (domain p i A B) Y

def pair (p : Blocks g r) (i : Fin r) (S : Finset g.V)
    (sy : ↑S ⊆ p.X) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) (X : Set p.B) (Y : Set g.V) :
    Pair (arena p i) where
  C := S
  D := v p i '' X
  mu A B := p.κ (domain p i A B) Y
  empty := by intro; simp [domain,zero]
  empty' := by intro; simp [domain,zero]
  mono := by
    intro A A' B B' hA hB
    apply p.kappa_mono _ (Set.Subset.refl _)
    rintro b ⟨hb,x,hx,e⟩
    exact ⟨hB hb,x,hA hx,e⟩
  sub := by
    intro A B C
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (p.kappa_subadd _ _ _)
    rintro b ⟨hb,h⟩
    exact hb.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' := by
    intro A B C
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (p.kappa_subadd _ _ _)
    rintro b ⟨hb,x,hx,e⟩
    exact hx.imp (fun h => ⟨hb,x,h,e⟩) (fun h => ⟨hb,x,h,e⟩)
  sep := Set.disjoint_left.mpr (by
    rintro _ h ⟨u,_,rfl⟩
    exact p.outside _ (sy h))
  indep := (arena p i).isIndepSet_iff.mpr fun x hx y hy _ h => ind x hx y hy h.1

variable {L : ℕ} {u : Pair (arena p i)}
theorem dx (z : Zone q i L u) {b : p.B} (hb : v p i b ∈ u.D) : b ∈ z.X := by
  rw [z.vu] at hb
  obtain ⟨b',hb',e⟩ := hb
  exact vinj _ _ e ▸ hb'

def world (reg : p.Regular σ w) (i : Fin r) (L : ℕ) : World (arena p i) (1+σ) where
  ok u := Nonempty (Zone q i L u)
  trim := by
    rintro u ⟨z⟩ A B ha hb
    refine ⟨⟨{b | v p i b ∈ B},z.Y,z.M,fun _ h => z.sub (dx q z (hb h)),?_,
      ha.trans z.rows,z.yd,z.mc,fun y hy x hx => z.away y hy x (ha hx),z.miss,
      fun x hx => z.sat x (ha hx),z.val⟩⟩
    apply Set.Subset.antisymm _ (by rintro _ ⟨b,hb,rfl⟩; exact hb)
    intro y hy
    have h := hb hy
    rw [z.vu] at h
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨b,hy,rfl⟩
  point := by
    rintro u ⟨z⟩ y hy
    rw [z.val]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      (localClosed reg i (z.yd.trans q.sy) y)
    rintro b ⟨_,x,(rfl : x = y),e⟩
    exact Or.inr ⟨e,Or.inl (q.sy (z.rows hy)),Or.inr ⟨b,rfl⟩⟩
  cost := by
    rintro u ⟨z⟩ E
    rw [z.val]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      (farBlock reg i (z.yd.trans q.sy) E)
    exact fun _ h => h.1.2

theorem drainOld {X : Set p.B} {Y : Set g.V} (xw : X ⊆ q.W) (yy : Y ⊆ q.Y)
    (hi : i ∈ I) {S : Finset g.V} (sy : ↑S ⊆ Y) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y)
    {U : Set g.V} (su : U ⊆ Y) (sep : ∀ y ∈ U, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z)
    {M : Set p.B} (mx : M ⊆ X) (hh : H ≤ L)
    (sat : ∀ z ∈ S, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L) :
    p.κ (X ∩ touchedAt p i S) (U \ reached p i U M) ≤ a := by
  refine (p.kappa_mono (Set.inter_subset_inter_left _ xw) (Set.Subset.refl _)).trans
    (q.drain i hi S (sy.trans yy) ind U (su.trans yy) sep M (mx.trans xw) ?_)
  intro z hz
  obtain ⟨B,hB,ct⟩ := sat z hz
  obtain ⟨C,cb,hc⟩ := Finset.exists_subset_card_eq (hh.trans ct.ge)
  exact ⟨C,eligible_subset _ cb hB,hc⟩

def Bounded (p : Blocks g r) (I : Finset (Fin r)) (L a n : ℕ) :=
  ∀ f : On p I L a, p.κ f.W f.Y ≤ n

theorem extract (reg : p.Regular σ w) (hl : H ≤ L)
    (fail : Bounded p (insert i I) L (a+(m+σ)) n)
    (X : Set p.B) (A : Set g.V) (xw : X ⊆ q.W) (ay : A ⊆ q.Y)
    (big : n < p.κ X A) :
    ∃ u : Pair (arena p i), ∃ z : Zone q i L u,
      m < u.total ∧ u.C ⊆ A ∧ z.X ⊆ X ∧ z.Y ⊆ A := by
  have bad : ¬ (∀ S : Finset g.V, ↑S ⊆ A →
      (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
      ∀ U ⊆ A, (∀ y ∈ U, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z) →
      ∀ M ⊆ X, (∀ z ∈ S, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L) →
      p.κ (X ∩ touchedAt p i S) (U \ reached p i U M) ≤ a+(m+σ)) := by
    intro yes
    refine big.not_ge (fail ⟨X,A,ay.trans q.sy,q.A,q.J,q.names,
      fun b => (q.width b).trans (by omega),?_,?_⟩)
    · intro c
      refine (p.kappa_mono ?_ ay).trans ((q.tr c).trans (by omega))
      exact fun _ h => ⟨xw h.1,h.2⟩
    · intro j hj S sy ind U su sep M mx sat
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact yes S sy ind U su sep M mx sat
      · exact (drainOld q xw ay h sy ind su sep mx hl sat).trans (by omega)
  push Not at bad
  obtain ⟨S,sa,ind,U,ua,apart,M,mx,sat,large⟩ := bad
  let V := (X ∩ touchedAt p i S) \ M
  let Y := U \ reached p i U M
  have mass : m < p.κ V Y := by
    have inc : X ∩ touchedAt p i S ⊆ V ∪ M :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    have le := (p.kappa_mono inc (Set.Subset.refl Y)).trans ((p.kappa_subadd _ _ _).trans
      (Nat.add_le_add le_rfl (restore reg i M (ua.trans (ay.trans q.sy)))))
    change a+(m+σ) < p.κ _ Y at large
    omega
  refine ⟨pair p i S (sa.trans (ay.trans q.sy)) ind V Y,
    ⟨V,Y,M,fun _ h => xw h.1.1,rfl,sa.trans ay,fun _ h => ay (ua h.1),mx.trans xw,
      fun y hy z hz => ⟨fun e => (apart y hy.1).1 (e.symm ▸ hz),(apart y hy.1).2 z hz⟩,
      fun _ hy b hb e => hy.2 ⟨hy.1,b,hb,e⟩,sat,fun _ _ => rfl⟩,?_,sa,
      fun _ h => h.1.1,fun _ h => ua h.1⟩
  exact mass.trans_le (p.kappa_mono (fun b h => ⟨⟨b,h,rfl⟩,h.1.2⟩) (Set.Subset.refl _))

variable (norm : Normal T k F β) (ht : T.IsTree)

theorem second (norm : Normal T k F β) (hg : F g) (reg : p.Regular σ w) (hl : H ≤ L)
    (fail : Bounded p (insert i I) L (a+(m+σ)) n)
    (u : Pair (arena p i)) (z : Zone q i L u) (E : Set g.V) (few : E.ncard ≤ b)
    (big : n+b*(1+β 1) < u.total) :
    ∃ j : Pair (arena p i), Nonempty (Zone q i L j) ∧ m < j.total ∧ j.D ⊆ u.D ∧
      (∀ y ∈ j.C, y ∉ u.C ∧ Far (arena p i) E y) ∧
      ∀ Z ⊆ j.D, j.mu j.C Z ≤ u.mu u.C Z := by
  let X := domain p i u.C u.D
  let A := {y | y ∈ z.Y ∧ Far (arena p i) E y}
  let B := {y | ¬ Far (arena p i) E y}
  have low : p.κ X B ≤ b*(1+β 1) := by
    refine (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans
      ((farRow norm hg p i E).trans (Nat.mul_le_mul_right _ few)))
  have large : n < p.κ X A := by
    have cov : z.Y ⊆ A ∪ B :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,not_not.mp hn⟩
    have le := (p.kappa_mono (Set.Subset.refl X) cov).trans (p.kappa_subadd_rows _ _ _)
    rw [Pair.total,z.val] at big
    change n+b*(1+β 1) < p.κ X z.Y at big
    omega
  obtain ⟨j,t,h,ja,tx,ta⟩ := extract q reg hl fail X A
    (fun _ h => z.sub (dx q z h.1)) (fun _ h => z.yd h.1) large
  refine ⟨j,⟨t⟩,h,?_,fun y hy => ⟨fun h => (z.away y (ja hy).1 y h).1 rfl,(ja hy).2⟩,?_⟩
  · rw [t.vu]
    rintro _ ⟨x,hx,rfl⟩
    exact (tx hx).1
  intro Z hz
  rw [t.val,z.val]
  exact p.kappa_mono (fun b h => ⟨h.1,(tx (dx q t (hz h.1))).2⟩) (fun _ h => (ta h).1)

variable {G : ℕ → Graph} {P : ∀ n, Blocks (G n) r} (Q : ∀ n, On (P n) I H a)

def system (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ n, F (G n)) (reg : ∀ n, (P n).Regular σ w)
    (hl : H ≤ L) (fail : ∀ m, ∃ n, ∀ j, Bounded (P j) (insert i I) L (a+(m+σ)) n)
    (big : ∀ n, n < (P n).κ (Q n).W (Q n).Y) :
    RecordSystem T (1+σ) where
  I := ℕ
  g j := ⟨(G j).V,(G j).fin,arena (P j) i⟩
  free j := free ht (norm.free _ (hg j)) _
  w j := world (Q j) (reg j) i L
  large := by
    intro m
    obtain ⟨n,hn⟩ := fail m
    obtain ⟨u,z,gt,_⟩ := extract (Q n) (reg n) hl (hn n) _ _
      (Set.Subset.refl _) (Set.Subset.refl _) (big n)
    exact ⟨n,u,⟨z⟩,gt⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := fail m
    refine ⟨n+b*(1+β 1),?_⟩
    rintro j u ⟨z⟩ gt E few
    exact second (Q j) norm (hg j) (reg j) hl (hn j) u z E few gt

variable {q}

theorem indC (z : Zone q i L u) {x y : g.V} (hx : x ∈ u.C) (hy : y ∈ u.C) :
    ¬ g.G.Adj x y := by
  intro e
  exact (arena p i).isIndepSet_iff.mp u.indep hx hy e.ne
    ⟨e,.inl (q.sy (z.rows hx)),.inl (q.sy (z.rows hy))⟩

theorem indD (z : Zone q i L u) {x y : g.V} (hx : x ∈ u.D) (hy : y ∈ u.D) :
    ¬ g.G.Adj x y := by
  rw [z.vu] at hx hy
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  exact p.independent _ _ _

def host (z : Zone q i L u) : BipHost where
  g := ⟨g.V,g.fin,fence g (u.C ∪ u.D)⟩
  side x := decide (x ∈ u.C)
  split := by
    rintro x y ⟨e,hx,hy⟩ eq
    have he : x ∈ u.C ↔ y ∈ u.C := by simpa using eq
    by_cases h : x ∈ u.C
    · exact indC z h (he.mp h) e
    exact indD z (hx.resolve_left h) (hy.resolve_left (mt he.mpr h)) e
  mass _ _ := 0
  empty _ := rfl
  mono _ _ _ _ := le_rfl
  subadd _ _ _ := le_rfl

def cover (z : Zone q i L u) (low : ∀ x ∈ u.D, u.value x ≤ b) :
    Mark.Cover (host z) true b where
  C := u.C
  D := u.D ∩ Mark.nb (host z) u.C
  sc _ h := decide_eq_true h
  sd _ h := by
    change decide (_ ∈ u.C) ≠ true
    intro e
    exact Set.disjoint_left.mp u.sep (of_decide_eq_true e) h.1
  ν B := p.κ (v p i ⁻¹' B) z.Y
  zero := zero p z.Y
  mono _ _ h := p.kappa_mono (Set.preimage_mono h) (Set.Subset.refl _)
  sub A B := p.kappa_subadd (v p i ⁻¹' A) (v p i ⁻¹' B) z.Y
  cov _ h := h.2
  shadow x hx := by
    have le := low x hx.1
    erw [Pair.value,z.val] at le
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans le
    rintro a ⟨ha,y,⟨hy,e⟩,e'⟩
    obtain ⟨a',_,eq⟩ := (show x ∈ v p i '' z.X by rw [← z.vu]; exact hx.1)
    subst x
    exact ⟨ha.1,y,⟨hy,e.1,Or.inr ⟨a',rfl⟩,Or.inl (q.sy (z.rows hy))⟩,e'.1⟩

theorem total (z : Zone q i L u) (low : ∀ x ∈ u.D, u.value x ≤ b) :
    u.total ≤ (cover z low).ν (cover z low).D := by
  rw [Pair.total,z.val]
  refine p.kappa_mono ?_ (Set.Subset.refl _)
  rintro a ⟨ha,y,hy,e⟩
  exact ⟨ha,y,hy,e,Or.inl hy,Or.inr ha⟩

structure Rev (q : On p I H a) (q' : On p I H b) (i : Fin r) (L : ℕ) : Prop where
  src : q'.W ⊆ q.W
  tgt : q'.Y ⊆ q.Y
  old : ∀ x y, Disjoint (q'.J x) (q'.J y) → Disjoint (q.J x) (q.J y)
  lift : ∀ x ∈ q'.W, ∃ z ∈ q.Y, (∀ y ∈ q'.Y, z ≠ y ∧ ¬ g.G.Adj z y) ∧ x ∈ p.slice i z ∧
    (∀ y ∈ q'.W, Disjoint (q'.J x) (q'.J y) → y ∉ p.slice i z) ∧
    ∃ M ⊆ q.W, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L ∧
      ∀ y ∈ q'.Y, ∀ c ∈ M, c ∉ p.slice i y

variable {t : ℕ}
theorem advance (z : Zone q i L u) {low : ∀ x ∈ u.D, u.value x ≤ b}
    (a' : Mark.Thin (cover z low) t) :
    ∃ q' : On p I H (a+(t+t)), Rev q q' i L ∧ p.κ q'.W q'.Y = (cover z low).ν a'.V := by
  let X := v (g := g) p i ⁻¹' a'.V
  have get : ∀ x, x ∈ X → ∃ y ∈ a'.U, (host z).g.G.Adj y (v (g := g) p i x) :=
    fun _ h => a'.cov h
  let r := fun x => if hx : x ∈ X then (get x hx).choose else v (g := g) p i x
  have hr (x) (hx : x ∈ X) : r x ∈ a'.U ∧ (host z).g.G.Adj (r x) (v (g := g) p i x) := by
    have eq : r x = (get x hx).choose := dite_eq_left hx
    erw [eq]
    exact (get x hx).choose_spec
  let D := fun x => a'.I (v (g := g) p i x) ∪ a'.K (r x)
  let J := fun x => ((q.J x).map (Function.Embedding.inl (β := a'.A))) ∪
    ((D x).map Function.Embedding.inr)
  have xw : X ⊆ q.W := fun _ h => z.sub (dx q z (a'.vd h).1)
  have old : ∀ x y, Disjoint (J x) (J y) → Disjoint (q.J x) (q.J y) := by
    intro x y dis
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp dis
      (show Sum.inl c ∈ J x by simp [J,hx])
      (by simp [J,hy])
  let q' : On p I H (a+(t+t)) := by
    refine ⟨X,z.Y,z.yd.trans q.sy,q.A ⊕ a'.A,J,?_,?_,?_,?_⟩
    · intro x
      obtain ⟨c,hc⟩ := q.names x
      exact ⟨Sum.inl c,by simp [J,hc]⟩
    · intro x
      exact (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (q.width x)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a'.widthI (v (g := g) p i x)) (a'.widthK (r x)))))
    · rintro (c|c)
      · refine (p.kappa_mono ?_ z.yd).trans ((q.tr c).trans (by omega))
        exact fun _ h => ⟨xw h.1,by simpa [J,GS.inlValue,GS.inrValue] using h.2⟩
      · refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
          ((Nat.add_le_add (a'.trI c) (a'.trK c)).trans (by omega)))
        rintro x ⟨hx,hc⟩
        have hh : c ∈ D x := by simpa [J,GS.inlValue,GS.inrValue] using hc
        exact (Finset.mem_union.mp hh).imp (And.intro hx) (fun h =>
          ⟨hx,r x,⟨(hr x hx).1,h⟩,(hr x hx).2⟩)
    · intro j hj S sy ind U su sep M mx sat
      refine (drainOld q xw z.yd hj sy ind su sep mx le_rfl ?_).trans (by omega)
      intro y hy
      obtain ⟨B,hB,sz⟩ := sat y hy
      exact ⟨B,⟨hB.1,fun _ hi _ hk ne => old _ _ (hB.2 _ hi _ hk ne)⟩,sz⟩
  refine ⟨q',⟨xw,z.yd,old,?_⟩,rfl⟩
  intro x hx
  have hc : r x ∈ u.C := a'.uc (hr x hx).1
  obtain ⟨B,hB,cnt⟩ := z.sat _ hc
  refine ⟨r x,z.rows hc,fun y hy => ⟨(z.away y hy _ hc).1.symm,
    fun e => (z.away y hy _ hc).2 e.symm⟩,(hr x hx).2.1,?_,z.M,z.mc,B,hB,cnt,z.miss⟩
  intro y hy dis e
  have edge : (host z).g.G.Adj (r x) (v (g := g) p i y) :=
    ⟨e,Or.inl hc,Or.inr (a'.vd hy).1⟩
  obtain ⟨c,hl,hc'⟩ := Finset.not_disjoint_iff.mp (a'.cross _ (hr x hx).1 _ hy edge)
  change Disjoint (J x) (J y) at dis
  exact Finset.disjoint_left.mp dis
    (show Sum.inr c ∈ J x by simp [J,D,hl])
    (by simp [J,D,hc'])

theorem fair [Finite Z] (ht : T.IsTree) : Mark.Fair T true (fun _ _ _ => True) := by
  have h : Mark.Fair T true (Mark.Trees T 0) :=
    Mark.fairNext (Mark.inductionMark ht (Set.univ : Set Z).ncard 1 (by omega) _)
  intro b G C fg _ big
  refine h b G C fg ?_ big
  intro j
  refine ⟨⟨fun x => {x},fun _ _ => rfl,fun _ _ _ h ne => (ne h).elim,?_,?_⟩⟩
  · rintro x hx y hy ne _ (rfl : _ = x) _ (rfl : _ = y)
    exact fun h => h.elim ne fun e => (G j).split e
      (boolMatch ((C j).sd _ hx).symm ((C j).sd _ hy).symm)
  · intro x hx y S t h
    have := Set.ncard_lt_ncard (show ∅ ⊂ S from ⟨Set.empty_subset _,fun e => e (root_mem t)⟩)
    omega

theorem round [Finite Z] (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ n, F (G n)) (reg : ∀ n, (P n).Regular σ w)
    (hl : H ≤ L) (fail : ∀ m, ∃ n, ∀ j, Bounded (P j) (insert i I) L (a+(m+σ)) n)
    (big : ∀ n, n < (P n).κ (Q n).W (Q n).Y) :
    ∃ t, ∀ m, ∃ j, ∃ c : On (P j) I H t, Rev (Q j) c i L ∧ m < (P j).κ c.W c.Y := by
  let R := system Q norm ht hg reg hl fail big
  obtain ⟨b,hb⟩ := lemma6 ht R k (fun j => cl (norm.clique _ (hg j)) _) epsilonNet
  have pick (m : ℕ) : ∃ j, ∃ u : Pair (arena (P j) i), ∃ _ : Zone (Q j) i L u,
      m < u.total ∧ ∀ x ∈ u.D, u.value x ≤ b := by
    obtain ⟨j,u,⟨z⟩,hu,low⟩ := hb m
    exact ⟨j,u,z,hu,low⟩
  choose j u z hu low using pick
  let c := fun m => cover (z m) (low m)
  obtain ⟨t,thin⟩ := fair ht b (fun m => host (z m)) c
    (fun m => free ht (norm.free _ (hg (j m))) _) (fun _ => trivial)
    (fun m => (hu m).trans_le (total (z m) (low m)))
  refine ⟨a+(t+t),?_⟩
  intro m
  obtain ⟨n,f,hf⟩ := thin m
  obtain ⟨q',rev,eq⟩ := advance (z n) f
  exact ⟨j n,q',rev,by rw [eq]; exact hf⟩

variable {x y : Z} {E O R : Set Z}

structure Placed (q : On p I H a) (i : Fin r) (T : SimpleGraph Z) (E O : Set Z) where
  e : Z → p.B
  o : Z → g.V
  src : ∀ x ∈ E, e x ∈ q.W
  tgt : ∀ y ∈ O, o y ∈ q.Y
  dis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (q.J (e x)) (q.J (e y))
  inj : Set.InjOn o O
  ind : ∀ x ∈ O, ∀ y ∈ O, ¬ g.G.Adj (o x) (o y)
  adj : ∀ x ∈ E, ∀ y ∈ O, e x ∈ p.slice i (o y) ↔ T.Adj y x

theorem complete (st : Mark.Start T E O) (eq : E ∪ O = Set.univ)
    (u : Placed q i T E O) : T ⊴ g.G := by
  let j := fun x => if x ∈ E then v p i (u.e x) else u.o x
  have eo (x) (hx : x ∉ E) : x ∈ O := Or.resolve_left (show x ∈ E ∪ O by simp [eq]) hx
  have ne (x) (y) (hy : y ∈ O) : v p i (u.e x) ≠ u.o y :=
    fun e => p.outside _ (e.symm ▸ q.sy (u.tgt y hy))
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro x y e
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false] at e
    · by_contra h
      obtain ⟨a,ha⟩ := q.names (u.e x)
      exact Finset.disjoint_left.mp (u.dis x hx y hy h) ha (vinj p i e ▸ ha)
    · exact (ne x y (eo y hy) e).elim
    · exact (ne y x (eo x hx) e.symm).elim
    · exact u.inj (eo x hx) (eo y hy) e
  · intro x y
    change g.G.Adj (j x) (j y) ↔ _
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false]
    · exact iff_of_false (p.independent i _ _) (st.even x hx y hy)
    · rw [g.G.adj_comm,T.adj_comm]; exact u.adj x hx y (eo y hy)
    · exact u.adj y hy x (eo x hx)
    · exact iff_of_false (u.ind x (eo x hx) y (eo y hy)) (st.odd x (eo x hx) y (eo y hy))

theorem lift [Fintype Z] {q' : On p I H t} (gr : Mark.Grow T E O x y R)
    (step : Rev q q' i (H + (Fintype.card Z * a + Fintype.card Z))) (u : Placed q' i T E O) :
    Nonempty (Placed q i T (E ∪ R) (insert y O)) := by
  obtain ⟨z,hz,na,ea,miss,M,mc,B,hB,big,away⟩ := step.lift _ (u.src x gr.xe)
  let D := Finset.univ.biUnion fun j => q.J (u.e j)
  let n := Fintype.card Z
  have width : D.card + n ≤ B.card := by
    rw [big]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ a (fun _ _ => q.width _)) _
  obtain ⟨A,ab,cnt,good⟩ := avoidUsed q.J B D hB.2 n width
  let r := (Fintype.equivOfCardEq (α := Z) (β := A) (by simpa [n] using cnt.symm))
  let k := fun j => (r j).val
  have kb j : k j ∈ B := ab (r j).property
  have kd j l : Disjoint (q.J (k j)) (q.J (u.e l)) :=
    (good _ (r j).property).mono_right (Finset.subset_biUnion_of_mem
      (fun j => q.J (u.e j)) (Finset.mem_univ l))
  have ok j l (hl : l ∈ O) : k j ∉ p.slice i (u.o l) :=
    away _ (u.tgt l hl) _ (hB.1 (kb j)).1
  let e := fun j => if j ∈ E then u.e j else k j
  let o := fun j => if j = y then z else u.o j
  have ek (j) (hj : j ∈ R) : e j = k j := ite_eq_right fun h => gr.fresh _ hj (.inl h)
  have oo (j) (hj : j ∈ O) : o j = u.o j :=
    ite_eq_right fun (h : j = y) => gr.out (.inr (h ▸ hj))
  refine ⟨⟨e,o,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro j (hj|hj)
    · rw [show e j = u.e j from ite_eq_left hj]; exact step.src (u.src j hj)
    · rw [ek j hj]; exact mc (hB.1 (kb j)).1
  · rintro j (rfl|hj)
    · simpa [o] using hz
    · rw [oo _ hj]; exact step.tgt (u.tgt _ hj)
  · rintro j (hj|hj) l (hl|hl) hn
    · simp only [e,hj,hl,ite_true]; exact step.old _ _ (u.dis j hj l hl hn)
    · rw [ek l hl,show e j = u.e j from ite_eq_left hj]; exact (kd l j).symm
    · rw [ek j hj,show e l = u.e l from ite_eq_left hl]; exact kd j l
    · rw [ek j hj,ek l hl]
      exact hB.2 _ (kb j) _ (kb l) (fun h => hn (r.injective (Subtype.ext h)))
  · rintro j (rfl|hj) l (rfl|hl) he
    · rfl
    · rw [oo _ hl,show o _ = z from ite_eq_left rfl] at he
      exact ((na _ (u.tgt _ hl)).1 he).elim
    · rw [oo _ hj,show o _ = z from ite_eq_left rfl] at he
      exact ((na _ (u.tgt _ hj)).1 he.symm).elim
    · rw [oo _ hj,oo _ hl] at he; exact u.inj hj hl he
  · rintro j (rfl|hj) l (rfl|hl)
    · exact g.G.loopless.irrefl _
    · rw [oo _ hl,show o _ = z from ite_eq_left rfl]; exact (na _ (u.tgt _ hl)).2
    · rw [oo _ hj,show o _ = z from ite_eq_left rfl]; exact fun e => (na _ (u.tgt _ hj)).2 e.symm
    · rw [oo _ hj,oo _ hl]; exact u.ind _ hj _ hl
  · rintro j (hj|hj) l (rfl|hl)
    · rw [show e j = u.e j from ite_eq_left hj,show o _ = z from ite_eq_left rfl,gr.leaf j hj]
      exact ⟨fun h => by_contra fun hn => miss _ (u.src j hj) (u.dis x gr.xe j hj (Ne.symm hn)) h,
        by rintro rfl; exact ea⟩
    · rw [show e j = u.e j from ite_eq_left hj,oo _ hl]; exact u.adj j hj _ hl
    · rw [ek j hj,show o _ = z from ite_eq_left rfl]
      exact iff_of_true (hB.1 (kb j)).2 (gr.att _ hj)
    · rw [ek j hj,oo _ hl]; exact iff_of_false (ok j l hl) (gr.avoid j hj l hl)

def Fails (P : ∀ n, Blocks (G n) r) (J : Finset (Fin r)) :=
  ∀ L a, ∃ n, ∀ j, Bounded (P j) J L a n

def Force (T : SimpleGraph Z) (F : Graph → Prop) (I : Finset (Fin r)) (i : Fin r)
    (E O : Set Z) :=
  ∀ H a σ w (G : ℕ → Graph) (P : ∀ n, Blocks (G n) r) (Q : ∀ n, On (P n) I H a),
    (∀ j, F (G j)) → (∀ j, (P j).Regular σ w) →
    (∀ j, j < (P j).κ (Q j).W (Q j).Y) → Fails P (insert i I) →
    ∃ j, Nonempty (Placed (Q j) i T E O)

theorem one (T : SimpleGraph Z) (F : Graph → Prop) (I : Finset (Fin r)) (i : Fin r)
    (x : Z) : Force T F I i {x} ∅ := by
  intro H a σ w G P Q _ _ big _
  have ne : (Q 0).W.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    have h := big 0
    rw [e,zero] at h
    omega)
  obtain ⟨b,hb⟩ := ne
  exact ⟨0,⟨⟨fun _ => b,fun _ => v (P 0) i b,fun _ _ => hb,by simp,by simp,
    by simp [Set.InjOn],by simp,by simp⟩⟩⟩

theorem more [Fintype Z] (norm : Normal T k F β) (ht : T.IsTree)
    (gr : Mark.Grow T E O x y R) (ih : Force T F I i E O) :
    Force T F I i (E ∪ R) (insert y O) := by
  intro H a σ w G P Q hg reg big fail
  let L := H + (Fintype.card Z * a + Fintype.card Z)
  obtain ⟨t,h⟩ := round Q norm ht hg reg (show H ≤ L from Nat.le_add_right _ _)
    (fun m => fail L (a+(m+σ))) big
  choose j V rev large using h
  have bad : Fails (fun m => P (j m)) (insert i I) := by
    intro L a
    obtain ⟨n,hn⟩ := fail L a
    exact ⟨n,fun m => hn _⟩
  obtain ⟨m,⟨u⟩⟩ := ih H t σ w (fun m => G (j m)) (fun m => P (j m)) V
    (fun _ => hg _) (fun _ => reg _) large bad
  exact ⟨j m,lift gr (rev m) u⟩

theorem full [Fintype Z] (norm : Normal T k F β) (ht : T.IsTree)
    (I : Finset (Fin r)) (i : Fin r) :
    ∃ E O, Mark.Start T E O ∧ E ∪ O = Set.univ ∧ Force T F I i E O := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let S := Finset.univ.filter fun O : Finset Z => ∃ E, Mark.Start T E O ∧ Force T F I i E O
  have st : Mark.Start T {x} ∅ :=
    ⟨⟨x,rfl⟩,by simp,by simp,by simp,by simp,by simp⟩
  have ns : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (show ∃ E, Mark.Start T E ∅ ∧ Force T F I i E ∅ from ⟨_,st,one _ _ _ _ x⟩)⟩⟩
  obtain ⟨O,hO,mx⟩ := S.exists_max_image Finset.card ns
  obtain ⟨E,st,force⟩ := (Finset.mem_filter.mp hO).2
  refine ⟨E,O,st,?_,force⟩
  by_contra hn
  obtain ⟨x,y,R,gr,st'⟩ := Mark.grow ht st hn
  have le := mx (insert y O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Finset.coe_insert]
    exact ⟨_,st',more norm ht gr force⟩⟩)
  rw [Finset.card_insert_of_notMem (show y ∉ O from fun h => gr.out (.inr h))] at le
  omega

theorem step [Finite Z] (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ j, F (G j)) (reg : ∀ j, (P j).Regular σ w)
    (big : ∀ j, j < (P j).κ (Q j).W (Q j).Y) (i : Fin r) :
    ∃ L t, ∀ n, ∃ j, ∃ v : On (P j) (insert i I) L t, n < (P j).κ v.W v.Y := by
  let _ := Fintype.ofFinite Z
  obtain ⟨E,O,st,eq,force⟩ := full norm ht I i
  by_contra! bad
  obtain ⟨j,⟨u⟩⟩ := force H a σ w G P Q hg reg big bad
  exact norm.free _ (hg j) (complete st eq u)

def init (p : Blocks g r) : On p ∅ 1 1 where
  W := Set.univ
  Y := p.X
  sy := Set.Subset.refl _
  A := p.B
  J u := {u}
  names := by simp
  width := by simp
  tr := by
    intro u
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (single p u p.X)
    exact fun _ h => (Finset.mem_singleton.mp h.2).symm
  drain := by simp

theorem many [Finite Z] (norm : Normal T k F β) (ht : T.IsTree)
    (s : FailedC F d h r σ K w) (I : Finset (Fin r)) :
    ∃ H a, ∀ n, ∃ j, ∃ v : On (s.p j) I H a, n < (s.p j).κ v.W v.Y := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,1,fun n => ⟨n,init (s.p n),((s.p n).kappa_large _ _ _).mpr
      ⟨(s.p n).X,Set.Subset.refl _,s.large n,?_⟩⟩⟩
    intro y hy
    simpa [init] using s.support n y hy
  | @insert i I _ ih =>
    obtain ⟨H,a,large⟩ := ih
    choose j V big using large
    obtain ⟨L,t,pick⟩ := step V norm ht (fun n => s.member (j n)) (fun n => s.reg (j n)) big i
    refine ⟨L,t,?_⟩
    intro n
    obtain ⟨m,u,h⟩ := pick n
    exact ⟨j m,u,h⟩

end
end Drain

open SimpleGraph
theorem markedSequence {W : Type} [Finite W] {T : SimpleGraph W} {k F β}
    (ht : T.IsTree) (a : Normal T k F β) : MarkedSequence F := by
  apply markedOfRestriction
  intro h d _ r _ σ K w s
  exact Drain.many a ht s Finset.univ

end GS.Records
