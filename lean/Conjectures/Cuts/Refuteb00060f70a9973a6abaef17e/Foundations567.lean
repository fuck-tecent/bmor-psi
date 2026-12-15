import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
/- Independent development based on Peilin Liu, A superquadratic Ramsey lower bound
for the single-edge subdivision of K4 (2026-12-13), sections 1 and 7.4.
https://github.com/peilinliu66-dev/number-theory-notes/blob/4806cba98f15e64781335a06422da12e14761411/Erdos-567-H5.md
The conclusion only needs an unbounded quotient along a sequence. -/

open Finset SimpleGraph
namespace PL567
variable {V : Type} {G : SimpleGraph V}

/-- In a graph excluding a single subdivision of a K₄ edge, two different
pages of a root edge have precisely the endpoints as common neighbours. -/
def Safe (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b x y z : V⦄, G.Adj a b → G.Adj x a → G.Adj x b →
    G.Adj y a → G.Adj y b → x ≠ y → G.Adj x z → G.Adj y z → z = a ∨ z = b

def Sparse (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ U : Finset V, t ≤ U.card → ∃ x ∈ U, ∃ y ∈ U, G.Adj x y

def Supply : Prop :=
  ∀ C : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (t : ℕ),
    2 ≤ t ∧ C * t * t < Fintype.card V ∧ Safe G ∧ Sparse G t

abbrev H5 : SimpleGraph (Fin 5) := cycleGraph 5 ⊔ edge 0 2 ⊔ edge 1 3

theorem Safe.exclude (h : Safe G) (f : Copy H5 G) : False := by
  have i : Function.Injective f := f.injective
  have e : ∀ (a b : Fin 5), H5.Adj a b → G.Adj (f a) (f b) :=
    fun a b p => f.toHom.map_adj p
  have q := h (e 1 2 (by decide)) (e 0 1 (by decide)) (e 0 2 (Or.inl (Or.inr ((edge_adj ..).mpr (by decide)))))
     (e 3 1 (Or.inr ((edge_adj ..).mpr (by decide)))) (e 3 2 (by decide)) (i.ne (by decide))
     (e 0 4 (by decide)) (e 3 4 (by decide))
  exact q.elim (fun a => (by decide : (4 : Fin 5) ≠ 1) (i a))
    (fun b => (by decide : (4 : Fin 5) ≠ 2) (i b))

theorem Sparse.exclude {t : ℕ} (h : Sparse G t)
    (f : Copy (⊤ : SimpleGraph (Fin t)) Gᶜ) : False := by
  classical
  have hl : t ≤ (univ.map f.toEmbedding).card := by simp
  obtain ⟨x,hx,y,hy,hxy⟩ := h _ hl
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := mem_map.mp hy
  have hne : a ≠ b := fun he => hxy.ne (congrArg f.toEmbedding he)
  exact ((compl_adj ..).mp (f.toHom.map_adj (show (⊤ : SimpleGraph _).Adj a b from hne))).2 hxy

def Dense (G : SimpleGraph V) (W : Finset V) (k : ℕ) : Prop :=
  ∃ T ⊆ W, k ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y

theorem Dense.extend {W : Finset V} {k : ℕ} {x : V} {B : Finset V} (hx : x ∈ W)
    (hb : B ⊆ W) (hN : ∀ y ∈ B, G.Adj x y) (d : Dense G B k) : Dense G W (k+1) := by
  classical
  obtain ⟨T,ts,tk,tc⟩ := d
  have hn : x ∉ T := fun h => (hN x (ts h)).ne rfl
  refine ⟨insert x T, insert_subset hx (ts.trans hb), by rw [card_insert_of_notMem hn]; omega, ?_⟩
  intro a ha b hb' ne
  rcases mem_insert.mp ha with rfl | hta
  · rcases mem_insert.mp hb' with he | htb
    · exact False.elim (ne he.symm)
    · exact hN _ (ts htb)
  · rcases mem_insert.mp hb' with rfl | htb
    · exact (hN _ (ts hta)).symm
    · exact tc _ hta _ htb ne

theorem ramsey_aux (m n : ℕ) : ∃ s : ℕ, ∀ (V : Type) (G : SimpleGraph V)
    (W : Finset V), s ≤ W.card → Dense G W m ∨ Dense Gᶜ W n := by
  classical
  induction m generalizing n with
  | zero => exact ⟨0,fun _ _ _ _ => .inl ⟨∅,empty_subset _,by simp⟩⟩
  | succ m im =>
    induction n with
    | zero => exact ⟨0,fun _ _ _ _ => .inr ⟨∅,empty_subset _,by simp⟩⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := im (n+1)
      obtain ⟨b,hb⟩ := ih
      refine ⟨a+b+1,?_⟩
      intro V G W wc
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<W.card by omega)
      let A := W.filter (G.Adj x)
      by_cases h : a ≤ A.card
      · exact (ha V G A h).imp
          (Dense.extend hx (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2))
          (by rintro ⟨T,th,rest⟩; exact ⟨T,th.trans (filter_subset _ _),rest⟩)
      · let B := W.erase x \ A
        have he : A ⊆ W.erase x := by
          intro y hy
          obtain ⟨hy,xy⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨xy.ne.symm,hy⟩
        have bc : b ≤ B.card := by
          unfold B
          rw [card_sdiff_of_subset he,card_erase_of_mem hx]
          omega
        have bw : B ⊆ W := sdiff_subset.trans (erase_subset _ _)
        have hn : ∀ y ∈ B, Gᶜ.Adj x y := by
          intro y hy
          obtain ⟨hy',ne⟩ := mem_sdiff.mp hy
          exact (compl_adj ..).mpr ⟨(mem_erase.mp hy').1.symm,
            fun p => ne (mem_filter.mpr ⟨bw hy,p⟩)⟩
        exact (hb V G B bc).imp
          (by rintro ⟨T,th,rest⟩; exact ⟨T,th.trans bw,rest⟩) (Dense.extend hx bw hn)

theorem Dense.contains {W : Finset V} {k : ℕ} (d : Dense G W k)
    (F : SimpleGraph (Fin k)) : F.IsContained G := by
  obtain ⟨T,_,tk,tc⟩ := d
  obtain ⟨f⟩ : Nonempty (Fin k ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using tk)
  refine ⟨⟨⟨fun i => (f i).val,?_⟩,?_⟩⟩
  · intro i j ij
    exact tc _ (f i).prop _ (f j).prop (fun e => ij.ne (f.injective (Subtype.ext e)))
  · intro i j e
    exact f.injective (Subtype.ext e)

noncomputable def rnumber (t : ℕ) :=
  sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), H5.IsContained C ∨
    (⊤ : SimpleGraph (Fin t)).IsContained Cᶜ}

theorem critical (t : ℕ) : ∀ C : SimpleGraph (Fin (rnumber t)),
    H5.IsContained C ∨ (⊤ : SimpleGraph (Fin t)).IsContained Cᶜ := by
  let S := {n : ℕ | ∀ C : SimpleGraph (Fin n), H5.IsContained C ∨
    (⊤ : SimpleGraph (Fin t)).IsContained Cᶜ}
  have sn : S.Nonempty := by
    obtain ⟨s,hs⟩ := ramsey_aux 5 t
    refine ⟨s,fun C => ?_⟩
    exact (hs _ C univ (by simp)).imp (fun e => e.contains H5) (fun e => e.contains ⊤)
  exact Nat.sInf_mem sn

theorem lower [Fintype V] {t : ℕ} (h : Safe G) (s : Sparse G t) :
    Fintype.card V < rnumber t := by
  by_contra! hi
  obtain ⟨f⟩ : Nonempty (Fin (rnumber t) ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hi)
  rcases critical t (G.comap f) with a|b
  · obtain ⟨w⟩ := a
    apply h.exclude
    exact ⟨⟨fun i => f (w i),fun e => w.toHom.map_adj e⟩,f.injective.comp w.injective⟩
  · obtain ⟨w⟩ := b
    apply s.exclude
    refine ⟨⟨fun i => f (w i),?_⟩,f.injective.comp w.injective⟩
    intro i j ij
    obtain ⟨p,q⟩ := (compl_adj ..).mp (w.toHom.map_adj ij)
    exact (compl_adj ..).mpr ⟨f.injective.ne p,q⟩

theorem refutation (p : Supply) : ¬((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let graphRamsey {α β : Type} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) : ℕ := sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ };
let linear {V : Type} [Fintype V] (G : SimpleGraph V) := ∃ c : ℝ, 0 < c ∧
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v, ∃ w, H.Adj v w) → (graphRamsey G H : ℝ) ≤ c * H.edgeSet.ncard;
let cube := SimpleGraph.fromRel (fun u v : Fin 3 → Bool =>
  (Finset.univ.filter (fun i => u i ≠ v i)).card = 1);
let H : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3;
linear cube ∧ linear (SimpleGraph.fromRel (fun u v : Bool × Fin 3 => u.1 ≠ v.1)) ∧ linear H
)) := by
  classical
  intro h
  obtain ⟨c,_,hl⟩ := h.2.2
  obtain ⟨C,hC⟩ := exists_nat_gt c
  obtain ⟨V,hV,G,t,ht,lt,s,r⟩ := p C
  have hn : ∀ v : Fin t, ∃ w, (⊤ : SimpleGraph (Fin t)).Adj v w := by
    intro v
    by_cases hv : v.val = 0
    · exact ⟨⟨1,by omega⟩,show v ≠ ⟨1,by omega⟩ from fun e => by
        have e' := congrArg Fin.val e; simp [hv] at e'⟩
    · exact ⟨⟨0,by omega⟩,show v ≠ ⟨0,by omega⟩ from fun e => hv (congrArg Fin.val e)⟩
  have u : (rnumber t : ℝ) ≤ c * (⊤ : SimpleGraph (Fin t)).edgeSet.ncard := hl _ _ hn
  have ec : (⊤ : SimpleGraph (Fin t)).edgeSet.ncard ≤ t*t := by
    rw [Set.ncard_eq_toFinset_card']
    change (⊤ : SimpleGraph (Fin t)).edgeFinset.card ≤ _
    rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,
      Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have v : (rnumber t : ℝ) ≤ (C : ℝ) * (t*t : ℕ) :=
    u.trans ((mul_le_mul_of_nonneg_right hC.le (by positivity)).trans
       (mul_le_mul_of_nonneg_left (by exact_mod_cast ec) (by positivity)))
  have vv : rnumber t ≤ C*t*t := by rw [Nat.mul_assoc]; exact_mod_cast v
  exact (lt.trans (lower s r)).not_ge vv

end PL567
end

section
/- Independent development following P. Liu, Erdős 567, sections 5.1 and 6.1.
The same joining lemma suffices for the supplementary graph and for the final union. -/
open SimpleGraph
namespace PL567

variable {V : Type} {G H G' H' : SimpleGraph V} {a b x y z : V}

/-- Two pages of a specified edge. -/
structure Pages (G : SimpleGraph V) (a b x y : V) : Prop where
  root : G.Adj a b
  xa : G.Adj x a
  xb : G.Adj x b
  ya : G.Adj y a
  yb : G.Adj y b
  ne : x ≠ y

def D (G : SimpleGraph V) (x y : V) : Prop := ∃ a b, Pages G a b x y

def EE (G : SimpleGraph V) (x y : V) : Prop := ∃ z, G.Adj x z ∧ G.Adj y z

def ED (G : SimpleGraph V) (x y : V) : Prop := ∃ z, G.Adj x z ∧ D G y z

theorem Pages.d (p : Pages G a b x y) : D G x y := ⟨a,b,p⟩
theorem Pages.swap (p : Pages G a b x y) : Pages G a b y x :=
  ⟨p.root,p.ya,p.yb,p.xa,p.xb,p.ne.symm⟩
theorem Pages.mono (p : Pages G a b x y) (h : G ≤ H) : Pages H a b x y :=
  ⟨h p.root,h p.xa,h p.xb,h p.ya,h p.yb,p.ne⟩
theorem D.symm (p : D G x y) : D G y x := by
  obtain ⟨a,b,h⟩ := p
  exact h.swap.d
theorem D.mono (p : D G x y) (h : G ≤ H) : D H x y := by
  obtain ⟨a,b,hp⟩ := p
  exact (hp.mono h).d
theorem D.ne (p : D G x y) : x ≠ y := by
  obtain ⟨a,b,hp⟩ := p
  exact hp.ne
theorem EE.mono (p : EE G x y) (h : G ≤ H) : EE H x y := by
  obtain ⟨z,hx,hy⟩ := p
  exact ⟨z,h hx,h hy⟩
theorem ED.mono (p : ED G x y) (h : G ≤ H) : ED H x y := by
  obtain ⟨z,hx,hy⟩ := p
  exact ⟨z,h hx,hy.mono h⟩
theorem Safe.mono (s : Safe G) (h : H ≤ G) : Safe H := by
  intro a b x y z r xa xb ya yb ne xz yz
  exact s (h r) (h xa) (h xb) (h ya) (h yb) ne (h xz) (h yz)

/-- Constraints imposed on the left graph by the right graph. -/
structure Avoid (G H : SimpleGraph V) : Prop where
  edge : ∀ ⦃x y⦄, G.Adj x y → ¬ EE H x y
  page : ∀ ⦃x y⦄, D G x y → ¬ EE H x y
  path : ∀ ⦃x y⦄, G.Adj x y → ¬ ED H x y

theorem Avoid.mono (w : Avoid G H) (g : G' ≤ G) (h : H' ≤ H) : Avoid G' H' :=
  ⟨fun _ _ p q => w.edge (g p) (q.mono h),
   fun _ _ p q => w.page (p.mono g) (q.mono h),
   fun _ _ p q => w.path (g p) (q.mono h)⟩

theorem Avoid.triangle (g : Avoid G H) (h : Avoid H G)
    (r : G.Adj a b) (xa : (G ⊔ H).Adj x a) (xb : (G ⊔ H).Adj x b) :
    G.Adj x a ∧ G.Adj x b := by
  rcases xa with xa | xa <;> rcases xb with xb | xb
  · exact ⟨xa,xb⟩
  · exact (h.edge xb ⟨a,xa,r.symm⟩).elim
  · exact (h.edge xa ⟨b,xb,r⟩).elim
  · exact (g.edge r ⟨x,xa.symm,xb.symm⟩).elim

theorem Avoid.pages (g : Avoid G H) (h : Avoid H G)
    (r : G.Adj a b) (p : Pages (G ⊔ H) a b x y) : Pages G a b x y :=
  let hx := g.triangle h r p.xa p.xb
  let hy := g.triangle h r p.ya p.yb
  ⟨r,hx.1,hx.2,hy.1,hy.2,p.ne⟩

theorem Avoid.common (g : Avoid G H) (h : Avoid H G)
    (s : Safe G) (r : G.Adj a b) (p : Pages (G ⊔ H) a b x y)
    (xz : (G ⊔ H).Adj x z) (yz : (G ⊔ H).Adj y z) : z = a ∨ z = b := by
  have u := g.pages h r p
  rcases xz with xz | xz <;> rcases yz with yz | yz
  · exact s r u.xa u.xb u.ya u.yb u.ne xz yz
  · exact (h.path yz.symm ⟨x,xz.symm,u.swap.d⟩).elim
  · exact (h.path xz.symm ⟨y,yz.symm,u.d⟩).elim
  · exact (g.page u.d ⟨z,xz,yz⟩).elim

theorem Safe.join (s : Safe G) (t : Safe H) (g : Avoid G H) (h : Avoid H G) :
    Safe (G ⊔ H) := by
  intro a b x y z r xa xb ya yb ne xz yz
  have p : Pages (G ⊔ H) a b x y := ⟨r,xa,xb,ya,yb,ne⟩
  rcases r with r | r
  · exact g.common h s r p xz yz
  · rw [sup_comm] at p xz yz
    exact h.common g t r p xz yz

def NoTri (G : SimpleGraph V) : Prop := ∀ ⦃x y⦄, G.Adj x y → ¬ EE G x y

theorem NoTri.empty (h : NoTri G) : ¬ D G x y := by
  rintro ⟨a,b,p⟩
  exact h p.root ⟨x,p.xa.symm,p.xb.symm⟩

theorem NoTri.safe (h : NoTri G) : Safe G := by
  intro a b x y z r xa xb
  exact (h r ⟨x,xa.symm,xb.symm⟩).elim

/-- Constraints generated by the candidate predicate and the two forbidden
local patterns. -/
structure Supplement (G B : SimpleGraph V) : Prop where
  candidate : ∀ ⦃x y⦄, B.Adj x y → ¬ EE G x y ∧ ¬ ED G x y
  avoid_pair : ∀ ⦃x y⦄, G.Adj x y ∨ D G x y → ¬ EE B x y
  avoid_triangle : NoTri B

namespace Supplement
variable {B : SimpleGraph V} (u : Supplement G B)
include u

theorem forward : Avoid G B :=
  ⟨fun _ _ p => u.avoid_pair (.inl p),fun _ _ p => u.avoid_pair (.inr p),
    by rintro _ _ _ ⟨_,_,d⟩; exact u.avoid_triangle.empty d⟩

theorem backward : Avoid B G :=
  ⟨fun _ _ p => (u.candidate p).1,fun _ _ p => (u.avoid_triangle.empty p).elim,
    fun _ _ p => (u.candidate p).2⟩

theorem safe (s : Safe G) : Safe (G ⊔ B) :=
  s.join u.avoid_triangle.safe u.forward u.backward

theorem pages (p : Pages (G ⊔ B) a b x y) : Pages G a b x y := by
  rcases p.root with r | r
  · exact u.forward.pages u.backward r p
  · rw [sup_comm] at p
    exact (u.avoid_triangle.empty (u.backward.pages u.forward r p).d).elim

theorem eqD : D (G ⊔ B) x y ↔ D G x y := by
  constructor
  · rintro ⟨a,b,p⟩
    exact (u.pages p).d
  · exact fun d => d.mono le_sup_left

end Supplement

/-- Enough of the blocking predicate for safety, computed before deletion. -/
structure Blocks (G : SimpleGraph V) (O : V → V → Prop) : Prop where
  pair : ∀ ⦃x y⦄, x ≠ y → EE G x y → O x y
  path : ∀ ⦃x y⦄, x ≠ y → ED G x y → O x y

structure Retains (G R : SimpleGraph V) (O : V → V → Prop) : Prop where
  sub : R ≤ G
  edge : ∀ ⦃x y⦄, R.Adj x y → ¬ O x y
  page : ∀ ⦃x y⦄, D R x y → ¬ O x y

theorem Retains.avoids {O : V → V → Prop} (g : Retains G G' O) (h : Blocks H O) :
    Avoid G' H :=
  ⟨fun _ _ p q => g.edge p (h.pair p.ne q),fun _ _ p q => g.page p (h.pair p.ne q),
   fun _ _ p q => g.edge p (h.path p.ne q)⟩

theorem Safe.interlace {O P : V → V → Prop} (s : Safe G) (t : Safe H)
    (g : Blocks G O) (h : Blocks H P) (r : Retains G G' P) (w : Retains H H' O) :
    Safe (G' ⊔ H') :=
  (s.mono r.sub).join (t.mono w.sub) ((r.avoids h).mono le_rfl w.sub)
    ((w.avoids g).mono le_rfl r.sub)

end PL567
end

section
/- Parameters from P. Liu, 13 December 2026, Erdős 567, equations (5), (6).
   We only need an unbounded ratio along the chosen sequence. -/

namespace PL567.Scale
noncomputable section
open Filter

def eta : ℝ := 1/100000
def gamma : ℝ := 1/10000
def a : ℝ := (1/10 + eta - gamma) / 24
def delta : ℝ := 5/10000
def b (q : ℕ) := q ^ 24
def M (q : ℕ) := (b q) ^ 3
def n (q : ℕ) := q ^ 600
def N (q : ℕ) := n q * M q
def x (q : ℕ) := (q:ℝ) ^ ((336:ℝ) - eta)
def t (q : ℕ) := ⌈x q⌉₊
def h (q : ℕ) := ⌊(t q:ℝ) / (q:ℝ)^5⌋₊
def d (q : ℕ) := (q:ℝ) ^ ((2881:ℝ) / 10)
def D0 (q : ℕ) := (q:ℝ) * d q
def activation (q : ℕ) := (q:ℝ) ^ (-a)
def supp (q : ℕ) := (q:ℝ)^6 / (t q:ℝ)

theorem M_eq (q : ℕ) : M q = q ^ 72 := by
  unfold M b
  rw [← pow_mul]

theorem N_eq (q : ℕ) : N q = q ^ 672 := by
  unfold N n
  rw [M_eq, ← pow_add]

theorem x_le (q : ℕ) : x q ≤ (t q:ℝ) := Nat.le_ceil _

theorem t_lt (q : ℕ) : (t q:ℝ) < x q + 1 :=
  Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)

variable {q : ℕ}

lemma x_ge_q (hq : 1 ≤ q) : (q:ℝ) ≤ x q := by
  change (q:ℝ) ≤ (q:ℝ) ^ ((336:ℝ) - eta)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ q by exact_mod_cast hq) (show (1:ℝ) ≤ (336:ℝ) - eta by norm_num [eta])

lemma t_le_two (hq : 1 ≤ q) : (t q:ℝ) ≤ 2 * x q := by
  linarith only [t_lt q,x_ge_q hq,show (1:ℝ) ≤ q by exact_mod_cast hq]

theorem D0_eq (hq : 0 < q) : D0 q = (q:ℝ)^((2891:ℝ)/10) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [D0,d,show (2891:ℝ)/10 = (2881:ℝ)/10 + 1 by norm_num,Real.rpow_add_one hp.ne',mul_comm]

theorem collision (hq : 0 < q) :
    D0 q ^ 2 / (n q:ℝ) = (q:ℝ)^((-218:ℝ)/10) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold n
  rw [D0_eq hq,Nat.cast_pow,←Real.rpow_mul_natCast hp.le,←Real.rpow_sub_natCast hp.ne']
  congr 1
  norm_num

theorem shadow (hq : 1 ≤ q) :
    D0 q * (b q:ℝ)^2 ≤ (t q:ℝ) * (q:ℝ)^((111:ℝ)/100) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (x_le q) (Real.rpow_nonneg hp.le _))
  unfold b x
  rw [D0_eq hq,Nat.cast_pow,←pow_mul,←Real.rpow_add_natCast hp.ne',←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  norm_num [eta]

theorem active (hq : 0 < q) :
    d q * (b q:ℝ)^2 * activation q ^ 24 = x q * (q:ℝ)^gamma := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold d b activation x
  rw [Nat.cast_pow,←pow_mul,←Real.rpow_add_natCast hp.ne',←Real.rpow_mul_natCast hp.le,
      ←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1
  norm_num [eta,gamma,a]

theorem quadratic (hq : 0 < q) :
    (N q:ℝ) = (q:ℝ)^(2*eta) * x q * x q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold x
  rw [N_eq,Nat.cast_pow,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_natCast _ 672]
  congr 1
  norm_num [eta]

theorem gap (C : ℕ) : ∀ᶠ q : ℕ in atTop, 2 ≤ t q ∧ C * t q * t q < N q := by
  have hlim : Tendsto (fun q : ℕ => (q:ℝ) ^ (2*eta)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [eta] : 0 < 2*eta)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (eventually_gt_atTop (4 * (C:ℝ)))]
    with q hq hg
  have h1 : 1 ≤ q := by omega
  have h2 : (2:ℝ) ≤ x q := le_trans (by exact_mod_cast hq : (2:ℝ) ≤ q) (x_ge_q h1)
  have hx : 0 < x q := by linarith only [h2]
  constructor
  · exact_mod_cast h2.trans (x_le q)
  · suffices h : (C:ℝ) * t q * t q < N q by exact_mod_cast h
    rw [quadratic h1]
    calc
      _ ≤ (C:ℝ) * (2 * x q) * (2 * x q) := by gcongr <;> exact t_le_two h1
      _ = 4 * (C:ℝ) * x q * x q := by ring
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hg hx) hx


open scoped Topology

theorem x_atTop : Tendsto x atTop atTop :=
  (tendsto_rpow_atTop (by norm_num [eta] : 0 < (336:ℝ)-eta)).comp tendsto_natCast_atTop_atTop

theorem t_atTop : Tendsto t atTop atTop := tendsto_nat_ceil_atTop.comp x_atTop

theorem active_ratio : Tendsto
    (fun q : ℕ => d q * (b q:ℝ)^2 * activation q ^ 24 / (t q:ℝ) / (q:ℝ)^gamma)
    atTop (𝓝 1) := by
  have h₁ : Tendsto (fun q => (t q:ℝ) / x q) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp x_atTop
  have h₂ := h₁.inv₀ one_ne_zero
  rw [inv_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hg : 0 < (q:ℝ)^gamma := Real.rpow_pos_of_pos (by exact_mod_cast hq) _
  rw [active hq,inv_div,div_right_comm,mul_div_cancel_right₀ _ hg.ne']

theorem seed_atTop : Tendsto (fun j : ℕ => 2 * (2 ^ j : ℕ) ^ 144) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun j : ℕ => 2 ^ j) ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ)))
  intro j
  exact (Nat.le_self_pow (by decide : 144 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem seed_gap (C : ℕ) : ∀ᶠ j : ℕ in atTop,
    let q := 2 * (2 ^ j : ℕ) ^ 144
    2 ≤ t q ∧ C * t q * t q < N q :=
  seed_atTop.eventually (gap C)

end
end PL567.Scale
end

section
/- Independent formal proof following the geometric setup in Sec. 4.1 of
   Peilin Liu, A superquadratic Ramsey lower bound for the single-edge
   subdivision of K4 (13 Dec 2026). The separated-rank induction below
   avoids the extension field, binary expansion and valuation estimates. -/
namespace PL567.Geo
open Finset
open scoped Classical
variable {K : Type} [Field K] [CharP K 2]

abbrev Cell (K : Type) := Fin 4 → K

def Good (β : K) : Prop := ∀ z : K, z^2 + z ≠ β

def R (β z t : K) := z^2 + z*t + β*t^2

def Q (β : K) (x : Cell K) := x 0 * x 1 + R β (x 2) (x 3)

def Flat (β : K) (S : Finset (Cell K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Q β (x-y) = 0

theorem good_exists (K : Type) [Field K] [CharP K 2] [Finite K] : ∃ β : K, Good β := by
  by_contra h
  have hs : Function.Surjective (fun z : K => z^2 + z) := by
    intro y
    by_contra hy
    exact h ⟨y, fun z hz => hy ⟨z, hz⟩⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  exact zero_ne_one (hi (a₁ := 0) (a₂ := 1) (by simp [CharTwo.add_self_eq_zero]))

theorem anisotropic {β z t : K} (hg : Good β) (h : R β z t = 0) : z = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · exact ⟨by simpa [R,ht,sq_eq_zero_iff] using h, ht⟩
  · exfalso
    apply hg (z/t)
    have he := CharTwo.add_eq_zero.mp h
    field_simp
    simpa [mul_add,sq,mul_comm,mul_left_comm,mul_assoc] using he

def P (x y : Cell K) := x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

theorem R_sub (β z t u v : K) :
    R β (z-u) (t-v) = R β z t + R β u v + z*v + t*u := by
  simp only [R,CharTwo.sub_eq_add,add_sq,CharTwo.two_eq_zero]
  ring

theorem Q_sub (β : K) (x y : Cell K) :
    Q β (x-y) = Q β x + Q β y + P x y := by
  simp only [Q, P, Pi.sub_apply, R, CharTwo.sub_eq_add, add_sq, CharTwo.two_eq_zero]
  ring

omit [CharP K 2] in
theorem Q_smul (β a : K) (x : Cell K) : Q β (a • x) = a^2 * Q β x := by
  simp only [Q, R, Pi.smul_apply, smul_eq_mul]
  ring

theorem Q_symm (β : K) (x y : Cell K) : Q β (x-y) = Q β (y-x) := by
  rw [Q_sub, Q_sub]
  unfold P
  ring

theorem null_last {β : K} (hg : Good β) {v : Cell K} (h : Q β v = 0) (h0 : v 0 = 0) :
    v 2 = 0 ∧ v 3 = 0 := by
  apply anisotropic hg
  simpa only [Q,h0,zero_mul,zero_add] using h

theorem null_dichotomy {β : K} (hg : Good β) {v : Cell K} (h : Q β v = 0)
    (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_cases h0 : v 0 = 0
  · right
    intro h1
    obtain ⟨h2,h3⟩ := null_last hg h h0
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exact .inl h0

/-- Two nonzero null directions with zero polar pairing must be proportional. -/
theorem aligned {β : K} (hg : Good β) {v w : Cell K}
    (hv : v ≠ 0) (h₁ : Q β v = 0) (h₂ : Q β w = 0) (h₃ : Q β (w-v) = 0) :
    ∃ c : K, w = c • v := by
  have hp : P w v = 0 := by simpa only [Q_sub, h₁,h₂, zero_add] using h₃
  by_cases h0 : v 0 = 0
  · obtain ⟨h2,h3⟩ := null_last hg h₁ h0
    have h1 : v 1 ≠ 0 := (null_dichotomy hg h₁ hv).resolve_left (not_not.mpr h0)
    have hw : w 0 = 0 := by
      apply (mul_eq_zero.mp (show w 0 * v 1 = 0 from ?_)).resolve_right h1
      simpa [P,h0,h2,h3] using hp
    obtain ⟨hw2,hw3⟩ := null_last hg h₂ hw
    refine ⟨w 1 / v 1, ?_⟩
    funext i
    fin_cases i <;> simp [h0,h2,h3,hw,hw2,hw3,div_mul_cancel₀ _ h1]
  · let c := w 0 / v 0
    let u := w - c • v
    have hpu : P u v = 0 := by
      calc
        P u v = P w v - 2*c*(v 0*v 1+v 2*v 3) := by
          simp only [P,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
          ring
        _ = 0 := by simp [hp,CharTwo.two_eq_zero]
    have hu : Q β u = 0 := by
      have h : P w (c • v) = c * P w v := by
        simp only [P, Pi.smul_apply,smul_eq_mul]
        ring
      simp only [u,Q_sub,Q_smul,h,h₁,h₂,hp,mul_zero,zero_add]
    have hu0 : u 0 = 0 := by simp [u,c,div_mul_cancel₀ _ h0]
    obtain ⟨hu2,hu3⟩ := null_last hg hu hu0
    have hu1 : u 1 = 0 := by
      apply (mul_eq_zero.mp (show u 1 * v 0 = 0 from ?_)).resolve_right h0
      simpa [P,hu0,hu2,hu3] using hpu
    refine ⟨c,sub_eq_zero.mp (show u = 0 from ?_)⟩
    funext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3

def CoordInj (k : Fin 4) (S : Finset (Cell K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x k = y k → x = y

theorem coord_inj {β : K} (hg : Good β) {S : Finset (Cell K)} (h : Flat β S) :
    CoordInj 0 S ∨ CoordInj 1 S := by
  by_cases h0 : CoordInj 0 S
  · exact .inl h0
  right
  unfold CoordInj at h0
  push Not at h0
  obtain ⟨x,hx,y,hy,hxy,hne⟩ := h0
  have same (p : Cell K) (hp : p ∈ S) : p 0 = y 0 := by
    have ht : Q β ((p-y)-(x-y)) = 0 := by
      rw [sub_sub_sub_cancel_right]; exact h p hp x hx
    obtain ⟨c,hc⟩ := aligned hg (sub_ne_zero.mpr hne) (h x hx y hy) (h p hp y hy) ht
    have hh := congrFun hc 0
    exact sub_eq_zero.mp (by simpa [hxy] using hh : p 0 - y 0 = 0)
  intro p hp z hz he
  by_contra hn
  rcases null_dichotomy hg (h p hp z hz) (sub_ne_zero.mpr hn) with h1|h1
  · exact h1 (sub_eq_zero.mpr ((same p hp).trans (same z hz).symm))
  · exact h1 (sub_eq_zero.mpr he)

abbrev Dir (K : Type) [Field K] := Kˣ × K

def dir (β : K) (d : Dir K) : Cell K :=
  ![(d.1 : K), R β d.2 1 / (d.1 : K), d.2, 1]

def trace (β : K) (d : Dir K) (p : Cell K) (l : K) : Cell K :=
  p + (l - p 3) • dir β d

omit [CharP K 2] in
theorem card_dir (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (Dir K) = Fintype.card K * (Fintype.card K - 1) := by
  rw [Fintype.card_prod,Fintype.card_units,mul_comm]

omit [CharP K 2] in
@[simp] theorem dir_last (β : K) (d : Dir K) : dir β d 3 = (1 : K) := rfl

theorem dir_null (β : K) (d : Dir K) : Q β (dir β d) = 0 := by
  change ((d.1 : K) * (R β d.2 1 / (d.1 : K)) + R β d.2 1) = 0
  rw [mul_div_cancel₀ _ d.1.ne_zero,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
@[simp] theorem trace_last (β : K) (d : Dir K) (p : Cell K) (l : K) :
    trace β d p l 3 = l := by simp [trace]

omit [CharP K 2] in
@[simp] theorem trace_self (β : K) (d : Dir K) (p : Cell K) :
    trace β d p (p 3) = p := by simp [trace]

omit [CharP K 2] in
theorem trace_diff (β : K) (d : Dir K) (p : Cell K) (l : K) :
    trace β d p l - p = (l - p 3) • dir β d := by simp [trace]

omit [CharP K 2] in
theorem trace_trace (β : K) (d : Dir K) (p : Cell K) (l m : K) :
    trace β d (trace β d p l) m = trace β d p m := by
  rw [trace,trace_last,trace,trace,add_assoc,←add_smul]
  congr 2
  ring

theorem trace_null (β : K) (d : Dir K) (p : Cell K) (l m : K) :
    Q β (trace β d p l - trace β d p m) = 0 := by
  rw [← trace_trace β d p m l,trace_diff,Q_smul,dir_null,mul_zero]

omit [CharP K 2] in
theorem trace_inj {β : K} {p : Cell K} {l : K} (h : l ≠ p 3) :
    Function.Injective (fun d => trace β d p l) := by
  intro d e he
  have hd : dir β d = dir β e := by
    exact (smul_right_injective (Cell K) (sub_ne_zero.mpr h)) (add_left_cancel he)
  exact Prod.ext (Units.ext (congrFun hd 0)) (congrFun hd 2)

theorem unique_trace {β : K} (hg : Good β) {p q : Cell K} (h : Q β (q - p) = 0)
    (hne : q 3 ≠ p 3) : ∃! d : Dir K, q = trace β d p (q 3) := by
  let a := q 3 - p 3
  let v := a⁻¹ • (q-p)
  have ha : a ≠ 0 := sub_ne_zero.mpr hne
  have hv : Q β v = 0 := by rw [Q_smul,h,mul_zero]
  have h3 : v 3 = 1 := inv_mul_cancel₀ ha
  have h0 : v 0 ≠ 0 := fun he => one_ne_zero (h3.symm.trans (null_last hg hv he).2)
  let d : Dir K := (Units.mk0 (v 0) h0,v 2)
  have h1 : v 1 = R β (v 2) 1 / v 0 := by
    apply (eq_div_iff h0).mpr
    rw [mul_comm,←h3]
    exact CharTwo.add_eq_zero.mp hv
  have hd : v = dir β d := by
    funext i
    fin_cases i
    · rfl
    · exact h1
    · rfl
    · exact h3
  have he : q = trace β d p (q 3) := by
    rw [trace,←hd]
    change q = p + a • (a⁻¹ • (q-p))
    rw [smul_inv_smul₀ ha, add_sub_cancel]
  exact ⟨d,he,fun e he' => trace_inj hne (he'.symm.trans he)⟩

theorem common_trace {β : K} (hg : Good β) {p r : Cell K} {d : Dir K} {l : K}
    (hne : l ≠ p 3) (h : Q β (r - p) = 0) (hr : Q β (r - trace β d p l) = 0) :
    r = trace β d p (r 3) := by
  have hv : trace β d p l ≠ p := fun he => hne ((trace_last β d p l).symm.trans (congrFun he 3))
  have h₁ : Q β (trace β d p l - p) = 0 := by rw [trace_diff,Q_smul,dir_null,mul_zero]
  have h₃ : Q β ((r-p) - (trace β d p l - p)) = 0 := by
    rw [sub_sub_sub_cancel_right]; exact hr
  obtain ⟨c,hc⟩ := aligned hg (sub_ne_zero.mpr hv) h₁ h h₃
  rw [trace_diff, smul_smul] at hc
  have h3 : r 3 - p 3 = c * (l - p 3) := by simpa using congrFun hc 3
  rw [trace, h3, ← hc, add_sub_cancel]

end PL567.Geo
end

section
/- Finite Bernoulli calculus for Erdős 567, Peilin Liu 2026-12-13 §3.2.
   Positive correlation of decreasing events replaces the LLL calculation. -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {s t I : Finset ι} {p : ι → ℝ} {a : ι}

def Valid (p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

def weight (s : Finset ι) (p : ι → ℝ) (t : Finset ι) : ℝ :=
  ∏ i ∈ s, (if i ∈ t then p i else 1 - p i)

def avg (s : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, weight s p t * f t

def pr (s : Finset ι) (p : ι → ℝ) (A : Finset ι → Prop) : ℝ :=
  avg s p fun t => if A t then 1 else 0

def localOn (I : Finset ι) (A : Finset ι → Prop) : Prop :=
  ∀ i, i ∉ I → ∀ t, A (insert i t) ↔ A t

def avoid (F : Finset (Finset ι)) (t : Finset ι) : Prop :=
  ∀ b ∈ F, ¬ b ⊆ t

def cond (s : Finset ι) (p : ι → ℝ) (F : Finset (Finset ι)) (A : Finset ι → Prop) : ℝ :=
  pr s p (fun t => A t ∧ avoid F t) / pr s p (avoid F)

lemma weight_nn (hp : Valid p) (s t : Finset ι) : 0 ≤ weight s p t := by
  unfold weight
  exact prod_nonneg fun i _ => iteInduction (fun _ => (hp i).1) (fun _ => sub_nonneg.mpr (hp i).2)

lemma avg_empty (p : ι → ℝ) (f : Finset ι → ℝ) :
    avg ∅ p f = f ∅ := by simp [avg,weight]

lemma avg_insert (ha : a ∉ s) (p : ι → ℝ) (f : Finset ι → ℝ) :
    avg (insert a s) p f =
      (1-p a)*avg s p f + p a * avg s p (fun t => f (insert a t)) := by
  unfold avg
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    simp only [weight,prod_insert ha,ite_eq_right hat,mul_assoc]
  · apply sum_congr rfl
    intro t _
    have eq : weight s p (insert a t) = weight s p t := by
      apply prod_congr rfl
      intro i hi
      have h : i ≠ a := fun e => ha (e ▸ hi)
      simp [h]
    rw [show weight (insert a s) p (insert a t) = p a * weight s p (insert a t) by
      simp [weight,ha],eq,mul_assoc]

lemma pr_empty (p : ι → ℝ) (A : Finset ι → Prop) :
    pr ∅ p A = if A ∅ then 1 else 0 := avg_empty _ _

lemma pr_insert (ha : a ∉ s) (p : ι → ℝ) (A : Finset ι → Prop) :
    pr (insert a s) p A =
      (1-p a)*pr s p A + p a * pr s p (fun t => A (insert a t)) := avg_insert ha _ _

lemma pr_true (s : Finset ι) (p : ι → ℝ) : pr s p (fun _ => True) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [pr_empty]
  | @insert a s ha ih => rw [pr_insert ha,ih]; ring

lemma pr_nn (hp : Valid p) (s : Finset ι) (A : Finset ι → Prop) : 0 ≤ pr s p A := by
  refine sum_nonneg fun t _ => mul_nonneg (weight_nn hp s t) ?_
  by_cases h : A t <;> simp [h]

lemma pr_mono (hp : Valid p) {A B : Finset ι → Prop} (h : ∀ t ⊆ s, A t → B t) :
    pr s p A ≤ pr s p B := by
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (weight_nn hp s t)
  have hu := h t (mem_powerset.mp ht)
  by_cases hx : A t
  · simp [hx,hu hx]
  · by_cases hy : B t <;> simp [hx,hy]

lemma pr_add_not (s : Finset ι) (p : ι → ℝ) (A : Finset ι → Prop) :
    pr s p A + pr s p (fun t => ¬ A t) = 1 := by
  conv => rhs; rw [← pr_true s p]
  unfold pr avg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : A t <;> simp [h]

lemma pr_split (s : Finset ι) (p : ι → ℝ) (A B : Finset ι → Prop) :
    pr s p (fun t => A t ∧ B t) + pr s p (fun t => ¬ A t ∧ B t) = pr s p B := by
  unfold pr avg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : A t <;> simp [h]

lemma avg2_assoc {u x y z w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : y ≤ x) (hz : w ≤ z) :
    ((1-u)*x+u*y)*((1-u)*z+u*w) ≤ (1-u)*(x*z)+u*(y*w) := by
  have h := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu'))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz))
  linarith only [h]

lemma harris (hp : Valid p) (s : Finset ι) {A B : Finset ι → Prop}
    (ha : Antitone A) (hb : Antitone B) :
    pr s p A * pr s p B ≤ pr s p (fun t => A t ∧ B t) := by
  induction s using Finset.induction_on generalizing A B with
  | empty => by_cases u : A ∅ <;> by_cases v : B ∅ <;> simp [pr_empty,u,v]
  | @insert i s hi ih =>
    rw [pr_insert hi,pr_insert hi,pr_insert hi]
    refine (avg2_assoc (hp i).1 (hp i).2 ?_ ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih ha hb) (sub_nonneg.mpr (hp i).2))
        (mul_le_mul_of_nonneg_left (ih ?_ ?_) (hp i).1))
    · exact pr_mono hp fun t _ => ha (Finset.subset_insert i t)
    · exact pr_mono hp fun t _ => hb (Finset.subset_insert i t)
    · exact fun _ _ h => ha (Finset.insert_subset_insert i h)
    · exact fun _ _ h => hb (Finset.insert_subset_insert i h)

omit [DecidableEq ι] in
lemma avoid_down (F : Finset (Finset ι)) : Antitone (avoid F) := by
  intro t u h hu b hb hbt
  exact hu b hb (hbt.trans h)

lemma cond_increasing (hp : Valid p) (s : Finset ι) (F : Finset (Finset ι))
    {A : Finset ι → Prop} (ha : Monotone A) : cond s p F A ≤ pr s p A := by
  by_cases hz : pr s p (avoid F) = 0
  · simpa [cond,hz] using pr_nn hp s A
  apply (div_le_iff₀ ((pr_nn hp s (avoid F)).lt_of_ne (Ne.symm hz))).mpr
  have hc := harris hp s (A := fun t => ¬ A t) (fun _ _ h => mt (ha h)) (avoid_down F)
  have ht := congrArg (· * pr s p (avoid F)) (pr_add_not s p A)
  linarith only [hc,ht,pr_split s p A (avoid F)]

lemma pr_indep (s : Finset ι) (p : ι → ℝ) {A B : Finset ι → Prop}
    (h : ∀ i, (∀ t, A (insert i t) ↔ A t) ∨ (∀ t, B (insert i t) ↔ B t)) :
    pr s p (fun t => A t ∧ B t) = pr s p A * pr s p B := by
  induction s using Finset.induction_on generalizing A B with
  | empty => by_cases u : A ∅ <;> by_cases v : B ∅ <;> simp [pr_empty,u,v]
  | @insert i s hi ih =>
    have h' : ∀ j, (∀ t, A (insert i (insert j t)) ↔ A (insert i t)) ∨
        (∀ t, B (insert i (insert j t)) ↔ B (insert i t)) := by
      intro j
      rcases h j with hj | hj
      · exact Or.inl fun t => by rw [Finset.insert_comm]; exact hj _
      · exact Or.inr fun t => by rw [Finset.insert_comm]; exact hj _
    rw [pr_insert hi,pr_insert hi,pr_insert hi,ih h,ih (A:=fun t => A (insert i t))
      (B:=fun t => B (insert i t)) h']
    rcases h i with hA | hB
    · rw [show (fun t => A (insert i t)) = A from funext fun t => propext (hA t)]; ring
    · rw [show (fun t => B (insert i t)) = B from funext fun t => propext (hB t)]; ring

lemma pr_equiv {A B : Finset ι → Prop} (h : ∀ t ⊆ s, A t ↔ B t) :
    pr s p A = pr s p B := by
  exact sum_congr rfl fun t ht => by simp only [h t (mem_powerset.mp ht)]

def cost (s : Finset ι) (p : ι → ℝ) (b : Finset ι) : ℝ :=
  pr s p fun t => b ⊆ t

lemma cost_prod (hb : I ⊆ s) (p : ι → ℝ) : cost s p I = ∏ i ∈ I, p i := by
  unfold cost
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have h : I = ∅ := Finset.Subset.antisymm hb (Finset.empty_subset _)
    simp [h,pr_empty]
  | @insert i s hi ih =>
    rw [pr_insert hi]
    by_cases hu : i ∈ I
    · have he : I.erase i ⊆ s := by
        intro x hx
        exact (Finset.mem_insert.mp (hb (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have hz : pr s p (fun t => I ⊆ t) = 0 := by
        refine sum_eq_zero fun t ht => ?_
        have hn : ¬ I ⊆ t := fun h => hi (mem_powerset.mp ht (h hu))
        simp [hn]
      have hrel : pr s p (fun t => I ⊆ insert i t) = pr s p (fun t => I.erase i ⊆ t) := by
        refine pr_equiv fun t _ => ⟨fun hu x hx => ?_,fun he x hx => ?_⟩
        · exact (mem_insert.mp (hu (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
        · by_cases h : x = i
          · exact mem_insert.mpr (Or.inl h)
          · exact mem_insert.mpr (Or.inr (he (mem_erase.mpr ⟨h, hx⟩)))
      rw [hz,hrel,ih he,mul_zero,zero_add,Finset.mul_prod_erase I p hu]
    · have he : I ⊆ s := by
        intro x hx
        exact (mem_insert.mp (hb hx)).resolve_left (fun e => hu (e ▸ hx))
      have hrel : pr s p (fun t => I ⊆ insert i t) = pr s p (fun t => I ⊆ t) :=
        pr_equiv fun t _ => ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left
          (fun e => hu (e ▸ hx)),fun h => h.trans (Finset.subset_insert _ _)⟩
      rw [hrel,ih he]; ring

lemma cost_nn (hp : Valid p) (s b : Finset ι) : 0 ≤ cost s p b := pr_nn hp _ _

lemma exp_cost (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    1 ≤ Real.exp (2*u) * (1-u) := by
  have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*u)) (show 0 ≤ 1-u by linarith)
  nlinarith only [hx,mul_nonneg hu (sub_nonneg.mpr hv)]

variable {F : Finset (Finset ι)} {ξ : ℝ}

lemma pr_avoid_protect (hp : Valid p) (hsmall : ∀ b ∈ F, cost s p b ≤ 1/2)
    {A : Finset ι → Prop} (ha : Antitone A) :
    pr s p A ≤ Real.exp (2 * ∑ b ∈ F, cost s p b) * pr s p (fun t => A t ∧ avoid F t) := by
  induction F using Finset.induction_on with
  | empty => simp [avoid]
  | @insert b F hb ih =>
    have ih' := ih (fun c hc => hsmall c (mem_insert_of_mem hc))
    let D : Finset ι → Prop := fun t => A t ∧ avoid F t
    let C : Finset ι → Prop := fun t => ¬ b ⊆ t
    have hd : Antitone D := fun _ _ h hu => ⟨ha h hu.1, avoid_down F h hu.2⟩
    have hc : Antitone C := fun _ _ h hu ht => hu (ht.trans h)
    have he : pr s p C = 1 - cost s p b := by
      exact eq_sub_of_add_eq' (pr_add_not s p (fun t => b ⊆ t))
    have hr : pr s p (fun t => A t ∧ avoid (insert b F) t) = pr s p (fun t => D t ∧ C t) := by
      apply pr_equiv
      intro t _
      simp [D,C,avoid,and_comm,and_left_comm]
    rw [hr,sum_insert hb,mul_add,Real.exp_add,mul_comm (Real.exp (2 * cost s p b)),mul_assoc]
    refine ih'.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    calc
      pr s p D ≤ pr s p D * (Real.exp (2*cost s p b) * (1-cost s p b)) :=
        le_mul_of_one_le_right (pr_nn hp _ _) (exp_cost _ (cost_nn hp _ _) (hsmall b (mem_insert_self _ _)))
      _ = Real.exp (2*cost s p b) * (pr s p D * pr s p C) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harris hp s hd hc) (Real.exp_pos _).le

lemma pr_avoid_pos (hp : Valid p) (hsmall : ∀ b ∈ F, cost s p b ≤ 1/2) :
    0 < pr s p (avoid F) := by
  have hx := pr_avoid_protect hp hsmall (A:=fun _ => True) (fun _ _ _ _ => trivial)
  simp only [pr_true,true_and] at hx
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hx) (Real.exp_pos _).le

def Budget (s : Finset ι) (p : ι → ℝ) (F : Finset (Finset ι)) (ξ : ℝ) : Prop :=
  (∀ b ∈ F, b.Nonempty) ∧ ∀ i, ∑ b ∈ F with i ∈ b, cost s p b ≤ ξ * p i

lemma Budget.small (h : Budget s p F ξ) (hp : Valid p) (hξ : ξ ≤ 1/2) :
    ∀ b ∈ F, cost s p b ≤ 1/2 := by
  intro b hb
  obtain ⟨i, hi⟩ := h.1 b hb
  exact (single_le_sum (f:=cost s p) (fun c _ => cost_nn hp s c)
    (mem_filter.mpr ⟨hb,hi⟩)).trans ((h.2 i).trans
      ((mul_le_mul_of_nonneg_right hξ (hp i).1).trans
        (mul_le_of_le_one_right (by norm_num) (hp i).2)))

lemma Budget.touch (h : Budget s p F ξ) (hp : Valid p) (I : Finset ι) :
    ∑ b ∈ F with ¬ Disjoint I b, cost s p b ≤ ξ * ∑ i ∈ I, p i := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s:=I) fun i _ => h.2 i)
  simp_rw [sum_filter]
  rw [Finset.sum_comm (s:=I)]
  refine sum_le_sum fun b hb => ?_
  by_cases hu : Disjoint I b
  · simp only [hu,not_true_eq_false,ite_false]
    exact sum_nonneg fun i _ => iteInduction (fun _ => cost_nn hp s b) (fun _ => le_rfl)
  · obtain ⟨i,hi,hb'⟩ := Finset.not_disjoint_iff.mp hu
    simpa only [ite_eq_left hu, ite_eq_left hb'] using
      (single_le_sum (s:=I) (f:=fun i => if i ∈ b then cost s p b else 0)
        (fun i _ => iteInduction (fun _ => cost_nn hp s b) (fun _ => le_rfl)) hi)

lemma cond_local (hp : Valid p) (h : Budget s p F ξ) (hξ : ξ ≤ 1/2)
    {A : Finset ι → Prop} (ha : localOn I A) :
    cond s p F A ≤ pr s p A * Real.exp (2 * ξ * ∑ i ∈ I, p i) := by
  let G := F.filter (Disjoint I)
  let H := F.filter (fun b => ¬ Disjoint I b)
  have hind : pr s p (fun t => A t ∧ avoid G t) = pr s p A * pr s p (avoid G) := by
    apply pr_indep
    intro i
    by_cases hi : i ∈ I
    · right
      intro t
      refine ⟨fun ht b hb hu => ht b hb (hu.trans (subset_insert _ _)),fun ht b hb hu => ht b hb ?_⟩
      intro j hj
      exact (mem_insert.mp (hu hj)).resolve_left (fun e =>
        Finset.disjoint_left.mp (mem_filter.mp hb).2 hi (e ▸ hj))
    · exact Or.inl (ha i hi)
  have heq : (fun t => avoid G t ∧ avoid H t) = avoid F := by
    funext t
    apply propext
    constructor
    · intro ht b hb
      by_cases hd : Disjoint I b
      · exact ht.1 b (mem_filter.mpr ⟨hb,hd⟩)
      · exact ht.2 b (mem_filter.mpr ⟨hb,hd⟩)
    · intro ht
      exact ⟨fun b hb => ht b (mem_filter.mp hb).1,fun b hb => ht b (mem_filter.mp hb).1⟩
  have hcond := pr_avoid_protect hp (F:=H)
    (fun b hb => h.small hp hξ b (mem_filter.mp hb).1) (avoid_down G)
  rw [heq] at hcond
  apply (div_le_iff₀ (pr_avoid_pos hp (h.small hp hξ))).mpr
  rw [mul_assoc]
  calc
    _ ≤ pr s p (fun t => A t ∧ avoid G t) :=
      pr_mono hp fun t _ ht => ⟨ht.1,fun b hb => ht.2 b (mem_filter.mp hb).1⟩
    _ = _ := hind
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcond.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.touch hp I) (by norm_num)))
         (pr_nn hp s (avoid F)))) (pr_nn hp s A)

/-- Exponential moment on a subset of the trials. -/
lemma mgf (hp : Valid p) (s I : Finset ι) (r : ℝ) :
    avg s p (fun t => Real.exp (r * (t ∩ I).card)) ≤
      Real.exp ((Real.exp r - 1) * ∑ i ∈ s ∩ I, p i) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert i s hi ih =>
    rw [avg_insert hi]
    by_cases h : i ∈ I
    · have hs : i ∉ s ∩ I := fun hi' => hi (mem_inter.mp hi').1
      have eq : avg s p (fun t => Real.exp (r * ((insert i t) ∩ I).card)) =
          Real.exp r * avg s p (fun t => Real.exp (r * (t ∩ I).card)) := by
        unfold avg
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have ht' : i ∉ t ∩ I := fun hi' => hi (mem_powerset.mp ht (mem_inter.mp hi').1)
        dsimp only
        rw [insert_inter_of_mem h,card_insert_of_notMem ht',Nat.cast_add,Nat.cast_one,
          mul_add,mul_one,Real.exp_add]
        ring
      rw [eq,insert_inter_of_mem h,sum_insert hs,mul_add,Real.exp_add]
      calc
        _ = (p i * (Real.exp r - 1) + 1) *
              avg s p (fun t => Real.exp (r * (t ∩ I).card)) := by ring
        _ ≤ _ := mul_le_mul
          (by rw [mul_comm (p i)]; exact Real.add_one_le_exp _) ih
          (sum_nonneg fun t _ => mul_nonneg (weight_nn hp s t) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    · simp only [insert_inter_of_notMem h]
      linarith only [ih]

lemma exp_tail (hp : Valid p) (hI : I ⊆ s) {A : Finset ι → Prop} (r y : ℝ)
    (h : ∀ t ⊆ s, A t → y ≤ r * (t ∩ I).card) :
    pr s p A ≤ Real.exp ((Real.exp r - 1) * (∑ i ∈ I, p i) - y) := by
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  have hm := mgf hp s I r
  rw [inter_eq_right.mpr hI] at hm
  refine le_trans ?_ hm
  unfold pr avg
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nn hp s t)
  by_cases hu : A t
  · simp only [hu,ite_true,one_mul]
    exact Real.exp_le_exp.mpr (h t (mem_powerset.mp ht) hu)
  · simpa [hu] using (Real.exp_pos (r * (t ∩ I).card)).le

lemma pr_lower (hp : Valid p) (hI : I ⊆ s) :
    pr s p (fun t => ((t ∩ I).card : ℝ) < (∑ i ∈ I, p i) / 2) ≤
      Real.exp (-(∑ i ∈ I, p i) / 8) := by
  refine (exp_tail hp hI (-1) (-(∑ i ∈ I, p i) / 2)
    (fun t _ ht => (by linarith only [ht]))).trans (Real.exp_le_exp.mpr ?_)
  have h : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [Real.exp_one_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right h (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma pr_upper (hp : Valid p) (hI : I ⊆ s) {y : ℝ} (hy : 4 * ∑ i ∈ I, p i ≤ y) :
    pr s p (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/2) := by
  refine (exp_tail hp hI 1 y (fun t _ ht => (by simpa using ht))).trans (Real.exp_le_exp.mpr ?_)
  linarith only [hy,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma cond_lower (hp : Valid p) (h : Budget s p F ξ) (hξ : ξ ≤ 1/32) (hI : I ⊆ s) :
    cond s p F (fun t => ((t ∩ I).card : ℝ) < (∑ i ∈ I, p i) / 2) ≤
      Real.exp (-(∑ i ∈ I, p i) / 16) := by
  refine (cond_local hp h (by linarith only [hξ]) (I:=I)
    (fun i hi t => by simp only [insert_inter_of_notMem hi])).trans ?_
  refine (mul_le_mul_of_nonneg_right (pr_lower hp hI) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma cond_upper (hp : Valid p) (F : Finset (Finset ι)) (hI : I ⊆ s) {y : ℝ}
    (hy : 4 * ∑ i ∈ I, p i ≤ y) :
    cond s p F (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/2) := by
  refine le_trans (cond_increasing hp s F ?_) (pr_upper hp hI hy)
  intro t u h ht
  exact le_trans ht (Nat.cast_le.mpr (card_le_card (inter_subset_inter h (Subset.refl I))))

lemma pr_twice (hp : Valid p) (hI : I ⊆ s) {y : ℝ} (hy : 2 * ∑ i ∈ I, p i ≤ y) :
    pr s p (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/8) := by
  refine (exp_tail hp hI (1/2) (y/2) (fun t _ ht => (by linarith only [ht]))).trans
    (Real.exp_le_exp.mpr ?_)
  have h : Real.exp (1/2) ≤ 7/4 := by
    have hh : Real.exp (1/2) * Real.exp (1/2) < 3 := by
      rw [← Real.exp_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num]
      exact Real.exp_one_lt_three
    nlinarith only [hh]
  linarith only [hy,mul_le_mul_of_nonneg_right h (sum_nonneg (s:=I) fun i _ => (hp i).1)]

lemma cond_twice (hp : Valid p) (F : Finset (Finset ι)) (hI : I ⊆ s) {y : ℝ}
    (hy : 2 * ∑ i ∈ I, p i ≤ y) :
    cond s p F (fun t => y ≤ ((t ∩ I).card : ℝ)) ≤ Real.exp (-y/8) := by
  refine le_trans (cond_increasing hp s F ?_) (pr_twice hp hI hy)
  intro t u h ht
  exact le_trans ht (Nat.cast_le.mpr (card_le_card (inter_subset_inter h (Subset.refl I))))

lemma pr_union {κ : Type} (hp : Valid p) (s : Finset ι) (K : Finset κ)
    (A : κ → Finset ι → Prop) :
    pr s p (fun t => ∃ k ∈ K, A k t) ≤ ∑ k ∈ K, pr s p (A k) := by
  unfold pr avg
  rw [Finset.sum_comm (s:=K)]
  refine sum_le_sum fun t ht => ?_
  have hn : ∀ k ∈ K, 0 ≤ weight s p t * (if A k t then (1:ℝ) else 0) :=
    fun k _ => mul_nonneg (weight_nn hp s t) (by by_cases h : A k t <;> simp [h])
  by_cases hu : ∃ k ∈ K, A k t
  · obtain ⟨k,hk,ha⟩ := hu
    simpa [ha,show ∃ j ∈ K, A j t from ⟨k,hk,ha⟩] using single_le_sum hn hk
  · simpa [hu] using sum_nonneg hn

lemma cond_union {κ : Type} (hp : Valid p) (s : Finset ι) (F : Finset (Finset ι))
    (K : Finset κ) (A : κ → Finset ι → Prop) :
    cond s p F (fun t => ∃ k ∈ K, A k t) ≤ ∑ k ∈ K, cond s p F (A k) := by
  unfold cond
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pr_nn hp _ _))
  refine le_trans (pr_mono hp ?_) (pr_union hp s K (fun k t => A k t ∧ avoid F t))
  rintro t _ ⟨⟨k,hk,ha⟩,h⟩
  exact ⟨k,hk,ha,h⟩

lemma exists_avoid {κ : Type} (hp : Valid p) (h : Budget s p F ξ) (hξ : ξ ≤ 1/2)
    (K : Finset κ) (A : κ → Finset ι → Prop)
    (hsum : (∑ k ∈ K, cond s p F (A k)) < 1) :
    ∃ t ⊆ s, avoid F t ∧ ∀ k ∈ K, ¬ A k t := by
  by_contra hn
  have hz : pr s p (avoid F) ≤ pr s p (fun t => (∃ k ∈ K, A k t) ∧ avoid F t) := by
    refine pr_mono hp fun t ht h' => ⟨?_, h'⟩
    by_contra hno
    exact hn ⟨t,ht,h',fun k hk ha => hno ⟨k,hk,ha⟩⟩
  have hh := (cond_union hp s F K A).trans_lt hsum
  rw [cond, div_lt_iff₀ (pr_avoid_pos hp (h.small hp hξ)),one_mul] at hh
  exact hh.not_ge hz

end
end PL567
end

section
/- Finite probability distributions and elementary operations. -/
namespace PL567
open Finset
open scoped Classical
noncomputable section

structure Law (A : Type) [Fintype A] where
  prob : A → ℝ
  nn : ∀ a, 0 ≤ prob a
  mass : ∑ a, prob a = 1

namespace Law
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def E (D : Law A) (f : A → ℝ) : ℝ := ∑ a, D.prob a * f a

def P (D : Law A) (F : A → Prop) : ℝ := D.E fun a => if F a then 1 else 0

theorem E_const (D : Law A) (r : ℝ) : D.E (fun _ => r) = r := by
  rw [E,← sum_mul,D.mass,one_mul]

theorem E_add (D : Law A) (f g : A → ℝ) :
    D.E (fun a => f a + g a) = D.E f + D.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem E_scale (D : Law A) (c : ℝ) (g : A → ℝ) :
    D.E (fun a => c * g a) = c * D.E g := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm .. 

theorem E_mono {D : Law A} {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    D.E f ≤ D.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (D.nn _)

theorem E_comm (D : Law A) (M : Law B) (f : A → B → ℝ) :
    D.E (fun a => M.E (f a)) = M.E (fun b => D.E fun a => f a b) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm .. 

theorem P_nn (D : Law A) (F : A → Prop) : 0 ≤ D.P F :=
  sum_nonneg fun a _ => mul_nonneg (D.nn _) (by dsimp only; split <;> norm_num)

theorem P_le (D : Law A) (F : A → Prop) : D.P F ≤ 1 := by
  refine le_trans (E_mono (D:=D) (g:=fun _ => 1) ?_) (D.E_const 1).le
  intro a; split <;> norm_num

theorem P_mono {D : Law A} {F G : A → Prop} (h : ∀ a, F a → G a) :
    D.P F ≤ D.P G := by
  apply E_mono
  intro a
  by_cases h₁ : F a
  · simp [h₁,h a h₁]
  · by_cases h₂ : G a <;> simp [h₁,h₂]

theorem P_congr {D : Law A} {F G : A → Prop} (h : ∀ a, F a ↔ G a) :
    D.P F = D.P G := by rw [show F = G from funext (fun a => propext (h a))]

theorem P_true (D : Law A) : D.P (fun _ => True) = 1 := by simp [P,E_const]
theorem P_false (D : Law A) : D.P (fun _ => False) = 0 := by simp [P,E_const]

theorem P_or (D : Law A) (F G : A → Prop) :
    D.P (fun a => F a ∨ G a) ≤ D.P F + D.P G := by
  unfold P
  rw [← E_add]
  apply E_mono
  intro a
  by_cases h : F a <;> by_cases g : G a <;> norm_num [h,g]

theorem P_union {J : Type} (D : Law A) (X : Finset J) (F : J → A → Prop) :
    D.P (fun a => ∃ i ∈ X, F i a) ≤ ∑ i ∈ X, D.P (F i) := by
  induction X using Finset.induction_on with
  | empty => simp [P_false]
  | @insert i X hn ih =>
    rw [sum_insert hn]
    simp only [exists_mem_insert]
    exact (D.P_or _ _).trans (add_le_add le_rfl ih)

theorem P_const (D : Law A) (F : I → A → Prop) {b : ℝ} (h : ∀ i, D.P (F i) ≤ b) :
    D.P (fun a => ∃ i, F i a) ≤ (Fintype.card I:ℝ) * b := by
  have u := D.P_union univ F
  simp only [mem_univ,true_and] at u
  exact u.trans ((sum_le_sum fun i _ => h i).trans (by simp))

theorem P_compl (D : Law A) (F : A → Prop) :
    D.P F + D.P (fun a => ¬ F a) = 1 := by
  unfold P
  rw [← E_add]
  refine Eq.trans (congrArg D.E ?_) (D.E_const 1)
  funext a
  by_cases h : F a <;> simp [h]

theorem P_find (D : Law A) {F : A → Prop} (h : D.P F < 1) : ∃ a, ¬ F a := by
  by_contra! e
  have t : F = fun _ => True := by funext a; simp [e]
  rw [t,P_true] at h
  exact lt_irrefl _ h

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  prob _ := 1 / Fintype.card A
  nn _ := by positivity
  mass := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card A:ℝ) ≠ 0 := by positivity
    field_simp

theorem P_uniform (A : Type) [Fintype A] [Nonempty A] (F : A → Prop) :
    (uniform A).P F = ((univ.filter F).card:ℝ) / Fintype.card A := by
  unfold P E
  simp only [uniform,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

def prod (D : Law A) (M : Law B) : Law (A × B) where
  prob x := D.prob x.1 * M.prob x.2
  nn x := mul_nonneg (D.nn _) (M.nn _)
  mass := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,M.mass,mul_one,D.mass]

theorem E_prod (D : Law A) (M : Law B) (f : A × B → ℝ) :
    (D.prod M).E f = D.E (fun a => M.E fun b => f (a,b)) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [prod,mul_assoc,mul_sum]

theorem P_prod (D : Law A) (M : Law B) (F : A × B → Prop) :
    (D.prod M).P F = D.E (fun a => M.P fun b => F (a,b)) := E_prod .. 

theorem P_prod_left (D : Law A) (M : Law B) (F : A → Prop) :
    (D.prod M).P (fun a => F a.1) = D.P F := by
  rw [P_prod]
  unfold P
  congr 1
  funext a
  by_cases h : F a <;> simp [h,E_const]

theorem P_prod_right (D : Law A) (M : Law B) (F : B → Prop) :
    (D.prod M).P (fun a => F a.2) = M.P F := by rw [P_prod]; simp only [E_const]

def pi [DecidableEq I] (D : I → Law A) : Law (I → A) where
  prob f := ∏ i, (D i).prob (f i)
  nn f := prod_nonneg fun i _ => (D i).nn (f i)
  mass := by
    rw [← Fintype.prod_sum (fun i a => (D i).prob a)]
    simp [Law.mass]

theorem E_pi [DecidableEq I] (D : I → Law A) (g : I → A → ℝ) :
    (pi D).E (fun f => ∏ i, g i (f i)) = ∏ i, (D i).E (g i) := by
  unfold E
  simp only [pi,← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem P_pi [DecidableEq I] (D : I → Law A) (G : I → A → Prop) :
    (pi D).P (fun f => ∀ i, G i (f i)) = ∏ i, (D i).P (G i) := by
  unfold P
  rw [← E_pi D (fun i x => if G i x then 1 else 0)]
  congr 1
  funext f
  by_cases h : ∀ i, G i (f i)
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)

def coin (hp : Valid p) : Law (Finset ι) where
  prob t := if t ⊆ s then weight s p t else 0
  nn t := by split; exact weight_nn hp _ _; exact le_rfl
  mass := by
    have e : (univ.filter fun t : Finset ι => t ⊆ s) = s.powerset := by ext; simp
    rw [← sum_filter,e]
    simpa [pr,avg] using pr_true s p

theorem E_coin (hp : Valid p) (g : Finset ι → ℝ) : (coin s p hp).E g = avg s p g := by
  have e : (univ.filter fun t : Finset ι => t ⊆ s) = s.powerset := by ext; simp
  simp only [E,coin,ite_mul,zero_mul]
  rw [← sum_filter,e,avg]

theorem P_coin (hp : Valid p) (G : Finset ι → Prop) : (coin s p hp).P G = pr s p G :=
  E_coin ..

def given (F : Finset (Finset ι)) (hp : Valid p) (hs : ∀ b ∈ F, cost s p b ≤ 1/2) :
    Law (Finset ι) where
  prob t := if avoid F t then (coin s p hp).prob t / pr s p (avoid F) else 0
  nn t := by
    split
    · exact div_nonneg ((coin s p hp).nn _) (pr_nn hp _ _)
    · exact le_rfl
  mass := by
    have e := P_coin s p hp (avoid F)
    have v : (∑ t, if avoid F t then (coin s p hp).prob t else 0) = pr s p (avoid F) := by
      simpa only [P,E,mul_ite,mul_one,mul_zero] using e
    rw [← sum_filter,← sum_div]
    rw [← sum_filter] at v
    rw [v,div_self (pr_avoid_pos hp hs).ne']

theorem P_given (F : Finset (Finset ι)) (hp : Valid p) (hs : ∀ b ∈ F, cost s p b ≤ 1/2)
    (G : Finset ι → Prop) : (given s p F hp hs).P G = cond s p F G := by
  rw [cond,← P_coin s p hp]
  unfold P E
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  by_cases h : avoid F t <;> by_cases g : G t <;> simp [given,h,g]

end Law
end
end PL567
end

section
/- Uniform nonzero differences under independent random bijections.
   P. Liu, Erdős 567, Lemma 4.2. -/

namespace PL567.Layer
open Finset
open scoped Classical
noncomputable section

variable {S K : Type} [Fintype S] [Fintype K] [AddGroup K]
  {u v : S} {a b : K}

def choices (u v : S) (a : K) := univ.filter fun f : S ≃ K => f v - f u = a

lemma shift_count (u v : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    (choices u v a).card = (choices u v b).card := by
  let σ (f : S ≃ K) := Equiv.swap (a + f u) (b + f u)
  let g (f : S ≃ K) := f.trans (σ f)
  have fix (f : S ≃ K) : g f u = f u := by
    change σ f (f u) = f u
    apply Equiv.swap_apply_of_ne_of_ne
    · simpa [eq_comm] using ha
    · simpa [eq_comm] using hb
  have inv (f : S ≃ K) : g (g f) = f := by
    ext t
    change σ (g f) (σ f (f t)) = f t
    have e : σ (g f) = σ f := by unfold σ; rw [fix]
    rw [e]
    exact Equiv.swap_apply_self _ _ _
  refine card_bij' (fun f _ => g f) (fun f _ => g f) ?_ ?_ (fun f _ => inv f) (fun f _ => inv f)
  · intro f hf
    have e := sub_eq_iff_eq_add.mp (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [fix,sub_eq_iff_eq_add]
    change σ f (f v) = b + f u
    rw [e]
    exact Equiv.swap_apply_left _ _
  · intro f hf
    have e := sub_eq_iff_eq_add.mp (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [fix,sub_eq_iff_eq_add]
    change σ f (f v) = a + f u
    rw [e]
    exact Equiv.swap_apply_right _ _

lemma counts (hu : u ≠ v) (ha : a ≠ 0) :
    (Fintype.card K - 1) * (choices u v a).card = Fintype.card (S ≃ K) := by
  let E := univ.erase (0:K)
  have he : E.card = Fintype.card K - 1 := by
    unfold E
    rw [card_erase_of_mem (mem_univ _),card_univ]
  calc
    _ = ∑ b ∈ E, ∑ f : S ≃ K, if f v - f u = b then (1:ℕ) else 0 := by
      rw [← he,←smul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro b hb
      rw [sum_boole,Nat.cast_id]
      exact shift_count u v ha (mem_erase.mp hb).1
    _ = ∑ _ : S ≃ K, (1:ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      have hn : f v - f u ≠ 0 := sub_ne_zero.mpr (f.injective.ne hu.symm)
      simp [E,hn]
    _ = _ := by simp

end
end PL567.Layer
end

section
/- Probability of the difference constraints in P. Liu, Erdős 567, §4.3. -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

namespace Layer
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]

theorem uniform_pi (G : I → A → Prop) :
    (Law.uniform (I → A)).P (fun f => ∀ i, G i (f i)) =
      ∏ i, (Law.uniform A).P (G i) := by
  rw [←Law.P_pi (fun _ : I => Law.uniform A) G]
  unfold Law.P Law.E
  apply sum_congr rfl
  intro f _
  simp [Law.uniform,Law.pi]

variable {S K : Type} [Fintype S] [Fintype K] [AddGroup K]
  [Nonempty (S ≃ K)] {u v : S} {a : K}

theorem diff (hu : u ≠ v) (ha : a ≠ 0) (hk : 2 ≤ Fintype.card K) :
    (Law.uniform (S ≃ K)).P (fun f => f v - f u = a) =
      1 / ((Fintype.card K:ℝ) - 1) := by
  rw [Law.P_uniform]
  have h := congrArg (Nat.cast : ℕ → ℝ) (counts hu ha)
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at h
  have hm : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  have he : (0:ℝ) < Fintype.card (S ≃ K) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff he.ne' (by linarith : (Fintype.card K:ℝ)-1 ≠ 0),one_mul,mul_comm]
  unfold choices at h
  convert h using 2

theorem diff_le (hu : u ≠ v) (a : K) (hk : 2 ≤ Fintype.card K) :
    (Law.uniform (S ≃ K)).P (fun f => f v - f u = a) ≤ 2 / (Fintype.card K:ℝ) := by
  by_cases h : a = 0
  · subst a
    have hz : (fun f : S ≃ K => f v - f u = 0) = fun _ => False := by
      funext f
      simp [sub_eq_zero,hu.symm]
    rw [hz,Law.P_false]
    positivity
  · have hm : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
    rw [diff hu h hk,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [hm]

theorem prescribed (hu : u ≠ v) (δ : Fin 24 → K) (hk : 2 ≤ Fintype.card K) :
    (Law.uniform (Fin 24 → S ≃ K)).P (fun f => ∀ i, f i v - f i u = δ i)
      ≤ (2 / (Fintype.card K:ℝ))^24 := by
  rw [uniform_pi (fun i (e : S ≃ K) => e v - e u = δ i)]
  refine (prod_le_prod₀ (s:=univ) (fun i _ => Law.P_nn _ _) (fun i _ => diff_le hu (δ i) hk)).trans ?_
  simp [div_pow]
end Layer
end
end PL567
end

section
/- A deterministic replacement for sampling in P. Liu's Erdős 567 §§3.4, 5.1:
extract many distinct witnesses in a small rectangular submatrix, greedily.
No hypothesis of disjointness of its row and column sets is necessary. -/
open Finset
open scoped Classical
namespace PL567.Greedy

variable {U V W : Type} {k C : ℕ} {X : Finset U} {Y : Finset V}

theorem loss [DecidableEq W] (f : U → Finset W) (B : Finset W) (M : ℕ)
    (h : ∀ w, M * (X.filter fun x => w ∈ f x).card ≤ X.card) :
    M * ∑ x ∈ X, (B ∩ f x).card ≤ B.card * X.card := by
  have eq : ∀ x, (B ∩ f x).card = ∑ w ∈ B, if w ∈ f x then 1 else 0 := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
    congr 1
  simp_rw [eq]
  rw [sum_comm, mul_sum, show B.card * X.card = ∑ _ ∈ B, X.card by simp]
  apply sum_le_sum
  intro w _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact h w

theorem select [DecidableEq W] (k C L : ℕ) (f : U → Finset W) (hx : X.Nonempty)
    (small : ∀ x ∈ X, (f x).card ≤ L)
    (rare : ∀ w, 2*C*k * (X.filter fun x => w ∈ f x).card ≤ X.card)
    (many : L * X.card ≤ C * ∑ x ∈ X, (f x).card) :
    ∃ A ⊆ X, A.card ≤ k ∧ k*L ≤ 2*C*(A.biUnion f).card := by
  have main (n : ℕ) (hn : n ≤ k) :
      ∃ A ⊆ X, A.card ≤ n ∧ n*L ≤ 2*C*(A.biUnion f).card := by
    induction n with
    | zero => exact ⟨∅,empty_subset _,by simp⟩
    | succ n ih =>
      obtain ⟨A,sub,ac,ma⟩ := ih (by omega)
      let B := A.biUnion f
      have bc : B.card ≤ k*L := calc
        _ ≤ ∑ x ∈ A, (f x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ A, L := sum_le_sum fun x a => small x (sub a)
        _ = A.card*L := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      have drop := (loss f B _ rare).trans (Nat.mul_le_mul_right X.card bc)
      have split : (∑ x ∈ X, (B ∩ f x).card) + (∑ x ∈ X, (f x \ B).card) =
          ∑ x ∈ X, (f x).card := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [add_comm, inter_comm,card_sdiff_add_card_inter]
      rw [← split] at many
      have kp : 0 < k := by omega
      have drop' : 2*C*(∑ x ∈ X, (B ∩ f x).card) ≤ L * X.card := by
        apply Nat.le_of_mul_le_mul_left _ kp
        convert drop using 1 <;> ring
      have account : L * X.card ≤ 2*C*∑ x ∈ X, (f x \ B).card := by
        rw [mul_add] at many
        rw [mul_assoc] at drop' ⊢
        omega
      obtain ⟨x,hx',hg⟩ : ∃ x ∈ X, L ≤ 2*C*(f x \ B).card := by
        by_contra! h
        rw [mul_sum] at account
        have m := sum_lt_sum_of_nonempty hx h
        rw [show (∑ _ ∈ X, L) = L * X.card by simp [mul_comm]] at m
        exact m.not_ge account
      refine ⟨insert x A,insert_subset hx' sub,(card_insert_le ..).trans (by omega),?_⟩
      have eq : ((insert x A).biUnion f).card = (f x \ B).card + B.card := by
        rw [biUnion_insert]
        change (f x ∪ B).card = _
        exact (card_sdiff_add_card (f x) B).symm
      rw [eq,mul_add, Nat.succ_mul,add_comm]
      exact Nat.add_le_add hg ma
  exact main k le_rfl


noncomputable def tags (Y : Finset V) (f : V → Finset W) : Finset (V × W) :=
  Y.biUnion fun y => (f y).image (Prod.mk y)

theorem mem_tags {f : V → Finset W} {a : V × W} :
    a ∈ tags Y f ↔ a.1 ∈ Y ∧ a.2 ∈ f a.1 := by
  rcases a with ⟨y,w⟩
  simp [tags]

theorem card_tags (Y : Finset V) (f : V → Finset W) :
    (tags Y f).card = ∑ y ∈ Y, (f y).card := by
  unfold tags
  rw [card_biUnion]
  · exact sum_congr rfl fun y _ => card_image_of_injective _
      (fun _ _ e => congrArg Prod.snd e)
  · intro y _ z _ ne
    apply disjoint_left.mpr
    intro a hy hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    obtain ⟨w',_,he⟩ := mem_image.mp hz
    exact ne (congrArg Prod.fst he.symm)

noncomputable def pick (R : U → V → W → Prop) (x : U) (y : V) : Finset W :=
  if h : ∃ w, R x y w then {h.choose} else ∅

theorem pick_valid {R : U → V → W → Prop} {x : U} {y : V} {w : W}
    (h : w ∈ pick R x y) : R x y w := by
  unfold pick at h
  split at h
  · next hh => rw [mem_singleton.mp h]; exact hh.choose_spec
  · simp at h

theorem pick_card (R : U → V → W → Prop) (x : U) (y : V) :
    (pick R x y).card = if ∃ w, R x y w then 1 else 0 := by
  unfold pick
  split <;> simp_all

theorem pick_count (R : U → V → W → Prop) (X : Finset U) (Y : Finset V) :
    (∑ x ∈ X, (tags Y (pick R x)).card) =
    ((X ×ˢ Y).filter fun a => ∃ w, R a.1 a.2 w).card := by
  simp_rw [card_tags,pick_card]
  have h := sum_product X Y (fun p => if ∃ w, R p.1 p.2 w then 1 else (0:ℕ))
  refine h.symm.trans ?_
  rw [← sum_filter]
  simp

/-- Choose up to k rows and k columns witnessing at least k²/(4C) distinct
colors, when at least 1/C of the entries have some color. -/
theorem rectangle (k C : ℕ) (R : U → V → W → Prop) (hx : X.Nonempty) (hy : Y.Nonempty)
    (row : ∀ w, 4*C*k * (X.filter fun x => ∃ y, R x y w).card ≤ X.card)
    (col : ∀ w, 4*C*k * (Y.filter fun y => ∃ x, R x y w).card ≤ Y.card)
    (many : X.card * Y.card ≤ C * ((X ×ˢ Y).filter fun p => ∃ w, R p.1 p.2 w).card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, ∃ M : Finset W, A.card ≤ k ∧ B.card ≤ k ∧
      k*k ≤ 4*C*M.card ∧ ∀ w ∈ M, ∃ x ∈ A, ∃ y ∈ B, R x y w := by
  let f := fun x => tags Y (pick R x)
  have fsmall : ∀ x ∈ X, (f x).card ≤ Y.card := by
    intro x _
    unfold f
    rw [card_tags]
    apply le_trans (b:=∑ _ ∈ Y, (1 : ℕ))
    · apply sum_le_sum
      intro y _
      rw [pick_card]; split <;> simp
    · simp
  have frare : ∀ w, 2*C*k * (X.filter fun x => w ∈ f x).card ≤ X.card := by
    intro w
    apply le_trans _ (row w.2)
    apply Nat.mul_le_mul (by gcongr; norm_num) (card_le_card ?_)
    intro x h
    obtain ⟨hx',hw⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx',w.1,pick_valid (mem_tags.mp hw).2⟩
  rw [← pick_count, mul_comm X.card] at many
  obtain ⟨A,subA,ac,good⟩ := select k C Y.card f hx fsmall frare many
  let g := fun y => A.biUnion fun x => pick R x y
  have eq : A.biUnion f = tags Y g := by
    ext p
    simp only [f,g,mem_biUnion,mem_tags]
    grind
  rw [eq,card_tags] at good
  have gsmall : ∀ y ∈ Y, (g y).card ≤ k := by
    intro y _
    apply le_trans (b:=∑ x ∈ A, (pick R x y).card) card_biUnion_le
    apply le_trans (b:=∑ _ ∈ A, (1 : ℕ))
    · apply sum_le_sum
      intro x _
      rw [pick_card]; split <;> simp
    · simpa using ac
  have grare : ∀ w, 2*(2*C)*k * (Y.filter fun y => w ∈ g y).card ≤ Y.card := by
    intro w
    rw [← mul_assoc,show 2 * 2 = (4:ℕ) by decide]
    apply le_trans _ (col w)
    apply Nat.mul_le_mul_left _ (card_le_card ?_)
    intro y h
    obtain ⟨hy',hw⟩ := mem_filter.mp h
    obtain ⟨x,_,hw⟩ := mem_biUnion.mp hw
    exact mem_filter.mpr ⟨hy',x,pick_valid hw⟩
  obtain ⟨B,subB,bc,big⟩ := select k (2*C) k g hy gsmall grare good
  rw [← mul_assoc,show 2 * 2 = (4:ℕ) by decide] at big
  refine ⟨A,subA,B,subB,B.biUnion g,ac,bc,big,?_⟩
  intro w h
  obtain ⟨y,hy',hw⟩ := mem_biUnion.mp h
  obtain ⟨x,hx',hw⟩ := mem_biUnion.mp hw
  exact ⟨x,hx',y,hy',pick_valid hw⟩

end PL567.Greedy
end

section
/- Two-stage Bernoulli exposure for Erdős 567. Truncate the expensive
   first-stage outcomes only after applying the Harris bound. -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {p : ι → ℝ} {s : Finset ι}

lemma pr_or (hp : Valid p) (s : Finset ι) (A B : Finset ι → Prop) :
    pr s p (fun t => A t ∨ B t) ≤ pr s p A + pr s p B := by
  unfold pr avg
  rw [←sum_add_distrib]
  exact sum_le_sum fun t _ => by
    by_cases a : A t <;> by_cases b : B t <;> simp [a,b,weight_nn hp s t]

lemma pr_partition (s I : Finset ι) (p : ι → ℝ) :
    ∑ u ∈ I.powerset, pr s p (fun t => t ∩ I = u) = 1 := by
  conv => rhs; rw [←pr_true s p]
  unfold pr avg
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have ht : t ∩ I ∈ I.powerset := mem_powerset.mpr inter_subset_right
  rw [sum_eq_single (t ∩ I)]
  · simp
  · intro u hu h
    simp [Ne.symm h]
  · exact fun h => (h ht).elim

lemma pr_adaptive (hp : Valid p) (s I : Finset ι) (J : Finset ι → Finset ι)
    (D : Finset ι → Prop) {y : ℝ}
    (hd : ∀ u ⊆ I, Disjoint I (J u))
    (hs : ∀ u ⊆ I, J u ⊆ s)
    (hm : ∀ t, ¬ D t → 4 * ∑ i ∈ J (t ∩ I), p i ≤ y) :
    pr s p (fun t => y ≤ ((t ∩ J (t ∩ I)).card:ℝ)) ≤
      pr s p D + Real.exp (-y/2) := by
  let E := fun u t => t ∩ I = u ∧ y ≤ ((t ∩ J u).card:ℝ)
  let A := fun u => if 4 * ∑ i ∈ J u, p i ≤ y then E u else (fun _ => False)
  refine le_trans ?_ ((pr_or hp s D (fun t => ∃ u ∈ I.powerset, A u t)).trans
    (add_le_add (le_refl _) ((pr_union hp s I.powerset A).trans ?_)))
  · refine pr_mono hp fun t _ ht => ?_
    by_cases h : D t
    · exact Or.inl h
    · refine Or.inr ⟨t ∩ I, mem_powerset.mpr inter_subset_right,?_⟩
      simp only [A,ite_eq_left (hm t h)]
      exact ⟨rfl,ht⟩
  · conv => rhs; rw [←one_mul (Real.exp _),←pr_partition s I p,Finset.sum_mul]
    refine sum_le_sum fun u hu => ?_
    have hu' := mem_powerset.mp hu
    unfold A
    split
    next h =>
      have hi : pr s p (E u) = pr s p (fun t => t ∩ I = u) *
          pr s p (fun t => y ≤ ((t ∩ J u).card:ℝ)) := by
        unfold E
        apply pr_indep
        intro i
        by_cases h : i ∈ I
        · exact Or.inr fun t => by simp only [insert_inter_of_notMem (disjoint_left.mp (hd u hu') h)]
        · exact Or.inl fun t => by simp only [insert_inter_of_notMem h]
      rw [hi]
      exact mul_le_mul_of_nonneg_left (pr_upper hp (hs u hu') h) (pr_nn hp _ _)
    next =>
      have hn := mul_nonneg (pr_nn hp s (fun t => t ∩ I = u)) (Real.exp_pos (-y/2)).le
      simpa [pr,avg] using hn

lemma cond_adaptive (hp : Valid p) (s I : Finset ι) (F : Finset (Finset ι))
    {J : Finset ι → Finset ι} (hj : Monotone J)
    (D : Finset ι → Prop) {y : ℝ}
    (hd : ∀ u ⊆ I, Disjoint I (J u))
    (hs : ∀ u ⊆ I, J u ⊆ s)
    (hm : ∀ t, ¬ D t → 4 * ∑ i ∈ J (t ∩ I), p i ≤ y) :
    cond s p F (fun t => y ≤ ((t ∩ J (t ∩ I)).card:ℝ)) ≤
      pr s p D + Real.exp (-y/2) := by
  refine le_trans (cond_increasing hp s F ?_) (pr_adaptive hp s I J D hd hs hm)
  intro t u h ht
  exact le_trans ht (Nat.cast_le.mpr
    (card_le_card (inter_subset_inter h (hj (inter_subset_inter h (Subset.refl I))))))

end
end PL567
end

section
/- Counting many witnesses with disjoint Bernoulli supports. -/
open Finset
open scoped Classical
namespace PL567

variable {U V I : Type} {k r : ℕ}

def Crowd (R : V → V → V → Prop) (k r : ℕ) : Prop :=
  ∃ f : Fin k → V, ∃ g : Fin r → V, Function.Injective g ∧
    (∀ i j, f i ≠ g j) ∧ ∀ j, ∃ a b, R (f a) (f b) (g j)

theorem crowd {R : V → V → V → Prop} (π : U → V) {X Y : Finset U} {C : ℕ}
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (row : ∀ w, 4*C*k * (X.filter fun x => ∃ y, R (π x) y w).card ≤ X.card)
    (col : ∀ w, 4*C*k * (Y.filter fun y => ∃ x, R x (π y) w).card ≤ Y.card)
    (many : X.card * Y.card ≤ C * ((X ×ˢ Y).filter fun p => ∃ w, R (π p.1) (π p.2) w).card)
    (hr : 0 < r) (hc : 0 < C) (hk : 4*C*(2*k+r) ≤ k*k) : Crowd R (2*k) r := by
  have ro : ∀ w, 4*C*k * (X.filter fun x => ∃ y, R (π x) (π y) w).card ≤ X.card := by
    intro w
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (row w)
    intro x h
    obtain ⟨a,y,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,π y,b⟩
  have co : ∀ w, 4*C*k * (Y.filter fun y => ∃ x, R (π x) (π y) w).card ≤ Y.card := by
    intro w
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (col w)
    intro y h
    obtain ⟨a,x,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,π x,b⟩
  obtain ⟨A,_,B,_,M,ha,hb,hm,hw⟩ :=
    Greedy.rectangle k C (fun x y w => R (π x) (π y) w) hx hy ro co many
  let S := (A ∪ B).image π
  have hs : S.card ≤ 2*k :=
    card_image_le.trans ((card_union_le ..).trans (by omega))
  have hms : r ≤ (M \ S).card := by
    have h : 2*k+r ≤ M.card := Nat.le_of_mul_le_mul_left (hk.trans hm) (by positivity)
    have g : M.card ≤ (M \ S).card + S.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨g⟩ : Nonempty (Fin r ↪ {w // w ∈ M \ S}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hms)
  have sn : S.Nonempty := by
    obtain ⟨x,hx',_⟩ := hw _ (mem_sdiff.mp (g ⟨0,hr⟩).prop).1
    exact ⟨π x,mem_image_of_mem π (mem_union_left B hx')⟩
  let _ : Nonempty {w // w ∈ S} := sn.to_subtype
  obtain ⟨e⟩ : Nonempty ({w // w ∈ S} ↪ Fin (2*k)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  refine ⟨fun i => (Function.invFun e i).val,fun j => (g j).val,
    Subtype.val_injective.comp g.injective,?_,?_⟩
  · intro i j eq
    change (Function.invFun e i).val = (g j).val at eq
    exact (mem_sdiff.mp (g j).prop).2 (eq ▸ (Function.invFun e i).prop)
  · intro j
    obtain ⟨x,hx',y,hy',hxy⟩ := hw _ (mem_sdiff.mp (g j).prop).1
    let a : {w // w ∈ S} := ⟨π x,mem_image_of_mem π (mem_union_left B hx')⟩
    let b : {w // w ∈ S} := ⟨π y,mem_image_of_mem π (mem_union_right A hy')⟩
    refine ⟨e a,e b,?_⟩
    dsimp only
    rw [Function.leftInverse_invFun e.injective a,Function.leftInverse_invFun e.injective b]
    exact hxy

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {p : ι → ℝ}

def Joint [Fintype I] (W : I → Finset (Finset ι)) (t : Finset ι) : Prop :=
  ∃ f : I → Finset ι, (∀ i, f i ∈ W i) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ (∀ i, f i ⊆ t)

theorem joint [Fintype I] (hp : Valid p) (W : I → Finset (Finset ι)) :
    pr s p (Joint W) ≤ ∏ i, ∑ b ∈ W i, cost s p b := by
  let Z := fun (f : I → Finset ι) (t : Finset ι) =>
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ (∀ i, f i ⊆ t)
  rw [prod_univ_sum W (fun _ b => cost s p b)]
  refine le_trans (pr_mono hp ?_) ((pr_union hp s (Fintype.piFinset W) Z).trans ?_)
  · rintro t _ ⟨f,hf,he⟩
    exact ⟨f,Fintype.mem_piFinset.mpr hf,he⟩
  apply sum_le_sum
  intro f _
  by_cases h : ∃ t ⊆ s, Z f t
  · obtain ⟨t,sub,disj,sel⟩ := h
    have sub' : ∀ i, f i ⊆ s := fun i => (sel i).trans sub
    have U : univ.biUnion f ⊆ s := biUnion_subset.mpr (fun i _ => sub' i)
    have d : ((univ : Finset I) : Set I).PairwiseDisjoint f := fun i _ j _ ne => disj i j ne
    have eq : (∏ i, cost s p (f i)) = cost s p (univ.biUnion f) := by
      rw [cost_prod U,prod_biUnion d]
      exact prod_congr rfl fun i _ => cost_prod (sub' i) p
    rw [eq]
    exact pr_mono hp fun _ _ k => biUnion_subset.mpr (fun i _ => k.2 i)
  · push Not at h
    have eq : pr s p (Z f) = 0 := by
      unfold pr avg
      exact sum_eq_zero fun t ht => by simp [h t (mem_powerset.mp ht)]
    rw [eq]
    exact prod_nonneg fun i _ => cost_nn hp _ _

theorem union_const [Fintype I] (hp : Valid p) (s : Finset ι)
    (A : I → Finset ι → Prop) {b : ℝ} (h : ∀ i, pr s p (A i) ≤ b) :
    pr s p (fun t => ∃ i, A i t) ≤ (Fintype.card I:ℝ) * b := by
  have hu := pr_union hp s univ A
  simp only [mem_univ, true_and] at hu
  refine hu.trans ((sum_le_sum fun i _ => h i).trans ?_)
  simp

end PL567
end

section
/- P. Liu, Erdős 567, §6.2. Free coordinates after a two-point pinning.
   Resampling one free coordinate preserves the pinned event. -/
namespace PL567.Layer
open Finset
open scoped Classical
noncomputable section

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {a b c d : S} {x y : A} {δ : ℝ}

def pin (a b : S) (x y : A) (f : S → A) := f a = x ∧ f b = y

lemma pin_prob (hab : a ≠ b) (x y : A) :
    (Law.uniform (S → A)).P (pin a b x y) = (1 / (Fintype.card A:ℝ))^2 := by
  let L (i : S) (z : A) := (i = a → z = x) ∧ (i = b → z = y)
  have eq : pin a b x y = (fun f => ∀ i, L i (f i)) := by
    funext f
    apply propext
    exact ⟨fun h i => ⟨fun e => e.symm ▸ h.1, fun e => e.symm ▸ h.2⟩,
      fun h => ⟨(h a).1 rfl,(h b).2 rfl⟩⟩
  rw [eq,uniform_pi L,←prod_subset (subset_univ ({a,b}:Finset S))]
  · rw [prod_insert (by simp [hab]),prod_singleton,Law.P_uniform,Law.P_uniform]
    have h₁ : @Finset.filter A (L a) (fun i => Classical.propDecidable _) univ = {x} := by ext; simp [L,hab]
    have h₂ : @Finset.filter A (L b) (fun i => Classical.propDecidable _) univ = {y} := by ext; simp [L,hab.symm]
    rw [h₁,h₂,card_singleton,card_singleton,Nat.cast_one,pow_two]
  · intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [show L i = fun _ => True by funext z; simp [L,hi.1,hi.2],Law.P_true]

lemma refresh (d : S) (F : (S → A) → Prop) :
    (Law.uniform (S → A)).P F =
    (Law.uniform (S → A)).E (fun f => (Law.uniform A).P
      (fun t => F (Function.update f d t))) := by
  let D := Law.uniform (S → A)
  let M := Law.uniform A
  let r : ((S → A) × A) → ((S → A) × A) := fun w => (Function.update w.1 d w.2,w.1 d)
  have hr : Function.Involutive r := by
    rintro ⟨f,t⟩
    simp [r]
  rw [←Law.P_prod_left D M F]
  have heq : (D.prod M).P (fun w => F w.1) = (D.prod M).P (fun w => F (r w).1) := by
    unfold Law.P Law.E
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective r hr.bijective) _ _ ?_
    intro w
    rfl
  rw [heq,Law.P_prod]

def thin (O : S → A → S → A → Prop) (δ : ℝ) : Prop :=
  ∀ c x d, (Law.uniform A).P (O c x d) ≤ δ

variable {O : S → A → S → A → Prop}

lemma fresh_free (ht : thin O δ) (hcd : c ≠ d) (ha : a ≠ d) (hb : b ≠ d) :
    (Law.uniform (S → A)).P (fun f => pin a b x y f ∧ O c (f c) d (f d)) ≤
      δ * (Law.uniform (S → A)).P (pin a b x y) := by
  rw [refresh d,Law.P,←Law.E_scale]
  refine Law.E_mono fun f => ?_
  by_cases h : pin a b x y f
  · simp only [ite_eq_left h,mul_one]
    exact le_trans (Law.P_mono (fun t hh => by
      simpa [Function.update_of_ne hcd] using hh.2)) (ht c (f c) d)
  · rw [ite_eq_right h,mul_zero]
    refine le_trans (Law.P_mono (G:=fun _ => False) ?_) (Law.P_false _).le
    intro t ht
    exact h (by simpa [pin,Function.update_of_ne ha,Function.update_of_ne hb] using ht.1)

def unobstructed (O : S → A → S → A → Prop) (f : S → A) : Prop :=
  ∀ c d, c ≠ d → ¬ O c (f c) d (f d)

def sym (O : S → A → S → A → Prop) : Prop :=
  ∀ ⦃c r d t⦄, O c r d t → O d t c r

lemma bad_pair (ht : thin O δ) (hs : sym O) (hδ : 0 ≤ δ) (hxy : ¬O a x b y)
    (c d : S) :
    (Law.uniform (S → A)).P (fun f => pin a b x y f ∧ c ≠ d ∧ O c (f c) d (f d)) ≤
      δ * (Law.uniform (S → A)).P (pin a b x y) := by
  by_cases hd : a ≠ d ∧ b ≠ d
  · by_cases ne : c ≠ d
    · exact le_trans (Law.P_mono (fun _ h => ⟨h.1,h.2.2⟩)) (fresh_free ht ne hd.1 hd.2)
    · exact le_trans (Law.P_mono (G:=fun _ => False) (fun _ h => ne h.2.1))
        ((Law.P_false _).le.trans (mul_nonneg hδ (Law.P_nn _ _)))
  by_cases hc : a ≠ c ∧ b ≠ c
  · by_cases ne : d ≠ c
    · exact le_trans (Law.P_mono (fun _ h => ⟨h.1,hs h.2.2⟩)) (fresh_free ht ne hc.1 hc.2)
    · exact le_trans (Law.P_mono (G:=fun _ => False) (fun _ h => ne h.2.1.symm))
        ((Law.P_false _).le.trans (mul_nonneg hδ (Law.P_nn _ _)))
  refine le_trans (Law.P_mono (G:=fun _ => False) ?_)
    ((Law.P_false _).le.trans (mul_nonneg hδ (Law.P_nn _ _)))
  rintro f ⟨⟨hx,hy⟩,hne,h⟩
  apply hxy
  rw [←hx,←hy]
  rw [not_and_or,not_ne_iff,not_ne_iff] at hc hd
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exact (hne rfl).elim
  · exact h
  · exact hs h
  · exact (hne rfl).elim

theorem pinned (ht : thin O δ) (hs : sym O) (hδ : 0 ≤ δ) (hxy : ¬O a x b y)
    (hab : a ≠ b) (hc : (Fintype.card S:ℝ)^2 * δ ≤ 1/2) :
    (1 / (Fintype.card A:ℝ))^2 / 2 ≤
      (Law.uniform (S → A)).P (fun f => pin a b x y f ∧ unobstructed O f) := by
  let M := Law.uniform (S → A)
  let F := fun p : S × S => fun f => pin a b x y f ∧ p.1 ≠ p.2 ∧ O p.1 (f p.1) p.2 (f p.2)
  have hu := M.P_const F (fun p => bad_pair ht hs hδ hxy p.1 p.2)
  rw [Fintype.card_prod,Nat.cast_mul,←pow_two,←mul_assoc] at hu
  have hc' := hu.trans (mul_le_mul_of_nonneg_right hc (Law.P_nn _ _))
  have h : M.P (pin a b x y) ≤ M.P (fun f => pin a b x y f ∧ unobstructed O f) +
      M.P (fun f => ∃ p, F p f) := by
    refine le_trans (Law.P_mono ?_) (M.P_or _ _)
    intro f hf
    by_cases hs' : unobstructed O f
    · exact Or.inl ⟨hf,hs'⟩
    · unfold unobstructed at hs'
      push Not at hs'
      obtain ⟨c,d,hcd,ho⟩ := hs'
      exact Or.inr ⟨(c,d),hf,hcd,ho⟩
  change _ ≤ M.P _
  rw [←pin_prob hab x y]
  change M.P (pin a b x y) / 2 ≤ M.P _
  linarith only [h,hc']

end
end PL567.Layer
end

section
/- P. Liu, December 2026: the numerical union bound in Lemma 6.2.
   We count sequences of length t, padding nonempty sets by repetition. -/
namespace PL567.Position
open Filter Scale
noncomputable section

def u (q : ℕ) := (t q:ℝ)^2 / (q:ℝ)^(gamma/2)
def hit (q : ℕ) := activation q ^ 24 / (2^25*(b q:ℝ))

theorem hit_le {q : ℕ} (hp : 1 ≤ q) : hit q ≤ 1/8 := by
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hp
  have h₂ : (1:ℝ) ≤ b q := by rw [b,Nat.cast_pow];exact one_le_pow₀ h₁
  have h₃ : activation q ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num [a,eta,gamma])
  have h₄ : activation q ^ 24 ≤ 1 := pow_le_one₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h₃
  rw [hit,div_le_iff₀ (by linarith : 0 < (2:ℝ)^25 * b q)]
  linarith only [h₂,h₄]

lemma target_expansion {q : ℕ} (hp : 1 ≤ q) :
    u q * d q / (8*(n q:ℝ)) * hit q =
      ((t q:ℝ)^2 / x q) * ((q:ℝ)^(gamma/2 - 2*eta) / 2^28) := by
  have p : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hp)
  have px : 0 < x q := Real.rpow_pos_of_pos p _
  have npos : 0 < (n q:ℝ) := by rw [n,Nat.cast_pow];positivity
  have bpos : 0 < (b q:ℝ) := by rw [b,Nat.cast_pow];positivity
  have r : (q:ℝ)^(gamma/2) > 0 := Real.rpow_pos_of_pos p _
  have r' : (q:ℝ)^(2*eta) > 0 := Real.rpow_pos_of_pos p _
  calc
    _ = (t q:ℝ)^2 * (d q * (b q:ℝ)^2 * activation q ^ 24) /
        ((q:ℝ)^(gamma/2) * (N q:ℝ) * 2^28) := by
      rw [hit,u,N,M,Nat.cast_mul,Nat.cast_pow]
      field_simp
      ring
    _ = _ := by
      rw [active hp,quadratic hp,Real.rpow_sub p,show gamma = gamma/2 + gamma/2 by ring,
        Real.rpow_add p]
      field_simp
      ring

lemma log_saving {e : ℝ} (pe : 0 < e) : ∀ᶠ q : ℕ in atTop,
    Real.log (N q) + 200 ≤ (q:ℝ)^e / 2^28 := by
  have l := (isLittleO_log_rpow_atTop pe).bound
    (by norm_num : (0:ℝ) < 1 / (2^29 * 672))
  have t₀ : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t₀.eventually l,t₀.eventually ((tendsto_rpow_atTop pe).eventually
    (eventually_ge_atTop (200 * (2:ℝ)^29))),eventually_ge_atTop 1] with q h k hq
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  change ‖Real.log (q:ℝ)‖ ≤ _ * ‖(q:ℝ)^e‖ at h
  change 200 * (2:ℝ)^29 ≤ (q:ℝ)^e at k
  rw [Real.norm_of_nonneg (Real.log_nonneg h₁),Real.norm_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  rw [N_eq,Nat.cast_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,k]

lemma exp_budget {m : ℕ} {R v : ℝ} (mp : 0 < m) (rp : 0 < R)
    (hv : (m:ℝ)*(Real.log R + 200) ≤ v) :
    R^m * Real.exp (-v) ≤ 1/200 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from mp)
  have full : R^m = Real.exp ((m:ℝ) * Real.log R) := by
    rw [Real.exp_nat_mul,Real.exp_log rp]
  rw [full,←Real.exp_add]
  calc
    _ ≤ Real.exp (-200) := Real.exp_le_exp.mpr (by linarith only [hm,hv])
    _ ≤ _ := by
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
        (by linarith only [Real.add_one_le_exp 200])

theorem target_small : ∀ᶠ q : ℕ in atTop,
    (N q:ℝ)^(t q) * (Real.exp (-(u q * d q)/(64*(n q:ℝ))) +
      Real.exp (-(u q * d q)/(8*(n q:ℝ)) * hit q)) ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1,log_saving
    (by norm_num [gamma,eta] : 0 < gamma/2 - 2*eta)] with q hp save
  have p : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hp)
  have px : 0 < x q := Real.rpow_pos_of_pos p _
  have pt : 0 < (t q:ℝ) := px.trans_le (x_le q)
  have pn : 0 < (N q:ℝ) := by rw [N_eq,Nat.cast_pow];positivity
  have a : (t q:ℝ)*(Real.log (N q) + 200) ≤ u q * d q / (8*(n q:ℝ)) * hit q := by
    rw [target_expansion hp]
    refine (mul_le_mul_of_nonneg_left save pt.le).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ px,sq]
    exact mul_le_mul_of_nonneg_left (x_le q) pt.le
  have b₀ : 0 ≤ u q * d q / (8*(n q:ℝ)) := by unfold u d; positivity
  have b : (t q:ℝ)*(Real.log (N q) + 200) ≤ u q * d q / (64*(n q:ℝ)) := by
    refine a.trans ((mul_le_mul_of_nonneg_left (hit_le hp) b₀).trans ?_)
    rw [mul_one_div,div_div,show 8*(n q:ℝ)*8 = 64*(n q:ℝ) by ring]
  have pt' : 0 < t q := by exact_mod_cast pt
  rw [mul_add,neg_div,neg_div,neg_mul]
  linarith only [exp_budget pt' pn b,exp_budget pt' pn a]

end
end PL567.Position
end

section
/- Erdős 567, finite field directions in Peilin Liu, 2026-12-13 §2.1.
   We specialize to t=2^j and r=t^12 so no rounding of exponents is required. -/

namespace PL567.Seed
open Finset
noncomputable section

def circle (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : ℕ) : Finset K :=
  univ.filter fun x => x ^ (t ^ 12 + 1) = 1

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {t : ℕ} {x y h g k l : K}

@[simp] theorem mem_circle : x ∈ circle K t ↔ x ^ (t ^ 12 + 1) = 1 := by simp [circle]

theorem card_circle (ht : 64 ≤ t) (hc : Fintype.card K = t^24) :
    (circle K t).card = t^12+1 := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,hc] at hz
  have hp : IsPrimitiveRoot (z : K) (t^24-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hz)
  have ht' : 1 < t^12 := one_lt_pow₀ (by omega : 1 < t) (by decide)
  have eq : t^24-1=(t^12-1)*(t^12+1) := by
    rw [Nat.sub_mul,Nat.one_mul]
    have he : t^12 * (t^12 + 1) = t^24 + t^12 := by ring
    omega
  have he : circle K t = Polynomial.nthRootsFinset (t^12+1) (1 : K) := by
    ext x
    rw [mem_circle,Polynomial.mem_nthRootsFinset (by omega)]
  rw [he, (hp.pow (by rw [eq]; exact mul_pos (by omega) (by omega)) eq).card_nthRootsFinset]

theorem ne_zero (hh : h ∈ circle K t) : h ≠ 0 := by
  rintro rfl
  simpa using mem_circle.mp hh

theorem cube_inj (htwo : ∃ j : ℕ, t = 2^j) (hh : h ∈ circle K t) (hg : g ∈ circle K t)
    (he : h^3 = g^3) : h = g := by
  have ht : t^12 ≡ 1 [MOD 3] := by
    obtain ⟨j,rfl⟩ := htwo
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simpa only [one_pow] using Nat.ModEq.pow j (by decide : 2^12 ≡ 1 [MOD 3])
  have hd : 3 ∣ t^12+1+1 := by
    change t^12 % 3 = 1 at ht
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  obtain ⟨a,ha⟩ := hd
  have q := congrArg (· ^ a) he
  simpa only [← pow_mul,← ha, pow_succ h (t^12+1),pow_succ g (t^12+1),
    mem_circle.mp hh,mem_circle.mp hg, one_mul] using q

variable [CharP K 2]

theorem circle_prod (htwo : ∃ j : ℕ, t = 2^j) (hh : h ∈ circle K t) (hg : g ∈ circle K t) :
    (h+g)^(t^12)*(h*g)=h+g := by
  have he : (h+g)^(t^12) = h^(t^12) + g^(t^12) := by
    obtain ⟨j,rfl⟩ := htwo
    rw [← pow_mul, add_pow_char_pow]
  rw [he]
  have hu := mem_circle.mp hh
  have hv := mem_circle.mp hg
  rw [pow_succ] at hu hv
  linear_combination g * hu + h * hv

theorem sum_not_mem (htwo : ∃ j : ℕ, t=2^j) (hh : h ∈ circle K t) (hg : g ∈ circle K t) :
    h+g ∉ circle K t := by
  intro hs
  have he := circle_prod htwo hh hg
  have hv := mem_circle.mp hs
  rw [pow_succ] at hv
  have hq : h*g=(h+g)^2 := by
    linear_combination (h+g)*he - (h*g)*hv
  have ht : h^3 = g^3 := by
    have ha : h^2+h*g+g^2=0 := by linear_combination -hq
    linear_combination (h-g) * ha
  have heq := cube_inj htwo hh hg ht
  exact ne_zero hs (CharTwo.add_eq_zero.mpr heq)

theorem sidon (htwo : ∃ j : ℕ, t = 2^j)
    (hh : h ∈ circle K t) (hg : g ∈ circle K t)
    (hk : k ∈ circle K t) (hl : l ∈ circle K t)
    (hne : h ≠ g) (he : h+g=k+l) : (h=k ∧ g=l) ∨ (h=l ∧ g=k) := by
  have q := circle_prod htwo hk hl
  rw [← he] at q
  have hs : h+g≠0 := fun z => hne (CharTwo.add_eq_zero.mp z)
  have hprod := mul_left_cancel₀ (pow_ne_zero (t^12) hs) ((circle_prod htwo hh hg).trans q.symm)
  have hp : (h-k)*(h-l)=0 := by linear_combination h*he - hprod
  rcases mul_eq_zero.mp hp with a|a
  · have e := sub_eq_zero.mp a
    exact .inl ⟨e,add_left_cancel (e ▸ he : k+g=k+l)⟩
  · have e := sub_eq_zero.mp a
    exact .inr ⟨e,add_left_cancel ((e ▸ he : l+g=k+l).trans (add_comm k l))⟩

end
end PL567.Seed
end

section
/- Absolute and relative coordinates for the affine lift of P. Liu, §4. -/
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section

abbrev Space (K : Type) := Fin 3 → K
abbrev Addr (K : Type) := Fin 24 → Space K
abbrev Line (K : Type) [Field K] := Geo.Dir K × Space K
abbrev Path (K : Type) [Field K] := Fin 24 → Line K
abbrev Draw (S K : Type) [Field K] :=
  (Fin 24 → S ≃ K) × ((S → Addr K) × Finset (Fin 24 × Line K))

variable {K S : Type} [Field K]

def pack (s : Space K) (t : K) : Geo.Cell K := ![s 0,s 1,s 2,t]
def xyz (p : Geo.Cell K) : Space K := ![p 0,p 1,p 2]
def ray (β : K) (l : Line K) (t : K) : Geo.Cell K :=
  Geo.trace β l.1 (pack l.2 0) t
def foot (β : K) (d : Geo.Dir K) (p : Geo.Cell K) : Space K :=
  xyz (Geo.trace β d p 0)
def σ (β : K) (layer : Fin 24 → S ≃ K) (tag : Path K) (a : S) : Addr K :=
  fun i => xyz (ray β (tag i) (layer i a))
def pointAt (β : K) (ω : Draw S K) (tag : Path K) (a : S) : Addr K :=
  σ β ω.1 tag a - ω.2.1 a
def active (ω : Draw S K) (tag : Path K) : Prop :=
  ∀ i, (i,tag i) ∈ ω.2.2
def cell (ω : Draw S K) (a : S) (u : Addr K) (i : Fin 24) : Geo.Cell K :=
  pack (u i + ω.2.1 a i) (ω.1 i a)
def rel (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) : Geo.Cell K :=
  cell ω a u i - cell ω z 0 i
def absLine (β : K) (ω : Draw S K) (z : S) (i : Fin 24) (l : Line K) : Line K :=
  (l.1,foot β l.1 (pack l.2 0 + cell ω z 0 i))
def act (β : K) (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) (d : Geo.Dir K) : Prop :=
  (i,absLine β ω z i (d,foot β d (rel ω z a u i))) ∈ ω.2.2
def pathThrough (β : K) (layer : Fin 24 → S ≃ K) (z : S) (x t : Addr K)
    (ρ : Fin 24 → Geo.Dir K) : Path K :=
  fun i => (ρ i,foot β (ρ i) (pack (x i + t i) (layer i z)))

omit [Field K] in
@[simp] theorem pack_last (s : Space K) (t : K) : pack s t 3 = t := rfl
omit [Field K] in
@[simp] theorem xyz_pack (s : Space K) (t : K) : xyz (pack s t) = s := by
  funext i
  fin_cases i <;> rfl
omit [Field K] in
theorem pack_xyz (p : Geo.Cell K) : pack (xyz p) (p 3) = p := by
  funext i
  fin_cases i <;> rfl
omit [Field K] in
theorem pack_xyz_of {p : Geo.Cell K} {t : K} (h : p 3 = t) : pack (xyz p) t = p :=
  h ▸ pack_xyz p
@[simp] theorem ray_last (β : K) (l : Line K) (t : K) : ray β l t 3 = t :=
  Geo.trace_last _ _ _ _
@[simp] theorem cell_last (ω : Draw S K) (a : S) (u : Addr K) (i : Fin 24) :
    cell ω a u i 3 = ω.1 i a := rfl
@[simp] theorem rel_last (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) :
    rel ω z a u i 3 = ω.1 i a - ω.1 i z := rfl

theorem trace_add (β : K) (d : Geo.Dir K) (p r : Geo.Cell K) (l : K) :
    Geo.trace β d (p+r) (l+r 3) = Geo.trace β d p l + r := by
  simp only [Geo.trace, Pi.add_apply,add_sub_add_right_eq_sub]
  exact add_right_comm _ _ _

theorem trace_translate (β : K) (d : Geo.Dir K) (p r : Geo.Cell K) (l : K) :
    Geo.trace β d (p+r) l = Geo.trace β d p (l-r 3) + r := by
  simpa only [sub_add_cancel] using trace_add β d p r (l-r 3)

theorem foot_pack (β : K) (d : Geo.Dir K) (p : Geo.Cell K) :
    pack (foot β d p) 0 = Geo.trace β d p 0 :=
  pack_xyz_of (Geo.trace_last _ _ _ _)

theorem foot_translate (β : K) (d : Geo.Dir K) (p r : Geo.Cell K) :
    foot β d (Geo.trace β d p 0 + r) = foot β d (p+r) := by
  rw [foot,foot,trace_translate,Geo.trace_trace,trace_translate]

theorem foot_inj (β : K) (d : Geo.Dir K) {p r : Geo.Cell K}
    (h : p 3 = r 3) (hf : foot β d p = foot β d r) : p = r := by
  have he := congrArg (fun s => Geo.trace β d (pack s 0) (p 3)) hf
  rw [foot_pack,foot_pack,Geo.trace_trace,Geo.trace_trace,Geo.trace_self,h,Geo.trace_self] at he
  exact he

theorem absLine_inj (β : K) (ω : Draw S K) (z : S) (i : Fin 24) :
    Function.Injective (absLine β ω z i) := by
  rintro ⟨d,s⟩ ⟨f,t⟩ he
  have hd : d = f := congrArg Prod.fst he
  subst f
  have hft : foot β d (pack s 0 + cell ω z 0 i) = foot β d (pack t 0 + cell ω z 0 i) :=
    congrArg Prod.snd he
  have hs := add_right_cancel (foot_inj β d (p := pack s 0 + cell ω z 0 i) (r := pack t 0 + cell ω z 0 i) rfl hft)
  exact Prod.ext rfl (by simpa using congrArg xyz hs)

theorem absLine_foot (β : K) (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) (d : Geo.Dir K) :
    absLine β ω z i (d,foot β d (rel ω z a u i)) = (d,foot β d (cell ω a u i)) := by
  change (_,foot _ _ (pack (foot _ _ _) 0 + cell ω z 0 i)) = _
  rw [foot_pack,foot_translate,rel,sub_add_cancel]

theorem ray_foot (β : K) (d : Geo.Dir K) (p : Geo.Cell K) (t : K) :
    ray β (d,foot β d p) t = Geo.trace β d p t := by
  change Geo.trace β d (pack (foot β d p) 0) _ = _
  rw [foot_pack,Geo.trace_trace]

theorem foot_ray (β : K) (l : Line K) (t : K) : foot β l.1 (ray β l t) = l.2 := by
  rw [foot,ray,Geo.trace_trace]
  change xyz (Geo.trace β l.1 (pack l.2 0) (pack l.2 0 3)) = _
  rw [Geo.trace_self,xyz_pack]

theorem cell_pointAt (β : K) (ω : Draw S K) (tag : Path K) (a : S) (i : Fin 24) :
    cell ω a (pointAt β ω tag a) i = ray β (tag i) (ω.1 i a) := by
  rw [cell,pointAt,Pi.sub_apply,sub_add_cancel]
  exact pack_xyz_of (ray_last _ _ _)

theorem cell_inj (ω : Draw S K) (a : S) {u v : Addr K}
    (h : ∀ i, cell ω a u i = cell ω a v i) : u = v := by
  funext i
  have hh := congrArg xyz (h i)
  simpa only [cell, xyz_pack, add_left_inj] using hh

@[simp] theorem pathThrough_point (β : K) (ω : Draw S K) (z : S) (x : Addr K)
    (ρ : Fin 24 → Geo.Dir K) :
    pointAt β ω (pathThrough β ω.1 z x (ω.2.1 z) ρ) z = x := by
  apply cell_inj ω z
  intro i
  rw [cell_pointAt,pathThrough,ray_foot]
  exact Geo.trace_self β (ρ i) (cell ω z x i)

theorem pathThrough_inj (β : K) (layer : Fin 24 → S ≃ K) {z a : S} (hne : a ≠ z)
    (x t : Addr K) :
    Function.Injective (fun ρ => σ β layer (pathThrough β layer z x t ρ) a) := by
  intro ρ ρ' he
  funext i
  have hh := congrFun he i
  let p := pack (x i + t i) (layer i z)
  have ht : layer i a ≠ p 3 := (layer i).injective.ne hne
  apply Geo.trace_inj (β := β) ht
  have h₁ := pack_xyz_of (Geo.trace_last β (ρ i) p (layer i a))
  have h₂ := pack_xyz_of (Geo.trace_last β (ρ' i) p (layer i a))
  dsimp only
  rw [←h₁,←h₂]
  apply congrArg (fun r => pack r (layer i a))
  simpa only [σ,pathThrough,ray_foot] using hh

def absPath (β : K) (ω : Draw S K) (z : S) (l : Path K) : Path K :=
  fun i => absLine β ω z i (l i)

def lineOn (β : K) (ω : Draw S K) (z : S) (l : Path K) : Prop :=
  active ω (absPath β ω z l)

def countCells [Fintype S] (β : K) (G : SimpleGraph S) (ω : Draw S K) (z : S)
    (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) : ℕ :=
  (univ.filter fun a => G.Adj z a ∧ (∀ i, p i 3 = ω.1 i a - ω.1 i z) ∧
    ∀ i, ∀ d ∈ P i, (i,absLine β ω z i (d,foot β d (p i))) ∈ ω.2.2).card

end
end PL567.Lift
end

section
/- Separable kernels and Frobenius recurrences for the quadric in Geo567. -/
namespace PL567.Geo
open Finset
open scoped Classical

variable {A K : Type} [Field K]

/-- A sum of at most n separated products. -/
def Split (n : ℕ) (f : A → A → K) : Prop :=
  ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ n ∧
      ∃ a b : B → A → K, ∀ x y, f x y = ∑ i, a i x * b i y

namespace Split
variable {m n : ℕ} {f g : A → A → K}

theorem congr (hf : Split m f) (h : ∀ x y, f x y = g x y) : Split m g := by
  rwa [← funext (fun x => funext (h x))]

theorem mono (hf : Split m f) (h : m ≤ n) : Split n f := by
  obtain ⟨B,t,hb,rest⟩ := hf
  exact ⟨B,t,hb.trans h,rest⟩

theorem single (a b : A → K) : Split 1 (fun x y => a x * b y) :=
  ⟨Unit,inferInstance,by simp,fun _ => a, fun _ => b, fun _ _ => by simp⟩

theorem left (a : A → K) : Split 1 (fun x _ : A => a x) :=
  (single a (fun _ => 1)).congr fun _ _ => mul_one _

theorem right (a : A → K) : Split 1 (fun _ y : A => a y) :=
  (single (fun _ => 1) a).congr fun _ _ => one_mul _

theorem add (hf : Split m f) (hg : Split n g) : Split (m+n) (fun x y => f x y + g x y) := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  obtain ⟨C,u,hc,c,d,hcd⟩ := hg
  refine ⟨B ⊕ C,inferInstance,?_,Sum.elim a c,Sum.elim b d,?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hb hc
  · intro x y
    dsimp only
    rw [Fintype.sum_sum_type,hab,hcd]
    rfl

theorem mul (hf : Split m f) (hg : Split n g) : Split (m*n) (fun x y => f x y * g x y) := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  obtain ⟨C,u,hc,c,d,hcd⟩ := hg
  refine ⟨B × C,inferInstance,?_,fun i x => a i.1 x * c i.2 x,
    fun i y => b i.1 y * d i.2 y,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hb hc
  · intro x y
    dsimp only
    rw [Fintype.sum_prod_type,hab,hcd,sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring

/-- Rank lower bound by an injection of finite function spaces. -/
theorem points [Fintype K] (hf : Split n f) {I : Type} [Fintype I] (p : I → A)
    (h : ∀ u : I → K, (∀ x : I, ∑ y, f (p x) (p y) * u y = 0) → u = 0) :
    Fintype.card I ≤ n := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  let T : (I → K) → (B → K) := fun u i => ∑ y, b i (p y) * u y
  have hi : Function.Injective T := by
    intro u v huv
    apply sub_eq_zero.mp
    apply h
    intro x
    simp only [hab,sum_mul,Pi.sub_apply,mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum]
    have hi : ∑ y, b i (p y) * (u y - v y) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun huv i)
    rw [hi,mul_zero]
  have hc := Fintype.card_le_of_injective T hi
  rw [Fintype.card_fun,Fintype.card_fun] at hc
  apply le_trans _ hb
  exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_right Fintype.one_lt_card hlt).not_ge hc

variable [CharP K 2]

theorem frob (hf : Split n f) (j : ℕ) : Split n (fun x y => (f x y)^(2^j)) := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  refine ⟨B,t,hb,fun i x => a i x ^ (2^j), fun i y => b i y ^ (2^j),?_⟩
  intro x y
  dsimp only
  rw [hab,← iterateFrobenius_def,map_sum]
  simp only [iterateFrobenius_def,mul_pow]

theorem square (hf : Split n f) : Split n (fun x y => (f x y)^2) := by
  simpa using hf.frob 1

theorem powBits (hf : Split n f) (j : ℕ) : Split (n^j) (fun x y => (f x y)^(2^j-1)) := by
  induction j with
  | zero =>
    simpa using (left (fun _ : A => (1 : K)))
  | succ j ih =>
    rw [pow_succ n]
    apply (ih.square.mul hf).congr
    intro x y
    rw [←pow_mul, ←pow_succ]
    congr 1
    rw [pow_succ]
    have : 0 < 2^j := Nat.two_pow_pos j
    omega

end Split

variable [CharP K 2]

theorem coordSplit (K : Type) [Field K] [CharP K 2] (k : Fin 4) :
    Split 2 (fun x y : Cell K => x k - y k) :=
  ((Split.left (fun x : Cell K => x k)).add
    (Split.right (fun x : Cell K => x k))).congr fun _ _ => (CharTwo.sub_eq_add _ _).symm

theorem rSplit (β : K) :
    Split 4 (fun x y : Cell K => R β (x 2-y 2) (x 3-y 3)) := by
  let r := fun x : Cell K => R β (x 2) (x 3)
  let c := fun k : Fin 4 => fun x : Cell K => x k
  exact ((((Split.left r).add (Split.right r)).add (Split.single (c 2) (c 3))).add
      (Split.single (c 3) (c 2))).congr fun _ _ => (R_sub β _ _ _ _).symm

theorem qSplit (β : K) :
    Split 6 (fun x y : Cell K => Q β (x-y)) := by
  let c := fun k : Fin 4 => fun x : Cell K => x k
  have h := (((Split.single (c 0) (c 1)).add (Split.single (c 1) (c 0))).add
      (Split.single (c 2) (c 3))).add (Split.single (c 3) (c 2))
  exact (((Split.left (Q β)).add (Split.right (Q β))).add h).congr fun x y => (Q_sub β x y).symm

omit [CharP K 2] in
private theorem poly_step (x y r z : K) (h : z = x*y + r) (j : ℕ) :
    x * r * (x ^ (2^j-1) * z ^ (2^j-1))^2 +
      x ^ (2^(j+1)) * y * (z ^ (2^j-1))^2 =
    x ^ (2^(j+1)-1) * z ^ (2^(j+1)-1) := by
  have hp : 0 < 2^j := Nat.two_pow_pos j
  have ht : 2^(j+1) = (2^j-1)*2 + 1 + 1 := by rw [pow_succ]; omega
  rw [ht,Nat.add_sub_cancel,pow_succ x,pow_succ x,pow_succ z,pow_mul x,pow_mul z]
  rw [h]
  ring

private theorem cost_step (j : ℕ) :
    2 * 4 * ((1+j)*(2^j)^3) + 2 * 2 * 6^j ≤ (1 + (j+1)) * (2^(j+1))^3 := by
  have hp : 6^j ≤ (2^j)^3 := by
    rw [← pow_mul, Nat.mul_comm j, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) j
  apply le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul (show 2 * 2 ≤ 8 from by decide) hp) _)
  rw [pow_succ 2 j]
  exact le_of_eq (by ring)

def cost : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * 4 * cost j + 2 * 2 * 6^j

theorem cost_le (j : ℕ) : cost j ≤ (1+j)*(2^j)^3 := by
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _) (cost_step j)

theorem cost_exact (j : ℕ) : cost j + 2*6^j = 3*(2^j)^3 := by
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    rw [cost, pow_succ 2 j, pow_succ 6 j]
    calc
      _ = 8*(cost j + 2*6^j) := by ring
      _ = _ := by rw [ih]; ring

/-- A binary recurrence replaces extension-field factorization:
    F(2w) = X R F(w)² + X^(2w) Y (Q^(w-1))². -/
theorem splitFactor {X Y R Z : A → A → K}
    (hx : Split 2 X) (hy : Split 2 Y) (hr : Split 4 R)
    (hz : Split 6 Z) (he : ∀ x y, Z x y = X x y * Y x y + R x y) (j : ℕ) :
    Split (cost j) (fun x y => X x y ^ (2^j-1) * Z x y ^ (2^j-1)) := by
  induction j with
  | zero => simpa [cost] using (Split.left (fun _ : A => (1 : K)))
  | succ j ih =>
    have h₁ := (hx.mul hr).mul ih.square
    have h₂ := ((hx.frob (j+1)).mul hy).mul (hz.powBits j).square
    exact (h₁.add h₂).congr fun x y =>
      poly_step (X x y) (Y x y) (R x y) (Z x y) (he x y) j

def kernel (β : K) (k : Fin 4) (e j : ℕ) (x y : Cell K) : K :=
  (x k - y k)^(2^j-1) * (1 + Q β (x-y)^(2^e-1))

theorem kernel_split (β : K) {k : Fin 4} (hk : k = 0 ∨ k = 1) (e j : ℕ) (le : j ≤ e) :
    Split (2^j + 6^(e-j)*cost j) (kernel β k e j) := by
  let l : Fin 4 := if k = 0 then 1 else 0
  have he : ∀ x y : Cell K, Q β (x-y) =
      (x k-y k)*(x l-y l) + R β (x 2-y 2) (x 3-y 3) := by
    intro x y
    rcases hk with hk|hk
    · subst k; rfl
    · subst k
      change (x 0-y 0)*(x 1-y 1) + _ = (x 1-y 1)*(x 0-y 0) + _
      rw [mul_comm]; rfl
  have hΓ := splitFactor (coordSplit K k) (coordSplit K l) (rSplit β) (qSplit β) he j
  have hψ := ((qSplit β).powBits (e-j)).frob j
  have hF := ((coordSplit K k).powBits j).add (hψ.mul hΓ)
  have hpow : 2^e - 1 = (2^(e-j)-1)*2^j + (2^j-1) := by
    have hc := Nat.two_pow_pos (e-j)
    have hj := Nat.two_pow_pos j
    have heq : 2^e = ((2^(e-j)-1)+1)*2^j := by
      rw [Nat.sub_add_cancel hc,←pow_add,Nat.sub_add_cancel le]
    rw [heq,add_mul,one_mul]
    omega
  apply hF.congr
  intro x y
  simp only [kernel,hpow,pow_add,pow_mul]
  ring
end PL567.Geo
end
