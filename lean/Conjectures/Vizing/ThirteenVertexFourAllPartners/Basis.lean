import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.SimpRw

section

/-!
# Thirteen-vertex product domination

The finite left graph will be put in a degree-rooted order. The right graph has arbitrary
finite order. Repeated vertices are permitted in triples so that a smaller dominating set
also violates the triple condition.
-/

namespace Vizing13
open Finset

abbrev V := Fin 13

def Dom {A : Type} (G : SimpleGraph A) (Q : Finset A) : Prop :=
  ∀ v : A, ∃ u ∈ Q, u = v ∨ G.Adj u v

def Cvr (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

def Robust (G : SimpleGraph V) : Prop :=
  ∀ x y z : V, ∃ a : V, ¬ Cvr G x a ∧ ¬ Cvr G y a ∧ ¬ Cvr G z a

def Saturated (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ¬ Cvr G u v → ∃ x y z : V, ∀ a : V,
    Cvr (G ⊔ SimpleGraph.edge u v) x a ∨
    Cvr (G ⊔ SimpleGraph.edge u v) y a ∨
    Cvr (G ⊔ SimpleGraph.edge u v) z a

def Meet (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ a : V, Cvr G u a ∧ Cvr G v a

def SmallPack (G : SimpleGraph V) : Prop :=
  ∀ x y z : V, Meet G x y ∨ Meet G x z ∨ Meet G y z

def Good (G : SimpleGraph V) : Prop :=
  Robust G ∧ Saturated G ∧ SmallPack G

def relabel (G : SimpleGraph V) (e : Equiv.Perm V) : SimpleGraph V :=
  G.comap e

def Transfer (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (S : W → Finset V),
    (∀ w x, (∀ y ∈ S w, ¬ Cvr G y x) → ∃ w', H.Adj w w' ∧ x ∈ S w') →
    ∀ h : ℕ, (∀ Q, Dom H Q → h ≤ Q.card) → 4 * h ≤ ∑ w, (S w).card

end Vizing13

end

section

/-! # Boolean operations on batches of finite graphs -/

namespace Vizing13

abbrev Matrix := ℕ → ℕ → ℕ

def Encodes (G : SimpleGraph V) (N : Matrix) (h : ℕ) : Prop :=
  ∀ x y : V, (N x y).testBit h = true ↔ Cvr G x y

def anyBits : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => anyBits n f ||| f n

def allBits (full : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => full
  | n + 1, f => allBits full n f &&& f n

def negBits (full m : ℕ) : ℕ := full ^^^ m

@[simp] theorem and_bit {x y h : ℕ} :
    (x &&& y).testBit h = true ↔ x.testBit h = true ∧ y.testBit h = true := by
  rw [Nat.testBit_and, Bool.and_eq_true]

@[simp] theorem or_bit {x y h : ℕ} :
    (x ||| y).testBit h = true ↔ x.testBit h = true ∨ y.testBit h = true := by
  rw [Nat.testBit_or, Bool.or_eq_true]

@[simp] theorem negBits_bit {full m h : ℕ} (hf : full.testBit h = true) :
    (negBits full m).testBit h = true ↔ ¬ m.testBit h = true := by
  simp [negBits, Nat.testBit_xor, hf]

@[simp] theorem anyBits_bit {n h : ℕ} {f : ℕ → ℕ} :
    (anyBits n f).testBit h = true ↔ ∃ i < n, (f i).testBit h = true := by
  induction n with
  | zero => simp [anyBits]
  | succ n ih =>
    rw [anyBits, or_bit, ih]
    exact Nat.exists_lt_succ_right.symm

@[simp] theorem allBits_bit {n full h : ℕ} {f : ℕ → ℕ} (hf : full.testBit h = true) :
    (allBits full n f).testBit h = true ↔ ∀ i < n, (f i).testBit h = true := by
  induction n with
  | zero => simp [allBits, hf]
  | succ n ih =>
    rw [allBits, and_bit, ih]
    exact Nat.forall_lt_succ_right.symm

end Vizing13

end

section

/-!
# Simultaneous selection of graph rows

Each live position in a binary matrix describes one graph. A routing step either
keeps a position or shifts it down by a fixed amount. It checks disjointness of
the two sets of destinations and the lower endpoint at every step.

The shift schedule uses the parallel bit-extraction method in Hacker's Delight,
second edition, section 7-4. Only the two local checks are used for soundness.
-/

namespace Vizing13

def ones (n : ℕ) := (1 <<< n) - 1

@[simp] theorem ones_bit {n h : ℕ} : (ones n).testBit h = true ↔ h < n := by
  simp [ones, Nat.shiftLeft_eq]

structure Block where
  live : ℕ
  data : Matrix

structure Moves (source target : Block) : Prop where
  reach : ∀ h, source.live.testBit h = true → ∃ k, target.live.testBit k = true ∧
    ∀ i j, (target.data i j).testBit k = (source.data i j).testBit h

theorem Moves.refl (source : Block) : Moves source source :=
  ⟨fun h hh => ⟨h,hh,fun _ _ => rfl⟩⟩

theorem Moves.trans {s t u : Block} (hst : Moves s t) (htu : Moves t u) : Moves s u := by
  refine ⟨fun h hh => ?_⟩
  obtain ⟨k,hk,hke⟩ := hst.reach h hh
  obtain ⟨l,hl,hle⟩ := htu.reach k hk
  exact ⟨l,hl,fun i j => (hle i j).trans (hke i j)⟩

namespace Route

def parity : ℕ → ℕ → ℕ
  | 0, b => b
  | q+1, b => let p := parity q b; p ^^^ (p <<< (1 <<< q))

structure State where
  block : Block
  gaps : ℕ
  safe : Bool

def initial (full : ℕ) (b : Block) : State :=
  ⟨b,(full ^^^ b.live) <<< 1,true⟩

def slide (dist stay up x : ℕ) : ℕ :=
  (x &&& stay) ||| ((x &&& up) >>> dist)

def goodStep (dist stay up : ℕ) : Bool :=
  (up &&& ones dist == 0) && (stay &&& (up >>> dist) == 0)

def step (q full dist : ℕ) (s : State) : State :=
  let p := parity q s.gaps &&& full
  let up := s.block.live &&& p
  let stay := s.block.live ^^^ up
  ⟨⟨stay ||| (up >>> dist),fun x y => slide dist stay up (s.block.data x y)⟩,
    s.gaps &&& (full ^^^ p),s.safe && goodStep dist stay up⟩

def run (q full : ℕ) (b : Block) : ℕ → State
  | 0 => initial full b
  | i+1 => step q full (1 <<< i) (run q full b i)

private theorem off {x y h : ℕ} (hz : x &&& y = 0) (hl : x.testBit h = true) :
    y.testBit h = false := by
  have hn := congrArg (fun a : ℕ => a.testBit h) hz
  simpa [Nat.testBit_and,hl] using hn

private theorem slide_stay {dist stay up h : ℕ}
    (hg : goodStep dist stay up = true) (hh : stay.testBit h = true) (x : ℕ) :
    (slide dist stay up x).testBit h = x.testBit h := by
  simp only [goodStep, Bool.and_eq_true, beq_iff_eq] at hg
  have hm := off hg.2 hh
  rw [Nat.testBit_shiftRight] at hm
  simp [slide,Nat.testBit_or,Nat.testBit_and,hh,hm]

private theorem slide_move {dist stay up h : ℕ}
    (hg : goodStep dist stay up = true) (hh : up.testBit h = true) :
    (up >>> dist).testBit (h-dist) = true ∧
    ∀ x, (slide dist stay up x).testBit (h-dist) = x.testBit h := by
  simp only [goodStep, Bool.and_eq_true, beq_iff_eq] at hg
  have h0 := off hg.1 hh
  have hd : dist ≤ h := le_of_not_gt fun hs => by
    rw [ones_bit.mpr hs] at h0
    contradiction
  have he := Nat.add_sub_of_le hd
  have hu : (up >>> dist).testBit (h-dist) = true := by
    rw [Nat.testBit_shiftRight,he,hh]
  have hst := off ((Nat.and_comm ..).trans hg.2) hu
  exact ⟨hu,fun x => by simp [slide,Nat.testBit_or,Nat.testBit_and,hst,he,hh]⟩

theorem step_works (q full dist : ℕ) (s : State)
    (hg : (step q full dist s).safe = true) :
    s.safe = true ∧ Moves s.block (step q full dist s).block := by
  let up := s.block.live &&& (parity q s.gaps &&& full)
  let stay := s.block.live ^^^ up
  change s.safe && goodStep dist stay up = true at hg
  rw [Bool.and_eq_true] at hg
  refine ⟨hg.1,⟨fun h hh => ?_⟩⟩
  change ∃ k, (stay ||| (up >>> dist)).testBit k = true ∧
    ∀ i j, (slide dist stay up (s.block.data i j)).testBit k = _
  by_cases hu : up.testBit h = true
  · have hm := slide_move hg.2 hu
    exact ⟨_,or_bit.mpr (Or.inr hm.1),fun i j => hm.2 _⟩
  · have hs : stay.testBit h = true := by simp [stay,Nat.testBit_xor,hh,hu]
    exact ⟨h,or_bit.mpr (Or.inl hs),fun i j => slide_stay hg.2 hs _⟩

theorem run_works (q full : ℕ) (b : Block) (i : ℕ)
    (hg : (run q full b i).safe = true) : Moves b (run q full b i).block := by
  induction i with
  | zero => exact Moves.refl b
  | succ i ih =>
    rw [run] at hg ⊢
    have hstep := step_works _ _ _ _ hg
    exact (ih hstep.1).trans hstep.2

end Route

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

noncomputable def degree (G : SimpleGraph V) (x : V) : ℕ :=
  (univ.filter (G.Adj x)).card

def wt (m i j : ℕ) : ℕ :=
  if j < m then 600 - (i * 13 + j)
  else if i < m then 400 - (j * 13 + (12 - i))
  else 200 - (i * 13 + j)

structure Normal (G : SimpleGraph V) (m : ℕ) : Prop where
  root : ∀ x : V, Cvr G 12 x ↔ m ≤ x.val
  cap : ∀ x, degree G x ≤ 12 - m
  order : ∀ e : Equiv.Perm V, e 12 = 12 →
    (∀ x : V, (e x).val < m ↔ x.val < m) →
    ∀ i j : V, i < j → ¬ Cvr G i j → Cvr G (e i) (e j) →
      ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr G a b ∧ ¬ Cvr G (e a) (e b)

end Vizing13

end

section

/-! # Necessary conditions on an interval of graphs -/

namespace Vizing13

structure Sandwich (G : SimpleGraph V) (L U : Matrix) (h : ℕ) : Prop where
  lower : ∀ x y : V, (L x y).testBit h = true → Cvr G x y
  upper : ∀ x y : V, Cvr G x y → (U x y).testBit h = true

def triRow (N : Matrix) (i j k z : ℕ) : ℕ :=
  N i z ||| N j z ||| N k z

def triFull (full : ℕ) (N : Matrix) (i j k : ℕ) : ℕ :=
  allBits full 13 (triRow N i j k)

def noTri (full : ℕ) (N : Matrix) : ℕ :=
  negBits full (anyBits 13 fun i =>
    anyBits i fun j => anyBits j (triFull full N i j))

def canMeet (N : Matrix) (i j : ℕ) : ℕ :=
  anyBits 13 fun x => N i x &&& N j x

def noPack (full : ℕ) (N : Matrix) : ℕ :=
  allBits full 13 fun i => allBits full i fun j =>
    canMeet N i j ||| allBits full j fun k => canMeet N i k ||| canMeet N j k

def allExc (full v : ℕ) (f : ℕ → ℕ) : ℕ :=
  allBits full v f &&& allBits full (12-v) fun k => f (12-k)

def possibleAt (full : ℕ) (L U : Matrix) (v i j k : ℕ) : ℕ :=
  allExc full v (triRow U i j k) &&& negBits full (triRow L i j k v)

def witness (full : ℕ) (L U : Matrix) (i v : ℕ) : ℕ :=
  anyBits 13 fun j => anyBits (j+1) (possibleAt full L U v i j)

def required (full : ℕ) (L U : Matrix) (i v : ℕ) : ℕ :=
  U i v ||| witness full L U i v ||| witness full L U v i

def edgeTest (full : ℕ) (L U : Matrix) : ℕ :=
  allBits full 13 fun i => allBits full i (required full L U i)

theorem noTri_bit {G : SimpleGraph V} {L U : Matrix} {h full : ℕ} (hf : full.testBit h = true)
    (hh : Sandwich G L U h) (hg : Robust G) :
    (noTri full L).testBit h = true := by
  rw [noTri, negBits_bit hf, anyBits_bit]
  rintro ⟨i,hi,hij⟩
  rw [anyBits_bit] at hij
  obtain ⟨j,hj,hjk⟩ := hij
  rw [anyBits_bit] at hjk
  obtain ⟨k,hk,ht⟩ := hjk
  rw [triFull, allBits_bit hf] at ht
  obtain ⟨a,ha,hb,hc⟩ :=
    hg ⟨i,hi⟩ ⟨j,hj.trans hi⟩ ⟨k,hk.trans (hj.trans hi)⟩
  specialize ht a a.isLt
  rw [triRow, or_bit, or_bit] at ht
  exact ht.elim (fun t => t.elim (fun u => ha (hh.lower _ _ u)) (fun u => hb (hh.lower _ _ u)))
    (fun t => hc (hh.lower _ _ t))

theorem canMeet_bit {G : SimpleGraph V} {L U : Matrix} {h : ℕ} (hh : Sandwich G L U h)
    {x y : V} (hm : Meet G x y) : (canMeet U x y).testBit h = true := by
  obtain ⟨a,ha,hb⟩ := hm
  rw [canMeet, anyBits_bit]
  exact ⟨a,a.isLt,and_bit.mpr ⟨hh.upper _ _ ha, hh.upper _ _ hb⟩⟩

theorem noPack_bit {G : SimpleGraph V} {L U : Matrix} {h full : ℕ} (hf : full.testBit h = true)
    (hh : Sandwich G L U h) (hg : SmallPack G) :
    (noPack full U).testBit h = true := by
  rw [noPack, allBits_bit hf]
  intro i hi
  rw [allBits_bit hf]
  intro j hj
  rw [or_bit, allBits_bit hf]
  by_cases hm : Meet G ⟨i,hi⟩ ⟨j,hj.trans hi⟩
  · have hc := canMeet_bit hh hm
    exact Or.inl hc
  refine Or.inr ?_
  intro k hk
  rw [or_bit]
  rcases (hg ⟨i,hi⟩ ⟨j,hj.trans hi⟩ ⟨k,hk.trans (hj.trans hi)⟩).resolve_left hm with h1|h2
  · have hc := canMeet_bit hh h1
    exact Or.inl hc
  · have hc := canMeet_bit hh h2
    exact Or.inr hc

end Vizing13

end

section

/-!
# Degree-rooted graph tables

The root is vertex 12. Vertices below m form the outside set A. A batch of
graphs stores the upper triangle in separate columns. At depth r, all edges
with smaller endpoint less than r and larger endpoint below 12 are known.
-/

namespace Vizing13

def edgePos (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

def KnownA (G : SimpleGraph V) (m a : ℕ) : Prop :=
  ∀ i j : V, i < j → j.val < m → (a.testBit (edgePos i j) = true ↔ Cvr G i j)

def Carries (G : SimpleGraph V) (r : ℕ) (N : Matrix) (h : ℕ) : Prop :=
  ∀ i j : V, i < j → i.val < r → j.val < 12 → ((N i j).testBit h = true ↔ Cvr G i j)

def Present (G : SimpleGraph V) (r : ℕ) (B : Block) : Prop :=
  ∃ h, B.live.testBit h = true ∧ Carries G r B.data h

theorem Present.move {G : SimpleGraph V} {r : ℕ} {B C : Block}
    (hB : Present G r B) (hm : Moves B C) : Present G r C := by
  obtain ⟨h, hh, hn⟩ := hB
  obtain ⟨k,hk,he⟩ := hm.reach h hh
  refine ⟨k,hk,fun i j hij hi hj => ?_⟩
  exact (he _ _).symm ▸ hn i j hij hi hj

theorem cvr_comm {G : SimpleGraph V} {x y : V} : Cvr G x y ↔ Cvr G y x :=
  or_congr eq_comm (G.adj_comm _ _)

def readEdge (m r full : ℕ) (data : Matrix) (missing x y : ℕ) : ℕ :=
  if x = y then full
  else if 12 ≤ y then if m ≤ x then full else 0
  else if x < r then data x y else missing

def lowMatrix (m r full : ℕ) (data : Matrix) : Matrix :=
  fun u v => readEdge m r full data 0 (min u v) (max u v)

def highMatrix (m r full : ℕ) (data : Matrix) : Matrix :=
  fun u v => readEdge m r full data full (min u v) (max u v)

private theorem read_bounds {G : SimpleGraph V} {m r full h : ℕ} {data : Matrix}
    (hn : Normal G m) (hf : full.testBit h = true) (hc : Carries G r data h)
    {x y : V} (hxy : x ≤ y) :
    ((readEdge m r full data 0 x y).testBit h = true → Cvr G x y) ∧
    (Cvr G x y → (readEdge m r full data full x y).testBit h = true) := by
  rcases hxy.eq_or_lt with he|ht
  · subst y
    simp [Cvr,readEdge,hf]
  have hne : x.val ≠ y.val := Nat.ne_of_lt ht
  by_cases hy : 12 ≤ y.val
  · have hey : y = 12 := Fin.ext (by change y.val = 12; omega)
    rw [cvr_comm]
    have hr := hn.root x
    rw [← hey] at hr
    by_cases hmx : m ≤ x.val
    · simp [readEdge,hne,hy,hmx,hf,hr]
    · simp [readEdge,hne,hy,hmx,hr]
  by_cases hx : x.val < r
  · simp only [readEdge,ite_eq_right hne,ite_eq_right hy,ite_eq_left hx]
    have e := hc x y ht hx (Nat.lt_of_not_ge hy)
    exact ⟨e.mp,e.mpr⟩
  · simp [readEdge,hne,hy,hx,hf]

theorem Carries.sandwich {G : SimpleGraph V} {m r full h : ℕ} {data : Matrix}
    (hc : Carries G r data h) (hn : Normal G m) (hf : full.testBit h = true) :
    Sandwich G (lowMatrix m r full data) (highMatrix m r full data) h := by
  constructor
  · intro x y
    unfold lowMatrix
    rcases le_total x y with hxy|hyx
    · rw [min_eq_left (show x.val ≤ y.val from hxy),max_eq_right (show x.val ≤ y.val from hxy)]
      exact (read_bounds hn hf hc hxy).1
    · rw [min_eq_right (show y.val ≤ x.val from hyx),max_eq_left (show y.val ≤ x.val from hyx),cvr_comm]
      exact (read_bounds hn hf hc hyx).1
  · intro x y
    unfold highMatrix
    rcases le_total x y with hxy|hyx
    · rw [min_eq_left (show x.val ≤ y.val from hxy),max_eq_right (show x.val ≤ y.val from hxy)]
      exact (read_bounds hn hf hc hxy).2
    · rw [min_eq_right (show y.val ≤ x.val from hyx),max_eq_left (show y.val ≤ x.val from hyx),cvr_comm]
      exact (read_bounds hn hf hc hyx).2

theorem Carries.encodes {G : SimpleGraph V} {m full h : ℕ} {data : Matrix}
    (hc : Carries G 11 data h) (hn : Normal G m) (hf : full.testBit h = true) :
    Encodes G (lowMatrix m 11 full data) h := by
  have hs := hc.sandwich hn hf
  intro x y
  refine ⟨hs.lower _ _,fun he => ?_⟩
  have hu := hs.upper _ _ he
  have eq : lowMatrix m 11 full data x y = highMatrix m 11 full data x y := by
    unfold lowMatrix highMatrix readEdge
    split_ifs <;> first | rfl | omega
  exact eq.symm ▸ hu

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

private theorem firstIncrease {a b m : ℕ} (ha : a < 2^m) (hb : b < 2^m)
    (hab : a < b) :
    ∃ k < m, a.testBit k = false ∧ b.testBit k = true ∧
      ∀ u, k < u → a.testBit u = b.testBit u := by
  let dif := (range m).filter (fun k => a.testBit k ≠ b.testBit k)
  have hlarge (k : ℕ) (hk : m ≤ k) : a.testBit k = b.testBit k := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hpow), Nat.testBit_eq_false_of_lt (hb.trans_le hpow)]
  have hne : dif.Nonempty := by
    by_contra hn
    apply hab.ne
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < m
    · by_contra h
      exact hn ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,h⟩⟩
    · exact hlarge k (le_of_not_gt hk)
  let k := dif.max' hne
  have hk : k ∈ dif := dif.max'_mem hne
  have hkm : k < m := mem_range.mp (mem_filter.mp hk).1
  have hdiff : a.testBit k ≠ b.testBit k := (mem_filter.mp hk).2
  have high (u : ℕ) (hu : k < u) : a.testBit u = b.testBit u := by
    by_cases hm : u < m
    · by_contra hdiff
      exact (not_le_of_gt hu) (dif.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hm,hdiff⟩))
    · exact hlarge u (le_of_not_gt hm)
  refine ⟨k,hkm,?_⟩
  cases he : a.testBit k <;> cases hf : b.testBit k
  · exact (hdiff (he.trans hf.symm)).elim
  · exact ⟨rfl,rfl,high⟩
  · exact (not_lt_of_gt hab (Nat.lt_of_testBit k hf he (fun u hu => (high u hu).symm))).elim
  · exact (hdiff (he.trans hf.symm)).elim

theorem matrixSorted_of_normal {G : SimpleGraph V} {m : ℕ} (hn : Normal G m)
    (c : ℕ → ℕ) (hc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12-m),
      (c j).testBit u = true ↔ Cvr G ⟨u,by omega⟩ ⟨m+j,by omega⟩)
    (hsize : ∀ j < 12-m, c j < 2^m) :
    ∀ i j : ℕ, i < j → j < 12-m → c j ≤ c i := by
  intro i j hij hj
  have hi : i < 12-m := lt_trans hij hj
  by_contra h
  obtain ⟨u,hu,hui,huj,hhigh⟩ := firstIncrease (hsize i hi) (hsize j hj) (lt_of_not_ge h)
  let x : V := ⟨m+i,by omega⟩
  let y : V := ⟨m+j,by omega⟩
  let p : V := ⟨u,by omega⟩
  let e := Equiv.swap x y
  have hx : x.val = m+i := rfl
  have hy : y.val = m+j := rfl
  have hp : p.val = u := rfl
  have he (v : V) (hvx : v ≠ x) (hvy : v ≠ y) : e v = v :=
    Equiv.swap_apply_of_ne_of_ne hvx hvy
  have hlow (v : V) (hv : v.val < m) : e v = v :=
    he v (fun h => by rw [h,hx] at hv; omega) (fun h => by rw [h,hy] at hv; omega)
  have hroot : e 12 = 12 := he 12 (fun heq => by have := congrArg Fin.val heq; simp [hx] at this; omega)
    (fun heq => by have := congrArg Fin.val heq; simp [hy] at this; omega)
  have hpartition (v : V) : (e v).val < m ↔ v.val < m := by
    by_cases hvx : v = x
    · subst v
      change (Equiv.swap x y x).val < m ↔ _
      rw [Equiv.swap_apply_left, hx,hy]
      omega
    · by_cases hvy : v = y
      · subst v
        change (Equiv.swap x y y).val < m ↔ _
        rw [Equiv.swap_apply_right, hx,hy]
        omega
      · rw [he v hvx hvy]
  have hpx : p < x := by change u < m+i; omega
  have hN : ¬ Cvr G p x := fun hpx => by
    have hb := (hc u hu i hi).mpr hpx
    simp only [hui, Bool.false_eq_true] at hb
  have hY : Cvr G (e p) (e x) := by
    rw [hlow p hu, show e x = y from Equiv.swap_apply_left _ _]
    exact (hc u hu j hj).mp huj
  obtain ⟨a,b,hab,hweight,hC,hnot⟩ := hn.order e hroot hpartition p x hpx hN hY
  have wpx : wt m p x = 400 - ((m+i)*13 + (12-u)) := by
    have hxm : ¬ (m+i < m) := by omega
    simp only [wt, hp, hx, ite_eq_left hu, ite_eq_right hxm]
  rw [wpx] at hweight
  have ham : a.val < m := by
    by_contra hna
    have hnb : ¬ b.val < m := by change a.val < b.val at hab; omega
    simp only [wt, ite_eq_right hna, ite_eq_right hnb] at hweight
    omega
  have hbm : ¬ b.val < m := fun h => hnot (by simpa only [hlow a ham, hlow b h] using hC)
  have hbcase : b = x ∨ b = y := by
    by_contra h
    push Not at h
    exact hnot (by simpa only [hlow a ham, he b h.1 h.2] using hC)
  simp only [wt, ite_eq_left ham, ite_eq_right hbm] at hweight
  rcases hbcase with rfl | rfl
  · rw [hx] at hweight
    have ha : u ≤ a.val := by omega
    have hbOld := (hc a.val ham i hi).mpr hC
    have hbNew : ¬ (c j).testBit a.val = true := fun hnew => by
      apply hnot
      rw [hlow a ham, show e x = y from Equiv.swap_apply_left _ _]
      exact (hc a.val ham j hj).mp hnew
    rcases ha.eq_or_lt with heq | hgt
    · rw [← heq, hui] at hbOld
      contradiction
    · exact hbNew ((hhigh a.val hgt) ▸ hbOld)
  · rw [hy] at hweight
    have hval := a.isLt
    omega

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

noncomputable section

abbrev Colors := Fin 4

def uncovered (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun x => ∀ y ∈ S, ¬ Cvr G y x

def Improves {k : ℕ} (B C D : Finset (Fin k)) : Prop :=
  ∃ i : Fin k, i ∈ B ∧ i ∈ C ∧ i ∉ D ∧
    ∀ j < i, j ∈ B → (j ∈ C ↔ j ∈ D)

structure PaletteGroup (k : ℕ) (G : SimpleGraph V) where
  K : Finset (Fin k)
  options : Finset V → Finset (Finset (Fin k))
  supply : Finset (Fin k) → Finset V
  nonempty : ∀ S, (options S).Nonempty
  within : ∀ S C, C ∈ options S → C ⊆ K
  state_supply : ∀ S C, C ∈ options S → S ⊆ supply C
  mono : Monotone supply
  exchange : ∀ S B C, B ⊆ K → C ∈ options S → uncovered G S ⊆ supply B → B ∪ C ≠ K →
    ∃ D ∈ options S, Improves B C D

section Scores

variable {W : Type} [Fintype W] (H : SimpleGraph W) {k : ℕ}

private def coloredEdges (P : W → Finset (Fin k)) (i : Fin k) : Finset (W × W) :=
  univ.filter fun e => H.Adj e.1 e.2 ∧ i ∈ P e.1 ∧ i ∈ P e.2

private def edgeScore (P : W → Finset (Fin k)) : Lex (Fin k → ℕ) :=
  toLex fun i => (coloredEdges H P i).card

private theorem mem_coloredEdges {P : W → Finset (Fin k)} {i : Fin k} {e : W × W} :
    e ∈ coloredEdges H P i ↔ H.Adj e.1 e.2 ∧ i ∈ P e.1 ∧ i ∈ P e.2 := by
  simp [coloredEdges]

private def neighborColors (P : W → Finset (Fin k)) (x : W) : Finset (Fin k) :=
  (univ.filter (H.Adj x)).biUnion P

private theorem update_score_lt (P : W → Finset (Fin k)) (x : W) (D : Finset (Fin k))
    (hm : Improves (neighborColors H P x) (P x) D) :
    edgeScore H (Function.update P x D) < edgeScore H P := by
  obtain ⟨i,hi,hP,hD,hearly⟩ := hm
  have hn (j : Fin k) (hj : j ∉ neighborColors H P x) (y : W) (hxy : H.Adj x y) : j ∉ P y :=
    fun hy => hj (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hxy⟩,hy⟩)
  refine ⟨i,?_ ,?_⟩
  · intro j hj
    change (coloredEdges H (Function.update P x D) j).card = (coloredEdges H P j).card
    congr 1
    ext e
    obtain ⟨u,v⟩ := e
    simp only [mem_coloredEdges H]
    by_cases ha : H.Adj u v
    · by_cases hu : u = x
      · subst u
        rw [Function.update_self, Function.update_of_ne ha.ne']
        by_cases hB : j ∈ neighborColors H P x
        · rw [← hearly j hj hB]
        · simp only [hn j hB v ha, and_false]
      · by_cases hv : v = x
        · subst v
          rw [Function.update_self, Function.update_of_ne hu]
          by_cases hB : j ∈ neighborColors H P x
          · rw [← hearly j hj hB]
          · simp only [hn j hB u ha.symm, false_and, and_false]
        · rw [Function.update_of_ne hu, Function.update_of_ne hv]
    · simp only [ha,false_and]
  · change (coloredEdges H (Function.update P x D) i).card < (coloredEdges H P i).card
    have hsub : coloredEdges H (Function.update P x D) i ⊆ coloredEdges H P i := by
      intro e he
      rw [mem_coloredEdges H] at he ⊢
      refine ⟨he.1,?_ ,?_⟩
      · by_cases h : e.1 = x
        · exact (hD (by simpa only [h,Function.update_self] using he.2.1)).elim
        · simpa only [Function.update_of_ne h] using he.2.1
      · by_cases h : e.2 = x
        · have hf : i ∈ D := by simpa only [h,Function.update_self] using he.2.2
          exact (hD hf).elim
        · simpa only [Function.update_of_ne h] using he.2.2
    obtain ⟨y,hy,hiY⟩ := mem_biUnion.mp hi
    have hy' := (mem_filter.mp hy).2
    have hxy : (x,y) ∈ coloredEdges H P i := (mem_coloredEdges H).mpr ⟨hy',hP,hiY⟩
    have hnx : (x,y) ∉ coloredEdges H (Function.update P x D) i := by
      intro hm'
      exact hD (by simpa only [Function.update_self] using ((mem_coloredEdges H).mp hm').2.1)
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => hnx (h.symm ▸ hxy)⟩)

end Scores

theorem PaletteGroup.assign {k : ℕ} {G : SimpleGraph V} (group : PaletteGroup k G)
    {W : Type} [Fintype W] (H : SimpleGraph W) (S : W → Finset V)
    (hs : ∀ w x, (∀ y ∈ S w, ¬ Cvr G y x) → ∃ w', H.Adj w w' ∧ x ∈ S w') :
    ∃ P : W → Finset (Fin k), (∀ w, P w ∈ group.options (S w)) ∧
      ∀ i ∈ group.K, Dom H (univ.filter (fun w => i ∈ P w)) := by
  classical
  let choices : Finset (W → Finset (Fin k)) := univ.filter (fun P => ∀ w, P w ∈ group.options (S w))
  have hex : choices.Nonempty := by
    let P₀ := fun w => (group.nonempty (S w)).choose
    exact ⟨P₀,mem_filter.mpr ⟨mem_univ _,fun w => (group.nonempty (S w)).choose_spec⟩⟩
  obtain ⟨P,hP,hmin⟩ := exists_min_image choices (edgeScore H) hex
  have hopt w := (mem_filter.mp hP).2 w
  refine ⟨P,hopt,?_⟩
  intro i hi x
  by_contra hnone
  let B := neighborColors H P x
  have hB : B ⊆ group.K := by
    intro j hj
    obtain ⟨w,_,hjw⟩ := mem_biUnion.mp hj
    exact group.within _ _ (hopt w) hjw
  have hu : uncovered G (S x) ⊆ group.supply B := by
    intro y hy
    obtain ⟨w,hw,hyw⟩ := hs x y (mem_filter.mp hy).2
    have hsub : P w ⊆ B := fun j hj => mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,hj⟩
    exact group.mono hsub (group.state_supply _ _ (hopt w) hyw)
  have hn : B ∪ P x ≠ group.K := by
    intro he
    have hix : i ∈ B ∪ P x := he.symm ▸ hi
    rcases mem_union.mp hix with hix | hix
    · obtain ⟨w,hw,hiw⟩ := mem_biUnion.mp hix
      exact hnone ⟨w,mem_filter.mpr ⟨mem_univ _,hiw⟩,Or.inr (mem_filter.mp hw).2.symm⟩
    · exact hnone ⟨x,mem_filter.mpr ⟨mem_univ _,hix⟩,Or.inl rfl⟩
  obtain ⟨D,hD,hm⟩ := group.exchange (S x) B (P x) hB (hopt x) hu hn
  have hnew : Function.update P x D ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro w
    by_cases hw : w = x
    · simpa only [hw,Function.update_self] using hD
    · simpa only [Function.update_of_ne hw] using hopt w
  exact (not_lt_of_ge (hmin _ hnew)) (update_score_lt H P x D hm)

theorem palette_transfer {k : ℕ} {G : SimpleGraph V} {ι : Type} [Fintype ι]
    (groups : ι → PaletteGroup k G) (M : ℕ) (hM : 0 < M)
    (hK : (∑ j, (groups j).K.card) = 4*M)
    (budget : ∀ S (C : ι → Finset (Fin k)), (∀ j, C j ∈ (groups j).options S) →
      (∑ j, (C j).card) ≤ M * S.card) : Transfer G := by
  classical
  intro W _ H S hs h hdom
  choose P hP hcover using fun j => (groups j).assign H S hs
  have hgroups (j : ι) : (groups j).K.card * h ≤ ∑ w, (P j w).card := by
    calc
      _ = ∑ i ∈ (groups j).K, h := by simp [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ (groups j).K, ((univ.filter (fun w => i ∈ P j w)).card) :=
        sum_le_sum fun i hi => hdom _ (hcover j i hi)
      _ = ∑ w, (P j w).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro w _
        have hw := card_eq_sum_ite ((groups j).within _ _ (hP j w))
        exact hw.symm
  have he : (4*h)*M ≤ (∑ w, (S w).card)*M := by
    calc
      _ = (∑ j, (groups j).K.card) * h := by rw [hK]; ac_rfl
      _ ≤ ∑ j, ∑ w, (P j w).card := by rw [sum_mul]; exact sum_le_sum (fun j _ => hgroups j)
      _ ≤ _ := by
        rw [sum_comm, mul_comm _ M, mul_sum]
        exact sum_le_sum fun w _ => budget (S w) (P · w) (fun j => hP j w)
  exact Nat.le_of_mul_le_mul_right he hM

end
end Vizing13

end

section

open Finset

namespace Vizing13

def bitSet (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i.val

theorem mem_bitSet {n m : ℕ} {i : Fin n} : i ∈ bitSet n m ↔ m.testBit i.val = true := by
  simp [bitSet]

theorem bitSet_exists (n : ℕ) (S : Finset (Fin n)) : ∃ m < 2^n, bitSet n m = S := by
  let f : Fin (2^n) → Finset (Fin n) := fun m => bitSet n m.val
  have hi : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < n
    · have hs : (⟨i,h⟩ : Fin n) ∈ f a ↔ (⟨i,h⟩ : Fin n) ∈ f b := by rw [hab]
      exact Bool.eq_iff_iff.mpr ((mem_bitSet.symm.trans hs).trans mem_bitSet)
    · have hN := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h)
      rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le hN), Nat.testBit_eq_false_of_lt (b.isLt.trans_le hN)]
  classical
  have he : univ.image f = univ := by
    apply eq_univ_of_card
    simp [card_image_of_injective _ hi,Fintype.card_finset]
  obtain ⟨m,_,hm⟩ := mem_image.mp (he.symm ▸ mem_univ S : S ∈ univ.image f)
  exact ⟨m.val,m.isLt,hm⟩

theorem bitSet_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (h : bitSet n x = bitSet n y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have he : (⟨i,hi⟩ : Fin n) ∈ bitSet n x ↔ (⟨i,hi⟩ : Fin n) ∈ bitSet n y := by rw [h]
    exact Bool.eq_iff_iff.mpr ((mem_bitSet.symm.trans he).trans mem_bitSet)
  · have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le hn),Nat.testBit_eq_false_of_lt (hy.trans_le hn)]

noncomputable def maskFor {n : ℕ} (S : Finset (Fin n)) : ℕ := (bitSet_exists n S).choose

theorem maskFor_lt {n : ℕ} (S : Finset (Fin n)) : maskFor S < 2^n :=
  (bitSet_exists n S).choose_spec.1

theorem bitSet_maskFor {n : ℕ} (S : Finset (Fin n)) : bitSet n (maskFor S) = S :=
  (bitSet_exists n S).choose_spec.2

theorem maskFor_bitSet {n m : ℕ} (hm : m < 2^n) : maskFor (bitSet n m) = m :=
  bitSet_inj (maskFor_lt _) hm (bitSet_maskFor _)

theorem bitSet_full (n : ℕ) : bitSet n (2^n-1) = univ := by
  ext i
  rw [mem_bitSet,Nat.testBit_two_pow_sub_one]
  simp [i.isLt]

def maskSub (x y : ℕ) : Bool := (x &&& y) == x

theorem maskSub_iff {n x y : ℕ} (hx : x < 2^n) : maskSub x y = true ↔ bitSet n x ⊆ bitSet n y := by
  rw [maskSub,beq_iff_eq]
  constructor
  · intro h i hi
    have hb := congrArg (fun m : ℕ => m.testBit i.val) h
    rw [Nat.testBit_and,mem_bitSet.mp hi,Bool.true_and] at hb
    exact mem_bitSet.mpr hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : x.testBit i = true
    · have hin : i < n := by
        by_contra hh
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hh)
        have hn := Nat.testBit_eq_false_of_lt (hx.trans_le hp)
        rw [hn] at hi
        contradiction
      have he := mem_bitSet.mp (h (show (⟨i,hin⟩ : Fin n) ∈ bitSet n x from mem_bitSet.mpr hi))
      simp [hi,he]
    · have hi' : x.testBit i = false := Bool.eq_false_iff.mpr hi
      simp [hi']

theorem bitSet_or (n x y : ℕ) : bitSet n (x ||| y) = bitSet n x ∪ bitSet n y := by
  ext i
  simp only [mem_bitSet,Nat.testBit_or,Bool.or_eq_true,mem_union]

theorem bitSet_or_ne {n x y k : ℕ}
    (h : bitSet n x ∪ bitSet n y ≠ bitSet n k) : x ||| y ≠ k := by
  intro he
  exact h ((bitSet_or n x y).symm.trans (congrArg (bitSet n) he))

def maskCard (n m : ℕ) : ℕ := (bitSet n m).card

def maskImprove (B C D : ℕ) : Bool := (List.range 4).any fun i =>
  B.testBit i && C.testBit i && !(D.testBit i) &&
    (List.range i).all (fun j => !(B.testBit j) || (C.testBit j == D.testBit j))

theorem maskImprove_iff {B C D : ℕ} : maskImprove B C D = true ↔
    Improves (bitSet 4 B) (bitSet 4 C) (bitSet 4 D) := by
  rw [maskImprove,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,hm⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hm
    obtain ⟨⟨⟨hB,hC⟩,hD⟩,hE⟩ := hm
    refine ⟨⟨i,hi⟩,mem_bitSet.mpr hB,mem_bitSet.mpr hC,?_ ,?_⟩
    · exact fun h => by rw [mem_bitSet.mp h] at hD; contradiction
    · intro j hj hBj
      have he := hE _ hj
      rw [mem_bitSet.mp hBj] at he
      simp only [Bool.not_true,Bool.false_or,beq_iff_eq] at he
      simp only [mem_bitSet,he]
  · rintro ⟨i,hB,hC,hD,hE⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range]
    have hD' : D.testBit i.val = false := Bool.eq_false_iff.mpr (fun h => hD (mem_bitSet.mpr h))
    refine ⟨⟨⟨mem_bitSet.mp hB, mem_bitSet.mp hC⟩,by simp [hD']⟩,?_⟩
    intro j hj
    by_cases hB' : B.testBit j = true
    · have hJ : j < 4 := hj.trans i.isLt
      have he := hE ⟨j,hJ⟩ hj (mem_bitSet.mpr hB')
      have he' := Bool.eq_iff_iff.mpr (mem_bitSet.symm.trans (he.trans mem_bitSet))
      simp [hB',he']
    · simp [Bool.eq_false_iff.mpr hB']

def pop5 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 2 | 21 => 3 | 22 => 3 | 23 => 4
  | 24 => 2 | 25 => 3 | 26 => 3 | 27 => 4 | 28 => 3 | 29 => 4 | 30 => 4 | 31 => 5
  | _ => 6

theorem pop5_eq {m : ℕ} (hm : m < 32) : pop5 m = maskCard 5 m := by
  interval_cases m <;> decide

def maskImprove5 (B C D : ℕ) : Bool :=
  let diff := B &&& (C ^^^ D)
  if diff.testBit 0 then C.testBit 0
  else if diff.testBit 1 then C.testBit 1
  else if diff.testBit 2 then C.testBit 2
  else if diff.testBit 3 then C.testBit 3
  else if diff.testBit 4 then C.testBit 4
  else false

theorem maskImprove5_iff {B C D : ℕ} : maskImprove5 B C D = true →
    Improves (bitSet 5 B) (bitSet 5 C) (bitSet 5 D) := by
  have step (i : Fin 5) (hdiff : (B &&& (C ^^^ D)).testBit i.val = true)
      (hC : C.testBit i.val = true)
      (hprev : ∀ j : Fin 5, j < i → (B &&& (C ^^^ D)).testBit j.val = false) :
      Improves (bitSet 5 B) (bitSet 5 C) (bitSet 5 D) := by
    have h1 := and_bit.mp hdiff
    have hD : D.testBit i.val = false := by
      have hx := h1.2
      rw [Nat.testBit_xor, hC] at hx
      cases h : D.testBit i.val <;> simp_all
    refine ⟨i, mem_bitSet.mpr h1.1, mem_bitSet.mpr hC, fun h => by rw [mem_bitSet.mp h] at hD; contradiction, ?_⟩
    intro j hj hBj
    have hp := hprev j hj
    rw [Nat.testBit_and, mem_bitSet.mp hBj, Bool.true_and, Nat.testBit_xor] at hp
    have heq : C.testBit j.val = D.testBit j.val := by
      cases hc : C.testBit j.val <;> cases hd : D.testBit j.val <;> simp_all
    simp only [mem_bitSet, heq]
  intro h
  unfold maskImprove5 at h
  dsimp only at h
  split at h
  · next h0 => exact step 0 h0 h (fun j hj => by omega)
  · next h0 =>
    split at h
    · next h1 =>
      exact step 1 h1 h (fun j hj => by
        have : j = 0 := Fin.ext (by omega)
        subst this; exact Bool.eq_false_iff.mpr h0)
    · next h1 =>
      split at h
      · next h2 =>
        exact step 2 h2 h (fun j hj => by
          fin_cases j
          · exact Bool.eq_false_iff.mpr h0
          · exact Bool.eq_false_iff.mpr h1
          all_goals exact absurd hj (by decide))
      · next h2 =>
        split at h
        · next h3 =>
          exact step 3 h3 h (fun j hj => by
            fin_cases j
            · exact Bool.eq_false_iff.mpr h0
            · exact Bool.eq_false_iff.mpr h1
            · exact Bool.eq_false_iff.mpr h2
            all_goals exact absurd hj (by decide))
        · next h3 =>
          split at h
          · next h4 =>
            exact step 4 h4 h (fun j hj => by
              fin_cases j
              · exact Bool.eq_false_iff.mpr h0
              · exact Bool.eq_false_iff.mpr h1
              · exact Bool.eq_false_iff.mpr h2
              · exact Bool.eq_false_iff.mpr h3
              · exact absurd hj (by decide))
          · contradiction

end Vizing13

end

section

/-! # Tables of nonincreasing words -/

namespace Vizing13

structure Deck where
  width : ℕ
  cols : Matrix

namespace Deck

def join (a b : Deck) : Deck :=
  ⟨a.width + b.width, fun i j =>
    (a.cols i j &&& ones a.width) ||| (b.cols i j <<< a.width)⟩

theorem join_left (a b : Deck) {h : ℕ} (hh : h < a.width) (i j : ℕ) :
    ((a.join b).cols i j).testBit h = (a.cols i j).testBit h := by
  simp [join,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    ones_bit.mpr hh, not_le.mpr hh]

theorem join_right (a b : Deck) (h i j : ℕ) :
    ((a.join b).cols i j).testBit (a.width + h) = (b.cols i j).testBit h := by
  have h0 : (ones a.width).testBit (a.width + h) = false := by
    simp [ones, Nat.shiftLeft_eq]
  simp [join,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,h0]

def takeHead (x : ℕ) (a : Deck) : Deck :=
  ⟨a.width, fun i j => if j = 0 then
    (if x.testBit i then ones a.width else 0) else a.cols i (j-1)⟩

def grow (prev : List ℕ → Deck) : List ℕ → Deck
  | [] => ⟨0,fun _ _ => 0⟩
  | x::xs => (grow prev xs).join (takeHead x (prev (x::xs)))

def words : ℕ → List ℕ → Deck
  | 0 => fun _ => ⟨1,fun _ _ => 0⟩
  | d+1 => grow (words d)

def Covers (a : Deck) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ h < a.width, ∀ i j : ℕ, j < d → (a.cols i j).testBit h = (f j).testBit i

theorem Covers.left {a d f} (ha : Covers a d f) (b : Deck) : Covers (a.join b) d f := by
  obtain ⟨h,hh,ht⟩ := ha
  exact ⟨h,hh.trans_le (Nat.le_add_right _ _),fun i j hj =>
    (join_left a b hh i j).trans (ht i j hj)⟩

theorem Covers.right {b d f} (hb : Covers b d f) (a : Deck) : Covers (a.join b) d f := by
  obtain ⟨h,hh,ht⟩ := hb
  exact ⟨a.width+h,Nat.add_lt_add_left hh _,fun i j hj =>
    (join_right a b h i j).trans (ht i j hj)⟩

theorem Covers.prepend {a d} {f : ℕ → ℕ} (ha : Covers a d (fun j => f (j+1))) :
    Covers (takeHead (f 0) a) (d+1) f := by
  obtain ⟨h,hh,ht⟩ := ha
  refine ⟨h,hh,fun i j hj => ?_⟩
  cases j with
  | zero => cases h0 : (f 0).testBit i <;> simp [takeHead,h0,ones_bit.mpr hh]
  | succ j => simpa only [takeHead,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using (ht i j (Nat.lt_of_succ_lt_succ hj))

theorem words_covers (d : ℕ) (cs : List ℕ) (f : ℕ → ℕ)
    (hs : cs.Pairwise (· > ·)) (hm : ∀ j < d, f j ∈ cs)
    (ho : ∀ i j, i < j → j < d → f j ≤ f i) : Covers (words d cs) d f := by
  induction d generalizing cs f with
  | zero => exact ⟨0,Nat.zero_lt_one,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ d ih =>
    rw [words]
    induction cs with
    | nil => simpa using hm 0 (Nat.succ_pos _)
    | cons x xs hxs =>
      rw [grow]
      obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hs
      by_cases hx : f 0 = x
      · subst x
        apply Covers.right
        apply Covers.prepend
        apply ih _ _ hs
        · exact fun j hj => hm _ (Nat.succ_lt_succ hj)
        · exact fun i j hij hj => ho _ _ (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)
      · apply Covers.left
        apply hxs hp
        intro j hj
        rcases List.mem_cons.mp (hm j hj) with e|e
        · have h0 := ht _ ((List.mem_cons.mp (hm 0 (Nat.succ_pos d))).resolve_left hx)
          have hle : f j ≤ f 0 := by
            cases j with
            | zero => exact le_rfl
            | succ j => exact ho _ _ (Nat.succ_pos j) hj
          exact False.elim (h0.not_ge (e ▸ hle))
        · exact e

end Deck
end Vizing13

end

section

/-! # Legal intersections of a neighbor of the root with the outside set -/

namespace Vizing13
open Finset
open scoped Classical

def aCell (a i j : ℕ) : Bool :=
  i == j || a.testBit (edgePos (min i j) (max i j))

theorem KnownA.aCell_iff {G : SimpleGraph V} {m a : ℕ} (ha : KnownA G m a)
    {x y : V} (hx : x.val < m) (hy : y.val < m) :
    aCell a x y = true ↔ Cvr G x y := by
  rcases lt_trichotomy x.val y.val with h | h | h
  · simpa only [aCell, beq_eq_false_iff_ne.mpr h.ne, Bool.false_or, min_eq_left h.le,
      max_eq_right h.le] using ha x y h hy
  · have e : x = y := Fin.ext h
    simp [e,aCell,Cvr]
  · rw [cvr_comm]
    simpa only [aCell, beq_eq_false_iff_ne.mpr h.ne', Bool.false_or, min_eq_right h.le,
      max_eq_left h.le] using ha y x h hx

def aDegree (m a i : ℕ) : ℕ :=
  ((univ : Finset (Fin m)).filter fun x => i ≠ x.val ∧ aCell a i x.val = true).card

def choiceTest (m a c : ℕ) : Bool :=
  decide (maskCard m c < 12 - m) && (List.range m).all fun i =>
    (!c.testBit i || decide (aDegree m a i < 12 - m)) &&
    (List.range m).any (fun j => !aCell a i j && !c.testBit j)

def choices (m a : ℕ) : List ℕ :=
  ((List.range (2 ^ m)).filter (choiceTest m a)).reverse

theorem choices_sorted (m a : ℕ) : (choices m a).Pairwise (· > ·) := by
  rw [choices,List.pairwise_reverse]
  exact List.pairwise_lt_range.filter _

private noncomputable def smallAdj (G : SimpleGraph V) {m : ℕ} (hm : m ≤ 8) (x : V) :=
  (univ : Finset (Fin m)).filter fun i : Fin m => G.Adj x ⟨i.val,by omega⟩

private theorem smallAdj_lt {G : SimpleGraph V} {m : ℕ} (hm : m ≤ 8) (hn : Normal G m)
    {x z : V} (hz : m ≤ z.val) (hxz : G.Adj x z) :
    (smallAdj G hm x).card < 12-m := by
  let e : Fin m ↪ V := Fin.castLEEmb (by show m ≤ 13; omega)
  have hs : (smallAdj G hm x).map e ⊂ univ.filter (G.Adj x) := by
    constructor
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · intro hsub
      obtain ⟨j,_,he⟩ := mem_map.mp (hsub (mem_filter.mpr ⟨mem_univ z,hxz⟩))
      have hv : j.val = z.val := congrArg Fin.val he
      omega
  have hcard := card_lt_card hs
  rw [card_map] at hcard
  exact hcard.trans_le (hn.cap x)

private theorem aDegree_eq {G : SimpleGraph V} {m a : ℕ} (hm : m ≤ 8) (ha : KnownA G m a)
    {x : V} (hx : x.val < m) :
    aDegree m a x.val = (smallAdj G hm x).card := by
  unfold aDegree smallAdj
  apply congrArg Finset.card
  ext j
  let t : V := ⟨j,by omega⟩
  simp only [mem_filter,mem_univ,true_and]
  rw [ha.aCell_iff hx (show t.val < m from j.isLt)]
  exact ⟨fun h => h.2.resolve_left (fun e => h.1 (congrArg Fin.val e)),
    fun e => ⟨fun he => e.ne (Fin.ext he),Or.inr e⟩⟩

private theorem choice_memory {G : SimpleGraph V} {m a : ℕ} (hm : m ≤ 8)
    (hg : Good G) (hn : Normal G m) (ha : KnownA G m a)
    (b : V) (hb : m ≤ b.val) (hb' : b.val < 12) :
    maskFor (smallAdj G hm b) ∈ choices m a := by
  let c := maskFor (smallAdj G hm b)
  have he : ∀ i : Fin m, (c.testBit i.val = true ↔ G.Adj b ⟨i.val,by omega⟩) := by
    intro i
    rw [← mem_bitSet (n:=m) (i:=i),bitSet_maskFor]
    simp only [smallAdj,mem_filter,mem_univ,true_and]
  change c ∈ choices m a
  rw [choices,List.mem_reverse,List.mem_filter,List.mem_range]
  refine ⟨maskFor_lt _,?_⟩
  rw [choiceTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rw [maskCard,bitSet_maskFor]
    have hnb : G.Adj 12 b := ((hn.root b).mpr hb).resolve_left
      (fun e => by have h1 : (12 : ℕ) = b.val := congrArg Fin.val e; omega)
    exact smallAdj_lt hm hn (z:=12) (by show m ≤ 12; omega) hnb.symm
  intro i hi
  have hmi := List.mem_range.mp hi
  let x : V := ⟨i,by omega⟩
  rw [Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true]
  constructor
  · by_cases h : c.testBit i = true
    · have hadj : G.Adj b x := (he ⟨i,hmi⟩).mp h
      right
      rw [decide_eq_true_eq,aDegree_eq hm ha (x:=x) hmi]
      exact smallAdj_lt hm hn hb hadj.symm
    · exact Or.inl (by simp [h])
  · obtain ⟨t,ht,htb,htx⟩ := hg.1 12 b x
    have ht' := lt_of_not_ge (fun h => ht ((hn.root t).mpr h))
    refine ⟨t,List.mem_range.mpr ht',?_⟩
    have htx' : ¬ aCell a i t.val = true :=
      fun h => htx ((ha.aCell_iff (x:=x) hmi ht').mp h)
    have hb' : ¬ c.testBit t.val = true := fun h => htb (Or.inr ((he ⟨t.val,ht'⟩).mp h))
    simp [htx',hb']

theorem cross_words {G : SimpleGraph V} {m a : ℕ} (hm : m ≤ 8)
    (hg : Good G) (hn : Normal G m) (ha : KnownA G m a) :
    let W := Deck.words (12-m) (choices m a)
    ∃ h < W.width, ∀ i j : V, i.val < m → m ≤ j.val → j.val < 12 →
      ((W.cols i (j.val-m)).testBit h = true ↔ Cvr G i j) := by
  let f : ℕ → ℕ := fun j =>
    if hj : j < 12-m then maskFor (smallAdj G hm ⟨m+j,by omega⟩) else 0
  have hf : ∀ j < 12-m, f j ∈ choices m a := by
    intro j hj
    dsimp only [f]
    rw [dite_eq_left hj]
    exact choice_memory hm hg hn ha _ (Nat.le_add_right _ _) (by show m + j < 12; omega)
  have he : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12-m),
      (f j).testBit u = true ↔ Cvr G ⟨u,by omega⟩ ⟨m+j,by omega⟩ := by
    intro u hu j hj
    let v : Fin m := ⟨u,hu⟩
    dsimp only [f]
    rw [dite_eq_left hj,← mem_bitSet (n:=m) (i:=v),bitSet_maskFor,cvr_comm]
    simp only [smallAdj,mem_filter,mem_univ,true_and,Cvr]
    rw [or_iff_right (fun e => by have : m + j = u := congrArg Fin.val e;omega)]
  have hb : ∀ j < 12-m, f j < 2^m := by
    intro j hj
    exact List.mem_range.mp (List.mem_filter.mp (List.mem_reverse.mp (hf j hj))).1
  obtain ⟨h,hh,ht⟩ := Deck.words_covers _ _ f (choices_sorted m a) hf
    (matrixSorted_of_normal hn f he hb)
  refine ⟨h,hh,fun i j hi hj hj' => ?_⟩
  rw [ht i (j.val-m) (by omega)]
  have hy := he i hi (j.val-m) (by omega)
  simpa only [Nat.add_sub_of_le hj] using hy

end Vizing13

end

section

open scoped Classical

namespace Vizing13

def lexBits {α : Type} (full : ℕ) (known : α → Bool) (old new : α → ℕ) : List α → ℕ
  | [] => full
  | x :: xs =>
    if known x then
      (old x &&& negBits full (new x)) |||
        (negBits full (old x ^^^ new x) &&& lexBits full known old new xs)
    else full

theorem lexBits_fail {α : Type} {full h : ℕ} (hf : full.testBit h = true) (known : α → Bool)
    (old new weight : α → ℕ) (xs : List α)
    (hs : xs.Pairwise (fun a b => weight b < weight a))
    (hn : ¬ (lexBits full known old new xs).testBit h = true) :
    ∃ x ∈ xs, known x = true ∧ (old x).testBit h = false ∧ (new x).testBit h = true ∧
      ∀ y ∈ xs, y ≠ x → weight x ≤ weight y →
        known y = true ∧ (old y).testBit h = (new y).testBit h := by
  induction xs with
  | nil => exact (hn hf).elim
  | cons x xs ih =>
    have hknown : known x = true := by
      by_contra hno
      exact hn (by simp [lexBits,hno,hf])
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    have hn' := hn
    simp only [lexBits, hknown, ite_true, or_bit, and_bit, negBits_bit hf,
      Nat.testBit_xor] at hn'
    cases ho : (old x).testBit h <;> cases he : (new x).testBit h
    · have hrec : ¬ (lexBits full known old new xs).testBit h = true := by
        simpa [ho,he] using hn'
      obtain ⟨y,hy,hyK,hyO,hyN,hprev⟩ := ih ht hrec
      refine ⟨y,List.mem_cons_of_mem _ hy,hyK,hyO,hyN,?_⟩
      intro z hz hzy hw
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hknown,ho.trans he.symm⟩
      · exact hprev z hz hzy hw
    · refine ⟨x,List.mem_cons_self, hknown,ho,he,?_⟩
      intro y hy hne hweight
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hne rfl).elim
      · exact (not_le_of_gt (hh y hy) hweight).elim
    · exact (hn' (.inl ⟨ho,by simp [he]⟩)).elim
    · have hrec : ¬ (lexBits full known old new xs).testBit h = true := by
        simpa [ho,he] using hn'
      obtain ⟨y,hy,hyK,hyO,hyN,hprev⟩ := ih ht hrec
      refine ⟨y,List.mem_cons_of_mem _ hy,hyK,hyO,hyN,?_⟩
      intro z hz hzy hw
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hknown,ho.trans he.symm⟩
      · exact hprev z hz hzy hw

end Vizing13

end

section

open scoped Classical

namespace Vizing13

def pairWeight (m x y : ℕ) : ℕ := wt m (min x y) (max x y)

theorem pairWeight_comm (m x y : ℕ) : pairWeight m x y = pairWeight m y x := by
  simp only [pairWeight, min_comm, max_comm]

theorem pairWeight_upper {m x y : ℕ} (h : x < y) : pairWeight m x y = wt m x y := by
  simp only [pairWeight, min_eq_left h.le, max_eq_right h.le]

private theorem wt_injective {m a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hb : b < 13) (hd : d < 13) (h : wt m a b = wt m c d) : a = c ∧ b = d := by
  unfold wt at h
  split_ifs at h <;> omega

theorem pairWeight_injective {m a b c d : ℕ} (ha : a < 13) (hb : b < 13)
    (hc : c < 13) (hd : d < 13) (hab : a ≠ b) (hcd : c ≠ d)
    (he : pairWeight m a b = pairWeight m c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · exact .inl (wt_injective h1 h2 hb hd (by simpa only [pairWeight_upper h1, pairWeight_upper h2] using he))
  · rw [pairWeight_comm m c d] at he
    exact .inr (wt_injective h1 h2 hb hc (by simpa only [pairWeight_upper h1, pairWeight_upper h2] using he))
  · rw [pairWeight_comm m a b] at he
    exact .inr ((wt_injective h1 h2 ha hd (by simpa only [pairWeight_upper h1, pairWeight_upper h2] using he)).symm)
  · rw [pairWeight_comm m a b, pairWeight_comm m c d] at he
    exact .inl ((wt_injective h1 h2 ha hc (by simpa only [pairWeight_upper h1, pairWeight_upper h2] using he)).symm)

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

noncomputable section

theorem cvr_symm {G : SimpleGraph V} {x y : V} : Cvr G x y → Cvr G y x :=
  fun h => h.imp Eq.symm SimpleGraph.Adj.symm

theorem robust_miss {G : SimpleGraph V} (hG : Robust G) {S : Finset V}
    (hs : S.card ≤ 3) : ∃ x : V, ∀ y ∈ S, ¬ Cvr G y x := by
  obtain ⟨T, hST, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by decide : 3 ≤ (univ : Finset V).card)
  obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp hcard
  obtain ⟨a, hx, hy, hz⟩ := hG x y z
  refine ⟨a, fun b hb => ?_⟩
  have hb' : b = x ∨ b = y ∨ b = z := by simpa using hST hb
  rcases hb' with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

def hits (G : SimpleGraph V) (p : Fin 3 → V) (S : Finset V) : Finset (Fin 3) :=
  univ.filter (fun i => ∃ x ∈ S, Cvr G (p i) x)

theorem mem_hits {G : SimpleGraph V} {p : Fin 3 → V} {S : Finset V} {i : Fin 3} :
    i ∈ hits G p S ↔ ∃ x ∈ S, Cvr G (p i) x := by simp [hits]

def spare (G : SimpleGraph V) (p : Fin 3 → V) (S : Finset V) : Prop :=
  (hits G p S).card < S.card

theorem hit_card_and_complete {G : SimpleGraph V} {p : Fin 3 → V}
    (hp : ∀ i j, i ≠ j → ¬ Meet G (p i) (p j)) (S : Finset V) :
    (hits G p S).card ≤ S.card ∧
      (¬ spare G p S → ∀ x ∈ S, ∃ i, Cvr G (p i) x) := by
  let pick (i : Fin 3) := if hi : i ∈ hits G p S then (mem_hits.mp hi).choose else p i
  have hhit (i : Fin 3) (hi : i ∈ hits G p S) : pick i ∈ S ∧ Cvr G (p i) (pick i) := by
    simpa only [pick, dite_eq_left hi] using (mem_hits.mp hi).choose_spec
  have hinj : Set.InjOn pick ↑(hits G p S) := by
    intro i hi j hj he
    by_contra hn
    exact hp i j hn ⟨pick i, (hhit i hi).2, by simpa only [he] using (hhit j hj).2⟩
  have hsub : (hits G p S).image pick ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hhit i hi).1
  have hcard := Finset.card_image_of_injOn hinj
  refine ⟨hcard ▸ card_le_card hsub, fun hn x hx => ?_⟩
  have he : (hits G p S).image pick = S :=
    eq_of_subset_of_card_le hsub (hcard.symm ▸ le_of_not_gt hn)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (he.symm ▸ hx)
  exact ⟨i, (hhit i hi).2⟩

theorem independent_dominates {W : Type} [Fintype W] (H : SimpleGraph W) (E : Finset W) :
    ∃ J : Finset W, J ⊆ E ∧ (∀ w ∈ J, ∀ z ∈ J, ¬ H.Adj w z) ∧
      ∀ w ∈ E, ∃ z ∈ J, z = w ∨ H.Adj z w := by
  let independent (J : Finset W) := ∀ w ∈ J, ∀ z ∈ J, ¬ H.Adj w z
  let sets := E.powerset.filter independent
  have hn : sets.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [independent]⟩⟩
  obtain ⟨J, hJ, hmax⟩ := exists_max_image sets card hn
  have hsub := mem_powerset.mp (mem_filter.mp hJ).1
  have hI := (mem_filter.mp hJ).2
  refine ⟨J, hsub, hI, fun w hw => ?_⟩
  by_contra hnone
  have hwJ : w ∉ J := fun h => hnone ⟨w,h,.inl rfl⟩
  have hnot (z : W) (hz : z ∈ J) : ¬ H.Adj z w := fun h => hnone ⟨z,hz,.inr h⟩
  have hin : insert w J ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hw, hsub⟩), ?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with he | hx'
    · rcases mem_insert.mp hy with he' | hy'
      · subst x; subst y
        exact fun ha => H.irrefl ha
      · subst x
        exact fun hadj => hnot y hy' hadj.symm
    · rcases mem_insert.mp hy with he | hy'
      · subst y
        exact hnot x hx'
      · exact hI x hx' y hy'
  have hc := hmax _ hin
  rw [card_insert_of_notMem hwJ] at hc
  omega

variable {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {S : W → Finset V}

theorem safe_recolor (hG : Robust G) {p : Fin 3 → V}
    (hp : ∀ i j, i ≠ j → ¬ Meet G (p i) (p j))
    (hs : ∀ w x, (∀ y ∈ S w, ¬ Cvr G y x) → ∃ w', H.Adj w w' ∧ x ∈ S w')
    {w : W} (hb : ∀ j, (j = w ∨ H.Adj w j) → ¬ spare G p (S j)) :
    ∃ i ∈ hits G p (S w), p i ∉ S w ∧ ∃ j, H.Adj w j ∧ i ∈ hits G p (S j) := by
  let I := hits G p (S w)
  let J := univ.filter (fun i : Fin 3 => i ∉ I)
  let A := S w ∪ J.image p
  have hcard : A.card ≤ 3 := by
    have hcompl : I.card + J.card = 3 := by
      simpa only [J, filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) (fun i => i ∈ I))
    have hS : (S w).card ≤ I.card := le_of_not_gt (hb w (.inl rfl))
    exact (card_union_le _ _).trans (by have := card_image_le (s := J) (f := p); omega)
  obtain ⟨x, hx⟩ := robust_miss hG hcard
  have hloc (y : V) (hy : y ∈ S w) : ¬ Cvr G y x := hx y (mem_union_left _ hy)
  obtain ⟨j, hj, hxj⟩ := hs w x hloc
  obtain ⟨i, hi⟩ := (hit_card_and_complete hp (S j)).2 (hb j (.inr hj)) x hxj
  have hiI : i ∈ I := by
    by_contra hn
    exact hx (p i) (mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _, hn⟩))) hi
  exact ⟨i, hiI, fun hh => hloc _ hh hi, j, hj, mem_hits.mpr ⟨x, hxj, hi⟩⟩

end

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

def swapIndex (u v a : ℕ) : ℕ :=
  if a = u then v else if a = v then u else a

def swapChanges (u v n : ℕ) : Bool :=
  ((n/12 == u) || (n/12 == v)) != ((Nat.mod n 12 == u) || (Nat.mod n 12 == v))

def edgeIndices (m : ℕ) : List ℕ :=
  ((List.range 144).filter fun n => n/12 < Nat.mod n 12).insertionSort
    (fun a b => wt m (b/12) (Nat.mod b 12) ≤ wt m (a/12) (Nat.mod a 12))

theorem mem_edgeIndices {m n : ℕ} :
    n ∈ edgeIndices m ↔ n < 144 ∧ n/12 < Nat.mod n 12 := by
  simp [edgeIndices]

theorem sorted_edgeIndices (m : ℕ) :
    (edgeIndices m).Pairwise (fun a b => wt m (b/12) (Nat.mod b 12) < wt m (a/12) (Nat.mod a 12)) := by
  let raw := (List.range 144).filter (fun n => n/12 < Nat.mod n 12)
  let cmp (a b : ℕ) := wt m (b/12) (Nat.mod b 12) ≤ wt m (a/12) (Nat.mod a 12)
  let : Std.Total cmp := ⟨fun a b => by dsimp [cmp]; omega⟩
  let : IsTrans ℕ cmp := ⟨fun a b c => by dsimp [cmp]; omega⟩
  have hdup : (edgeIndices m).Nodup :=
    ((List.perm_insertionSort cmp raw).nodup_iff).mpr (List.nodup_range.filter _)
  have hmono : (edgeIndices m).Pairwise (fun a b => wt m (b/12) (Nat.mod b 12) ≤ wt m (a/12) (Nat.mod a 12)) := by
    exact List.pairwise_insertionSort cmp raw
  exact (hmono.and hdup).imp_of_mem fun ha hb hh => by
    rename_i a b
    have ⟨hb₀,hb₁⟩ := mem_edgeIndices.mp hb
    have ⟨ha₀,ha₁⟩ := mem_edgeIndices.mp ha
    have hmA : Nat.mod a 12 < 12 := Nat.mod_lt a (by decide)
    have hmB : Nat.mod b 12 < 12 := Nat.mod_lt b (by decide)
    apply lt_of_le_of_ne hh.1
    intro he
    obtain ⟨h1,h2⟩ | ⟨h1,h2⟩ :=
      pairWeight_injective (m := m) (a := b/12) (b := Nat.mod b 12)
        (c := a/12) (d := Nat.mod a 12) (by omega) (hmB.trans (by decide)) (by omega) (hmA.trans (by decide))
        hb₁.ne ha₁.ne (by rwa [pairWeight_upper hb₁, pairWeight_upper ha₁])
    · exact hh.2 (by
        calc
          a = Nat.mod a 12 + 12 * (a/12) := (Nat.mod_add_div a 12).symm
          _ = Nat.mod b 12 + 12 * (b/12) := by rw [← h1, ← h2]
          _ = b := Nat.mod_add_div b 12)
    · omega

theorem swapIndex_agrees (u v x : V) :
    swapIndex u v x = ((Equiv.swap u v) x).val := by
  by_cases hx : x = u
  · subst x
    simp [swapIndex, Equiv.swap_apply_left]
  · have hxu : x.val ≠ u.val := fun ha => hx (Fin.ext ha)
    by_cases hy : x = v
    · subst x
      simp [swapIndex, hxu, Equiv.swap_apply_right]
    · have hxv : x.val ≠ v.val := fun ha => hy (Fin.ext ha)
      simp [swapIndex, hxu, hxv, Equiv.swap_apply_of_ne_of_ne hx hy]

def orderedRead (N : Matrix) (i j : ℕ) : ℕ := N (min i j) (max i j)

def scanSwap (full : ℕ) (edges : List ℕ) (K : ℕ → ℕ → Bool) (N : Matrix) (u v : ℕ) : ℕ :=
  lexBits full
    (fun n =>
      K (n/12) (Nat.mod n 12) &&
        K (min (swapIndex u v (n/12)) (swapIndex u v (Nat.mod n 12)))
          (max (swapIndex u v (n/12)) (swapIndex u v (Nat.mod n 12))))
    (fun n => N (n/12) (Nat.mod n 12))
    (fun n => orderedRead N (swapIndex u v (n/12)) (swapIndex u v (Nat.mod n 12)))
    (edges.filter (swapChanges u v))

end Vizing13

end

section

open scoped Classical

namespace Vizing13

theorem swap_partition (m : ℕ) (u v : V)
    (hpart : u.val < m ↔ v.val < m) (x : V) :
    ((Equiv.swap u v) x).val < m ↔ x.val < m := by
  by_cases hu : x = u
  · subst x
    rw [Equiv.swap_apply_left]
    exact hpart.symm
  · by_cases hv : x = v
    · subst x
      rw [Equiv.swap_apply_right]
      exact hpart
    · rw [Equiv.swap_apply_of_ne_of_ne hu hv]

theorem needs_comparison {G : SimpleGraph V} {m : ℕ} (hn : Normal G m)
    {u v : V} (hu : u.val < 12) (hv : v.val < 12)
    (hpart : u.val < m ↔ v.val < m) {a b : V} (hab : a < b)
    (hc : Cvr G a b) (hnot : ¬ Cvr G ((Equiv.swap u v) a) ((Equiv.swap u v) b)) :
    b.val < 12 ∧ swapChanges u v (a.val*12+b.val) = true := by
  have hb11 : b.val < 12 := by
    by_contra hh
    have hb : b = 12 := Fin.ext (by have := b.isLt; omega)
    subst b
    have hfixed : (Equiv.swap u v) 12 = 12 := Equiv.swap_apply_of_ne_of_ne
      (fun he => by have h := congrArg Fin.val he; simp at h; omega)
      (fun he => by have h := congrArg Fin.val he; simp at h; omega)
    have ha := (hn.root a).mp (cvr_symm hc)
    rw [hfixed] at hnot
    apply hnot
    apply cvr_symm
    apply (hn.root _).mpr
    simpa only [Nat.not_lt] using (not_congr (swap_partition m u v hpart a)).mpr
      (Nat.not_lt.mpr ha)
  have hd : (a.val*12+b.val)/12 = a.val := by omega
  have hr : Nat.mod (a.val*12+b.val) 12 = b.val := by
    change (a.val*12+b.val) % 12 = b.val
    omega
  have hTest (x : V) : ((x.val == u.val) || (x.val == v.val)) = true ↔ x = u ∨ x = v := by
    simp only [Bool.or_eq_true, beq_iff_eq, Fin.val_inj]
  refine ⟨hb11,?_⟩
  rw [swapChanges, hd, hr]
  by_cases ha : a = u ∨ a = v
  · have haB := (hTest a).mpr ha
    by_cases hb : b = u ∨ b = v
    · exfalso
      rcases ha with he|he <;> rcases hb with hf|hf
      · exact hab.ne (he.trans hf.symm)
      · subst a; subst b
        exact hnot (by simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using cvr_symm hc)
      · subst a; subst b
        exact hnot (by simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using cvr_symm hc)
      · exact hab.ne (he.trans hf.symm)
    · have hbB : ((b.val == u.val) || (b.val == v.val)) = false := Bool.eq_false_iff.mpr (hb ∘ (hTest b).mp)
      simp [haB,hbB]
  · have haB : ((a.val == u.val) || (a.val == v.val)) = false := Bool.eq_false_iff.mpr (ha ∘ (hTest a).mp)
    by_cases hb : b = u ∨ b = v
    · have hbB := (hTest b).mpr hb
      simp [haB,hbB]
    · exfalso
      apply hnot
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (.inl h)) (fun h => ha (.inr h)),
        Equiv.swap_apply_of_ne_of_ne (fun h => hb (.inl h)) (fun h => hb (.inr h))]
      exact hc

theorem scanSwap_bit {G : SimpleGraph V} {m full h : ℕ} (hf : full.testBit h = true)
    (hn : Normal G m) (K : ℕ → ℕ → Bool) (N : Matrix)
    (hN : ∀ i j : V, i < j → j.val < 12 → K i j = true →
      ((N i j).testBit h = true ↔ Cvr G i j))
    (u v : V) (hu : u.val < 12) (hv : v.val < 12)
    (hpart : u.val < m ↔ v.val < m) :
    (scanSwap full (edgeIndices m) K N u v).testBit h = true := by
  let e := Equiv.swap u v
  let E := (edgeIndices m).filter (swapChanges u v)
  let known (n : ℕ) := K (n/12) (Nat.mod n 12) &&
        K (min (swapIndex u v (n/12)) (swapIndex u v (Nat.mod n 12)))
          (max (swapIndex u v (n/12)) (swapIndex u v (Nat.mod n 12)))
  let old (n : ℕ) := N (n/12) (Nat.mod n 12)
  let new (n : ℕ) := orderedRead N (swapIndex u v (n/12)) (swapIndex u v (Nat.mod n 12))
  let w (n : ℕ) := wt m (n/12) (Nat.mod n 12)
  have h11 : e 12 = 12 := Equiv.swap_apply_of_ne_of_ne
    (fun he => by have hh := congrArg Fin.val he; simp at hh; omega)
    (fun he => by have hh := congrArg Fin.val he; simp at hh; omega)
  have stays (x : V) (hx : x.val < 12) : (e x).val < 12 := by
    by_contra h
    have hek : e x = 12 := Fin.ext (by have := (e x).isLt; omega)
    have hex := e.injective (hek.trans h11.symm)
    have hval := congrArg Fin.val hex
    simp at hval
    omega
  have reads (a b : V) (hab : a < b) (hb : b.val < 12) (n : ℕ)
      (haN : n/12 = a.val) (hbN : Nat.mod n 12 = b.val) (hkn : known n = true) :
      ((old n).testBit h = true ↔ Cvr G a b) ∧
        ((new n).testBit h = true ↔ Cvr G (e a) (e b)) := by
    have hkn' : K a b = true ∧ K (min (e a).val (e b).val) (max (e a).val (e b).val) = true := by
      have hkk := (Bool.and_eq_true _ _).mp hkn
      simpa only [haN,hbN,swapIndex_agrees] using hkk
    have hint : a.val < 12 := lt_trans hab hb
    refine ⟨by simpa only [old,haN,hbN] using hN a b hab hb hkn'.1,?_⟩
    simp only [new, orderedRead, haN, hbN, swapIndex_agrees]
    rcases lt_or_gt_of_ne (fun he => hab.ne (e.injective he)) with hl|hl
    · have hl' : (e a).val ≤ (e b).val := hl.le
      change (N (min (e a).val (e b).val) (max (e a).val (e b).val)).testBit h = true ↔ _
      simp only [min_eq_left hl', max_eq_right hl'] at hkn' ⊢
      exact hN (e a) (e b) hl (stays b hb) hkn'.2
    · have hl' : (e b).val ≤ (e a).val := hl.le
      change (N (min (e a).val (e b).val) (max (e a).val (e b).val)).testBit h = true ↔ _
      simp only [min_eq_right hl', max_eq_left hl'] at hkn' ⊢
      exact (hN (e b) (e a) hl (stays a hint) hkn'.2).trans ⟨cvr_symm,cvr_symm⟩
  by_contra hfail
  change ¬ (lexBits full known old new E).testBit h = true at hfail
  obtain ⟨n,hnE,hknown,h0,h1,hprev⟩ := lexBits_fail hf known old new w E
    ((sorted_edgeIndices m).filter _) hfail
  have hnd := (mem_edgeIndices.mp (List.mem_filter.mp hnE).1).2
  have hnmod : Nat.mod n 12 < 12 := Nat.mod_lt n (by decide)
  let a : V := ⟨n/12,hnd.trans (hnmod.trans (by decide))⟩
  let b : V := ⟨Nat.mod n 12,hnmod.trans (by decide)⟩
  have hread := reads a b hnd hnmod n rfl rfl hknown
  have hno : ¬ Cvr G a b := fun h => Bool.false_ne_true (h0.symm.trans (hread.1.mpr h))
  obtain ⟨s,t,hst,hw,hc,hloss⟩ := hn.order e h11 (swap_partition m u v hpart)
    a b hnd hno (hread.2.mp h1)
  obtain ⟨ht,hchange⟩ := needs_comparison hn hu hv hpart hst hc hloss
  let q := s.val*12+t.val
  have hsval : s.val < t.val := hst
  have hdiv : q/12 = s.val := by dsimp [q]; omega
  have hmod : Nat.mod q 12 = t.val := by
    change (s.val*12+t.val) % 12 = t.val
    omega
  have hq : q ∈ E := List.mem_filter.mpr ⟨mem_edgeIndices.mpr
    ⟨by dsimp [q]; omega, by rwa [hdiv,hmod]⟩,hchange⟩
  have hqW : w n ≤ w q := by simpa only [w,hdiv,hmod] using hw
  have hneq : q ≠ n := by
    intro he
    have hs : s = a := Fin.ext (by rw [← hdiv, he])
    have ht' : t = b := Fin.ext (by rw [← hmod, he])
    exact hno (hs ▸ ht' ▸ hc)
  obtain ⟨hK,hEq⟩ := hprev q hq hneq hqW
  have hread' := reads s t hst ht q hdiv hmod hK
  exact hloss (hread'.2.mp (hEq ▸ hread'.1.mpr hc))

end Vizing13

end

section

open scoped Classical

namespace Vizing13

private theorem weight_low {m a b : ℕ} (ha : a < m) (hb : b < m) :
    pairWeight m a b = 600 - (min a b * 13 + max a b) := by
  simp only [pairWeight, wt, ite_eq_left (max_lt_iff.mpr ⟨ha,hb⟩)]

private theorem weight_low_antitone {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (ha12 : a < 13) (hc12 : c < 13) (hbc : b < c) :
    pairWeight m a c < pairWeight m a b := by
  rw [weight_low ha hc, weight_low ha hb]
  simp only [Nat.min_def, Nat.max_def]
  split_ifs <;> omega

private theorem swap_hit_iff (u v a : V) :
    ((a.val == u.val) || (a.val == v.val)) = true ↔ a = u ∨ a = v := by
  simp only [Bool.or_eq_true, beq_iff_eq, Fin.val_inj]

theorem normal_first_neighbor {G : SimpleGraph V} {m : ℕ} (hn : Normal G m) (hm : m ≤ 12)
    {u v z : V} (huv : u < v) (hvm : v.val < m) (hzm : z.val < m)
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hprev : ∀ t : V, t < z → t ≠ u → t ≠ v → (Cvr G u t ↔ Cvr G v t))
    (hz : Cvr G v z) : Cvr G u z := by
  by_contra hno
  let e := Equiv.swap u v
  have hum : u.val < m := lt_trans huv hvm
  have hu : u.val < 12 := by omega
  have hv : v.val < 12 := by omega
  have hpart : u.val < m ↔ v.val < m := iff_of_true hum hvm
  have h11 : e 12 = 12 := Equiv.swap_apply_of_ne_of_ne
    (fun he => by have h := congrArg Fin.val he; simp at h; omega)
    (fun he => by have h := congrArg Fin.val he; simp at h; omega)
  have hPos : Cvr G (e u) (e z) := by
    change Cvr G ((Equiv.swap u v) u) ((Equiv.swap u v) z)
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have hloss : ∃ a b : V, a < b ∧ pairWeight m u z ≤ wt m a b ∧
      Cvr G a b ∧ ¬ Cvr G (e a) (e b) := by
    rcases lt_or_gt_of_ne hzu.symm with h | h
    · obtain ⟨a,b,hab,hw,hcov,hnc⟩ := hn.order e h11 (swap_partition m u v hpart) _ _ h hno hPos
      exact ⟨a,b,hab,by rwa [pairWeight_upper (show u.val < z.val from h)],hcov,hnc⟩
    · have hh : ¬ Cvr G z u := fun hc => hno (cvr_symm hc)
      obtain ⟨a,b,hab,hw,hcov,hnc⟩ := hn.order e h11 (swap_partition m u v hpart) _ _ h hh (cvr_symm hPos)
      exact ⟨a,b,hab,by rwa [pairWeight_comm m u z, pairWeight_upper (show z.val < u.val from h)],hcov,hnc⟩
  obtain ⟨a,b,hab,hw,habOld,habNew⟩ := hloss
  obtain ⟨hb11,hchange⟩ := needs_comparison hn hu hv hpart hab habOld habNew
  have ho : pairWeight m u z ≤ pairWeight m a b := by
    rwa [pairWeight_upper (show a.val < b.val from hab)]
  have hd : (a.val*12+b.val)/12 = a.val := by omega
  have hr : Nat.mod (a.val*12+b.val) 12 = b.val := by
    change (a.val*12+b.val) % 12 = b.val
    omega
  simp only [swapChanges, hd, hr] at hchange
  have same (p k : V) (hp : p = u ∨ p = v) (hku : k ≠ u) (hkv : k ≠ v)
      (hweit : pairWeight m u z ≤ pairWeight m p k) (hpk : Cvr G p k) :
      Cvr G (e p) (e k) := by
    have hpm : p.val < m := hp.elim (fun hh => hh.symm ▸ hum) (fun hh => hh.symm ▸ hvm)
    have hkm : k.val < m := by
      by_contra hk
      rw [pairWeight_upper (show p.val < k.val by omega)] at hweit
      simp only [weight_low hum hzm, wt, ite_eq_left hpm, ite_eq_right hk] at hweit
      have h1 := u.isLt
      have h2 := z.isLt
      have hmax := max_lt_iff.mpr (show u.val < 13 ∧ z.val < 13 from ⟨h1,h2⟩)
      have hmin := min_lt_iff.mpr (show u.val < 13 ∨ z.val < 13 from .inl h1)
      omega
    have heK : e k = k := Equiv.swap_apply_of_ne_of_ne hku hkv
    have low (x : V) (hx : x.val < m) : pairWeight m v x < pairWeight m u x := by
      rw [pairWeight_comm m v x, pairWeight_comm m u x]
      exact weight_low_antitone hx hum hvm x.isLt v.isLt huv
    have hprior : pairWeight m p k ≤ pairWeight m u k := by
      rcases hp with rfl | rfl
      · exact le_rfl
      · exact (low k hkm).le
    have hkz : k ≤ z := by
      apply le_of_not_gt
      intro hk
      exact (weight_low_antitone hum hzm hkm u.isLt k.isLt hk).not_ge (hweit.trans hprior)
    rcases hkz.eq_or_lt with heq | hlt
    · subst k
      rcases hp with rfl | rfl
      · exact (hno hpk).elim
      · exact ((low z hzm).not_ge hweit).elim
    · rw [heK]
      rcases hp with hp | hp
      · rw [hp, show e u = v from Equiv.swap_apply_left _ _]
        exact (hprev _ hlt hku hkv).mp (hp ▸ hpk)
      · rw [hp, show e v = u from Equiv.swap_apply_right _ _]
        exact (hprev _ hlt hku hkv).mpr (hp ▸ hpk)
  by_cases ha : a = u ∨ a = v
  · have ha' := (swap_hit_iff u v a).mpr ha
    have hb' : ¬ (b = u ∨ b = v) := by
      intro hb
      simp only [ha', (swap_hit_iff u v b).mpr hb] at hchange
      contradiction
    exact habNew (same a b ha (fun h => hb' (.inl h)) (fun h => hb' (.inr h)) ho habOld)
  · have ha' : ((a.val == u.val) || (a.val == v.val)) = false :=
      Bool.eq_false_iff.mpr (ha ∘ (swap_hit_iff u v a).mp)
    have hb : b = u ∨ b = v := by
      apply (swap_hit_iff u v b).mp
      simpa [ha'] using hchange
    rw [pairWeight_comm m a b] at ho
    exact habNew (cvr_symm (same b a hb (fun h => ha (.inl h)) (fun h => ha (.inr h)) ho (cvr_symm habOld)))

end Vizing13

end

section

open scoped Classical

namespace Vizing13

def Apass (full m : ℕ) (N : Matrix) : ℕ :=
  let edges := edgeIndices m
  allBits full m fun v => allBits full v fun u =>
    scanSwap full edges (fun _ j => decide (j < m)) N u v

theorem Apass_bit {G : SimpleGraph V} {m full h : ℕ} {N : Matrix}
    (hf : full.testBit h = true) (hn : Normal G m) (hm : m ≤ 12)
    (hN : ∀ i j : V, i < j → j.val < m →
      ((N i j).testBit h = true ↔ Cvr G i j)) :
    (Apass full m N).testBit h = true := by
  rw [Apass, allBits_bit hf]
  intro v hv
  rw [allBits_bit hf]
  intro u hu
  let a : V := ⟨u,by omega⟩
  let b : V := ⟨v,by omega⟩
  exact scanSwap_bit hf hn (fun _ j => decide (j < m)) N
    (fun i j hij _ h => hN i j hij (of_decide_eq_true h)) a b
    (by dsimp [a]; omega) (by dsimp [b]; omega) (iff_of_true (lt_trans hu hv) hv)

def transposePass (full m r : ℕ) (N : Matrix) : ℕ :=
  let edges := edgeIndices m
  allBits full 12 fun v => allBits full v fun u =>
    if u < m ↔ v < m then scanSwap full edges (fun i _ => decide (i < r)) N u v else full

theorem transposePass_bit {G : SimpleGraph V} {m r full h : ℕ} {N : Matrix}
    (hf : full.testBit h = true) (hn : Normal G m)
    (hN : ∀ i j : V, i < j → i.val < r → j.val < 12 →
      ((N i j).testBit h = true ↔ Cvr G i j)) :
    (transposePass full m r N).testBit h = true := by
  rw [transposePass, allBits_bit hf]
  intro v hv
  rw [allBits_bit hf]
  intro u hu
  split_ifs with h
  · let a : V := ⟨u,by omega⟩
    let b : V := ⟨v,by omega⟩
    exact scanSwap_bit hf hn (fun i _ => decide (i < r)) N
      (fun i j hij hj hk => hN i j hij (of_decide_eq_true hk) hj) a b (lt_trans hu hv) hv h
  · exact hf

end Vizing13

end

section

namespace Vizing13

def Pivot (G : SimpleGraph V) (i v : V) : Prop :=
  ∃ x y, (∀ a : V, a ≠ v → Cvr G i a ∨ Cvr G x a ∨ Cvr G y a) ∧
    ¬(Cvr G i v ∨ Cvr G x v ∨ Cvr G y v)

private theorem cvr_added {G : SimpleGraph V} {i v x a : V}
    (h : Cvr (G ⊔ SimpleGraph.edge i v) x a) :
    Cvr G x a ∨ (x=i ∧ a=v) ∨ (x=v ∧ a=i) := by
  rcases h with he|ha
  · exact Or.inl (Or.inl he)
  change G.Adj x a ∨ (SimpleGraph.edge i v).Adj x a at ha
  rcases ha with h0|h1
  · exact Or.inl (Or.inr h0)
  · exact Or.inr ((SimpleGraph.edge_adj ..).mp h1).1

private theorem pivot_of_cover {G : SimpleGraph V} {i v x y : V}
    (ht : ∀ a, Cvr (G ⊔ SimpleGraph.edge i v) i a ∨ Cvr (G ⊔ SimpleGraph.edge i v) x a ∨
      Cvr (G ⊔ SimpleGraph.edge i v) y a)
    (hm : ¬(Cvr G i v ∨ Cvr G x v ∨ Cvr G y v)) :
    Pivot G i v := by
  refine ⟨x,y,?_,hm⟩
  intro a ha
  by_cases h : a=i
  · exact Or.inl (Or.inl h.symm)
  have isolate : ∀ t, Cvr (G ⊔ SimpleGraph.edge i v) t a → Cvr G t a := by
    intro t ht
    exact (cvr_added ht).resolve_right fun e => e.elim (fun e => ha e.2) (fun e => h e.2)
  exact (ht a).imp (isolate i) (Or.imp (isolate x) (isolate y))

private theorem pivot_of_miss {G : SimpleGraph V} {i v x y z : V}
    (hi : x=i ∨ y=i ∨ z=i)
    (ht : ∀ a, Cvr (G ⊔ SimpleGraph.edge i v) x a ∨ Cvr (G ⊔ SimpleGraph.edge i v) y a ∨
      Cvr (G ⊔ SimpleGraph.edge i v) z a)
    (hm : ¬(Cvr G x v ∨ Cvr G y v ∨ Cvr G z v)) :
    Pivot G i v := by
  rcases hi with rfl|rfl|rfl
  · exact pivot_of_cover ht hm
  · exact pivot_of_cover (x:=x) (y:=z) (fun a => by specialize ht a; tauto) (by tauto)
  · exact pivot_of_cover (x:=x) (y:=y) (fun a => by specialize ht a; tauto) (by tauto)

theorem edge_witness {G : SimpleGraph V} (hg : Good G) (i v : V) :
    Cvr G i v ∨ Pivot G i v ∨ Pivot G v i := by
  by_cases huv : Cvr G i v
  · exact Or.inl huv
  obtain ⟨x,y,z,ht⟩ := hg.2.1 _ _ huv
  obtain ⟨a,hx,hy,hz⟩ := hg.1 x y z
  have split : (a = v ∧ (x=i ∨ y=i ∨ z=i)) ∨ (a = i ∧ (x=v ∨ y=v ∨ z=v)) := by
    rcases ht a with t | t | t
    · have e := (cvr_added t).resolve_left hx
      tauto
    · have e := (cvr_added t).resolve_left hy
      tauto
    · have e := (cvr_added t).resolve_left hz
      tauto
  rcases split with ⟨rfl,he⟩ | ⟨rfl,he⟩
  · exact Or.inr (Or.inl (pivot_of_miss he ht (by tauto)))
  · rw [SimpleGraph.edge_comm] at ht
    exact Or.inr (Or.inr (pivot_of_miss he ht (by tauto)))

theorem allExc_bit {full h v : ℕ} {f : ℕ → ℕ} (hf : full.testBit h = true) (hv : v < 13)
    (ht : ∀ i < 13, i ≠ v → (f i).testBit h = true) :
    (allExc full v f).testBit h = true := by
  rw [allExc, and_bit, allBits_bit hf, allBits_bit hf]
  constructor
  · exact fun i hi => ht i (hi.trans hv) hi.ne
  · exact fun k hk => ht (12-k) (by omega) (by omega)

private theorem witness_of_order {G : SimpleGraph V} {L U : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) {i v x y : V}
    (hxy : y ≤ x)
    (ht : ∀ a : V, a ≠ v → Cvr G i a ∨ Cvr G x a ∨ Cvr G y a)
    (hm : ¬(Cvr G i v ∨ Cvr G x v ∨ Cvr G y v)) :
    (witness full L U i v).testBit h = true := by
  rw [witness, anyBits_bit]
  refine ⟨x,x.isLt,anyBits_bit.mpr ⟨y,Nat.lt_succ_of_le hxy,?_⟩⟩
  rw [possibleAt, and_bit, negBits_bit hf]
  constructor
  · refine allExc_bit hf v.isLt ?_
    intro a ha hne
    rw [triRow, or_bit, or_bit]
    rcases ht ⟨a,ha⟩ (fun e => hne (congrArg Fin.val e)) with z|z|z
    · exact Or.inl (Or.inl (hh.upper _ _ z))
    · exact Or.inl (Or.inr (hh.upper _ _ z))
    · exact Or.inr (hh.upper _ _ z)
  · rw [triRow, or_bit, or_bit]
    rintro ((h1|h2)|h3)
    · exact hm (Or.inl (hh.lower _ _ h1))
    · exact hm (Or.inr (Or.inl (hh.lower _ _ h2)))
    · exact hm (Or.inr (Or.inr (hh.lower _ _ h3)))

theorem witness_bit {G : SimpleGraph V} {L U : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) {i v : V} (hp : Pivot G i v) :
    (witness full L U i v).testBit h = true := by
  obtain ⟨x,y,ht,hm⟩ := hp
  rcases le_total y x with h0 | h0
  · exact witness_of_order hf hh h0 ht hm
  · exact witness_of_order hf hh h0 (fun a ha => by specialize ht a ha; tauto) (by tauto)

theorem edgeTest_bit {G : SimpleGraph V} {L U : Matrix} {h full : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hg : Good G) :
    (edgeTest full L U).testBit h = true := by
  rw [edgeTest, allBits_bit hf]
  intro i hi
  rw [allBits_bit hf]
  intro v hv
  rw [required, or_bit, or_bit]
  rcases edge_witness hg ⟨i,hi⟩ ⟨v,hv.trans hi⟩ with h0|h0|h0
  · exact Or.inl (Or.inl (hh.upper _ _ h0))
  · have hc := witness_bit hf hh h0
    exact Or.inl (Or.inr hc)
  · have hc := witness_bit hf hh h0
    exact Or.inr hc

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

private def addThresholds (edge : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | lower, x :: xs => (x ||| (lower &&& edge)) :: addThresholds edge x xs

private theorem addThresholds_length (edge lower : ℕ) (xs : List ℕ) :
    (addThresholds edge lower xs).length = xs.length := by
  induction xs generalizing lower with
  | nil => rfl
  | cons _ _ ih => simp [addThresholds, ih]

private theorem addThresholds_get (edge lower : ℕ) (xs : List ℕ) (i : ℕ)
    (hi : i < xs.length) :
    (addThresholds edge lower xs).getD i 0 =
      xs.getD i 0 ||| ((if i = 0 then lower else xs.getD (i-1) 0) &&& edge) := by
  induction xs generalizing lower i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [addThresholds]
    | succ i =>
      have hxs : i < xs.length := by simpa using hi
      simp only [addThresholds, List.getD_cons_succ, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
      rw [ih x i hxs]
      cases i <;> simp

private def thresholds (full : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => List.replicate k 0
  | n + 1 => addThresholds (f n) full (thresholds full f k n)

private theorem thresholds_length (full : ℕ) (f : ℕ → ℕ) (k n : ℕ) :
    (thresholds full f k n).length = k := by
  induction n with
  | zero => simp [thresholds]
  | succ n ih => rw [thresholds, addThresholds_length, ih]

private theorem thresholds_get_bit {full h : ℕ} (hf : full.testBit h = true)
    (f : ℕ → ℕ) (k n i : ℕ) (hi : i < k) :
    ((thresholds full f k n).getD i 0).testBit h = true ↔
      i + 1 ≤ ((range n).filter fun j => (f j).testBit h = true).card := by
  induction n generalizing i with
  | zero => simp [thresholds]
  | succ n ih =>
    have hl : i < (thresholds full f k n).length := by rwa [thresholds_length]
    rw [thresholds, addThresholds_get _ _ _ _ hl, or_bit, and_bit, ih i hi]
    have hc : ((range (n + 1)).filter fun j => (f j).testBit h = true).card =
        ((range n).filter fun j => (f j).testBit h = true).card +
          (if (f n).testBit h = true then 1 else 0) := by
      rw [range_add_one, filter_insert]
      by_cases hb : (f n).testBit h = true
      · rw [ite_eq_left hb, ite_eq_left hb, card_insert_of_notMem]
        simp
      · simp only [ite_eq_right hb, Nat.add_zero]
    have hprev : ((if i = 0 then full else (thresholds full f k n).getD (i - 1) 0)).testBit h = true ↔
        i ≤ ((range n).filter fun j => (f j).testBit h = true).card := by
      by_cases he : i = 0
      · simp [he, hf]
      · rw [ite_eq_right he, ih (i-1) (by omega)]
        omega
    rw [hc, hprev]
    by_cases hb : (f n).testBit h = true
    · simp [hb]
      omega
    · simp [hb]

/-- For each active bit, whether at least k of the first n masks contain that bit. -/
def atLeastBits (full n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => full
  | k+1 => (thresholds full f (k+1) n).getD k 0

theorem atLeastBits_bit {full h : ℕ} (hf : full.testBit h = true) (n : ℕ)
    (f : ℕ → ℕ) (k : ℕ) :
    (atLeastBits full n f k).testBit h = true ↔
      k ≤ ((range n).filter fun j => (f j).testBit h = true).card := by
  cases k with
  | zero => simp [atLeastBits, hf]
  | succ k => exact thresholds_get_bit hf f (k+1) n k (Nat.lt_succ_self _)

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

def openRow (L : Matrix) (s y : ℕ) : ℕ :=
  if s = y then 0 else L s y

def degreePass (full m : ℕ) (L : Matrix) : ℕ :=
  allBits full 13 fun s => negBits full (atLeastBits full 13 (openRow L s) (12-m+1))

def atCap (full m : ℕ) (L : Matrix) (s : ℕ) : ℕ :=
  atLeastBits full 13 (openRow L s) (12-m)

noncomputable def forcedNeighbors (L : Matrix) (h : ℕ) (x : V) : Finset V :=
  univ.filter fun y => x ≠ y ∧ (L x y).testBit h = true

private theorem forced_card (L : Matrix) (h : ℕ) (x : V) :
    ((range 13).filter fun y => (openRow L x y).testBit h = true).card =
      (forcedNeighbors L h x).card := by
  have he : (forcedNeighbors L h x).map Fin.valEmbedding =
      (range 13).filter (fun y => (openRow L x y).testBit h = true) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      have hp := (mem_filter.mp hz).2
      have hne : x.val ≠ z.val := fun he => hp.1 (Fin.ext he)
      refine mem_filter.mpr ⟨mem_range.mpr z.isLt, ?_⟩
      change (openRow L x z).testBit h = true
      simpa only [openRow, ite_eq_right hne] using hp.2
    · intro hy
      obtain ⟨hb,hp⟩ := mem_filter.mp hy
      let z : V := ⟨y,mem_range.mp hb⟩
      have hne : x.val ≠ y := by
        intro he
        simp [openRow,he] at hp
      have hproof : (L x z).testBit h = true := by
        simpa only [openRow, ite_eq_right hne] using hp
      have hneq : x ≠ z := fun he => hne (congrArg Fin.val he)
      exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hneq,hproof⟩,rfl⟩
  rw [← he, card_map]

private theorem forced_subset {G : SimpleGraph V} {L U : Matrix} {h : ℕ}
    (hh : Sandwich G L U h) (x : V) :
    forcedNeighbors L h x ⊆ univ.filter (G.Adj x) := by
  intro y hy
  obtain ⟨hn, hbit⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _, (hh.lower x y hbit).resolve_left hn⟩

theorem degreePass_bit {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hn : Normal G m) :
    (degreePass full m L).testBit h = true := by
  rw [degreePass, allBits_bit hf]
  intro s hs
  rw [negBits_bit hf, atLeastBits_bit hf]
  let x : V := ⟨s,hs⟩
  change ¬ 12 - m + 1 ≤ ((range 13).filter fun y => (openRow L x y).testBit h = true).card
  rw [forced_card]
  have hb : (forcedNeighbors L h x).card ≤ degree G x :=
    card_le_card (forced_subset hh x)
  have hc := hb.trans (hn.cap x)
  omega

theorem atCap_forces {G : SimpleGraph V} {L U : Matrix} {h full m : ℕ}
    (hf : full.testBit h = true) (hh : Sandwich G L U h) (hn : Normal G m)
    {x y : V} (hc : (atCap full m L x).testBit h = true) (hxy : x ≠ y) (ha : Cvr G x y) :
    (L x y).testBit h = true := by
  rw [atCap, atLeastBits_bit hf, forced_card] at hc
  have hdeg : (univ.filter (G.Adj x)).card ≤ (forcedNeighbors L h x).card :=
    (hn.cap x).trans hc
  have he := eq_of_subset_of_card_le (forced_subset hh x) hdeg
  have hy : y ∈ forcedNeighbors L h x :=
    he.symm ▸ mem_filter.mpr ⟨mem_univ _,ha.resolve_left hxy⟩
  exact (mem_filter.mp hy).2.2

end Vizing13

end
