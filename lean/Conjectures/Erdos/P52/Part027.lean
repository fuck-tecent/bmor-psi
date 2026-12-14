import Mathlib
import Conjectures.Erdos.P52.Part026

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma fast_head : B.headCode.Fast (smallArity s) (s.B 600000) := by
  refine (B.key.prod ((fast_fin _).prod (fast_signed _))).mono ?_
  have a := count_len s
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma fast_block : B.blockCode.Fast (smallArity s) (s.B 600000) := by
  refine (B.coord.prod (fast_signed _)).mono ?_
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma fast_guess (m : Len s) : (B.guessCode m).Fast (smallArity s) (s.B (10^16)) := by
  have v := B.fast_head.prod (fast_pi_fin (fun _ : Fin m.val => B.fast_block))
  refine (v.prod (fast_pi_fin (fun _ : Index s => B.fmt.row_fast.option))).mono ?_
  have a : m.val ≤ s.B listDegree := Nat.le_of_lt_succ m.isLt
  unfold groupCap
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma terminal_limit (m : Len s) : B.terminals m ≤ s.B (10^16) := by
  refine (B.term_le m).trans ?_
  have a : m.val ≤ s.B listDegree := Nat.le_of_lt_succ m.isLt
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma pass_test (m : Len s) :
    Test (smallArity s) (B.guessCode m).src (s.B (10^19)) B.pass := by
  have g := Easy.id (w:=smallArity s) (k:=0) (B.guessCode m)
  have a := g.snd
  have b := g.fst
  have r := (B.count_test a b).and ((B.exponent_test a b).and (B.total_test a b))
  have h := (B.nonempty_test a).and ((B.pure_test a b.fst.fst).and ((B.order_test b).and r))
  exact ((B.sorted_test a).and h).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma witness_fast (m : Len s) : (B.witnessCode m).Fast (smallArity s) (s.B (10^20)) := by
  refine ((B.fast_guess m).restrict ((B.pass_test m).congr ?_)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  intro t
  exact ⟨fun h => ⟨⟨t,h⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma label_easy (m : Len s) :
    (word _).Easy (smallArity s) (B.witnessCode m).src 0 B.label :=
  fun i => ((Easy.id (w:=smallArity s) (k:=0) (B.witnessCode m)).val.fst)
    ((B.fieldCode m).pos.symm i)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev cutoff : ℕ := 10^22
abbrev sizeBound : ℕ := 10^24
abbrev Panels := ∀ m : Len s, Slab (B.terminals m)

def correct (P : B.Panels) := ∀ (k : B.A.Key) (j : B.Job),
  (P j.1).value (B.wordAt (B.field k j)) = B.count k j

variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma gate_room (s : Scale) [s.Ample] :
    max 4 (smallArity s) + 6 ≤ s.B 500 := by
  have e : 4 ≤ smallArity s := by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  rw [max_eq_right e]
  unfold smallArity
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma build_panel (m : Len s) :
    ∃ P : Slab (B.terminals m), P.Small (s.B sizeBound) (s.B 500) ∧
      ∀ x, P.value x = ∑ᶠ u : B.Witness m, if B.label u = x then B.weight u else 0 := by
  obtain ⟨P,hp,val⟩ := First.circuit_panel (M:=s.B cutoff) (B.witness_fast m)
    (B.label_easy m) (B.weight_digits m) B.product_le
    (by rw [Nat.mul_zero,Nat.zero_add]; (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
    ((B.terminal_limit m).trans (s.B_mono (by decide)))
  exact ⟨P,hp.mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)) (gate_room s),val⟩

set_option maxHeartbeats 4000000 in
lemma panels : ∃ P : B.Panels, (∀ m, (P m).Small (s.B sizeBound) (s.B 500)) ∧ B.correct P := by
  choose P b v using B.build_panel
  exact ⟨P,b,fun k j => (v _ _).trans (B.count_eq k j)⟩

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev allowance (s : Scale) := s.N * s.B (peak-gap)

structure Profile where
  data : Finset (B.A.Key × B.Job)
  unique : Set.InjOn Prod.fst (↑data : Set (B.A.Key × B.Job))

set_option maxHeartbeats 4000000 in
lemma Profile.ext {B : Book s} {a b : B.Profile} (h0 : a.data = b.data) : a = b := by
  cases a; cases b; simp_all

instance profile_fin : Finite B.Profile :=
  Finite.of_injective Profile.data (fun _ _ h => Profile.ext h)

namespace Profile
variable {B} (p : B.Profile)
abbrev Used := ↥p.data
abbrev key (i : p.Used) := i.val.1
abbrev item (i : p.Used) := i.val.2
abbrev len (i : p.Used) := (p.item i).1
abbrev head (i : p.Used) := (p.item i).2.1
abbrev packets (i : p.Used) := (p.item i).2.2
abbrev bits (i : p.Used) := B.wordAt (B.field (p.key i) (p.item i))

set_option maxHeartbeats 4000000 in
lemma distinct : Function.Injective p.key :=
  fun i j h => Subtype.ext (p.unique i.property j.property h)

def volume := ∑ i : p.Used, (1+(p.len i).val)
def mass := ∑ i : p.Used, (p.head i).1.val
def shift := ∑ i : p.Used, (p.head i).2.val
def totals := ∑ i : p.Used, read (p.packets i)

structure Allowed (x : s.Input) : Prop where
  size : p.volume ≤ allowance s
  card : p.mass ≤ B.A.cap
  lo : -(s.D : ℤ) ≤ p.shift
  hi : p.shift ≤ 0
  charge : ∀ c, p.totals c + ∑ z, B.A.extCharge z (x z) c ≤ (B.A.threshold c).toNat

abbrev Choices := ∀ i : p.Used, B.Choice (p.key i) (p.item i)
def gather (v : p.Choices) := ∑ i, (v i).val
def priced (P : B.Panels) : ℝ :=
  (2:ℝ)^p.shift * ((∏ i, (P (p.len i)).value (p.bits i) : ℤ) : ℝ)

end Profile

abbrev Selected (x : s.Input) := {p : B.Profile // p.Allowed x}
def total (P : B.Panels) (x : s.Input) :=
  ∑ᶠ p : B.Selected x, p.val.priced P

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

variable (v : p.Choices)

set_option maxHeartbeats 4000000 in
lemma filtered (k : B.A.Key) :
    B.A.group (p.gather v) k = ∑ i, B.A.group (v i).val k := by
  let select : Multiset B.A.Row →+ Multiset B.A.Row :=
    { toFun := fun a => B.A.group a k
      map_zero' := rfl
      map_add' := Multiset.filter_add _ }
  exact map_sum select _ _

set_option maxHeartbeats 4000000 in
lemma absent (i : p.Used) (k : B.A.Key) (h : p.key i ≠ k) : B.A.group (v i).val k = 0 :=
  Multiset.filter_eq_nil.mpr (fun r e t => h (((v i).property.2.1 r e).symm.trans t))

set_option maxHeartbeats 4000000 in
lemma recover (i : p.Used) : B.A.group (p.gather v) (p.key i) = (v i).val := by
  rw [p.filtered,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Multiset.filter_eq_self.mpr (v i).property.2.1
  exact fun j _ h => p.absent v j _ (fun e => h (p.distinct e))

set_option maxHeartbeats 4000000 in
lemma missing (k : B.A.Key) (e : k ∉ Set.range p.key) :
    B.A.group (p.gather v) k = 0 := by
  rw [p.filtered]
  exact Finset.sum_eq_zero (fun i _ => p.absent v i _ (fun a => e ⟨i,a⟩))

set_option maxHeartbeats 4000000 in
lemma membership (k : B.A.Key) (j : B.Job) :
    (k,j) ∈ p.data ↔ B.describes k j (B.A.group (p.gather v) k) := by
  constructor
  · intro e
    let i : p.Used := ⟨(k,j),e⟩
    have a := p.recover v i
    change B.A.group _ k = _ at a
    rw [a]
    exact (v i).property
  intro d
  by_cases a : k ∈ Set.range p.key
  · obtain ⟨i,rfl⟩ := a
    rw [p.recover] at d
    rw [B.reports_unique d.2.2 (v i).property.2.2]
    exact i.property
  exact (d.1 (p.missing v k a)).elim

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

variable (v : p.Choices)

set_option maxHeartbeats 4000000 in
lemma volume_eq : p.volume = B.A.sparsity (p.gather v) := by
  let := Fintype.ofFinite B.A.Key
  rw [volume,Soup.sparsity,finsum_eq_sum_of_fintype]
  apply Fintype.sum_of_injective p.key p.distinct
  · intro k e
    simp [p.missing v k e,Soup.charges]
  intro i
  rw [p.recover,ite_eq_right (v i).property.1,B.reported_length (v i).property.2.2]

set_option maxHeartbeats 4000000 in
lemma mass_eq : p.mass = (p.gather v).card := by
  rw [mass,gather,Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => (v i).property.2.2.2.1

set_option maxHeartbeats 4000000 in
lemma shift_eq : p.shift = B.A.exponent (p.gather v) := by
  rw [shift,Soup.exponent,gather,First.Library.map_pile,Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => (v i).property.2.2.2.2.1

set_option maxHeartbeats 4000000 in
lemma totals_eq : p.totals = B.A.charges (p.gather v) := by
  rw [totals,Soup.charges,gather,First.Library.map_pile,Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => (v i).property.2.2.2.2.2

set_option maxHeartbeats 4000000 in
lemma weights_eq :
    B.A.weights (p.gather v) = ∏ i, B.A.weights (v i).val := by
  rw [Soup.weights,gather,First.Library.map_pile,Multiset.prod_sum]
  rfl

set_option maxHeartbeats 4000000 in
lemma allowed_iff (x : s.Input) : p.Allowed x ↔ B.A.Valid x (p.gather v) := by
  constructor
  · rintro ⟨_,e,l,h,a⟩
    rw [p.mass_eq v] at e
    rw [p.shift_eq v] at l h
    rw [p.totals_eq v] at a
    exact ⟨e,l,h,a⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [p.volume_eq v]
    exact B.small.sparse x _ g
  · rw [p.mass_eq v]; exact g.size
  · rw [p.shift_eq v]; exact g.lo
  · rw [p.shift_eq v]; exact g.hi
  rw [p.totals_eq v]; exact g.charges

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable (g : Multiset B.A.Row)
def actual : B.Profile where
  data :=
    letI := Fintype.ofFinite (B.A.Key × B.Job)
    Finset.univ.filter fun z => B.describes z.1 z.2 (B.A.group g z.1)
  unique := by
    rintro ⟨k,u⟩ a ⟨l,v⟩ b e
    change k = l at e
    subst l
    exact Prod.ext rfl (B.reports_unique (Finset.mem_filter.mp a).2.2.2
      (Finset.mem_filter.mp b).2.2.2)

set_option maxHeartbeats 4000000 in
lemma in_actual (k : B.A.Key) (j : B.Job) :
    (k,j) ∈ (B.actual g).data ↔ B.describes k j (B.A.group g k) := by
  simp [actual]

def selected : (B.actual g).Choices := fun i =>
  ⟨B.A.group g i.val.1,(B.in_actual g _ _).mp i.property⟩

set_option maxHeartbeats 4000000 in
lemma group_ext {g t : Multiset B.A.Row} (h : ∀ k, B.A.group g k = B.A.group t k) : g = t := by
  apply Multiset.ext.mpr
  intro r
  have e := congrArg (Multiset.count r) (h (B.A.key r))
  simpa [Soup.group,Multiset.count_filter] using e

set_option maxHeartbeats 4000000 in
lemma actual_gather (p : B.Profile) (v : p.Choices) : B.actual (p.gather v) = p := by
  apply Profile.ext
  ext ⟨k,j⟩
  rw [B.in_actual,p.membership v k j]

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma ungroup {x : s.Input} (h : B.A.Valid x g) :
    (B.actual g).gather (B.selected g) = g := by
  apply B.group_ext
  intro k
  by_cases e : B.A.group g k = 0
  · rw [e]
    refine (B.actual g).missing (B.selected g) k ?_
    rintro ⟨i,rfl⟩
    exact (B.selected g i).property.1 e
  obtain ⟨j,d,_⟩ := B.summary_of (B.small.count x g h k)
  have a : (k,j) ∈ (B.actual g).data :=
    (B.in_actual g k j).mpr ⟨e,fun _ r => (Multiset.mem_filter.mp r).2,d⟩
  exact (B.actual g).recover (B.selected g) ⟨(k,j),a⟩

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev Family (x : s.Input) := Σ p : B.Selected x, p.val.Choices

variable {x : s.Input}
def assemble (z : B.Family x) : B.A.Config x :=
  ⟨z.1.val.gather z.2,(z.1.val.allowed_iff z.2 x).mp z.1.property⟩

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma bijective (x : s.Input) : Function.Bijective (B.assemble (x:=x)) := by
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    have e : p.val.gather u = q.val.gather v := congrArg Subtype.val h
    have same : p = q := Subtype.ext ((B.actual_gather _ u).symm.trans
      ((congrArg B.actual e).trans (B.actual_gather _ v)))
    subst q
    have eq : u = v := by
      funext i
      apply Subtype.ext
      rw [← p.val.recover u i,e,p.val.recover]
    rw [eq]
  intro g
  have a := B.ungroup g.val g.property
  have b := ((B.actual g.val).allowed_iff (B.selected g.val) x).mpr (by rw [a]; exact g.property)
  exact ⟨⟨⟨_,b⟩,B.selected g.val⟩,Subtype.ext a⟩

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

set_option maxHeartbeats 4000000 in
lemma price_sum {P : B.Panels} (e : B.correct P) :
    p.priced P = ∑ᶠ v : p.Choices, B.A.term (p.gather v) := by
  let J (i : p.Used) := B.Choice (p.key i) (p.item i)
  let T (i : p.Used) : Fintype (J i) := Fintype.ofFinite _
  let a (i : p.Used) (g : J i) := B.A.weights g.val
  have h (i : p.Used) : (P (p.len i)).value (p.bits i) = ∑ g, a i g := by
    rw [e (p.key i) (p.item i),count,finsum_eq_sum_of_fintype]
  rw [priced,Finset.prod_congr rfl (fun i _ => h i),Fintype.prod_sum a,
    Int.cast_sum,Finset.mul_sum,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Soup.term,p.weights_eq,← p.shift_eq]

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

set_option maxHeartbeats 4000000 in
lemma finite_sigma {U : Type} [Finite U] {V : U → Type} [∀ i, Finite (V i)] (a : (Σ i, V i) → ℝ) :
    (∑ᶠ u, a u) = ∑ᶠ i, ∑ᶠ j, a ⟨i,j⟩ := by
  let := Fintype.ofFinite U
  let e (i : U) := Fintype.ofFinite (V i)
  simp only [finsum_eq_sum_of_fintype,Fintype.sum_sigma]

namespace Book
variable {s : Scale} [s.Ample] (B : Book s)

set_option maxHeartbeats 4000000 in
theorem profile_identity {P : B.Panels} (e : B.correct P) (x : s.Input) :
    B.A.val x = B.total P x := by
  let cost (z : B.Family x) := B.A.term (B.assemble z).val
  have eq : B.A.val x = ∑ᶠ z, cost z := by
    exact sum_on_support B.assemble (B.bijective x).1 (fun _ => rfl) (fun t _ => (B.bijective x).2 t)
  rw [eq,finite_sigma,total]
  exact finsum_congr fun p => (p.val.price_sum e).symm

end Book

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev Pos (s : Scale) := Σ m : Len s, Fin m.val
abbrev Stamp := B.A.Key × Len s
abbrev Mark := B.Stamp × Core s
abbrev Line := (B.A.Key × Pos s) × B.Block
abbrev Page := B.Mark ⊕ B.Line

def mark (k : B.A.Key) (j : B.Job) : B.Mark := ((k,j.1),j.2.1)
def line (k : B.A.Key) (j : B.Job) (i : Fin j.1.val) : B.Line :=
  ((k,⟨j.1,i⟩),j.2.2 i)

namespace Profile
variable {B} (p : B.Profile)
def pages : Multiset B.Page := ∑ i : p.Used,
  (({Sum.inl (B.mark (p.key i) (p.item i))} : Multiset B.Page) +
    Multiset.tab (fun t => (Sum.inr (B.line (p.key i) (p.item i) t) : B.Page)))
set_option maxHeartbeats 4000000 in
lemma pages_card : p.pages.card = p.volume := by
  rw [pages,Multiset.card_sum,volume]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Multiset.card_add,Multiset.card_singleton,Multiset.card_tab,Nat.card_fin]
end Profile

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

abbrev Place := B.A.Key × Pos s

def site (k : B.A.Key) (m : Len s) (i : Fin m.val) : B.Place := (k,⟨m,i⟩)
def request (k : B.A.Key) (m : Len s) (n : ℕ) : Multiset B.Place :=
  if h : n < m.val then {B.site k m ⟨n,h⟩} else 0
def start (z : B.Stamp) := B.request z.1 z.2 0
def step (r : B.Place) := B.request r.1 r.2.1 (r.2.2.val+1)
def path (z : B.Stamp) := Multiset.tab (B.site z.1 z.2)

abbrev calls := Slots.total B.start
abbrev asks := Slots.total B.step
abbrev paths := Slots.total B.path

def Chained (h : Multiset B.Stamp) (l : Multiset B.Place) := B.calls h + B.asks l = l

set_option maxHeartbeats 4000000 in
lemma steps (k : B.A.Key) (m : Len s) :
    B.start (k,m) + B.asks (B.path (k,m)) = B.path (k,m) := by
  let f := B.request k m
  have end0 : f m.val = 0 := dite_eq_right (lt_irrefl _)
  have e : f 0 + ∑ i ∈ Finset.range m.val, f (i+1) = ∑ i ∈ Finset.range m.val, f i := by
    rw [add_comm,← Finset.sum_range_succ',Finset.sum_range_succ,end0,add_zero]
  have at_i (i : Fin m.val) : f i.val = {B.site k m i} := dite_eq_left i.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (j+1)),← Fin.sum_univ_eq_sum_range f] at e
  simp only [at_i] at e
  rw [path,Multiset.tab_eq_sum,map_sum]
  simp only [asks,Slots.total_apply,Multiset.map_singleton,Multiset.sum_singleton]
  exact e

set_option maxHeartbeats 4000000 in
lemma full_chain (h : Multiset B.Stamp) : B.Chained h (B.paths h) := by
  induction h using Multiset.induction_on with
  | empty => simp [Chained]
  | cons a h ih =>
    rw [Chained,← singleton_add, AddMonoidHom.map_add, AddMonoidHom.map_add, AddMonoidHom.map_add,add_add_add_comm]
    exact congrArg₂ (· + ·) (by simpa [paths,calls] using B.steps a.1 a.2) ih

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

abbrev depth (a : B.Place) := a.2.2.val

set_option maxHeartbeats 4000000 in
lemma increases {j i : B.Place} (h : j ∈ B.step i) : B.depth i < B.depth j := by
  unfold step request at h
  split at h
  · rw [Multiset.mem_singleton] at h
    subst j
    exact Nat.lt_succ_self _
  simp at h

def before (t : Multiset B.Place) (n : ℕ) := t.filter (fun r => B.depth r < n)

set_option maxHeartbeats 4000000 in
lemma reads_before (t : Multiset B.Place) (a : B.Place) :
    (B.asks (B.before t (B.depth a))).count a = (B.asks t).count a := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    by_cases e : B.depth r < B.depth a
    · simp only [before,filter_cons,ite_eq_left e,singleton_add,asks,Slots.total_apply,map_cons,sum_cons,count_add] at ih ⊢
      rw [ih]
    have z : (B.step r).count a = 0 :=
      count_eq_zero.mpr fun h => e (B.increases h)
    simp only [before,filter_cons,ite_eq_right e,asks,Slots.total_apply,map_cons,sum_cons,count_add,
      z,zero_add] at ih ⊢
    exact ih

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

set_option maxHeartbeats 4000000 in
lemma chain_unique {h : Multiset B.Stamp} {x y : Multiset B.Place}
    (a : B.Chained h x) (b : B.Chained h y) : x = y := by
  have aux (n : ℕ) : ∀ t : B.Place, B.depth t = n → x.count t = y.count t := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t e
      have early : B.before x (B.depth t) = B.before y (B.depth t) := by
        apply Multiset.ext.mpr
        intro j
        rw [before,before,count_filter,count_filter,e]
        split
        · rename_i l
          exact ih _ l j rfl
        rfl
      have eq : (B.asks x).count t = (B.asks y).count t := by
        rw [← B.reads_before x,← B.reads_before y,early]
      rw [← show B.calls h + B.asks x = x from a,
        ← show B.calls h + B.asks y = y from b,count_add,count_add,eq]
  exact Multiset.ext.mpr fun t => aux _ t rfl

set_option maxHeartbeats 4000000 in
lemma chain_iff (h : Multiset B.Stamp) (x : Multiset B.Place) :
    B.Chained h x ↔ x = B.paths h :=
  ⟨fun t => B.chain_unique t (B.full_chain h),fun e => e.symm ▸ B.full_chain h⟩

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

set_option maxHeartbeats 4000000 in
lemma has_mark (a : B.Mark) :
    Sum.inl a ∈ p.pages ↔ ∃ i, a = B.mark (p.key i) (p.item i) := by
  simp only [pages,Multiset.mem_sum,Finset.mem_univ,true_and,Multiset.mem_add,
    Multiset.mem_singleton,Sum.inl.injEq,Multiset.mem_tab,reduceCtorEq,
    exists_false,or_false]

set_option maxHeartbeats 4000000 in
lemma has_line (r : B.Line) :
    Sum.inr r ∈ p.pages ↔ ∃ i t, r = B.line (p.key i) (p.item i) t := by
  simp only [pages,Multiset.mem_sum,Finset.mem_univ,true_and,Multiset.mem_add,
    Multiset.mem_singleton,Sum.inr.injEq,Multiset.mem_tab,reduceCtorEq,
    false_or]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

set_option maxHeartbeats 4000000 in
lemma read_line (i : p.Used) (t : Fin (p.len i).val) (b : B.Block)
    (h : Sum.inr ((p.key i,⟨p.len i,t⟩),b) ∈ p.pages) : b = p.packets i t := by
  obtain ⟨j,r,e⟩ := (p.has_line _).mp h
  have g : p.key i = p.key j := congrArg (fun u : B.Line => u.1.1) e
  have f := p.distinct g
  subst j
  have u : t = r := by
    have z : (⟨p.len i,t⟩ : Pos s) = ⟨p.len i,r⟩ := congrArg (fun x : B.Line => x.1.2) e
    exact eq_of_heq (Sigma.mk.inj z).2
  subst r
  exact congrArg Prod.snd e

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

set_option maxHeartbeats 4000000 in
lemma in_data (k : B.A.Key) (j : B.Job) :
    (k,j) ∈ p.data ↔ Sum.inl (B.mark k j) ∈ p.pages ∧
      ∀ t, Sum.inr (B.line k j t) ∈ p.pages := by
  constructor
  · intro e
    let i : p.Used := ⟨(k,j),e⟩
    exact ⟨(p.has_mark _).mpr ⟨i,rfl⟩,fun t => (p.has_line _).mpr ⟨i,t,rfl⟩⟩
  rintro ⟨a,g⟩
  obtain ⟨⟨⟨l,m,c,v⟩,h⟩,f⟩ := (p.has_mark _).mp a
  rcases j with ⟨n,b,w⟩
  change ((k,n),b) = ((l,m),c) at f
  cases f
  have e : w = v := funext fun t =>
    p.read_line ⟨_,h⟩ t (w t) (g t)
  rwa [e]

set_option maxHeartbeats 4000000 in
lemma pages_inj : Function.Injective (pages (B:=B)) := by
  intro p q h
  apply Profile.ext
  ext ⟨k,j⟩
  rw [p.in_data,q.in_data,h]

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

def HeadersOk (h : Multiset B.Mark) :=
  (h.map fun t => t.1.1).Nodup

def PageChecks (h : Multiset B.Mark) (l : Multiset B.Line) :=
  B.HeadersOk h ∧ B.Chained (h.map Prod.fst) (l.map Prod.fst)

set_option maxHeartbeats 4000000 in
lemma checks_iff (h : Multiset B.Mark) (l : Multiset B.Line) :
    B.PageChecks h l ↔ B.HeadersOk h ∧ l.map Prod.fst = B.paths (h.map Prod.fst) :=
  and_congr_right fun _ => B.chain_iff _ _

namespace Profile
variable {B} (p : B.Profile)

def headers := tab (fun i => B.mark (p.key i) (p.item i))
def lines := ∑ i, tab (B.line (p.key i) (p.item i))

set_option maxHeartbeats 4000000 in
lemma pages_eq : p.pages = p.headers.map Sum.inl + p.lines.map Sum.inr := by
  rw [headers,lines,pages,Finset.sum_add_distrib,map_tab,tab_eq_sum,First.Library.map_pile]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (map_tab ..).symm)

set_option maxHeartbeats 4000000 in
lemma check_pages : B.PageChecks p.headers p.lines := by
  rw [B.checks_iff]
  constructor
  · rw [HeadersOk,headers,map_tab,nodup_tab]
    exact p.distinct
  rw [lines,First.Library.map_pile,headers,map_tab,paths,Slots.total_apply,map_tab,sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_tab]
  rfl
end Profile

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

abbrev Pin := Σ m, Fin (B.terminals m)
abbrev Message := (B.A.Key × B.Pin) × Bool
def say (z : B.Stamp) (i : Fin (B.terminals z.2)) (b : Bool) : B.Message :=
  ((z.1,⟨z.2,i⟩),b)

def headPin (m : Len s) (i : B.headCode.idx) : B.Pin :=
  ⟨m,(B.fieldCode m).pos (.inl i)⟩
def linePin (x : Pos s) (i : B.blockCode.idx) : B.Pin :=
  ⟨x.1,(B.fieldCode x.1).pos (.inr ⟨x.2,i⟩)⟩

def headBit (h : B.Mark) (i : B.headCode.idx) : B.Message :=
  ((h.1.1,B.headPin h.1.2 i),B.headCode.val (h.1.1,h.2) i)
def lineBit (l : B.Line) (i : B.blockCode.idx) : B.Message :=
  ((l.1.1,B.linePin l.1.2 i),B.blockCode.val l.2 i)
def wants (h : Multiset B.Mark) (l : Multiset B.Line) :=
  Slots.total (fun a => tab (B.headBit a)) h + Slots.total (fun a => tab (B.lineBit a)) l

def allBits (k : B.A.Key) (j : B.Job) : Multiset B.Message :=
  tab fun i => B.say (k,j.1) i (B.wordAt (B.field k j) i)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

set_option maxHeartbeats 4000000 in
lemma split_tab {α β X : Type} [Finite α] [Finite β] (f : α ⊕ β → X) :
    tab f = tab (fun i => f (.inl i)) + tab (fun i => f (.inr i)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [tab_eq_sum,Fintype.sum_sum_type,tab_eq_sum,tab_eq_sum]

set_option maxHeartbeats 4000000 in
lemma word_message (k : B.A.Key) (j : B.Job) :
    B.allBits k j = tab (B.headBit (B.mark k j)) +
      ∑ t, tab (B.lineBit (B.line k j t)) := by
  unfold allBits
  erw [← tab_reindex (B.fieldCode j.1).pos (fun i => B.say (k,j.1) i (B.wordAt (B.field k j) i))]
  let f := B.field k j
  let say (a : (B.fieldCode j.1).idx) :=
    B.say (k,j.1) ((B.fieldCode j.1).pos a) ((B.fieldCode j.1).val f a)
  simp only [wordAt,Equiv.symm_apply_apply]
  change tab say = _
  let u : B.headCode.idx ⊕ (Σ _ : Fin j.1.val, B.blockCode.idx) → B.Message := fun a => say a
  refine (split_tab u).trans ?_
  rw [tab_sigma (fun a => u (.inr a)),sum_tab]
  rfl

namespace Profile
variable {B} (p : B.Profile)

set_option maxHeartbeats 4000000 in
lemma wants_eq : B.wants p.headers p.lines = ∑ i, B.allBits (p.key i) (p.item i) := by
  rw [wants,headers,lines,map_sum]
  simp only [Slots.total_apply,map_tab,sum_tab,word_message,Finset.sum_add_distrib]
end Profile

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

abbrev stamp (i : p.Used) : B.Stamp := (p.key i,p.len i)
set_option maxHeartbeats 4000000 in
lemma stamp_inj : Function.Injective p.stamp :=
  fun _ _ e => p.distinct (congrArg (fun x : B.Stamp => x.1) e)

set_option maxHeartbeats 4000000 in
lemma stamps : p.headers.map Prod.fst = Multiset.tab p.stamp := by
  rw [headers,Multiset.map_tab]
  rfl

set_option maxHeartbeats 4000000 in
lemma single (i : p.Used) : (Multiset.tab p.stamp).count (p.stamp i) = 1 := by
  have p1 := Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_tab.mpr p.stamp_inj) (p.stamp i)
  exact le_antisymm p1 (Multiset.count_pos.mpr (Multiset.mem_tab.mpr ⟨i,rfl⟩))

set_option maxHeartbeats 4000000 in
lemma requested (i : p.Used) (a : Fin (B.terminals (p.len i))) (b : Bool)
    (h : B.say (p.stamp i) a b ∈ B.wants p.headers p.lines) : b = p.bits i a := by
  rw [p.wants_eq,Multiset.mem_sum] at h
  obtain ⟨j,_,m⟩ := h
  obtain ⟨u,e⟩ := Multiset.mem_tab.mp m
  have f : p.key j = p.key i := congrArg (fun z : B.Message => z.1.1) e
  have eq := p.distinct f
  subst j
  have pu : (⟨p.len i,u⟩ : B.Pin) = ⟨p.len i,a⟩ := congrArg (fun z : B.Message => z.1.2) e
  have g : u = a := eq_of_heq (Sigma.mk.inj pu).2
  subst u
  exact (congrArg Prod.snd e).symm

end SumProductProof.Second.Book.Profile

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev markCode := (B.fmt.label.prod (fin (listCap s+1))).prod (coreCode s)
abbrev lineCode := (B.fmt.label.prod (tiny (Pos s))).prod B.blockCode
abbrev pageCode := B.markCode.sum B.lineCode

def position (r : Pos s) : Len s × Len s :=
  (r.1,⟨r.2.val,r.2.isLt.trans r.1.isLt⟩)

set_option maxHeartbeats 4000000 in
lemma pos_inj : Function.Injective (position (s:=s)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have eq : i = j := congrArg Prod.fst e
  subst j
  have f : a.val = b.val := congrArg (fun t => t.2.val) e
  rw [Fin.ext f]

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma pos_size (s : Scale) [s.Ample] : Nat.card (Pos s) ≤ s.B (2*(listDegree+2)) := by
  have h := Nat.card_le_card_of_injective _ (pos_inj (s:=s))
  rw [Nat.card_prod,Nat.card_fin] at h
  apply h.trans
  have e : listCap s+1 ≤ s.B (listDegree+2) := by unfold listCap; (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  rw [two_mul,s.B_add]
  exact Nat.mul_le_mul e e

set_option maxHeartbeats 4000000 in
lemma pos_bits (s : Scale) [s.Ample] : (tiny (Pos s)).len ≤ s.B 2 := by
  rw [len_tiny]
  exact Scale.local_log (pos_size s) (by decide)

set_option maxHeartbeats 4000000 in
lemma page_len : B.pageCode.len ≤ s.B 400000 := by
  rw [pageCode,len_sum,markCode,len_prod,len_prod,coreCode,len_prod,len_signed,len_fin,len_fin,
    lineCode,len_prod,len_prod]
  have a := B.fmt.key_len
  have d := small_log s
  have g := count_len s
  have c := B.block_size
  have r := pos_bits s
  unfold shortWidth at a
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma page_card : Nat.card B.Page + 1 ≤ 2^(s.B 450000) := by
  have a := Nat.card_le_card_of_injective B.pageCode.encNat B.pageCode.encNat.injective
  rw [Nat.card_fin] at a
  have h : B.pageCode.len + 1 ≤ s.B 450000 := by
    have e := B.page_len
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
  rw [pow_succ]
  rw [mul_two]
  exact Nat.add_le_add a (Nat.pow_pos (by decide))

set_option maxHeartbeats 4000000 in
lemma profile_count (x : s.Input) :
    Nat.card (B.Selected x) ≤ 2^(allowance s * s.B 450000) := by
  let e (p : B.Selected x) := p.val.pages
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (Profile.pages_inj h)
  have le (p) : (e p).card ≤ allowance s := p.val.pages_card.le.trans p.property.size
  refine (Grammar.finite_card_soup inj le).2.trans ?_
  rw [mul_comm (allowance s),pow_mul (2:ℕ) (s.B 450000)]
  exact Nat.pow_le_pow_left B.page_card _

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev degree : ℕ := peak-gap+1000000
abbrev sizeCap (s : Scale) := s.N * s.B (peak - 10000*10000)

set_option maxHeartbeats 4000000 in
lemma allocation (s : Scale) : allowance s * s.B 400000 ≤ s.N*s.B degree := by
  rw [allowance,mul_assoc,← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by decide))

set_option maxHeartbeats 4000000 in
lemma error_room (s : Scale) :
    allowance s * s.B 450000 + 2 ≤ s.N*s.B degree*s.B 1 := by
  have h : allowance s * s.B 450000 ≤ s.N*s.B degree := by
    rw [allowance,mul_assoc,← s.B_add]
    exact Nat.mul_le_mul_left _ (s.B_mono (by decide))
  have t : 2 ≤ s.N*s.B degree := s.two_B.trans
    ((s.B_mono (by decide : 1 ≤ degree)).trans (Nat.le_mul_of_pos_left _ s.N_pos))
  exact (Nat.add_le_add h t).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ s.two_B))

set_option maxHeartbeats 4000000 in
lemma size_room (s : Scale) : allowance s + s.N*s.B degree*s.B 1 ≤ sizeCap s := by
  rw [allowance,mul_assoc,← s.B_add,← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  exact (Scale.Bsum (s:=s) (i:=peak-gap) (j:=degree+1) le_rfl le_rfl).trans
    (s.B_mono (by decide))

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma ports {x : s.Input} (p : B.Selected x) :
    ∑ i, B.terminals (p.val.len i) ≤ s.N*s.B degree := by
  refine (Finset.sum_le_sum (fun i _ => B.term_le (p.val.len i))).trans ?_
  rw [← Finset.sum_mul]
  exact (Nat.mul_le_mul_right _ p.property.size).trans (allocation s)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

open Book Filter Grammar
structure Stage (B : Book s) where
  P : B.Panels
  correct : B.correct P
  u : Compression s degree 500 P

set_option maxHeartbeats 4000000 in
lemma stages (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ B : Book s, Nonempty (Stage B) := by
  obtain ⟨_,f⟩ := sharp_compression (patch_of_crossing cross) sizeBound degree 500
  filter_upwards [Scale.ample_often,f] with s ample h
  intro B
  obtain ⟨P,sm,t⟩ := B.panels
  obtain ⟨u,_⟩ := h P B.term_pos sm
  exact ⟨P,t,u⟩

namespace Stage
variable {B : Book s} (S : Stage B)
def bundle (p : B.Profile) :=
  bundleValue (fun i => S.u.kit (p.len i)) S.u.costGate p.bits p.shift

def result (x : s.Input) : ℝ := ∑ᶠ p : B.Selected x, S.bundle p.val

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma approximate (x : s.Input) : Near (1/4) (B.A.val x) (S.result x) := by
  let := Fintype.ofFinite (B.Selected x)
  rw [B.profile_identity S.correct,Book.total,result,finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype,show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget (fun p _ => S.u.near p.val.len (B.ports p) p.val.bits
    p.val.shift p.property.hi) (by
      rw [Finset.card_univ,← Nat.card_eq_fintype_card]
      exact B.profile_count x) (error_room s)

end Stage

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

variable {I : Type} [Fintype I] (f : I → B.Mark)
abbrev Span := Σ i, Fin (f i).1.2.val

def numbered (d : B.Span f) := B.site (f d.1).1.1 (f d.1).1.2 d.2

set_option maxHeartbeats 4000000 in
lemma paths_tab :
    B.paths ((tab f).map Prod.fst) = tab (B.numbered f) := by
  rw [map_tab,paths,Slots.total_apply,map_tab,sum_tab,tab_eq_sum,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => tab_eq_sum _

def blockLines (w : ∀ i, B.Vec (f i).1.2) :=
  ∑ i, tab (fun j : Fin (f i).1.2.val => (B.site (f i).1.1 (f i).1.2 j,w i j))

set_option maxHeartbeats 4000000 in
lemma fill_chain (l : Multiset B.Line) (e : B.PageChecks (tab f) l) :
    ∃ w, B.blockLines f w = l := by
  have a := ((B.checks_iff _ _).mp e).2.trans (B.paths_tab f)
  obtain ⟨v,eq,place⟩ := exists_tab_of_map_eq a
  refine ⟨fun i j => (v ⟨i,j⟩).2,?_⟩
  rw [← eq,blockLines,tab_eq_sum v,Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tab_eq_sum]
  refine Finset.sum_congr rfl (fun j _ => congrArg (fun r => ({r} : Multiset B.Line)) ?_)
  exact Prod.ext (place ⟨i,j⟩).symm rfl

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

set_option maxHeartbeats 4000000 in
lemma recover_pages {h : Multiset B.Mark} {l : Multiset B.Line} (t : B.PageChecks h l) :
    ∃ p : B.Profile, p.headers = h ∧ p.lines = l := by
  obtain ⟨I,_,f,rfl⟩ := exists_tab h
  obtain ⟨w,rfl⟩ := B.fill_chain f l t
  have a := t.1
  rw [HeadersOk,map_tab,nodup_tab] at a
  let z (i : I) : B.A.Key × B.Job :=
    ((f i).1.1,⟨(f i).1.2,(f i).2,w i⟩)
  let data := Finset.univ.image z
  have inj : Set.InjOn Prod.fst (↑data : Set (B.A.Key × B.Job)) := by
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg z (a eq)
  let p : B.Profile := ⟨data,inj⟩
  let idp (i : I) : p.Used := ⟨z i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective idp := by
    refine ⟨fun _ _ e => a (congrArg p.key e),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i,rfl⟩
  let e := Equiv.ofBijective idp bij
  refine ⟨p,?_,?_⟩
  · exact (tab_reindex e (fun j => B.mark (p.key j) (p.item j))).symm
  exact (e.sum_comp (fun j => tab (B.line (p.key j) (p.item j)))).symm

set_option maxHeartbeats 4000000 in
lemma pages_unique {p q : B.Profile} (e : p.headers = q.headers) (d : p.lines = q.lines) : p = q :=
  Profile.pages_inj (by rw [p.pages_eq,q.pages_eq,e,d])

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

abbrev lib (z : B.Stamp) := S.u.kit z.2
abbrev Cell := Σ m, (S.u.kit m).R
abbrev Tile := B.A.Key × S.Cell
abbrev Dye := Σ m, (S.u.kit m).K
abbrev Color := B.A.Key × S.Dye

instance finiteDye : Finite S.Dye := by
  let e (m) := (S.u.tiny m).finiteKey
  unfold Dye
  infer_instance

def tag (r : S.Tile) : B.Stamp := (r.1,r.2.1)
def tile (z : B.Stamp) (r : (S.lib z).R) : S.Tile := (z.1,⟨z.2,r⟩)
def paint (z : B.Stamp) (c : (S.lib z).K) : S.Color := (z.1,⟨z.2,c⟩)
def ink (c : S.Color) : B.Stamp := (c.1,c.2.1)
def both (z : B.Stamp) (d : Socket (S.lib z).K) : Socket S.Color :=
  (S.paint z d.1,S.paint z d.2)
def ports (r : S.Tile) (i : Port) : Socket S.Color :=
  S.both (S.tag r) ((S.u.kit r.2.1).sock r.2.2 i)

set_option maxHeartbeats 4000000 in
lemma tile_inj (z : B.Stamp) : Function.Injective (S.tile z) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj (congrArg Prod.snd e)).2

set_option maxHeartbeats 4000000 in
lemma paint_inj (z : B.Stamp) : Function.Injective (S.paint z) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj (congrArg Prod.snd e)).2

set_option maxHeartbeats 4000000 in
lemma both_inj (z : B.Stamp) : Function.Injective (S.both z) :=
  fun _ _ e => Prod.ext (S.paint_inj z (congrArg Prod.fst e)) (S.paint_inj z (congrArg Prod.snd e))

set_option maxHeartbeats 4000000 in
lemma tag_tile (z : B.Stamp) (r) : S.tag (S.tile z r) = z := rfl

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

def atStamp (z : B.Stamp) (t : Multiset S.Tile) := t.filter fun r => S.tag r = z

set_option maxHeartbeats 4000000 in
lemma choose_pile (z : B.Stamp) (t : Multiset S.Tile) :
    ∃ v, (v : Multiset (S.lib z).R).map (S.tile z) = S.atStamp z t := by
  obtain ⟨V,_,f,e⟩ := exists_tab (S.atStamp z t)
  have a (i : V) : ∃ r, S.tile z r = f i := by
    have b : f i ∈ S.atStamp z t := e ▸ mem_tab.mpr ⟨i,rfl⟩
    have h := (mem_filter.mp b).2
    change S.tag (f i) = z at h
    subst z
    exact ⟨(f i).2.2,rfl⟩
  choose g hg using a
  exact ⟨tab g,by rw [map_tab,show (fun i => S.tile z (g i)) = f from funext hg,e]⟩

def pile (z : B.Stamp) (t : Multiset S.Tile) := (S.choose_pile z t).choose
set_option maxHeartbeats 4000000 in
lemma pile_eq (z : B.Stamp) (t : Multiset S.Tile) :
    (S.pile z t).map (S.tile z) = S.atStamp z t :=
  (S.choose_pile z t).choose_spec

set_option maxHeartbeats 4000000 in
lemma tile_ext {a b : Multiset S.Tile} (e : ∀ z, S.pile z a = S.pile z b) : a = b := by
  apply Multiset.ext.mpr
  intro r
  have b := congrArg (Multiset.map (S.tile (S.tag r))) (e (S.tag r))
  rw [S.pile_eq,S.pile_eq] at b
  simpa [atStamp,count_filter] using congrArg (Multiset.count r) b

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Knit

open Multiset
variable {D X : Type} {b : ℕ} (L : Knit b D)

set_option maxHeartbeats 4000000 in
lemma empty_if_no_root {m : Multiset L.R} (h : Bal L.sock m) (r : L.roots m = 0) : m = 0 := by
  obtain ⟨V,_,f,rfl⟩ := exists_tab m
  obtain ⟨G,t⟩ := bal_tab.mp h
  by_cases e : Nonempty V
  · have p := (L.sound e _ _ t (r.le.trans (by decide))).2
    obtain ⟨v,a⟩ := (p.each ⟨0,L.pos⟩).exists
    have g : some (⟨0,L.pos⟩ : Fin b) ∈ (tab f).map L.terminal :=
      mem_map.mpr ⟨f v,mem_tab.mpr ⟨v,rfl⟩,a⟩
    exact (count_eq_zero.mp r g).elim
  apply card_eq_zero.mp
  rw [card_tab,Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff]
  exact not_nonempty_iff.mp e

def sendBit (g : Fin b → Bool → X) (r : L.R) : Multiset X :=
  (L.terminal r).elim 0 fun j => {g j (L.bit r)}

set_option maxHeartbeats 4000000 in
lemma bit_table {m : Multiset L.R} {x : Fin b → Bool} (t : L.Valid x m)
    (g : Fin b → Bool → X) :
    Slots.total (L.sendBit g) m = tab (fun i => g i (x i)) := by
  obtain ⟨V,_,f,rfl⟩ := exists_tab m
  obtain ⟨G,u⟩ := t.exists_match rfl
  have p := (t.sound rfl u).2
  rw [Slots.total_apply,map_tab,sum_tab,tab_eq_sum]
  symm
  apply Fintype.sum_of_injective p.root p.root_injective
  · intro v h
    have a : L.terminal (f v) = none := by
      cases e : L.terminal (f v) with
      | none => rfl
      | some i => exact (h ⟨i,(p.eq_root e).symm⟩).elim
    rw [sendBit,a]
    rfl
  intro i
  have a : L.terminal (f (p.root i)) = some i := p.terminal_root i
  rw [sendBit,a,t.exposes _ (mem_tab.mpr ⟨_,rfl⟩) _ a]
  rfl

end SumProductProof.Knit

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

def initial (r : S.Tile) :=
  (S.lib (S.tag r)).terminal r.2.2 = some ⟨0,(S.lib (S.tag r)).pos⟩

def roots (t : Multiset S.Tile) := (t.filter S.initial).map S.tag

set_option maxHeartbeats 4000000 in
lemma local_count (z : B.Stamp) (m : Multiset (S.lib z).R) :
    ((m.map (S.tile z)).filter S.initial).card = (S.lib z).roots m := by
  rw [filter_map,card_map,Knit.roots,count_map]
  exact congrArg Multiset.card (filter_congr fun _ _ => eq_comm)

set_option maxHeartbeats 4000000 in
lemma root_count (z : B.Stamp) (t : Multiset S.Tile) :
    (S.roots t).count z = (S.lib z).roots (S.pile z t) := by
  rw [← S.local_count,S.pile_eq,roots,count_map,atStamp,filter_filter,filter_filter]
  exact congrArg Multiset.card (filter_congr fun _ _ => by simp only [eq_comm (a:=z), and_comm])

set_option maxHeartbeats 4000000 in
lemma roots_map (z : B.Stamp) (m : Multiset (S.lib z).R)
    (h : (S.lib z).roots m = 1) : S.roots (m.map (S.tile z)) = {z} := by
  have e := (S.local_count z m).trans h
  rw [filter_map,card_map] at e
  rw [roots,filter_map,map_map]
  change (m.filter (S.initial ∘ S.tile z)).map (fun _ => z) = _
  simp only [Function.comp_def] at e
  simp [e]

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

def atColor (z : B.Stamp) (d : Socket S.Color) := S.ink d.1 = z ∧ S.ink d.2 = z

set_option maxHeartbeats 4000000 in
lemma filter_ports (z : B.Stamp) (t : Multiset S.Tile) :
    (sockets S.ports t).filter (S.atColor z) = sockets S.ports (S.atStamp z t) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    have share (d) (h : d ∈ tab (S.ports r)) : S.atColor z d ↔ S.tag r = z := by
      obtain ⟨i,rfl⟩ := mem_tab.mp h
      exact ⟨And.left,fun e => ⟨e,e⟩⟩
    unfold sockets at ih ⊢
    rw [cons_bind,filter_add,ih]
    unfold atStamp
    rw [filter_cons]
    split
    · rename_i e
      rw [singleton_add,cons_bind,filter_eq_self.mpr (fun _ h => (share _ h).mpr e)]
    · rename_i e
      rw [filter_eq_nil.mpr (fun _ h d => e ((share _ h).mp d)),zero_add,zero_add]

set_option maxHeartbeats 4000000 in
lemma painted_ports (z : B.Stamp) (t : Multiset (S.lib z).R) :
    sockets S.ports (t.map (S.tile z)) = (sockets (S.lib z).sock t).map (S.both z) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    unfold sockets at ih ⊢
    rw [map_cons,cons_bind,cons_bind,map_add,map_tab,ih]
    rfl

set_option maxHeartbeats 4000000 in
lemma bal_stamp (z : B.Stamp) {t : Multiset S.Tile} (b : Bal S.ports t) :
    Bal (S.lib z).sock (S.pile z t) := by
  have e := InBal.filter b (S.atColor z) (fun _ => and_comm)
  rw [S.filter_ports,← S.pile_eq,S.painted_ports] at e
  exact (inBal_map (S.both z) (fun _ => rfl) (S.both_inj z)).mp e

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

def offer (r : S.Tile) := (S.lib (S.tag r)).sendBit (B.say (S.tag r)) r.2.2
abbrev replies := Slots.total S.offer

structure Local (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) : Prop where
  colors : Bal S.ports t
  anchors : S.roots t = h.map Prod.fst
  bits : S.replies t = B.wants h l

variable {t : Multiset S.Tile} {p : B.Profile}

set_option maxHeartbeats 4000000 in
lemma empty_pile (q : S.Local p.headers p.lines t) (z : B.Stamp) (e : z ∉ Set.range p.stamp) :
    S.pile z t = 0 := by
  apply Knit.empty_if_no_root _ (S.bal_stamp z q.colors)
  rw [← S.root_count,q.anchors,p.stamps,count_eq_zero,mem_tab]
  exact e

set_option maxHeartbeats 4000000 in
lemma assembly (q : S.Local p.headers p.lines t) (i : p.Used) :
    (S.lib (p.stamp i)).Valid (p.bits i) (S.pile (p.stamp i) t) := by
  refine ⟨S.bal_stamp _ q.colors,?_,?_⟩
  · rw [← S.root_count,q.anchors,p.stamps,p.single]
  intro r hr a e
  apply p.requested
  have h : S.tile (p.stamp i) r ∈ (S.pile (p.stamp i) t).map (S.tile (p.stamp i)) :=
    mem_map.mpr ⟨r,hr,rfl⟩
  rw [S.pile_eq] at h
  have g : S.tile (p.stamp i) r ∈ t := (mem_filter.mp h).1
  obtain ⟨v,eq⟩ := exists_cons_of_mem g
  rw [← q.bits,eq,replies,Slots.total_apply,map_cons,sum_cons]
  apply mem_add.mpr ∘ Or.inl
  change _ ∈ (S.lib (p.stamp i)).sendBit (B.say (p.stamp i)) r
  rw [Knit.sendBit,e]
  exact mem_singleton.mpr rfl

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open First.Library
abbrev Pack (p : B.Profile) :=
  ∀ i : p.Used, (S.lib (p.stamp i)).Cfg (p.bits i)
variable {p : B.Profile} (a : S.Pack p)
def tiles := ∑ i : p.Used, (a i).rows.map (S.tile (p.stamp i))

set_option maxHeartbeats 4000000 in
lemma tiles_at (i : p.Used) : S.pile (p.stamp i) (S.tiles a) = (a i).rows := by
  apply map_injective (S.tile_inj _)
  rw [S.pile_eq,atStamp,tiles,select_pile,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact filter_eq_self.mpr (by rintro _ h; obtain ⟨r,_,rfl⟩ := mem_map.mp h; rfl)
  intro j _ e
  apply filter_eq_nil.mpr
  intro r h
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  exact fun w => e (p.stamp_inj w)

set_option maxHeartbeats 4000000 in
lemma tiles_off (z : B.Stamp) (b : z ∉ Set.range p.stamp) : S.pile z (S.tiles a) = 0 := by
  apply map_injective (S.tile_inj z)
  rw [S.pile_eq,atStamp,tiles,select_pile,map_zero]
  refine Finset.sum_eq_zero fun i _ => filter_eq_nil.mpr ?_
  intro r h
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  exact fun w => b ⟨i,w⟩

set_option maxHeartbeats 4000000 in
lemma tiles_inj : Function.Injective (S.tiles (p:=p)) := by
  intro u v e
  funext i
  apply Knit.Cfg.ext
  rw [← S.tiles_at u i,e,S.tiles_at]

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open First.Library
variable {p : B.Profile} (a : S.Pack p)

set_option maxHeartbeats 4000000 in
lemma tiles_bal : Bal S.ports (S.tiles a) := by
  have all (u : Finset p.Used) : Bal S.ports (∑ i ∈ u, (a i).rows.map (S.tile (p.stamp i))) := by
    induction u using Finset.induction_on with
    | empty => simp [Bal,sockets,inBal_zero]
    | insert i u ni ih =>
      rw [Finset.sum_insert ni,Bal,sockets,add_bind]
      refine InBal.add ?_ ih
      change InBal (sockets S.ports _)
      rw [S.painted_ports]
      exact InBal.map (a i).valid.bal _ (fun _ => rfl)
  exact all _

set_option maxHeartbeats 4000000 in
lemma tiles_roots : S.roots (S.tiles a) = p.headers.map Prod.fst := by
  rw [p.stamps,tab_eq_sum,tiles,roots,select_pile,map_pile]
  exact Finset.sum_congr rfl fun i _ => S.roots_map _ _ (a i).valid.roots

set_option maxHeartbeats 4000000 in
lemma tiles_bits : S.replies (S.tiles a) = B.wants p.headers p.lines := by
  rw [p.wants_eq,tiles,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [replies,Slots.total_apply,map_map]
  exact Knit.bit_table _ (a i).valid (B.say (p.stamp i))

set_option maxHeartbeats 4000000 in
lemma tiles_good : S.Local p.headers p.lines (S.tiles a) :=
  ⟨S.tiles_bal a,S.tiles_roots a,S.tiles_bits a⟩

set_option maxHeartbeats 4000000 in
lemma restore {t : Multiset S.Tile} (q : S.Local p.headers p.lines t) :
    ∃ a : S.Pack p, S.tiles a = t := by
  let c : S.Pack p := fun i => ⟨_,S.assembly q i⟩
  refine ⟨c,S.tile_ext ?_⟩
  intro z
  by_cases h : z ∈ Set.range p.stamp
  · obtain ⟨i,rfl⟩ := h
    exact S.tiles_at c i
  rw [S.empty_pile q z h,S.tiles_off c z h]

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

structure Columns (s : Scale) (R C : Type) where
  row : R → C → ℤ
  ext : s.pid × Bool → C → ℤ
  threshold : C → Bool

namespace Columns
open Multiset
variable {R C E : Type} (F : Columns s R C) (G : Columns s R E)

def holds (m : Multiset R) (x : s.Input) :=
  ∀ c, (m.map F.row).sum c + ∑ i, F.ext (i,x i) c ≤ (F.threshold c).toNat

def plus : Columns s R (C ⊕ E) where
  row r := Sum.elim (F.row r) (G.row r)
  ext i := Sum.elim (F.ext i) (G.ext i)
  threshold := Sum.elim F.threshold G.threshold

set_option maxHeartbeats 4000000 in
lemma both (m : Multiset R) (x : s.Input) :
    (F.plus G).holds m x ↔ F.holds m x ∧ G.holds m x := by
  have left (c : C) : (m.map (F.plus G).row).sum (.inl c) = (m.map F.row).sum c := by
    rw [Pi.multiset_sum_apply,Pi.multiset_sum_apply,map_map,map_map]
    rfl
  have right (c : E) : (m.map (F.plus G).row).sum (.inr c) = (m.map G.row).sum c := by
    rw [Pi.multiset_sum_apply,Pi.multiset_sum_apply,map_map,map_map]
    rfl
  exact ⟨fun a => ⟨fun c => by rw [← left]; exact a (.inl c),
                     fun c => by rw [← right]; exact a (.inr c)⟩,
    by rintro ⟨a,b⟩ (c | c); exact (by rw [left]; exact a c); exact (by rw [right]; exact b c)⟩

def plain (s : Scale) (f : R → C → ℤ) : Columns s R C := ⟨f,fun _ => 0,fun _ => false⟩

set_option maxHeartbeats 4000000 in
lemma plain_iff (f : R → C → ℤ) (m : Multiset R) (x : s.Input) :
    (plain s f).holds m x ↔ ∀ c, (m.map f).sum c ≤ 0 := by
  simp [holds,plain]
end Columns

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

abbrev Row := B.Page ⊕ S.Tile
def rows (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) : Multiset S.Row :=
  ((h.map Sum.inl + l.map Sum.inr).map Sum.inl) + t.map Sum.inr

set_option maxHeartbeats 4000000 in
lemma split_two {A C : Type} (m : Multiset (A ⊕ C)) :
    ∃ h : Multiset A, ∃ l : Multiset C, m = h.map Sum.inl + l.map Sum.inr := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0,0,rfl⟩
  | cons a m ih =>
    obtain ⟨h,l,rfl⟩ := ih
    cases a with
    | inl a => exact ⟨a ::ₘ h,l,by rw [map_cons,cons_add]⟩
    | inr a => exact ⟨h,a ::ₘ l,by rw [map_cons,add_cons]⟩

set_option maxHeartbeats 4000000 in
lemma split_three (m : Multiset S.Row) :
    ∃ h l t, m = S.rows h l t := by
  obtain ⟨q,t,rfl⟩ := split_two m
  obtain ⟨h,l,rfl⟩ := split_two q
  exact ⟨h,l,t,rfl⟩

set_option maxHeartbeats 4000000 in
lemma unique_two {A C : Type} {h g : Multiset A} {l t : Multiset C}
    (e : h.map Sum.inl + l.map Sum.inr = g.map Sum.inl + t.map Sum.inr) : h = g ∧ l = t := by
  have gone {X Y : Type} (v : Multiset X) : v.filterMap (fun _ => (none : Option Y)) = 0 := by
    induction v using Multiset.induction_on with
    | empty => rfl
    | cons x v ih => simpa using ih
  have a := congrArg (filterMap (@Sum.getLeft? A C)) e
  have b := congrArg (filterMap (@Sum.getRight? A C)) e
  simp [filterMap_map,Function.comp_def,gone] at a b
  exact ⟨a,b⟩

def mux {Y : Type} (f : B.Mark → Y) (g : B.Line → Y) (d : S.Tile → Y) : S.Row → Y :=
  Sum.elim (Sum.elim f g) d

set_option maxHeartbeats 4000000 in
lemma row_sum {Y : Type} [AddCommMonoid Y] (f : B.Mark → Y) (g : B.Line → Y)
    (d : S.Tile → Y) (h l t) :
    ((S.rows h l t).map (S.mux f g d)).sum =
    (h.map f).sum + (l.map g).sum + (t.map d).sum := by
  rw [rows,map_add,map_map,map_map,map_add,map_map,map_map,sum_add,sum_add]
  rfl

end SumProductProof.Second.Stage

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Columns

open Multiset
variable {s : Scale} {R C E : Type}

def twin (c : C) := First.pairCharge (true,c) (false,c)
abbrev send (C : Type) := Slots.total (twin (C:=C))

set_option maxHeartbeats 4000000 in
lemma multiplicity [DecidableEq C] (m : Multiset C) (c : C) (b : Bool) :
    send C m (b,c) = if b then (m.count c : ℤ) else -(m.count c : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [send,Slots.total_apply,map_cons,sum_cons,Pi.add_apply,count_cons]
    change twin u _ + send C m _ = _
    rw [ih]
    cases b <;> by_cases h : c = u <;>
      simp [twin,First.pairCharge,postAt,h,add_comm]

set_option maxHeartbeats 4000000 in
lemma same (m n : Multiset C) :
    (∀ t, (send C m - send C n) t ≤ 0) ↔ m = n := by
  constructor
  · intro a
    apply Multiset.ext.mpr
    intro c
    have b := a (true,c)
    have d := a (false,c)
    simp only [Pi.sub_apply,multiplicity,ite_true,Bool.false_eq_true,ite_false] at b d
    omega
  rintro rfl t
  simp

def equal (s : Scale) (f g : R → Multiset C) : Columns s R (Bool × C) :=
  plain s (fun r => send C (f r) - send C (g r))

set_option maxHeartbeats 4000000 in
lemma equal_iff (f g : R → Multiset C) (m : Multiset R) (x : s.Input) :
    (equal s f g).holds m x ↔ Slots.total f m = Slots.total g m := by
  rw [equal,plain_iff,← same]
  have tot (a : R → Multiset C) : send C (Slots.total a m) = (m.map (fun r => send C (a r))).sum := by
    rw [Slots.total_apply a m,map_multiset_sum,Multiset.map_map]
    rfl
  rw [tot,tot]
  simp only [sub_eq_add_neg,sum_map_add,sum_map_neg]

end SumProductProof.Second.Columns

end
end
