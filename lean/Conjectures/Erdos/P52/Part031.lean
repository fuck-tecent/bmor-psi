import Mathlib
import Conjectures.Erdos.P52.Part012
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part026
import Conjectures.Erdos.P52.Part029
import Conjectures.Erdos.P52.Part030

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim

open Codec
variable {s : Scale} {A : Soup s} (S : Sim A)

variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma easy_three {σ : Type} {D : Signals σ} (a : Amt s) {b : σ → Amt s}
    (h : (amtCodec s).Easy (arityGate s) D 0 b) (j : Fin 3) :
    (amtCodec s).Easy (arityGate s) D (s.B 1100000) (fun t => three a (b t) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact h.mono (Nat.zero_le _)
  have sub := (Digits.const (w:=arityGate s) (S:=D) (k:=0) 0).sub h.signed_val
    (span s) (fun t => by rw [zero_sub,Int.natAbs_neg]; exact (b t).property)
  apply easy_signed_iff.mpr
  exact (sub.congr (fun t => zero_sub (b t).val)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

def ofRow (r : A.Row) : Data s := (none,S.row r)
def ofHeader (h : s.Header) : Data s := (some h,S.exterior h)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma row_source : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn S.ofRow) 0 id :=
  Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) S.ofRow).snd).2.1

set_option maxHeartbeats 4000000 in
lemma header_source : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn S.ofHeader) 0 id :=
  Easy.of_some (Easy.from_input (dataCodec s) S.ofHeader).fst

set_option maxHeartbeats 4000000 in
lemma make_row : Makes (arityGate s) S.data.row.src (s.B 10100000)
    ((dataCodec s).ofFn S.ofRow) := by
  let T := S.data.row.src ∪ (S.data.ordinary.outputs S.data.coord ∪
    lowBits 2 A.weight ∪ lowBits (Soup.fields s + 2) A.exp)
  have lab := (Easy.id (w:=arityGate s) (k:=0) S.data.row).more (show S.data.row.src ⊆ T
    from Set.subset_union_left)
  have em : (amtCodec s).Easy (arityGate s) T 0 S.exponent := fun i =>
    .input (.inr (.inr ⟨i,rfl⟩))
  have a : (dataCodec s).Easy (arityGate s) T (s.B 1100000) S.ofRow := by
    refine easy_prod_iff.mpr ⟨.const none,easy_payload_iff.mpr
      ⟨.const false,(lab.patch _).mono (Nat.zero_le _),?_,easy_three oneAmt em,?_⟩⟩
    · exact fun i => .input (.inr (.inl (.inr ⟨i,rfl⟩)))
    · exact (S.easy_notes S.data.ordinary (by intro f h; exact .inr (.inl (.inl h)))).mono
        (Nat.zero_le _)
  have d := (fast_data s 0).len_le
  exact (S.data.run.keep.trans a.make).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma make_header : Makes (arityGate s) s.headerCodec.src (s.B 10100000)
    ((dataCodec s).ofFn S.ofHeader) := by
  let pick (h : s.Header) := (h.1,h.2.1)
  let U := (S.data.outside.outputs S.data.coord).pull pick
  let T := s.headerCodec.src ∪ U
  have hd := Easy.id (w:=arityGate s) (k:=0) s.headerCodec
  have first : Makes (arityGate s) s.headerCodec.src (Soup.gates s) U := by
    have h := S.data.ext.pull pick
    rw [Codec.pull_src] at h
    simpa only [Nat.mul_zero,zero_add] using (hd.fst.prod hd.snd.fst).make.trans h
  have p := hd.more (show s.headerCodec.src ⊆ T from Set.subset_union_left)
  have u : (amtCodec s).Easy (arityGate s) T 0 (fun h : s.Header => pin h.2.2) :=
    easy_signed_iff.mpr p.snd.snd.fin_val.cast
  have a : (dataCodec s).Easy (arityGate s) T (s.B 1200000) S.ofHeader := by
    refine easy_prod_iff.mpr ⟨p.some.mono (Nat.zero_le _),easy_payload_iff.mpr
      ⟨.const false,.const _,.const _,fun j => ?_,?_⟩⟩
    · refine (Easy.ite (p.fst.eq_const (base s)) (easy_three S.cap u j)
        (.const (k:=0) zeroAmt)).mono ?_
      rw [Scale.pid_len]
      (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
    · exact (((S.easy_notes S.data.outside Set.Subset.rfl).pull pick).more
        Set.subset_union_right).mono (Nat.zero_le _)
  have d := (fast_data s 0).len_le
  exact (first.keep.trans a.make).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

end SumProductProof.Host.Sim

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim

open Codec
variable {s : Scale} {A : Soup s} (S : Sim A)

variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma legal_iff (a : Data s) :
    (a = (none,blank s) ∨ a ∈ Set.range S.ofRow ∨ a ∈ Set.range S.ofHeader) ↔ S.Legal a := by
  constructor
  · rintro (rfl|⟨r,rfl⟩|⟨h,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some r,rfl⟩
    · rfl
  · rcases a with ⟨_|h,b⟩
    · rintro ⟨_|r,rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨r,rfl⟩)
    · intro e
      exact .inr (.inr ⟨h,Prod.ext rfl e⟩)

set_option maxHeartbeats 4000000 in
lemma test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  have a := (Easy.id (w:=arityGate s) (k:=0) (dataCodec s)).eq_const (none,blank s)
  have b := S.data.row_fast.image_checked S.make_row S.row_source
  have d := s.fast_headerCodec.image_checked S.make_header S.header_source
  have lens := (fast_data s 0).len_le
  exact ((a.or (b.or d)).congr S.legal_iff).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

structure Session where
  input : s.Input
  code : Data s → Script s
  accepted (h : Option s.Header) (v : Packet s) :
    Allowed input h v ↔ S.Legal (h,v.body) ∧ code (h,v.body) = v.script

set_option maxHeartbeats 4000000 in
lemma exists_session : Nonempty S.Session := by
  obtain ⟨x,f,a⟩ := CircuitBook.permissions (c:=dataCodec s) (width_le s)
    (max_le (four_gate s) le_rfl) S.test_legal
  exact ⟨x,f,fun h v => a (h,v.body) v.script⟩

end SumProductProof.Host.Sim

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

def ord (a : Option A.Row) : Packet s := ⟨S.padded a,J.code (none,S.padded a)⟩
def ext (h : s.Header) : Packet s := ⟨S.exterior h,J.code (some h,S.exterior h)⟩

set_option maxHeartbeats 4000000 in
lemma ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

set_option maxHeartbeats 4000000 in
lemma forced_ord (u : Packet s) :
    Allowed J.input none u ↔ ∃ r, J.ord r = u := by
  rw [J.accepted]
  rcases u with ⟨a,u⟩
  change (∃ r, S.padded r = a) ∧ J.code (none,a) = u ↔ _
  constructor
  · rintro ⟨⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  · rintro ⟨r,e⟩
    have g : S.padded r = a := congrArg Packet.body e
    refine ⟨⟨r,g⟩,?_⟩
    rw [← g]
    exact congrArg Packet.script e

set_option maxHeartbeats 4000000 in
lemma forced_ext (h : s.Header) (u : Packet s) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.accepted]
  rcases u with ⟨a,u⟩
  change S.exterior h = a ∧ J.code (some h,a) = u ↔ _
  constructor
  · rintro ⟨rfl,rfl⟩
    rfl
  · intro e
    have g : S.exterior h = a := congrArg Packet.body e
    refine ⟨g,?_⟩
    rw [← g]
    exact congrArg Packet.script e

set_option maxHeartbeats 4000000 in
lemma ordinary_order {r : A.Row} : ¬ J.ord none ≤ J.ord (some r) :=
  Packet.empty_last rfl rfl

end SumProductProof.Host.Sim.Session

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

abbrev Place (s : Scale) := Pos (s.L+qh s)
abbrev Tape (A : Soup s) := Place s → Option A.Row

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma places (S : Sim A) : A.cap ≤ Fintype.card (Place s) := by
  change A.cap ≤ Fintype.card (Fin (2^(s.L+qh s)))
  rw [Fintype.card_fin,pow_add,pow_qh]
  exact S.small

variable (i : s.Pin)
def plans (r : Tape A) : Plans s :=
  fun p a => a.elim (J.ext (header J.input i p)) (fun k => J.ord (r (slot s _ (p,k))))

set_option maxHeartbeats 4000000 in
lemma permitted_plans (r : Tape A) : Permitted J.input i (J.plans i r) := by
  rintro p (_|k)
  · exact (J.forced_ext ..).mpr rfl
  · exact (J.forced_ord _).mpr ⟨_,rfl⟩

set_option maxHeartbeats 4000000 in
lemma plans_surj {v : Plans s} (h : Permitted J.input i v) : ∃ r, J.plans i r = v := by
  choose t ht using fun p k => (J.forced_ord _).mp (h p (some k))
  refine ⟨flatten s _ t,funext fun p => funext ?_⟩
  rintro (_|k)
  · exact (J.forced_ext ..).mp (h p none)
  · change J.ord (flatten s _ t (slot s _ (p,k))) = _
    rw [flatten_slot,ht]

set_option maxHeartbeats 4000000 in
lemma queue_plans (r : Tape A) : queue (J.plans i r) = J.ord ∘ r := by
  funext j
  obtain ⟨⟨p,k⟩,rfl⟩ := (slot s (qh s)).surjective j
  rw [queue,flatten_slot]
  rfl

set_option maxHeartbeats 4000000 in
lemma plans_injective : Function.Injective (J.plans i) := by
  intro r t e
  have g := congrArg queue e
  rw [J.queue_plans,J.queue_plans] at g
  exact funext fun j => J.ord_injective (congrFun g j)

set_option maxHeartbeats 4000000 in
lemma prod_plans {M : Type} [CommMonoid M] (r : Tape A) (f : Payload s → M) :
    (∏ p, ∏ a, f (J.plans i r p a).body) =
      (∏ p, f (S.exterior (header J.input i p))) * ∏ j, f (S.padded (r j)) := by
  simp only [Fintype.prod_option,Finset.prod_mul_distrib]
  rw [← (slot s (qh s)).prod_comp (fun j => f (S.padded (r j))),Fintype.prod_prod_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma sum_plans {M : Type} [AddCommMonoid M] (r : Tape A) (f : Payload s → M) :
    (∑ p, ∑ a, f (J.plans i r p a).body) =
      (∑ p, f (S.exterior (header J.input i p))) + ∑ j, f (S.padded (r j)) := by
  simp only [Fintype.sum_option,Finset.sum_add_distrib]
  rw [← (slot s (qh s)).sum_comp (fun j => f (S.padded (r j))),Fintype.sum_prod_type]
  rfl

end SumProductProof.Host.Sim.Session

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

open Slots
variable (i : s.Pin) (r : Tape A)

set_option maxHeartbeats 4000000 in
lemma prod_by_contents {M : Type} [CommMonoid M] (f : Payload s → M) (g : A.Row → M)
    (z : f (blank s) = 1) (u : ∀ a, f (S.row a) = g a) :
    (∏ p, ∏ a, f (J.plans i r p a).body) =
      (∏ p, f (S.exterior (header J.input i p))) * ((contents r).map g).prod := by
  rw [J.prod_plans,prod_contents]
  refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
  intro j _
  cases r j with
  | none => exact z
  | some a => exact u a

set_option maxHeartbeats 4000000 in
lemma sum_by_contents {M : Type} [AddCommMonoid M] (f : Payload s → M) (g : A.Row → M)
    (z : f (blank s) = 0) (u : ∀ a, f (S.row a) = g a) :
    (∑ p, ∑ a, f (J.plans i r p a).body) =
      (∑ p, f (S.exterior (header J.input i p))) + ((contents r).map g).sum :=
  J.prod_by_contents (M:=Multiplicative M) i r f g z u

set_option maxHeartbeats 4000000 in
lemma weights_plans : weights (J.plans i r) = A.weights (contents r) := by
  have e := J.prod_by_contents i r (fun b => b.wt.val) A.weight rfl (fun _ => rfl)
  change weights _ = (∏ _ : s.pid, (1 : ℤ)) * A.weights _ at e
  rwa [Finset.prod_const_one,one_mul] at e

set_option maxHeartbeats 4000000 in
lemma box_plans (c : A.Coord) :
    (∑ p, ∑ a, notesAmt (J.plans i r p a).body.notes (S.box c)) =
      A.charges (contents r) c + ∑ p, A.extCharge p (J.input p) c := by
  have e := J.sum_by_contents i r (fun b c => notesAmt b.notes (S.box c)) A.charge
    (funext fun c => blank_notes (S.box c)) (fun _ => funext fun _ => S.notes_box _ _ _)
  have m := congrFun e c
  simp only [Pi.add_apply,Finset.sum_apply,exterior,S.notes_box,header] at m
  exact m.trans (add_comm ..)

set_option maxHeartbeats 4000000 in
lemma box_outside {b : Box s} (h : b ∉ Set.range S.box) :
    (∑ p, ∑ a, notesAmt (J.plans i r p a).body.notes b) = 0 := by
  rw [J.sum_plans i r (fun z => notesAmt z.notes b)]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:ℤ))
  · exact Finset.sum_eq_zero fun _ _ => S.notes_outside S.data.outside _ h
  · apply Finset.sum_eq_zero
    intro j _
    cases r j with
    | none => exact blank_notes b
    | some a => exact S.notes_outside S.data.ordinary a h

def tally (j : Fin 3) := ∑ p, ∑ a, ((J.plans i r p a).body.special j).val

set_option maxHeartbeats 4000000 in
lemma tally_eq (j : Fin 3) :
    J.tally i r j = (three S.cap (pin i) j).val +
      ((contents r).map (fun a => (three oneAmt (S.exponent a) j).val)).sum := by
  refine (J.sum_by_contents i r (fun b => (b.special j).val)
    (fun a => (three oneAmt (S.exponent a) j).val) rfl (fun _ => rfl)).trans ?_
  refine congrArg (· + _) ?_
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior,header]
  · intro p _ e
    simp [exterior,header,e,zeroAmt]

end SumProductProof.Host.Sim.Session

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {s : Scale}

def Soup.atPin {A : Soup s} {x : s.Input} (m : A.Config x) : s.Pin :=
  ⟨(-A.exponent m.val).toNat, by have := m.property.lo; omega⟩

set_option maxHeartbeats 4000000 in
lemma Soup.atPin_iff {A : Soup s} {x : s.Input} (m : A.Config x) (i : s.Pin) :
    A.exponent m.val = -(i.val : ℤ) ↔ atPin m = i := by
  have := m.property.hi
  rw [Fin.ext_iff]
  change _ ↔ (-A.exponent m.val).toNat = i.val
  omega

set_option maxHeartbeats 4000000 in
lemma Soup.val_by_pin (A : Soup s) (x : s.Input) :
    A.val x = ∑ i : s.Pin, (2 : ℝ)^(-(i.val : ℤ)) * A.pinCounts x i.val := by
  let := Fintype.ofFinite (A.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := (atPin_iff m (atPin m)).mpr rfl
  simp only [atPin_iff, apply_ite (Int.cast (R := ℝ)), Int.cast_zero, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, term]
  rw [e]

set_option maxHeartbeats 4000000 in
lemma Host.val_eq_one_add (F : Host s) (A : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + A.pinCounts x i.val) :
    F.val x = 1 + A.val x := by
  rw [val, A.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  have hz (i : s.Pin) : i.val = 0 ↔ i = 0 := ⟨fun z => Fin.ext z, by rintro rfl; rfl⟩
  simp [hz,mul_ite]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

open Slots
variable (i : s.Pin)

set_option maxHeartbeats 4000000 in
lemma tally_spec (r : Tape A) :
    (∀ j, J.tally i r j ≤ 0) ↔
      (contents r).card ≤ A.cap ∧ A.exponent (contents r) = -(i.val : ℤ) := by
  have h0 : J.tally i r 0 = -(A.cap : ℤ) + (contents r).card := by
    rw [tally_eq]
    change -(A.cap : ℤ) + ((contents r).map (fun _ => (1 : ℤ))).sum = _
    simp
  have h1 : J.tally i r 1 = i.val + A.exponent (contents r) := J.tally_eq i r 1
  have h2 : J.tally i r 2 = -(i.val : ℤ) + -A.exponent (contents r) :=
    (J.tally_eq i r 2).trans (congrArg₂ (· + ·) rfl (Multiset.sum_map_neg (f:=A.exp)))
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    omega
  · intro h j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) := A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

set_option maxHeartbeats 4000000 in
lemma admissible_plans (r : Tape A) :
    Admissible J.input i (J.plans i r) ↔
      Monotone (J.ord ∘ r) ∧ J.Pinned i (contents r) := by
  rw [← J.queue_plans i]
  constructor
  · intro a
    obtain ⟨cap,e⟩ := (J.tally_spec i r).mp a.special
    refine ⟨a.sorted,⟨cap,by omega,by omega,fun c => ?_⟩,e⟩
    rw [← J.box_plans i]
    exact a.box (S.box c)
  · rintro ⟨ord,a,e⟩
    refine ⟨J.permitted_plans i r,ord,fun b => ?_,(J.tally_spec i r).mpr ⟨a.size,e⟩⟩
    by_cases h : b ∈ Set.range S.box
    · obtain ⟨c,rfl⟩ := h
      rw [box_plans]
      exact a.charges c
    · rw [J.box_outside i r h]
      exact Int.natCast_nonneg _

abbrev Good := {r : Tape A // Monotone (J.ord ∘ r) ∧ J.Pinned i (contents r)}

set_option maxHeartbeats 4000000 in
lemma score_good : score J.input i = ∑ᶠ r : J.Good i, A.weights (contents r.val) := by
  unfold score
  refine sum_on_support (fun r => ⟨J.plans i r.val,(J.admissible_plans i _).mpr r.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun r => J.weights_plans i r.val) ?_
  rintro ⟨v,hv⟩ _
  obtain ⟨r,rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨r,(J.admissible_plans i _).mp hv⟩,rfl⟩

set_option maxHeartbeats 4000000 in
lemma score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  rw [J.score_good, Soup.pinCounts]
  symm
  refine sum_on_support (fun r => ⟨contents r.val,r.property.2.1⟩) ?_ ?_ ?_
  · intro r t e
    exact Subtype.ext (Slots.unique J.ord_injective r.property.1 t.property.1 (congrArg Subtype.val e))
  · intro r
    exact ite_eq_left r.property.2.2
  · rintro ⟨m,hm⟩ u
    have e : A.exponent m = -(i.val : ℤ) := by
      by_contra h
      exact u (ite_eq_right h)
    obtain ⟨r,hr,rfl⟩ := Slots.exists_sorted J.ord m (hm.size.trans (places S))
    exact ⟨⟨r,hr,hm,e⟩,rfl⟩

end SumProductProof.Host.Sim.Session

end
end

section
noncomputable section
open Classical
namespace SumProductProof

namespace Host
variable {s : Scale} [s.Ample]

set_option maxHeartbeats 4000000 in
lemma verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) : ℤ := ∏ p, table (header x i p,c.val p)
  change (∑ᶠ c, g c) = _
  have ord (z : States s) : g (wiringCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have quiet : g (wiringCases none) = if i.val = 0 then 1 else 0 := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_quiet (header x i p)
    split <;> simp
  trans ∑ᶠ a, g (wiringCases a)
  · refine sum_on_support wiringCases wiringCases_injective (fun _ => rfl) ?_
    intro c e
    have loc (p) := support (header x i p) (c.val p)
      (Finset.prod_ne_zero_iff.mp e p (Finset.mem_univ p))
    rcases wire_cases c loc with rfl|⟨z,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some z,rfl⟩
  rw [finsum_option (Set.toFinite _),quiet]
  simp only [ord,state_count]

set_option maxHeartbeats 4000000 in
theorem diagonal {A : Soup s} (a : A.SmallB) (b : A.Bounded) :
    ∃ x, (verifier s).val x = 1 + A.val x := by
  obtain ⟨data⟩ := b
  let model : Sim A := ⟨data,a⟩
  obtain ⟨J⟩ := model.exists_session
  refine ⟨J.input,val_eq_one_add _ _ _ (fun i => ?_)⟩
  rw [verifier_count,J.score_pinCounts]
end Host

set_option maxHeartbeats 4000000 in
theorem universal_host : HostDiagonal := by
  filter_upwards [Scale.ample_often] with s g
  let _ : s.Ample := g
  exact ⟨Host.verifier s, Host.verifier_fast s,fun _ => Host.diagonal⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Filter

set_option maxHeartbeats 4000000 in
theorem no_crossing : ¬ CrossingRule := by
  intro cross
  have together := universal_host.and ((first_formatted cross).and (second_compression cross))
  obtain ⟨_,s,_,⟨F,fast,diagonal⟩,first,second⟩ := (Scale.by_nat together).exists
  obtain ⟨B,one⟩ := first F fast
  obtain ⟨A,small,bounded,two⟩ := second B
  obtain ⟨x,eq⟩ := diagonal A small bounded
  have absurd := ((one x).trans (two x)).diag eq
  norm_num at absurd

end SumProductProof

end
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

namespace Square.Bridge

open Filter
variable {w c : ℕ}

def lifted (t : Term w) : SumProductProof.Crossing.Term w :=
  ⟨t.u,t.v,t.width.le,t.A,t.B,t.C,t.D,-(t.denom : ℤ)⟩

set_option maxHeartbeats 4000000 in
lemma small {t : Term w} (h : t.small (c*w)) : (lifted t).Small c := by
  obtain ⟨he,a,b,d,e⟩ := h
  have u {v r : ℕ} {A : Table (Label w) ℤ v r} (f : Fits A (c*w))
      (x i j) : |A x i j| ≤ (2:ℤ)^(c*w) := by
    have g := f x i j
    unfold Dyad.box at g
    exact_mod_cast g
  refine ⟨?_,u a,u b,u d,u e⟩
  simp only [lifted,abs_neg,Nat.abs_cast]
  exact_mod_cast he

set_option maxHeartbeats 4000000 in
lemma read_lifted (t : Term w) (x y z l : Label w) :
    (2:ℝ)^(lifted t).e * ((lifted t).contract x y z l:ℝ) = t.read ((x,z),(y,l)) := by
  change (2:ℝ)^(-(t.denom:ℤ)) * ((t.total ((x,z),(y,l))):ℝ) = _
  rw [zpow_neg,zpow_natCast,Term.read,Dyad.box,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 4000000 in
theorem rule (h : Ledger.Square.Crossing) : SumProductProof.CrossingRule := by
  intro a d hd
  obtain ⟨b,g⟩ := h a d hd
  refine ⟨b,?_⟩
  filter_upwards [g] with w hw
  obtain ⟨I,_,T,r,hT,e⟩ := hw
  let v := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun i => lifted (T (v i)),r,fun i => small (hT _),?_⟩
  intro x y z l
  simp_rw [read_lifted]
  rw [Equiv.sum_comp v (fun i => (T i).read ((x,z),(y,l)))]
  exact e ((x,z),(y,l))

end Square.Bridge

 
set_option maxHeartbeats 4000000 in
theorem noCrossing_implies_nonTree (h : ¬ SumProductProof.CrossingRule) : NonTree :=
  Square.non_tree (fun k => h (Square.Bridge.rule k))

 
set_option maxHeartbeats 4000000 in
theorem nonTree_independent : NonTree :=
  noCrossing_implies_nonTree SumProductProof.no_crossing

end
end Ledger
end

section
set_option maxHeartbeats 4000000 in
theorem source_independent : Nonempty Ledger.Source :=
  Ledger.nonTree_independent.source Ledger.real_test_independent
end

section
namespace IntegralTransfer
noncomputable section
open Classical Finset Filter
open scoped Matrix

variable {α K M : Type} [Fintype α] [Field K] [AddCommGroup M]

structure Natural (α : Type) where
  act : ∀ (M : Type) [AddCommGroup M], (α → M) →+ (α → M)
  maps : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (x : α → M) (i : α), act N (φ ∘ x) i = φ (act M x i)

def witness (T : Natural α) : Matrix α α ℤ :=
  Matrix.of fun i j => T.act ℤ (Pi.single j 1) i

def bound (T : Natural α) : ℕ := (witness T).det.natAbs

set_option maxHeartbeats 4000000 in
lemma matrix (T : Natural α) (v : α → K) :
    (Int.castRingHom K).mapMatrix (witness T) *ᵥ v = T.act K v := by
  let φ (j : α) : ℤ →+ K := AddMonoidHom.mk' (fun n => (n:K)*v j)
    (by intro a b; rw [Int.cast_add,add_mul])
  have he : ∑ j, φ j ∘ (Pi.single j (1:ℤ) : α → ℤ) = v := by
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp [φ]
    intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  conv_rhs => rw [← he,map_sum]
  funext i
  rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  rw [T.maps]
  rfl

set_option maxHeartbeats 4000000 in
lemma det_ne (T : Natural α) (h : ∀ v, T.act ℝ v = 0 → v = 0) :
    (witness T).det ≠ 0 := by
  intro he
  have hz : ((Int.castRingHom ℝ).mapMatrix (witness T)).det = 0 := by
    rw [← RingHom.map_det,he,map_zero]
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [matrix] at hh
  exact hv (h v hh)

set_option maxHeartbeats 4000000 in
lemma in_field (T : Natural α) (h : ∀ v, T.act ℝ v = 0 → v = 0)
    {p : ℕ} [CharP K p] (hp : bound T < p) {v : α → K} (hv : T.act K v = 0) : v = 0 := by
  rw [← matrix] at hv
  apply Matrix.eq_zero_of_mulVec_eq_zero _ hv
  rw [← RingHom.map_det,Int.coe_castRingHom,Ne,CharP.intCast_eq_zero_iff K p,
    ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact fun hh => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (det_ne T h)) hh)

set_option maxHeartbeats 4000000 in
theorem inject (T : Natural α) (h : ∀ v, T.act ℝ v = 0 → v = 0)
    (K : Type) [Field K] {p : ℕ} [CharP K p] (hp : bound T < p)
    [Module K M] {v : α → M} (hv : T.act M v = 0) : v = 0 := by
  funext i
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  have hz : T.act K (φ ∘ v) = 0 := by
    funext j
    refine (T.maps φ.toAddMonoidHom v j).trans ?_
    rw [hv]
    exact map_zero _
  exact congrFun (in_field T h hp hz) i

end
end IntegralTransfer
end

section
namespace SignSwitch
noncomputable section
open Classical Finset

variable {I J U : Type} {A : I → J → ℤ}

structure Design (A : I → J → ℤ) : Prop where
  signs : ∀ i j, A i j = 1 ∨ A i j = -1
  toggle : ∀ j, ∃ π : Equiv.Perm I, (∀ i, A (π i) j = -A i j) ∧
    ∀ i k, k ≠ j → A (π i) k = A i k

def board (J U : Type) (i : (J → Bool) × U) (j : J) : ℤ :=
  if i.1 j then 1 else -1

def flip (j : J) (i : (J → Bool) × U) :=
  ((fun k => if k = j then !(i.1 k) else i.1 k),i.2)

set_option maxHeartbeats 4000000 in
lemma symmetry (J U : Type) : Design (board J U) := by
  refine ⟨fun i j => by unfold board; split <;> simp,fun j => ?_⟩
  have h : Function.Involutive (flip (U:=U) j) := by
    intro i
    ext k
    · by_cases hk : k = j <;> simp [flip,hk]
    rfl
  refine ⟨h.toPerm _,?_,?_⟩
  · intro i
    change board J U (flip j i) j = _
    cases he : i.1 j <;> simp [board,flip,he]
  intro i k hk
  change board J U (flip j i) k = _
  simp [board,flip,hk]

set_option maxHeartbeats 4000000 in
lemma copies (h : Design A) (U : Type) : Design (fun i : I × U => A i.1) := by
  refine ⟨fun i j => h.signs _ _,fun j => ?_⟩
  obtain ⟨π,hj,ho⟩ := h.toggle j
  exact ⟨Equiv.prodCongr π (Equiv.refl U),fun i => hj i.1,fun i => ho i.1⟩

set_option maxHeartbeats 4000000 in
lemma reindex (h : Design A) (e : U ≃ I) : Design (A ∘ e) := by
  refine ⟨fun _ _ => h.signs _ _,fun j => ?_⟩
  obtain ⟨π,hj,ho⟩ := h.toggle j
  refine ⟨(e.trans π).trans e.symm,?_,?_⟩
  · intro i; simp [hj]
  intro i k hk; simp [ho _ k hk]

variable [Fintype I]

set_option maxHeartbeats 4000000 in
lemma gram (h : Design A) (j k : J) :
    ∑ i, A i j * A i k = if k = j then (Fintype.card I : ℤ) else 0 := by
  by_cases hk : k = j
  · subst k
    have he (i : I) : A i j * A i j = 1 := by
      rcases h.signs i j with hj|hj <;> simp [hj]
    simp [he]
  rw [ite_eq_right hk]
  obtain ⟨π,hj,ho⟩ := h.toggle j
  have he := Equiv.sum_comp π (fun i => A i j * A i k)
  simp only [hj,ho _ k hk,neg_mul,sum_neg_distrib] at he
  omega

variable [Fintype J]

def value (A : I → J → ℤ) (v : J → ℝ) (i : I) := ∑ j, (A i j : ℝ) * v j

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma switch (h : Design A) (v : J → ℝ) (j : J) :
    ∃ π : Equiv.Perm I, ∀ i,
      (A (π i) j : ℝ) = -(A i j : ℝ) ∧
      value A v (π i) = value A v i - 2 * ((A i j:ℝ) * v j) := by
  obtain ⟨π,hj,ho⟩ := h.toggle j
  refine ⟨π,fun i => ⟨by simp [hj],?_⟩⟩
  unfold value
  rw [← sub_eq_zero,sub_sub_eq_add_sub,add_sub_right_comm,← sum_sub_distrib,
    sum_eq_single_of_mem j (mem_univ _)]
  · rw [hj,Int.cast_neg]
    ring
  intro k _ hk
  rw [ho i k hk,sub_self]

set_option maxHeartbeats 4000000 in
lemma paired (h : Design A) (v : J → ℝ) (j : J) :
    (∑ i, (A i j:ℝ)*v j * value A v i) = Fintype.card I * (v j)^2 ∧
    (∑ i, (A i j:ℝ)*v j * value A v i ^ 3) ≤ 3 * (v j)^2 * ∑ i, value A v i ^ 2 := by
  obtain ⟨π,hπ⟩ := switch h v j
  let u := fun i => (A i j:ℝ)*v j * value A v i
  let w := fun i => (A i j:ℝ)*v j * value A v i ^ 3
  let a := fun i => value A v i ^ 2
  have h₂ (i : I) : u i + u (π i) = 2 * v j ^ 2 := by
    unfold u
    rw [(hπ i).1,(hπ i).2]
    rcases h.signs i j with e|e <;> rw [e] <;> push_cast <;> ring
  have h₄ (i : I) : w i + w (π i) + 4 * (v j)^4 =
      3 * (v j)^2 * (a i + a (π i)) := by
    unfold w a
    rw [(hπ i).1,(hπ i).2]
    rcases h.signs i j with e|e <;> rw [e] <;> push_cast <;> ring
  have e₂ := sum_congr (s₁:=univ) rfl (fun i _ => h₂ i)
  have e₄ := sum_congr (s₁:=univ) rfl (fun i _ => h₄ i)
  rw [sum_add_distrib,Equiv.sum_comp π u,sum_const,card_univ,nsmul_eq_mul] at e₂
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp π w] at e₄
  conv_rhs at e₄ => rw [← mul_sum,sum_add_distrib,Equiv.sum_comp π a]
  have hnn : 0 ≤ ∑ _i : I, (4:ℝ) * v j ^ 4 :=
    sum_nonneg fun _ _ => by positivity
  exact ⟨show ∑ i, u i = _ by linarith only [e₂],
    show ∑ i, w i ≤ 3 * (v j)^2 * ∑ i, a i by linarith only [e₄,hnn]⟩

set_option maxHeartbeats 4000000 in
lemma moments (h : Design A) (v : J → ℝ) :
    (∑ i, value A v i ^ 2) = Fintype.card I * (∑ j, v j ^ 2) ∧
    ∑ i, value A v i ^ 4 ≤ 3 * (Fintype.card I : ℝ) * (∑ j, v j ^ 2)^2 := by
  have h₂ : ∑ i, value A v i ^ 2 = Fintype.card I * ∑ j, v j ^ 2 := by
    rw [mul_sum]
    simp_rw [← (fun j => (paired h v j).1)]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,sq]
    rfl
  refine ⟨h₂,?_⟩
  have h₄ := sum_le_sum (s:=univ) (fun j _ => (paired h v j).2)
  rw [sum_comm,← sum_mul,← mul_sum,h₂] at h₄
  refine le_trans ?_ (h₄.trans (le_of_eq (by ring)))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,pow_succ',value]

def dir (s : Finset I) (i : I) : ℤ := if i ∈ s then -1 else 1

set_option maxHeartbeats 4000000 in
lemma mass (s : Finset I) (r : I → ℝ) :
    ∑ i, (dir s i:ℝ) * r i = ∑ i, r i - 2 * ∑ i ∈ s, r i := by
  have he (i : I) : (dir s i : ℝ) * r i = r i - 2 * (if i ∈ s then r i else 0) := by
    by_cases hi : i ∈ s <;> simp [dir,hi]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_filter]
  simp

set_option maxHeartbeats 4000000 in
theorem definite [Nonempty I] (h : Design A) (v : J → ℝ) (hv : v ≠ 0)
    (s : Finset I) (hs : 100 * s.card ≤ Fintype.card I) :
    0 < ∑ i, (dir s i:ℝ) * value A v i ^ 2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let Q := ∑ j, v j ^ 2
  have hQ : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  have hb : 8 * Q * (∑ i ∈ s, value A v i ^ 2) ≤
      3 * Fintype.card I * Q^2 + s.card * (16 * Q^2) := by
    have hh : ∀ a : ℝ, 8 * Q * a^2 ≤ a^4 + 16 * Q^2 := by
      intro a; nlinarith only [sq_nonneg (a^2-4*Q)]
    rw [mul_sum]
    refine (sum_le_sum (fun i _ => hh (value A v i))).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add_left ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => by positivity)).trans (moments h v).2) _
  have he : 100 * (s.card:ℝ) ≤ Fintype.card I := by exact_mod_cast hs
  rw [mass s (fun i => value A v i ^ 2),(moments h v).1]
  change 0 < Fintype.card I * Q - 2 * _
  apply pos_of_mul_pos_right _ hQ.le
  nlinarith only [hb,mul_le_mul_of_nonneg_right he (sq_nonneg Q),
    mul_pos hn (sq_pos_of_pos hQ)]

end
end SignSwitch
end

section
namespace BooleanOperators
noncomputable section
open Classical Finset SignSwitch

variable {I J M N : Type} [DecidableEq I] [AddCommGroup M] [AddCommGroup N]

def takeAt (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun f s := if i ∈ s then 0 else f (insert i s)
  map_zero' := by ext; simp
  map_add' := by intro f g; funext s; simp; split <;> simp

def addAt (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun f s := if i ∈ s then f (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intro f g; funext s; simp; split <;> simp

set_option maxHeartbeats 4000000 in
lemma take_apply (i : I) (f : Finset I → M) (s : Finset I) :
    takeAt i f s = if i ∈ s then 0 else f (insert i s) := rfl

set_option maxHeartbeats 4000000 in
lemma add_apply (i : I) (f : Finset I → M) (s : Finset I) :
    addAt i f s = if i ∈ s then f (s.erase i) else 0 := rfl

set_option maxHeartbeats 4000000 in
lemma commute (i k : I) (f : Finset I → M) :
    takeAt i (takeAt k f) = takeAt k (takeAt i f) := by
  by_cases he : i = k
  · rw [he]
  funext s
  simp only [take_apply,mem_insert,he,Ne.symm he,false_or]
  split <;> split <;> simp [insert_comm]

set_option maxHeartbeats 4000000 in
lemma cross (i k : I) (f : Finset I → M) (s : Finset I) :
    takeAt i (addAt k f) s = addAt k (takeAt i f) s +
      if k = i then (dir s i) • f s else 0 := by
  by_cases he : k = i
  · subst k
    by_cases h : i ∈ s <;> simp [take_apply,add_apply,dir,h]
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [take_apply,add_apply,he,Ne.symm he,hi,hk,erase_insert_of_ne]

variable [Fintype I] (A : I → J → ℤ)

def down (j : J) : (Finset I → M) →+ (Finset I → M) := ∑ i, A i j • takeAt i
def up (j : J) : (Finset I → M) →+ (Finset I → M) := ∑ i, A i j • addAt i

set_option maxHeartbeats 4000000 in
lemma down_eq (j : J) (f : Finset I → M) : down A j f = ∑ i, A i j • takeAt i f := by
  simp [down]
set_option maxHeartbeats 4000000 in
lemma up_eq (j : J) (f : Finset I → M) : up A j f = ∑ i, A i j • addAt i f := by
  simp [up]

set_option maxHeartbeats 4000000 in
lemma down_at (j : J) (f : Finset I → M) (s : Finset I) :
    down A j f s = ∑ i, A i j • takeAt i f s := by simp [down_eq,Finset.sum_apply]
set_option maxHeartbeats 4000000 in
lemma up_at (j : J) (f : Finset I → M) (s : Finset I) :
    up A j f s = ∑ i, A i j • addAt i f s := by simp [up_eq,Finset.sum_apply]

set_option maxHeartbeats 4000000 in
lemma d_square (j k : J) (f : Finset I → M) :
    down A j (down A k f) = down A k (down A j f) := by
  simp only [down_eq,map_sum,map_zsmul,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by rw [commute,smul_comm]

set_option maxHeartbeats 4000000 in
lemma commutator (j k : J) (f : Finset I → M) (s : Finset I) :
    down A j (up A k f) s =
      up A k (down A j f) s + ∑ i, A i j • A i k • (dir s i) • f s := by
  rw [down_at,up_at,up_eq,down_eq]
  simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [cross,smul_add]
  rw [sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl]
  intro a _ ha
  simp [ha]

set_option maxHeartbeats 4000000 in
lemma down_map (j : J) (f : Finset I → M) (s : Finset I) (φ : M →+ N) :
    φ (down A j f s) = down A j (fun t => φ (f t)) s := by
  rw [down_at,down_at,map_sum]
  exact sum_congr rfl fun i _ => by
    by_cases h : i ∈ s <;> simp [take_apply,h,map_zsmul]

set_option maxHeartbeats 4000000 in
lemma up_map (j : J) (f : Finset I → M) (s : Finset I) (φ : M →+ N) :
    φ (up A j f s) = up A j (fun t => φ (f t)) s := by
  rw [up_at,up_at,map_sum]
  exact sum_congr rfl fun i _ => by
    by_cases h : i ∈ s <;> simp [add_apply,h,map_zsmul]

def Only (d : ℕ) (f : Finset I → M) := ∀ s, s.card ≠ d → f s = 0

set_option maxHeartbeats 4000000 in
lemma lower {d : ℕ} {f : Finset I → M} (j : J) (h : Only (d+1) f) :
    Only d (down A j f) := by
  intro s hs
  rw [down_at]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [take_apply,hi]
  rw [take_apply,ite_eq_right hi,h _ (by rw [card_insert_of_notMem hi]; omega),smul_zero]

set_option maxHeartbeats 4000000 in
lemma raise {d : ℕ} {f : Finset I → M} (j : J) (h : Only d f) :
    Only (d+1) (up A j f) := by
  intro s hs
  rw [up_at]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · have hc := card_erase_add_one hi
    rw [add_apply,ite_eq_left hi,h _ (by omega),smul_zero]
  simp [add_apply,hi]

end
end BooleanOperators
end

section
namespace BooleanLaplacian
noncomputable section
open Classical Finset SignSwitch BooleanOperators

variable {I J M N : Type} [DecidableEq I] [Fintype I] [Fintype J]
  [AddCommGroup M] [AddCommGroup N]

abbrev Forms (I J M : Type) := J → Finset I → M

def contraction (A : I → J → ℤ) (y : Forms I J M) : Finset I → M :=
  ∑ j, up A j (y j)

def Cycles (A : I → J → ℤ) (d : ℕ) (y : Forms I J M) :=
  (∀ j, Only d (y j)) ∧ ∀ j k, down A j (y k) = down A k (y j)

def box (A : I → J → ℤ) (y : Forms I J M) (j : J) (s : Finset I) :=
  (∑ k, up A k (down A k (y j)) s) +
    ∑ k, ∑ i, A i j • A i k • dir s i • y k s

def operator (A : I → J → ℤ) (d : ℕ) (y : Forms I J M) : Forms I J M :=
  fun j s => if s.card = d then box A y j s else y j s

variable (A : I → J → ℤ) (d : ℕ)

set_option maxHeartbeats 4000000 in
lemma operator_map (y : Forms I J M) (φ : M →+ N) (j : J) (s : Finset I) :
    φ (operator A d y j s) = operator A d (fun l t => φ (y l t)) j s := by
  by_cases h : s.card = d
  · simp [operator,h,box,map_zsmul,up_map,down_map]
  simp [operator,h]

set_option maxHeartbeats 4000000 in
lemma add (y z : Forms I J M) : operator A d (y+z) = operator A d y + operator A d z := by
  funext j s
  by_cases h : s.card = d
  · simp only [operator,h,ite_true,box,Pi.add_apply,map_add,smul_add,sum_add_distrib]
    abel
  simp [operator,h]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma toggle (i : I) (f g : Finset I → ℝ) :
    ∑ s, f s * addAt i g s = ∑ s, takeAt i f s * g s := by
  let a := fun s : Finset I => if i ∈ s then s.erase i else insert i s
  have h : Function.Involutive a := by
    intro s
    by_cases hi : i ∈ s <;> simp [a,hi]
  rw [← Equiv.sum_comp (h.toPerm _) (fun s => f s * addAt i g s)]
  apply sum_congr rfl
  intro s _
  change f (a s) * addAt i g (a s) = _
  by_cases hi : i ∈ s <;> simp [a,BooleanOperators.add_apply,take_apply,hi]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma adjoint (j : J) (f g : Finset I → ℝ) :
    ∑ s, f s * up A j g s = ∑ s, down A j f s * g s := by
  simp only [up_at,down_at,zsmul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,mul_left_comm (f _) (A i j:ℝ)]
  rw [← mul_sum,← mul_sum,toggle]

set_option maxHeartbeats 4000000 in
lemma off (y : Forms I J M) (h : operator A d y = 0) (j : J) :
    Only d (y j) := by
  intro s hs
  have he := congrFun (congrFun h j) s
  simpa [operator,hs] using he

set_option maxHeartbeats 4000000 in
lemma supported {y : Forms I J M} (h : ∀ j, Only d (y j)) :
    Only (d+1) (contraction A y) := by
  intro s hs
  rw [contraction,Finset.sum_apply]
  exact sum_eq_zero fun j _ => BooleanOperators.raise A j (h j) s hs

set_option maxHeartbeats 4000000 in
lemma on_cycles {y : Forms I J M} (h : Cycles A d y) (j : J) :
    operator A d y j = down A j (contraction A y) := by
  funext s
  by_cases hs : s.card = d
  · rw [operator,ite_eq_left hs,box,contraction,map_sum,Finset.sum_apply,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [BooleanOperators.commutator,h.2 j k]
  rw [operator,ite_eq_right hs,h.1 j s hs,lower A j (supported A d h.1) s hs]

set_option maxHeartbeats 4000000 in
lemma preserves {y : Forms I J M} (h : Cycles A d y) : Cycles A d (operator A d y) := by
  constructor
  · intro j
    rw [on_cycles A d h]
    exact lower A j (supported A d h.1)
  intro j k
  rw [on_cycles A d h,on_cycles A d h,d_square]

omit [DecidableEq I] in
set_option maxHeartbeats 4000000 in
lemma evaluate (v : J → ℝ) (s : Finset I) :
    ∑ j, v j * (∑ k, ∑ i, A i j • A i k • dir s i • v k) =
       ∑ i, (dir s i:ℝ) * value A v i ^ 2 := by
  have he (j : J) :
      v j * (∑ k, ∑ i, A i j • A i k • dir s i • v k) =
        ∑ i, (dir s i:ℝ) * ((A i j:ℝ)*v j) * value A v i := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [value,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [zsmul_eq_mul]
    ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← mul_sum,sq,← mul_assoc]
  rfl

set_option maxHeartbeats 4000000 in
lemma component (y : Forms I J ℝ) (j : J) :
    0 ≤ ∑ s, y j s * (∑ k, up A k (down A k (y j)) s) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro k _
  rw [adjoint]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

set_option maxHeartbeats 4000000 in
theorem kernel [Nonempty I] (hA : Design A) (hd : 100*d ≤ Fintype.card I)
    (y : Forms I J ℝ) (hy : operator A d y = 0) : y = 0 := by
  have hh (j : J) (s : Finset I) : y j s * box A y j s = 0 := by
    by_cases hs : s.card = d
    · have he := congrFun (congrFun hy j) s
      rw [operator,ite_eq_left hs] at he
      rw [he]
      exact mul_zero _
    rw [off A d y hy j s hs,zero_mul]
  have he : ∑ j, ∑ s, y j s * box A y j s = 0 := by simp [hh]
  simp only [box,mul_add,sum_add_distrib] at he
  conv_lhs at he => rhs; rw [sum_comm]
  let v := fun s j => y j s
  let G := fun s => ∑ i, (dir s i:ℝ) * value A (v s) i ^ 2
  have hG : ∑ s, G s ≤ 0 := by
    refine le_trans ?_ ((le_add_of_nonneg_left
      (sum_nonneg fun j _ => component A y j)).trans he.le)
    apply le_of_eq
    exact sum_congr rfl fun s _ => (evaluate A (v s) s).symm
  have hpos (s : Finset I) (hn : v s ≠ 0) : 0 < G s := by
    have hs : s.card = d := Classical.byContradiction fun h =>
      hn (funext fun j => off A d y hy j s h)
    exact definite hA _ hn _ (by rw [hs]; exact hd)
  have hn (s : Finset I) : 0 ≤ G s := by
    by_cases hs : v s = 0
    · simp [G,hs,value]
    exact (hpos s hs).le
  funext j s
  have hv : v s = 0 := Classical.byContradiction fun h =>
    (not_lt.mpr hG) (sum_pos' (fun t _ => hn t) ⟨s,mem_univ _,hpos s h⟩)
  exact congrFun hv j

end
end BooleanLaplacian
end

section
namespace BooleanPotential
noncomputable section
open Classical Finset SignSwitch BooleanOperators BooleanLaplacian IntegralTransfer

variable {I J K M : Type} [DecidableEq I] [Fintype I] [Fintype J] [Field K]
  [AddCommGroup M] [Module K M] {p d D : ℕ} {A : I → J → ℤ}

def test (A : I → J → ℤ) (d : ℕ) : Natural (J × Finset I) where
  act _ _ := AddMonoidHom.mk'
    (fun x => Function.uncurry (operator A d (Function.curry x))) (by
      intro x y
      exact congrArg Function.uncurry
        (BooleanLaplacian.add A d (Function.curry x) (Function.curry y)))
  maps φ x i := (operator_map A d (Function.curry x) φ i.1 i.2).symm

def threshold (A : I → J → ℤ) (D : ℕ) := (range (D+1)).sup (fun d => bound (test A d))

set_option maxHeartbeats 4000000 in
lemma injective [Nonempty I] (K : Type) [Field K] [Module K M] [CharP K p]
    (h : Design A) (hd : 100*d ≤ Fintype.card I)
    (hp : bound (test A d) < p) {y : Forms I J M} (hy : operator A d y = 0) :
    y = 0 := by
  have hr : ∀ v, (test A d).act ℝ v = 0 → v = 0 := by
    intro v hv
    have he : operator A d (Function.curry v) = 0 :=
      congrArg Function.curry hv
    exact congrArg Function.uncurry (kernel A d h hd _ he)
  have hu : (test A d).act M (Function.uncurry y) = 0 := congrArg Function.uncurry hy
  exact congrArg Function.curry (IntegralTransfer.inject _ hr K hp hu)

def scale (c : K) : M →+ M := AddMonoidHom.mk' (c • ·) (smul_add c)

def space (A : I → J → ℤ) (d : ℕ) (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    Submodule K (Forms I J M) :=
  { add_mem' {y z} h g := by
      constructor
      · intro j s hs
        exact (congrArg₂ (·+·) (h.1 j s hs) (g.1 j s hs)).trans (zero_add _)
      intro j k
      rw [Pi.add_apply,Pi.add_apply,map_add,map_add,h.2 j k,g.2 j k]
    carrier := {y | Cycles A d y}
    zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩
    smul_mem' c y h := by
      constructor
      · intro j s hs
        rw [Pi.smul_apply,Pi.smul_apply,h.1 j s hs,smul_zero]
      intro j k
      funext s
      exact (down_map A j (y k) s (scale c)).symm.trans
        ((congrArg (scale c) (congrFun (h.2 j k) s)).trans (down_map A k (y j) s (scale c))) }

def change (A : I → J → ℤ) (d : ℕ) (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    space A d K M →ₗ[K] space A d K M where
  toFun y := ⟨operator A d y.val,preserves A d y.property⟩
  map_add' y z := Subtype.ext (BooleanLaplacian.add A d y.val z.val)
  map_smul' c y := by
    apply Subtype.ext
    funext j s
    exact (operator_map A d y.val (scale c) j s).symm

set_option maxHeartbeats 4000000 in
theorem potential [Nonempty I] (K : Type) [Field K] [Module K M] [FiniteDimensional K M]
    [CharP K p] (h : Design A) (hd : 100*D ≤ Fintype.card I)
    (hp : threshold A D < p) (hl : d ≤ D) {y : Forms I J M} (hy : Cycles A d y) :
    ∃ f : Finset I → M, Only (d+1) f ∧ ∀ j, down A j f = y j := by
  have hb : bound (test A d) < p :=
    lt_of_le_of_lt (le_sup (f:=fun a => bound (test A a)) (mem_range.mpr
      (Nat.lt_succ_of_le hl))) hp
  have hi : Function.Injective (change A d K M) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    exact Subtype.ext (injective K h ((Nat.mul_le_mul_left _ hl).trans hd)
      hb (congrArg Subtype.val hf))
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    hi ⟨y,hy⟩
  have he : operator A d z.val = y := congrArg Subtype.val hz
  exact ⟨contraction A z.val,supported A d z.property.1,
    fun j => (on_cycles A d z.property j).symm.trans (congrFun he j)⟩

end
end BooleanPotential
end

section
namespace SignedWeights
noncomputable section
open Classical Finset MvPolynomial
open Finsupp (weight)

variable {α β γ R : Type} [CommRing R] {w v : α → ℤ} {d e : ℤ}
variable {f g : MvPolynomial α R}

def Bound (w : α → ℤ) (d : ℤ) (f : MvPolynomial α R) :=
  ∀ x ∈ f.support, weight w x ≤ d

set_option maxHeartbeats 4000000 in
lemma Bound.mono (hf : Bound w d f) (h : d ≤ e) : Bound w e f :=
  fun x hx => (hf x hx).trans h

set_option maxHeartbeats 4000000 in
lemma Bound.zero (w : α → ℤ) (d : ℤ) : Bound w d (0 : MvPolynomial α R) := by
  simp [Bound]

set_option maxHeartbeats 4000000 in
lemma atom (w : α → ℤ) (x : α →₀ ℕ) (a : R) :
    Bound w (weight w x) (monomial x a) := by
  intro y hy
  have he := mem_support_iff.mp hy
  rw [coeff_monomial] at he
  split at he
  · rename_i h
    rw [h]
  · exact (he rfl).elim

set_option maxHeartbeats 4000000 in
lemma Bound.const (w : α → ℤ) (a : R) : Bound w 0 (C a) := by
  simpa using atom w 0 a

set_option maxHeartbeats 4000000 in
lemma Bound.var (w : α → ℤ) (i : α) : Bound w (w i) (X i : MvPolynomial α R) := by
  simpa [Finsupp.weight_single,X] using atom w (Finsupp.single i 1) (1:R)

open scoped Pointwise

set_option maxHeartbeats 4000000 in
lemma Bound.one (w : α → ℤ) : Bound w 0 (1 : MvPolynomial α R) := by
  simpa using Bound.const w (1:R)

set_option maxHeartbeats 4000000 in
lemma Bound.add (hf : Bound w d f) (hg : Bound w d g) : Bound w d (f+g) := by
  intro x hx
  exact (mem_union.mp (support_add hx)).elim (hf x) (hg x)

set_option maxHeartbeats 4000000 in
lemma Bound.neg (hf : Bound w d f) : Bound w d (-f) := by
  simpa only [Bound,support_neg] using hf

set_option maxHeartbeats 4000000 in
lemma Bound.sub (hf : Bound w d f) (hg : Bound w d g) : Bound w d (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

set_option maxHeartbeats 4000000 in
lemma Bound.mul (hf : Bound w d f) (hg : Bound w e g) : Bound w (d+e) (f*g) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp ((support_mul f g) hx)
  rw [map_add]
  exact add_le_add (hf y hy) (hg z hz)

set_option maxHeartbeats 4000000 in
lemma Bound.pow (hf : Bound w d f) (n : ℕ) : Bound w (n*d) (f^n) := by
  induction n with
  | zero => simpa using (Bound.one (R := R) w)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

set_option maxHeartbeats 4000000 in
lemma Bound.sum {s : Finset β} {g : β → MvPolynomial α R}
    (hg : ∀ i ∈ s, Bound w d (g i)) : Bound w d (∑ i ∈ s, g i) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (support_sum hx)
  exact hg i hi _ hx

set_option maxHeartbeats 4000000 in
lemma Bound.prod {s : Finset β} {g : β → MvPolynomial α R} {a : β → ℤ}
    (hg : ∀ i ∈ s, Bound w (a i) (g i)) :
    Bound w (∑ i ∈ s, a i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Bound.one (R := R) w)
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (hg i (mem_insert_self ..)).mul (ih (fun j hj => hg j (mem_insert_of_mem hj)))

set_option maxHeartbeats 4000000 in
lemma Bound.substitute {w' : β → ℤ} {P : α → MvPolynomial β R}
    (hf : Bound w d f) (hP : ∀ i, Bound w' (w i) (P i)) : Bound w' d (aeval P f) := by
  rw [← support_sum_monomial_coeff f,map_sum]
  apply Bound.sum
  intro x hx
  rw [aeval_monomial,algebraMap_eq]
  apply Bound.mono _ (hf x hx)
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.prod]
  simp only [nsmul_eq_mul]
  simpa only [zero_add] using (Bound.const w' (f.coeff x)).mul
    (Bound.prod (s := x.support) (fun i _ => (hP i).pow (x i)))

set_option maxHeartbeats 4000000 in
lemma stat_add (w v : α → ℤ) (x : α →₀ ℕ) :
    weight (fun i => w i + v i) x = weight w x + weight v x := by
  simp [Finsupp.weight_apply,Finsupp.sum,mul_add,sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma stat_mul (w : α → ℤ) (x : α →₀ ℕ) (a : ℤ) :
    weight (fun i => a * w i) x = a * weight w x := by
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 4000000 in
lemma stat_sub (w v : α → ℤ) (x : α →₀ ℕ) :
    weight (fun i => w i - v i) x = weight w x - weight v x := by
  simp [Finsupp.weight_apply,Finsupp.sum,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 4000000 in
lemma stat_nat (u : α → ℕ) (x : α →₀ ℕ) :
    weight (fun i => (u i:ℤ)) x = ((weight u x:ℕ):ℤ) := by
  simp [Finsupp.weight_apply,Finsupp.sum]

set_option maxHeartbeats 4000000 in
lemma stat_single (i : α) (x : α →₀ ℕ) :
    weight (fun j => if j = i then (-1:ℤ) else 0) x = -(x i:ℤ) := by
  have he : (fun j => if j = i then (-1:ℤ) else 0) = Pi.single i (-1:ℤ) :=
    funext fun j => (Pi.single_apply ..).symm
  rw [he,Finsupp.weight_single_index,nsmul_eq_mul,mul_neg_one]

set_option maxHeartbeats 4000000 in
lemma Bound.mix (hf : Bound w d f) (hg : Bound v e f) :
    Bound (fun i => w i + v i) (d+e) f := by
  intro x hx
  rw [stat_add]
  exact add_le_add (hf _ hx) (hg _ hx)

set_option maxHeartbeats 4000000 in
lemma Bound.scale (hf : Bound w d f) {a : ℤ} (ha : 0 ≤ a) :
    Bound (fun i => a * w i) (a*d) f := by
  intro x hx
  rw [stat_mul]
  exact mul_le_mul_of_nonneg_left (hf _ hx) ha

set_option maxHeartbeats 4000000 in
lemma Bound.by_var (f : MvPolynomial α R) (hw : ∀ i, w i ≤ 0) : Bound w 0 f := by
  intro x _
  rw [Finsupp.weight_apply,Finsupp.sum]
  exact sum_nonpos (fun i _ => nsmul_nonpos (hw i) _)

set_option maxHeartbeats 4000000 in
lemma Bound.reweight (hf : Bound w d f) (hv : ∀ i, v i ≤ w i) : Bound v d f := by
  intro x hx
  apply le_trans _ (hf x hx)
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
  exact sum_le_sum fun i _ => by
    simp only [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma Bound.transfer {S : Type} [CommRing S] (hf : Bound w d f) (φ : R →+* S) :
    Bound w d (MvPolynomial.map φ f) := by
  intro x hx
  apply hf x
  rw [mem_support_iff,coeff_map] at hx
  exact mem_support_iff.mpr fun h => hx (by rw [h,map_zero])

set_option maxHeartbeats 4000000 in
lemma power_dvd_iff (i : α) (n : ℕ) :
    (X i)^n ∣ f ↔ ∀ x ∈ f.support, n ≤ x i := by
  constructor
  · rintro ⟨g,rfl⟩ x hx
    rw [X_pow_eq_monomial,mem_support_iff,coeff_monomial_mul'] at hx
    split at hx
    · exact Finsupp.single_le_iff.mp (by assumption)
    exact False.elim (hx rfl)
  intro h
  rw [← support_sum_monomial_coeff f]
  apply Finset.dvd_sum
  intro x hx
  refine ⟨monomial (x-Finsupp.single i n) (f.coeff x),?_⟩
  rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le
    (Finsupp.single_le_iff.mpr (h _ hx))]

set_option maxHeartbeats 4000000 in
lemma power_bound (i : α) (n : ℕ) :
    (X i)^n ∣ f ↔ Bound (fun j => if j = i then -1 else 0) (-(n:ℤ)) f := by
  rw [power_dvd_iff]
  simp only [Bound,stat_single,neg_le_neg_iff,Int.ofNat_le]

set_option maxHeartbeats 4000000 in
lemma compose (P : α → MvPolynomial β R) (Q : β → MvPolynomial γ R)
    (f : MvPolynomial α R) :
    aeval Q (aeval P f) = aeval (fun i => aeval Q (P i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f i hf => rw [map_mul,map_mul,hf,aeval_X,map_mul,aeval_X]

set_option maxHeartbeats 4000000 in
lemma Bound.rename {w' : β → ℤ} (hf : Bound w d f) (φ : α → β)
    (hφ : ∀ i, w' (φ i) ≤ w i) : Bound w' d (MvPolynomial.rename φ f) := by
  have he : MvPolynomial.rename φ f = aeval (fun i => X (φ i) : α → MvPolynomial β R) f := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hq hp => rw [map_add,map_add,hq,hp]
    | mul_X p i hp => rw [map_mul,map_mul,hp,rename_X,aeval_X]
  rw [he]
  exact hf.substitute (fun i => (Bound.var _ _).mono (hφ i))
end
end SignedWeights
end

section
namespace PairedVariables
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α β γ K A R : Type} [CommRing K] [CommRing A] [CommRing R]
variable {w : α → ℤ} {v : β → ℤ} {f : MvPolynomial α K} {d : ℤ}

set_option maxHeartbeats 4000000 in
lemma pair_C (a : K) : sumAlgEquiv K α β (C a) = C (C a) :=
  (sumAlgEquiv K α β).commutes a

set_option maxHeartbeats 4000000 in
lemma pair_coeff (P : MvPolynomial (α ⊕ β) K) (x : α →₀ ℕ) (y : β →₀ ℕ) :
    ((sumAlgEquiv K α β P).coeff x).coeff y = P.coeff (x.sumElim y) := by
  induction P using MvPolynomial.induction_on generalizing x y with
  | C a =>
    have he : 0 = x.sumElim y ↔ 0 = x ∧ 0 = y := by
      constructor
      · intro h
        exact ⟨Finsupp.ext fun i => by simpa using DFunLike.congr_fun h (.inl i),
          Finsupp.ext fun i => by simpa using DFunLike.congr_fun h (.inr i)⟩
      rintro ⟨rfl,rfl⟩
      exact Finsupp.sumElim_zero_zero.symm
    by_cases h : 0 = x <;> simp [coeff_C,he,h]
  | add P Q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
  | mul_X P i ih =>
    cases i with
    | inl i =>
      have he : x.sumElim y - Finsupp.single (.inl i) 1 =
          (x - Finsupp.single i 1).sumElim y := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      simp only [map_mul,sumAlgEquiv_X_inl,coeff_mul_X',he,Finsupp.mem_support_iff,
        Finsupp.sumElim_inl]
      split <;> simp [ih]
    | inr i =>
      have he : x.sumElim y - Finsupp.single (.inr i) 1 =
          x.sumElim (y - Finsupp.single i 1) := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      rw [map_mul,sumAlgEquiv_X_inr,mul_comm,coeff_C_mul]
      rw [mul_comm,coeff_mul_X',coeff_mul_X',he,ih]
      simp

set_option maxHeartbeats 4000000 in
lemma pair_bound {P : MvPolynomial (α ⊕ β) K}
    (hp : Bound (Sum.elim w v) d P) (x : α →₀ ℕ) :
    Bound v (d - weight w x) ((sumAlgEquiv K α β P).coeff x) := by
  intro y hy
  rw [mem_support_iff,pair_coeff] at hy
  have hz := hp _ (mem_support_iff.mpr hy)
  rw [Finsupp.weight_apply,Finsupp.sum_sumElim] at hz
  rw [le_sub_iff_add_le',Finsupp.weight_apply,Finsupp.weight_apply]
  exact hz

set_option maxHeartbeats 4000000 in
lemma linear_mul (P Q : MvPolynomial α K) (i : α) :
    (P*Q).coeff (Finsupp.single i 1) =
      P.coeff 0 * Q.coeff (Finsupp.single i 1) + P.coeff (Finsupp.single i 1) * Q.coeff 0 := by
  rw [coeff_mul,Finsupp.antidiagonal_single,Finset.sum_map]
  have h : HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
  rw [h]
  simp

set_option maxHeartbeats 4000000 in
lemma pair_sym {P : MvPolynomial (α ⊕ α) K} (h : rename (Equiv.sumComm α α) P = P)
    (x y : α →₀ ℕ) : ((sumAlgEquiv K α α P).coeff x).coeff y =
      ((sumAlgEquiv K α α P).coeff y).coeff x := by
  have he : Finsupp.mapDomain (Equiv.sumComm α α) (x.sumElim y) = y.sumElim x := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    cases i <;> rfl
  rw [pair_coeff,pair_coeff,← he]
  have hh := coeff_rename_mapDomain (Equiv.sumComm α α) (Equiv.sumComm α α).injective P
    (x.sumElim y)
  rw [h] at hh
  exact hh.symm
end
end PairedVariables
end
