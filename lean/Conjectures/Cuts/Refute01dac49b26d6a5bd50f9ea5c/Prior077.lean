import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior052
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior053
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior059
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior061
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior066

open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

private abbrev z407n0 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n1 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n2 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n3 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n4 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n5 : ℕ := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n6 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n8 : ℕ := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n9 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z407n10 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

namespace Sparse

variable {C : Type} {n b : ℕ}

def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)

theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)

theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]

end Sorted

theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)

end Sparse

variable (s : Scale)

abbrev width := s.B 1000

abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

abbrev block := s.B (10^950)

abbrev packetLimit := s.B (10^960)

abbrev amountFuel := s.B (10^220)

def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

abbrev Extra := Option Bool

def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      change ((r ::ₘ m).map A.publicRow).sum = A.publicRow r + (m.map A.publicRow).sum
      rw [Multiset.map_cons, Multiset.sum_cons]
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]

theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]

theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩

theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact Nat.le_trans (R_add s true (load (A.charges m)) 3 ⟨0,z407n0,0,1⟩ 1 1 (R_trans true (load (A.charges m)) (m.card * fuel s) (v s ⟨0,z407n0,0,1⟩) (Soup.FastData.load_charges A.data m) (BoundCore.R_mul s true m.card (fuel s) ⟨0,z407n1,0,1⟩ ⟨0,z407n2,0,1⟩ (R_trans true m.card (block s) (v s ⟨0,z407n1,0,1⟩) hm (R_of_eq true (s.B (10 ^ 950)) (v s ⟨0,z407n1,0,1⟩) (v_B s z407n1))) (R_of_eq true (s.B (10 ^ 200)) (v s ⟨0,z407n2,0,1⟩) (v_B s z407n2)))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,z407n0,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,z407n0,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z407n0,0,2⟩ ⟨0,z407n3,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 960)) (v s ⟨0,z407n3,0,1⟩) (v_B s z407n3)))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact Nat.le_trans (R_trans true (A.exponent m).natAbs (m.card * 2 ^ fuel s) (Nat.pow 2 (v s ⟨0,z407n2,0,2⟩)) (Soup.FastData.exponent_bound A.data m) (BoundCore.L_mul s true m.card (2 ^ fuel s) ⟨0,z407n2,0,1⟩ 1 1 (R_trans true m.card (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) (Nat.pow 2 (v s ⟨0,z407n2,0,1⟩)) (R_trans true m.card (block s) (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) hm (R_of_eq true (s.B (10 ^ 950)) (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) (L_B s z407n1))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,z407n1⟩ ⟨0,z407n2,0,1⟩ (Eq.refl true))))) (L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,z407n2,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^ 200)) (v s ⟨0,z407n2,0,1⟩) (v_B s z407n2))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,z407n2,0,2⟩ ⟨0,z407n4,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,z407n4,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 220)) (v s ⟨0,z407n4,0,1⟩) (v_B s z407n4))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact Nat.le_trans (R_trans true (A.charges m a).natAbs (m.card * (fuel s * 2 ^ fuel s)) (Nat.pow 2 (v s ⟨0,z407n2,0,3⟩)) (Soup.FastData.charges_bound A.data m a) (BoundCore.L_mul s true m.card (fuel s * 2 ^ fuel s) ⟨0,z407n2,0,1⟩ 1 2 (R_trans true m.card (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) (Nat.pow 2 (v s ⟨0,z407n2,0,1⟩)) (R_trans true m.card (block s) (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) hm (R_of_eq true (s.B (10 ^ 950)) (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) (L_B s z407n1))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,z407n1⟩ ⟨0,z407n2,0,1⟩ (Eq.refl true))))) (BoundCore.L_mul s true (fuel s) (2 ^ fuel s) ⟨0,z407n2,0,1⟩ 1 1 (R_trans true (fuel s) (Nat.pow 2 (v s ⟨0,0,1,z407n2⟩)) (Nat.pow 2 (v s ⟨0,z407n2,0,1⟩)) (R_of_eq true (s.B (10 ^ 200)) (Nat.pow 2 (v s ⟨0,0,1,z407n2⟩)) (L_B s z407n2)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,z407n2⟩ ⟨0,z407n2,0,1⟩ (Eq.refl true))))) (L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,z407n2,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^ 200)) (v s ⟨0,z407n2,0,1⟩) (v_B s z407n2)))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,z407n2,0,3⟩ ⟨0,z407n4,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,z407n4,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 220)) (v s ⟨0,z407n4,0,1⟩) (v_B s z407n4))))
    · rw [Int.natAbs_natCast]; exact Nat.le_trans (R_trans true m.card (block s) (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) hm (R_of_eq true (s.B (10 ^ 950)) (Nat.pow 2 (v s ⟨0,0,1,z407n1⟩)) (L_B s z407n1))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,z407n1⟩ ⟨0,z407n4,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,z407n4,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 220)) (v s ⟨0,z407n4,0,1⟩) (v_B s z407n4))))
    · simpa
    · exact h

theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h

theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1

theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)

theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm

theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)

theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩

theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2

theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl

theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl

theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        (2:ℝ) ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => (2:ℝ) ^ A.temperature p)
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]

end Starter

abbrev tape := s.B (10^230)

def recutIndex := peak - gap / 2

def volume := s.N * s.B recutIndex

variable {s}

def terminals (n : Index s) := (n.val+1) * tape s

theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact Nat.le_trans (BoundCore.R_mul s true (Capsule.volume p) (tape s) ⟨1,z407n5,0,3⟩ ⟨0,z407n6,0,1⟩ (R_trans true (Capsule.volume p) (quota s) (v s ⟨1,z407n5,0,3⟩) h.volume (BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,0,0,3⟩ ⟨1,z407n5,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (BoundCore.R_mul s true s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,z407n5,0,1⟩ (R_of_eq true s.N (v s ⟨1,0,0,1⟩) (v_N s)) (R_of_eq true (s.B (peak - gap)) (v s ⟨0,z407n5,0,1⟩) (v_B s z407n5))))) (R_of_eq true (s.B (10 ^ 230)) (v s ⟨0,z407n6,0,1⟩) (v_B s z407n6))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨1,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,3⟩ ⟨1,z407n8,0,1⟩ (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,z407n8,0,1⟩ (R_of_eq false s.N (v s ⟨1,0,0,1⟩) (v_N s)) (R_of_eq false (s.B recutIndex) (v s ⟨0,z407n8,0,1⟩) (v_B s z407n8))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact Nat.le_trans (R_add s true (3 * (fuel s + (3 * 1 + 1))) 5 ⟨0,z407n2,0,6⟩ 6 1 (BoundCore.R_mul s true 3 (fuel s + (3 * 1 + 1)) ⟨0,0,0,3⟩ ⟨0,z407n2,0,2⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_add s true (fuel s) (3 * 1 + 1) ⟨0,z407n2,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 200)) (v s ⟨0,z407n2,0,1⟩) (v_B s z407n2)) (R_trans true (3 * 1 + 1) (v s ⟨0,0,0,4⟩) (v s ⟨0,z407n2,0,1⟩) (R_add s true (3 * 1) 1 ⟨0,0,0,3⟩ 3 1 (BoundCore.R_mul s true 3 1 ⟨0,0,0,3⟩ ⟨0,0,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4⟩ ⟨0,z407n2,0,1⟩ (Eq.refl true)))))) (R_trans true 5 (v s ⟨0,0,0,5⟩) (v s ⟨0,z407n2,0,1⟩) (R_of_eq true 5 (v s ⟨0,0,0,5⟩) (v_lit s 5)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,z407n2,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z407n2,0,7⟩ ⟨0,z407n9,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 210)) (v s ⟨0,z407n9,0,1⟩) (v_B s z407n9))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact Nat.le_trans (R_add s true (s.B (10 ^ 210) + (7 * amountFuel s + 37)) 1 ⟨0,z407n4,0,9⟩ 9 1 (R_add s true (s.B (10 ^ 210)) (7 * amountFuel s + 37) ⟨0,z407n4,0,1⟩ 1 8 (R_trans true (s.B (10 ^ 210)) (v s ⟨0,z407n9,0,1⟩) (v s ⟨0,z407n4,0,1⟩) (R_of_eq true (s.B (10 ^ 210)) (v s ⟨0,z407n9,0,1⟩) (v_B s z407n9)) (Nat.le_of_lt (lt_of_dom s ⟨0,z407n9,0,1⟩ ⟨0,z407n4,0,1⟩ (Eq.refl true)))) (R_add s true (7 * amountFuel s) 37 ⟨0,z407n4,0,7⟩ 7 1 (BoundCore.R_mul s true 7 (amountFuel s) ⟨0,0,0,7⟩ ⟨0,z407n4,0,1⟩ (R_of_eq true 7 (v s ⟨0,0,0,7⟩) (v_lit s 7)) (R_of_eq true (s.B (10 ^ 220)) (v s ⟨0,z407n4,0,1⟩) (v_B s z407n4))) (R_trans true 37 (v s ⟨0,0,0,37⟩) (v s ⟨0,z407n4,0,1⟩) (R_of_eq true 37 (v s ⟨0,0,0,37⟩) (v_lit s 37)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,37⟩ ⟨0,z407n4,0,1⟩ (Eq.refl true)))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z407n4,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z407n4,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z407n4,0,10⟩ ⟨0,z407n10,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 225)) (v s ⟨0,z407n10,0,1⟩) (v_B s z407n10))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact Nat.le_trans (R_add s true (fuel s + s.B (10 ^ 225)) 1 ⟨0,z407n10,0,2⟩ 2 1 (R_add s true (fuel s) (s.B (10 ^ 225)) ⟨0,z407n10,0,1⟩ 1 1 (R_trans true (fuel s) (v s ⟨0,z407n2,0,1⟩) (v s ⟨0,z407n10,0,1⟩) (R_of_eq true (s.B (10 ^ 200)) (v s ⟨0,z407n2,0,1⟩) (v_B s z407n2)) (Nat.le_of_lt (lt_of_dom s ⟨0,z407n2,0,1⟩ ⟨0,z407n10,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 225)) (v s ⟨0,z407n10,0,1⟩) (v_B s z407n10))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z407n10,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z407n10,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z407n10,0,3⟩ ⟨0,z407n6,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 230)) (v s ⟨0,z407n6,0,1⟩) (v_B s z407n6))))

def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]

theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩

private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact Nat.le_trans (L_pow s true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (quota s) ⟨0,z407n10,0,4⟩ ⟨1,z407n5,0,3⟩ (R_trans true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (Nat.pow 2 ((v s ⟨0,z407n10,0,3⟩).add 1)) (Nat.pow 2 (v s ⟨0,z407n10,0,4⟩)) (L_add (Nat.card A.Key * (packetLimit s * Nat.card A.Packet)) 1 (v s ⟨0,z407n10,0,3⟩) (BoundCore.L_mul s true (Nat.card A.Key) (packetLimit s * Nat.card A.Packet) ⟨0,z407n10,0,1⟩ 1 2 (R_trans true (Nat.card A.Key) (Nat.pow 2 (v s ⟨0,z407n2,0,1⟩)) (Nat.pow 2 (v s ⟨0,z407n10,0,1⟩)) (R_trans true (Nat.card A.Key) (2 ^ fuel s) (Nat.pow 2 (v s ⟨0,z407n2,0,1⟩)) (card_le A.data.key_fast) (L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,z407n2,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^ 200)) (v s ⟨0,z407n2,0,1⟩) (v_B s z407n2)))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,z407n2,0,1⟩ ⟨0,z407n10,0,1⟩ (Eq.refl true))))) (BoundCore.L_mul s true (packetLimit s) (Nat.card A.Packet) ⟨0,z407n10,0,1⟩ 1 1 (R_trans true (packetLimit s) (Nat.pow 2 (v s ⟨0,0,1,z407n3⟩)) (Nat.pow 2 (v s ⟨0,z407n10,0,1⟩)) (R_of_eq true (s.B (10 ^ 960)) (Nat.pow 2 (v s ⟨0,0,1,z407n3⟩)) (L_B s z407n3)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,z407n3⟩ ⟨0,z407n10,0,1⟩ (Eq.refl true))))) (R_trans true (Nat.card A.Packet) (2 ^ s.B (10 ^ 225)) (Nat.pow 2 (v s ⟨0,z407n10,0,1⟩)) (card_le (packet_fast A)) (L_pow s true 2 (s.B (10 ^ 225)) ⟨0,0,0,1⟩ ⟨0,z407n10,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^ 225)) (v s ⟨0,z407n10,0,1⟩) (v_B s z407n10)))))) (R_trans true 1 (Nat.pow 2 (v s ⟨0,0,0,0⟩)) (Nat.pow 2 (v s ⟨0,z407n10,0,3⟩)) (L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,z407n10,0,3⟩ (Eq.refl true)))))) (R_two true ((v s ⟨0,z407n10,0,3⟩).add 1) (v s ⟨0,z407n10,0,4⟩) (R_add s true (v s ⟨0,z407n10,0,3⟩) 1 ⟨0,z407n10,0,3⟩ 3 1 (Nat.le_refl (v s ⟨0,z407n10,0,3⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z407n10,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z407n10,0,1⟩ (Eq.refl true))))))) (BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,0,0,3⟩ ⟨1,z407n5,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (BoundCore.R_mul s true s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,z407n5,0,1⟩ (R_of_eq true s.N (v s ⟨1,0,0,1⟩) (v_N s)) (R_of_eq true (s.B (peak - gap)) (v s ⟨0,z407n5,0,1⟩) (v_B s z407n5))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨1,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,12⟩ ⟨1,z407n8,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (volume s) ⟨0,0,0,1⟩ ⟨1,z407n8,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,z407n8,0,1⟩ (R_of_eq false s.N (v s ⟨1,0,0,1⟩) (v_N s)) (R_of_eq false (s.B recutIndex) (v s ⟨0,z407n8,0,1⟩) (v_B s z407n8)))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end
