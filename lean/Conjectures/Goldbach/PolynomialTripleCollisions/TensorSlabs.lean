import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCore
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorGrammar
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorScript
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.NormNum

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean
section TensorSourceDiagonalPhaseBProfile
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseBProfile0 : ℕ := (10^200)
private def gradePhaseBProfile1 : ℕ := (10^210)
private def gradePhaseBProfile2 : ℕ := (10^220)
private def gradePhaseBProfile3 : ℕ := (10^225)
private def gradePhaseBProfile4 : ℕ := (10^230)
private def gradePhaseBProfile5 : ℕ := (((10^95)^10))
private def gradePhaseBProfile6 : ℕ := (((10^95)^10) + (10^200))
private def gradePhaseBProfile7 : ℕ := (((10^96)^10))
private def gradePhaseBProfile8 : ℕ := ((10^100 - 1)*((10^90)^10))
private def gradePhaseBProfile9 : ℕ := ((10^100 - 1)*((10^90)^10) + (10^225))
private def gradePhaseBProfile10 : ℕ := ((10^100 - 1)*((10^90)^10) + (10^230))
private def gradePhaseBProfile11 : ℕ := ((10^101 - 5)*((10^89)^10 * 10^9))
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical

theorem tensorJobsTotalApply {R A : Type*} [AddCommMonoid A] (f : R → A) (m : Multiset R) :
    Jobs.total f m = (m.map f).sum := rfl

theorem tensorJobsFiberApply {R K : Type*} (tag : R → K) (m : Multiset R) (key : K) :
    Jobs.fiber tag m key = m.filter (tag · = key) := rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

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

abbrev block := s.B (((10^95)^10))

abbrev packetLimit := s.B (((10^96)^10))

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
      simp [publicSum, tensorJobsTotalApply]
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

theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBProfile6,0,2⟩) _
        (R_add s true _ _ ⟨0,gradePhaseBProfile6,0,1⟩ 1 1
          (R_trans true _ _ _ (A.data.load_charges m)
            (R_mul s true _ _ ⟨0,gradePhaseBProfile5,0,1⟩ ⟨0,gradePhaseBProfile0,0,1⟩
              (R_trans true _ _ _ (hm) (R_of_eq true _ _ (v_B s gradePhaseBProfile5))) (R_of_eq true _ _ (v_B s gradePhaseBProfile0))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBProfile6,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBProfile6,0,2⟩) (BoundCore.v s ⟨0,gradePhaseBProfile7,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradePhaseBProfile6,0,2⟩ ⟨0,gradePhaseBProfile7,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBProfile7))))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBProfile0,0,2⟩)) _
          (R_trans true _ _ _ (A.data.exponent_bound m)
            (L_mul s true _ _ ⟨0,gradePhaseBProfile0,0,1⟩ 1 1
              (R_trans true _ _ _
                (R_trans true _ _ _ (hm) (R_of_eq true _ _ (L_B s gradePhaseBProfile5)))
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,0,1,gradePhaseBProfile5⟩ ⟨0,gradePhaseBProfile0,0,1⟩ rfl))))
              (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBProfile0)))))
          (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBProfile0,0,2⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBProfile2,0,1⟩)) _
            (Nat.le_of_lt
              (two_lt
                (lt_of_dom s ⟨0,gradePhaseBProfile0,0,2⟩ ⟨0,gradePhaseBProfile2,0,1⟩ rfl)))
            (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile2,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBProfile2)))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBProfile0,0,3⟩)) _
          (R_trans true _ _ _ (A.data.charges_bound m a)
            (L_mul s true _ _ ⟨0,gradePhaseBProfile0,0,1⟩ 1 2
              (R_trans true _ _ _
                (R_trans true _ _ _ (hm) (R_of_eq true _ _ (L_B s gradePhaseBProfile5)))
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,0,1,gradePhaseBProfile5⟩ ⟨0,gradePhaseBProfile0,0,1⟩ rfl))))
              (L_mul s true _ _ ⟨0,gradePhaseBProfile0,0,1⟩ 1 1
                (R_trans true _ _ _ (R_of_eq true _ _ (L_B s gradePhaseBProfile0))
                  (Nat.le_of_lt
                    (two_lt
                      (lt_of_dom s ⟨0,0,1,gradePhaseBProfile0⟩ ⟨0,gradePhaseBProfile0,0,1⟩ rfl))))
                (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBProfile0))))))
          (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBProfile0,0,3⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBProfile2,0,1⟩)) _
            (Nat.le_of_lt
              (two_lt
                (lt_of_dom s ⟨0,gradePhaseBProfile0,0,3⟩ ⟨0,gradePhaseBProfile2,0,1⟩ rfl)))
            (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile2,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBProfile2)))))
    · rw [Int.natAbs_natCast]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradePhaseBProfile5⟩)) _
              (R_trans true _ _ _ (hm) (R_of_eq true _ _ (L_B s gradePhaseBProfile5)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradePhaseBProfile5⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBProfile2,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,0,1,gradePhaseBProfile5⟩ ⟨0,gradePhaseBProfile2,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile2,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBProfile2)))))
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

theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseBProfile10,0,3⟩) _
      (R_mul s true _ _ ⟨1,gradePhaseBProfile8,0,3⟩ ⟨0,gradePhaseBProfile4,0,1⟩
        (R_trans true _ _ _ (h.volume)
          (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨1,gradePhaseBProfile8,0,1⟩ (R_of_eq true _ _ (v_lit s 3))
            (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBProfile8,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseBProfile8))))) (R_of_eq true _ _ (v_B s gradePhaseBProfile4)))
      (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseBProfile10,0,3⟩) (BoundCore.v s ⟨1,gradePhaseBProfile11,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨1,gradePhaseBProfile10,0,3⟩ ⟨1,gradePhaseBProfile11,0,1⟩ rfl))
        (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBProfile11,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseBProfile11)))))

theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBProfile0,0,7⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBProfile0,0,6⟩ 6 1
                (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseBProfile0,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
                  (R_add s true _ _ ⟨0,gradePhaseBProfile0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBProfile0))
                    (R_trans true _ _ _
                      (R_add s true _ _ ⟨0,0,0,3⟩ 3 1
                        (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,0,0,1⟩ (R_of_eq true _ _ (v_lit s 3)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 1)))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4⟩ ⟨0,gradePhaseBProfile0,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradePhaseBProfile0,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBProfile0,0,7⟩) (BoundCore.v s ⟨0,gradePhaseBProfile1,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBProfile0,0,7⟩ ⟨0,gradePhaseBProfile1,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBProfile1)))))

theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBProfile2,0,10⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBProfile2,0,9⟩ 9 1
                (R_add s true _ _ ⟨0,gradePhaseBProfile2,0,1⟩ 1 8
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBProfile1))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradePhaseBProfile1,0,1⟩ ⟨0,gradePhaseBProfile2,0,1⟩ rfl)))
                  (R_add s true _ _ ⟨0,gradePhaseBProfile2,0,7⟩ 7 1
                    (R_mul s true _ _ ⟨0,0,0,7⟩ ⟨0,gradePhaseBProfile2,0,1⟩ (R_of_eq true _ _ (v_lit s 7)) (R_of_eq true _ _ (v_B s gradePhaseBProfile2)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 37))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,37⟩ ⟨0,gradePhaseBProfile2,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile2,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBProfile2,0,10⟩) (BoundCore.v s ⟨0,gradePhaseBProfile3,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBProfile2,0,10⟩ ⟨0,gradePhaseBProfile3,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBProfile3)))))

theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBProfile3,0,3⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBProfile3,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,gradePhaseBProfile3,0,1⟩ 1 1
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBProfile0))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradePhaseBProfile0,0,1⟩ ⟨0,gradePhaseBProfile3,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBProfile3)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile3,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBProfile3,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBProfile4,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBProfile3,0,3⟩ ⟨0,gradePhaseBProfile4,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBProfile4)))))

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

theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨1,gradePhaseBProfile9,0,12⟩)) _
      (L_pow s true _ _ ⟨0,gradePhaseBProfile3,0,4⟩ ⟨1,gradePhaseBProfile8,0,3⟩
        (R_trans true _ _ _
          (L_add _ _ (BoundCore.v s ⟨0,gradePhaseBProfile3,0,3⟩)
            (L_mul s true _ _ ⟨0,gradePhaseBProfile3,0,1⟩ 1 2
              (R_trans true _ _ _
                (R_trans true _ _ _ (card_le A.data.key_fast)
                  (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBProfile0))))
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,gradePhaseBProfile0,0,1⟩ ⟨0,gradePhaseBProfile3,0,1⟩ rfl))))
              (L_mul s true _ _ ⟨0,gradePhaseBProfile3,0,1⟩ 1 1
                (R_trans true _ _ _ (R_of_eq true _ _ (L_B s gradePhaseBProfile7))
                  (Nat.le_of_lt
                    (two_lt
                      (lt_of_dom s ⟨0,0,1,gradePhaseBProfile7⟩ ⟨0,gradePhaseBProfile3,0,1⟩ rfl))))
                (R_trans true _ _ _ (card_le A.packet_fast)
                  (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile3,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBProfile3))))))
            (R_trans true _ _ _ (L_lit_hi s 1 0 rfl)
              (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,gradePhaseBProfile3,0,3⟩ rfl)))))
          (R_two true ((BoundCore.v s ⟨0,gradePhaseBProfile3,0,3⟩) + 1) (BoundCore.v s ⟨0,gradePhaseBProfile3,0,4⟩)
            (R_add s true (BoundCore.v s ⟨0,gradePhaseBProfile3,0,3⟩) 1 ⟨0,gradePhaseBProfile3,0,3⟩ 3 1 (@Nat.le_refl (BoundCore.v s ⟨0,gradePhaseBProfile3,0,3⟩))
              (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBProfile3,0,1⟩ rfl))))))
        (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨1,gradePhaseBProfile8,0,1⟩ (R_of_eq true _ _ (v_lit s 3))
          (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBProfile8,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseBProfile8)))))
      (@Nat.le_trans (2^(BoundCore.v s ⟨1,gradePhaseBProfile9,0,12⟩)) (2^(BoundCore.v s ⟨1,gradePhaseBProfile11,0,1⟩)) _
        (Nat.le_of_lt
          (two_lt
            (lt_of_dom s ⟨1,gradePhaseBProfile9,0,12⟩ ⟨1,gradePhaseBProfile11,0,1⟩ rfl)))
        (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨1,gradePhaseBProfile11,0,1⟩ (L_lit_lo s 2 1 rfl)
          (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBProfile11,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseBProfile11))))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end TensorSourceDiagonalPhaseBProfile

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean
section TensorSourceDiagonalPhaseBSlabs
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseBSlabs0 : ℕ := (10^200)
private def gradePhaseBSlabs1 : ℕ := (2*10^200)
private def gradePhaseBSlabs2 : ℕ := (10^210)
private def gradePhaseBSlabs3 : ℕ := (10^220)
private def gradePhaseBSlabs4 : ℕ := (10^225)
private def gradePhaseBSlabs5 : ℕ := (10^230)
private def gradePhaseBSlabs6 : ℕ := (10^250)
private def gradePhaseBSlabs7 : ℕ := (((10^26)^10))
private def gradePhaseBSlabs8 : ℕ := (((10^95)^10))
private def gradePhaseBSlabs9 : ℕ := (((10^95)^10) + (10^200))
private def gradePhaseBSlabs10 : ℕ := (((10^95)^10) + (2*10^200))
private def gradePhaseBSlabs11 : ℕ := (((10^95)^10) + (((10^26)^10)))
private def gradePhaseBSlabs12 : ℕ := (2*((10^95)^10) + (10^200))
private def gradePhaseBSlabs13 : ℕ := (((10^96)^10))
private def gradePhaseBSlabs14 : ℕ := (((10^96)^10) + (10^210))
private def gradePhaseBSlabs15 : ℕ := (((10^96)^10) + (10^220))
private def gradePhaseBSlabs16 : ℕ := (((10^96)^10) + (10^225))
private def gradePhaseBSlabs17 : ℕ := (((10^96)^10) + (10^230))
private def gradePhaseBSlabs18 : ℕ := (2*((10^96)^10) + (10^210))
private def gradePhaseBSlabs19 : ℕ := (((10^98)^10))
private def gradePhaseBSlabs20 : ℕ := (2*((10^98)^10))
private def gradePhaseBSlabs21 : ℕ := (((10^99)^10))
private def gradePhaseBSlabs22 : ℕ := (((10^99)^10) + (10^210))
private def gradePhaseBSlabs23 : ℕ := (2*((10^99)^10) + (10^210))
private def gradePhaseBSlabs24 : ℕ := (3*((10^99)^10) + (10^210))
private def gradePhaseBSlabs25 : ℕ := (4*((10^99)^10) + (10^210))
private def gradePhaseBSlabs26 : ℕ := (5*((10^99)^10) + (10^210))
private def gradePhaseBSlabs27 : ℕ := ((10^101 - 5)*((10^89)^10 * 10^9))
private def gradePhaseBSlabs28 : ℕ := ((10^101 - 5)*((10^89)^10 * 10^9) + 1)
private def gradePhaseBSlabs29 : ℕ := (((10^100)^10))
private def gradePhaseBSlabs30 : ℕ := (((10^110)^10))
private def gradePhaseBSlabs31 : ℕ := (4*((10^110)^10))
private def gradePhaseBSlabs32 : ℕ := (((10^140)^10))

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

variable {s : Scale}

namespace Starter

variable (A : Starter s)

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt

private theorem codec_fast : (A.codec n).Fast (width s) (s.B (((10^110)^10))) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs16,0,6⟩) _
      (R_add s true _ _ ⟨0,gradePhaseBSlabs16,0,5⟩ 5 1
        (R_add s true _ _ ⟨0,gradePhaseBSlabs16,0,4⟩ 4 1
          (R_add s true _ _ ⟨0,gradePhaseBSlabs16,0,3⟩ 3 1
            (R_add s true _ _ ⟨0,gradePhaseBSlabs16,0,1⟩ 1 2
              (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs0,0,1⟩ ⟨0,gradePhaseBSlabs16,0,1⟩ rfl)))
              (R_mul s true _ _ ⟨0,gradePhaseBSlabs13,0,1⟩ ⟨0,gradePhaseBSlabs4,0,2⟩
                (R_trans true _ _ _ (slots_card n) (R_of_eq true _ _ (v_B s gradePhaseBSlabs13)))
                (R_add s true _ _ ⟨0,gradePhaseBSlabs4,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs4))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs4,0,1⟩ rfl))))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs16,0,1⟩ rfl))))
          (R_trans true _ _ _
            (R_mul s true _ _ ⟨0,gradePhaseBSlabs8,0,1⟩ ⟨0,gradePhaseBSlabs0,0,5⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs8))
              (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,4⟩ 4 1
                (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,3⟩ 3 1
                  (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ (R_of_eq true _ _ (v_lit s 3)) (R_of_eq true _ _ (v_B s gradePhaseBSlabs0)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))))
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradePhaseBSlabs9,0,5⟩ ⟨0,gradePhaseBSlabs16,0,1⟩ rfl))))
        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs16,0,1⟩ rfl))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs16,0,6⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs30,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBSlabs16,0,6⟩ ⟨0,gradePhaseBSlabs30,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs30))))

private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst

private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i

private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i

private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2

private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B (((10^98)^10)))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs18,0,11⟩) _
        (R_add s true _ _ ⟨0,gradePhaseBSlabs18,0,10⟩ 10 1
          (R_add s true _ _ ⟨0,gradePhaseBSlabs18,0,1⟩ 1 9
            (R_trans true _ _ _
              (R_mul s true _ _ ⟨0,gradePhaseBSlabs13,0,1⟩ ⟨0,gradePhaseBSlabs3,0,6⟩
                (R_trans true _ _ _ (slots_card n) (R_of_eq true _ _ (v_B s gradePhaseBSlabs13)))
                (R_add s true _ _ ⟨0,gradePhaseBSlabs3,0,5⟩ 5 1
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs3,0,4⟩ 4 1
                    (R_mul s true _ _ ⟨0,gradePhaseBSlabs3,0,2⟩ ⟨0,0,0,2⟩
                      (R_add s true _ _ ⟨0,gradePhaseBSlabs3,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs3))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs3,0,1⟩ rfl))))
                      (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs3,0,1⟩ rfl))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs3,0,1⟩ rfl)))))
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradePhaseBSlabs15,0,6⟩ ⟨0,gradePhaseBSlabs18,0,1⟩ rfl)))
            (R_mul s true _ _ ⟨0,gradePhaseBSlabs13,0,1⟩ ⟨0,gradePhaseBSlabs14,0,9⟩
              (R_trans true _ _ _ (slots_card n) (R_of_eq true _ _ (v_B s gradePhaseBSlabs13)))
              (R_add s true _ _ ⟨0,gradePhaseBSlabs14,0,8⟩ 8 1
                (R_mul s true _ _ ⟨0,gradePhaseBSlabs13,0,1⟩ ⟨0,gradePhaseBSlabs2,0,8⟩
                  (R_trans true _ _ _ (slots_card n) (R_of_eq true _ _ (v_B s gradePhaseBSlabs13)))
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs2,0,7⟩ 7 1
                    (R_add s true _ _ ⟨0,gradePhaseBSlabs2,0,6⟩ 6 1
                      (R_add s true _ _ ⟨0,gradePhaseBSlabs2,0,0⟩ 0 6
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs2,0,0⟩))
                        (R_mul s true _ _ ⟨0,gradePhaseBSlabs2,0,2⟩ ⟨0,0,0,3⟩
                          (R_add s true _ _ ⟨0,gradePhaseBSlabs2,0,1⟩ 1 1
                            (R_trans true _ _ _ (A.public_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBSlabs2)))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs2,0,1⟩ rfl))))
                          (R_add s true _ _ ⟨0,0,0,0⟩ 0 3
                            (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 3)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs2,0,1⟩ rfl))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs2,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs14,0,1⟩ rfl))))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs18,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs18,0,11⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs19,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradePhaseBSlabs18,0,11⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs19))))
  · simp only [z, Subtype.ext_iff]; rfl

private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B (((10^98)^10))) (fun g => A.Ordered g.2) := by
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  rw [Nat.card_fin, Codec.len_option]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs12,0,13⟩) _
      (R_mul s true _ _ ⟨0,gradePhaseBSlabs8,0,1⟩ ⟨0,gradePhaseBSlabs9,0,13⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs8))
        (R_add s true _ _ ⟨0,gradePhaseBSlabs9,0,12⟩ 12 1
          (R_mul s true _ _ ⟨0,gradePhaseBSlabs8,0,1⟩ ⟨0,gradePhaseBSlabs0,0,12⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs8))
            (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,11⟩ 11 1
              (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,10⟩ 10 1
                (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,0⟩ 0 10
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs0,0,0⟩))
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,9⟩ 9 1
                    (R_mul s true _ _ ⟨0,gradePhaseBSlabs0,0,3⟩ ⟨0,0,0,3⟩
                      (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ 2 1
                        (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))
                          (R_trans true _ _ _ (A.data.row_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl))))
                      (R_add s true _ _ ⟨0,0,0,0⟩ 0 3
                        (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 3))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs9,0,1⟩ rfl)))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs12,0,13⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs19,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBSlabs12,0,13⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs19))))

private theorem test_pure :
    Test (width s) (A.codec n).src (s.B (((10^98)^10))) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs10,0,8⟩) _
        (R_mul s true _ _ ⟨0,gradePhaseBSlabs8,0,1⟩ ⟨0,gradePhaseBSlabs1,0,8⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs8))
          (R_add s true _ _ ⟨0,gradePhaseBSlabs1,0,7⟩ 7 1
            (R_add s true _ _ ⟨0,gradePhaseBSlabs1,0,6⟩ 6 1
              (R_add s true _ _ ⟨0,gradePhaseBSlabs1,0,0⟩ 0 6
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs1,0,0⟩))
                (R_mul s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ ⟨0,gradePhaseBSlabs0,0,3⟩
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))
                    (R_trans true _ _ _ (A.data.key_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))))
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ 2 1
                    (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ 2 0
                      (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,0⟩ 0 2
                        (R_mul s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ ⟨0,0,0,0⟩
                          (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))
                            (R_trans true _ _ _ (A.data.row_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBSlabs0)))) (R_of_eq true _ _ (v_lit s 0)))
                        (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs0,0,0⟩)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl))))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs1,0,1⟩ rfl))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs1,0,1⟩ rfl)))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs10,0,8⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs19,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradePhaseBSlabs10,0,8⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs19))))
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)

private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (((10^26)^10))) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs1,0,4⟩) _
              (R_mul s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ ⟨0,gradePhaseBSlabs0,0,2⟩
                (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs1,0,4⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs6,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs1,0,4⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs6)))))
      · exact A.data.exp_easy.mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs0,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs6,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs0,0,1⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs6)))))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBSlabs0,0,1⟩)) _
              (R_trans true _ _ _ (A.data.exp_small r)
                (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBSlabs0,0,1⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBSlabs6,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,gradePhaseBSlabs0,0,1⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBSlabs6)))))
      · rw [extra]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradePhaseBSlabs0,0,1⟩)) _
              (R_trans true _ _ _ (A.data.exp_small r)
                (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradePhaseBSlabs0,0,1⟩)) (2^(BoundCore.v s ⟨0,gradePhaseBSlabs6,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,gradePhaseBSlabs0,0,1⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseBSlabs6)))))
    · rw [Fintype.card_option, Fintype.card_bool]
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,0,3⟩) _
          (R_add s true _ _ ⟨0,0,0,2⟩ 2 1 (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_lit s 1)))
          (@Nat.le_trans (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs6,0,1⟩) _
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs6))))
  exact (A.data.charge_emits.sumElim hextra).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs6,0,2⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBSlabs6,0,1⟩ 1 1
                (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradePhaseBSlabs0,0,1⟩ ⟨0,gradePhaseBSlabs6,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBSlabs6)))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs6,0,2⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs7,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs6,0,2⟩ ⟨0,gradePhaseBSlabs7,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs7)))))

private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (((10^98)^10)))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs11,0,2⟩) _
      (R_mul s true _ _ ⟨0,gradePhaseBSlabs8,0,1⟩ ⟨0,gradePhaseBSlabs7,0,2⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs8))
        (R_add s true _ _ ⟨0,gradePhaseBSlabs7,0,0⟩ 0 2
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs7,0,0⟩))
          (R_add s true _ _ ⟨0,gradePhaseBSlabs7,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs7))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs7,0,1⟩ rfl))))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs11,0,2⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs19,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBSlabs11,0,2⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs19))))

theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)

private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (((10^98)^10)))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs15,0,1⟩) _
      (R_mul s true _ _ ⟨0,gradePhaseBSlabs13,0,1⟩ ⟨0,gradePhaseBSlabs3,0,1⟩
        (R_trans true _ _ _ (slots_card n) (R_of_eq true _ _ (v_B s gradePhaseBSlabs13))) (R_of_eq true _ _ (v_B s gradePhaseBSlabs3)))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs15,0,1⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs19,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBSlabs15,0,1⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs19))))

private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (((10^100)^10)))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (((10^99)^10))) (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs20,0,5⟩) _
              (R_add s true _ _ ⟨0,gradePhaseBSlabs20,0,1⟩ 1 4
                (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs19))
                  (Nat.le_of_lt
                    (lt_of_dom s ⟨0,gradePhaseBSlabs19,0,1⟩ ⟨0,gradePhaseBSlabs20,0,1⟩ rfl)))
                (R_mul s true _ _ ⟨0,gradePhaseBSlabs19,0,2⟩ ⟨0,gradePhaseBSlabs19,0,2⟩
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs19,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs19))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl))))
                  (R_add s true _ _ ⟨0,gradePhaseBSlabs19,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs19))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs19,0,1⟩ rfl))))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs20,0,5⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs21,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs20,0,5⟩ ⟨0,gradePhaseBSlabs21,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs21)))))
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs26,0,55⟩) _
      (R_add s true _ _ ⟨0,gradePhaseBSlabs26,0,54⟩ 54 1
        (R_add s true _ _ ⟨0,gradePhaseBSlabs26,0,1⟩ 1 53
          (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs19))
            (Nat.le_of_lt
              (lt_of_dom s ⟨0,gradePhaseBSlabs19,0,1⟩ ⟨0,gradePhaseBSlabs26,0,1⟩ rfl)))
          (R_add s true _ _ ⟨0,gradePhaseBSlabs26,0,52⟩ 52 1
            (R_add s true _ _ ⟨0,gradePhaseBSlabs26,0,1⟩ 1 51
              (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs19))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs19,0,1⟩ ⟨0,gradePhaseBSlabs26,0,1⟩ rfl)))
              (R_add s true _ _ ⟨0,gradePhaseBSlabs26,0,50⟩ 50 1
                (R_add s true _ _ ⟨0,gradePhaseBSlabs26,0,1⟩ 1 49
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs19))
                    (Nat.le_of_lt
                      (lt_of_dom s ⟨0,gradePhaseBSlabs19,0,1⟩ ⟨0,gradePhaseBSlabs26,0,1⟩ rfl)))
                  (R_mul s true _ _ ⟨0,gradePhaseBSlabs21,0,1⟩ ⟨0,gradePhaseBSlabs25,0,49⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs21))
                    (R_add s true _ _ ⟨0,gradePhaseBSlabs25,0,48⟩ 48 1
                      (R_mul s true _ _ ⟨0,gradePhaseBSlabs21,0,3⟩ ⟨0,gradePhaseBSlabs24,0,16⟩
                        (R_add s true _ _ ⟨0,gradePhaseBSlabs21,0,2⟩ 2 1
                          (R_add s true _ _ ⟨0,gradePhaseBSlabs21,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs21)) (R_of_eq true _ _ (v_B s gradePhaseBSlabs21)))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs21,0,1⟩ rfl))))
                        (R_add s true _ _ ⟨0,gradePhaseBSlabs24,0,15⟩ 15 1
                          (R_mul s true _ _ ⟨0,gradePhaseBSlabs21,0,1⟩ ⟨0,gradePhaseBSlabs23,0,15⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs21))
                            (R_mul s true _ _ ⟨0,gradePhaseBSlabs21,0,3⟩ ⟨0,gradePhaseBSlabs22,0,5⟩
                              (R_add s true _ _ ⟨0,gradePhaseBSlabs21,0,2⟩ 2 1
                                (R_add s true _ _ ⟨0,gradePhaseBSlabs21,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs21)) (R_of_eq true _ _ (v_B s gradePhaseBSlabs21)))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs21,0,1⟩ rfl))))
                              (R_add s true _ _ ⟨0,gradePhaseBSlabs22,0,4⟩ 4 1
                                (R_add s true _ _ ⟨0,gradePhaseBSlabs22,0,3⟩ 3 1
                                  (R_mul s true _ _ ⟨0,gradePhaseBSlabs2,0,1⟩ ⟨0,gradePhaseBSlabs21,0,3⟩
                                    (R_trans true _ _ _ (A.public_fast.len_le) (R_of_eq true _ _ (v_B s gradePhaseBSlabs2)))
                                    (R_add s true _ _ ⟨0,gradePhaseBSlabs21,0,2⟩ 2 1
                                      (R_add s true _ _ ⟨0,gradePhaseBSlabs21,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs21)) (R_of_eq true _ _ (v_B s gradePhaseBSlabs21)))
                                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs21,0,1⟩ rfl)))))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseBSlabs21))
                                    (Nat.le_of_lt
                                      (lt_of_dom s ⟨0,gradePhaseBSlabs21,0,1⟩ ⟨0,gradePhaseBSlabs22,0,1⟩ rfl))))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseBSlabs22,0,1⟩ rfl))))))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs24,0,1⟩ rfl)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs25,0,1⟩ rfl))))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs26,0,1⟩ rfl)))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs26,0,1⟩ rfl)))))
        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs26,0,1⟩ rfl))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs26,0,55⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs29,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBSlabs26,0,55⟩ ⟨0,gradePhaseBSlabs29,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs29))))

private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B (((10^110)^10))) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs29,0,3⟩) _
        (R_add s true _ _ ⟨0,gradePhaseBSlabs29,0,2⟩ 2 1
          (R_add s true _ _ ⟨0,gradePhaseBSlabs29,0,2⟩ 2 0
            (R_add s true _ _ ⟨0,gradePhaseBSlabs29,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs29))
              (R_trans true _ _ _
                (R_mul s true _ _ ⟨0,gradePhaseBSlabs8,0,1⟩ ⟨0,gradePhaseBSlabs0,0,6⟩ (R_of_eq true _ _ (v_B s gradePhaseBSlabs8))
                  (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,gradePhaseBSlabs0,0,3⟩ (R_of_eq true _ _ (v_lit s 2))
                    (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,2⟩ 2 1
                      (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,0⟩ 0 2
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs0,0,0⟩))
                        (R_add s true _ _ ⟨0,gradePhaseBSlabs0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseBSlabs0))
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 6))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,6⟩ ⟨0,gradePhaseBSlabs0,0,1⟩ rfl))))))
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseBSlabs9,0,6⟩ ⟨0,gradePhaseBSlabs29,0,1⟩ rfl))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseBSlabs29,0,0⟩)))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs29,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs29,0,3⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs30,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradePhaseBSlabs29,0,3⟩ ⟨0,gradePhaseBSlabs30,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs30))))

private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp

theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => ite_eq_right i.property), add_zero]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.property

private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)

theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (((10^140)^10))) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000,0,2⟩) _
              (R_add s true _ _ ⟨0,1000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 10)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,10⟩ ⟨0,1000,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,1000,0,2⟩) (BoundCore.v s ⟨0,10000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,1000,0,2⟩ ⟨0,10000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 10000))))),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseBSlabs31,0,81⟩) _
      (R_pow s true _ 4 ⟨0,gradePhaseBSlabs30,0,3⟩
        (R_add s true _ _ ⟨0,gradePhaseBSlabs30,0,2⟩ 2 1
          (R_add s true _ _ ⟨0,gradePhaseBSlabs30,0,1⟩ 1 1
            (R_trans true _ _ _
              (R_mul s true _ _ ⟨0,gradePhaseBSlabs13,0,2⟩ ⟨0,gradePhaseBSlabs5,0,1⟩
                (R_add s true _ _ ⟨0,gradePhaseBSlabs13,0,1⟩ 1 1
                  (R_trans true _ _ _ (Nat.le_of_lt (n.isLt)) (R_of_eq true _ _ (v_B s gradePhaseBSlabs13)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseBSlabs13,0,1⟩ rfl)))) (R_of_eq true _ _ (v_B s gradePhaseBSlabs5)))
              (Nat.le_of_lt
                (lt_of_dom s ⟨0,gradePhaseBSlabs17,0,2⟩ ⟨0,gradePhaseBSlabs30,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseBSlabs30)))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 6))
            (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,6⟩ ⟨0,gradePhaseBSlabs30,0,1⟩ rfl)))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseBSlabs31,0,81⟩) (BoundCore.v s ⟨0,gradePhaseBSlabs32,0,1⟩) _
        (Nat.le_of_lt
          (lt_of_dom s ⟨0,gradePhaseBSlabs31,0,81⟩ ⟨0,gradePhaseBSlabs32,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs32))))

end Starter

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (((10^140)^10)) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩

variable {A : Starter s} (E : Stage A)

abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate

def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      ((2:ℝ) ^ A.temperature p * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)

theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseBSlabs27,0,2⟩) _
            (R_add s true _ _ ⟨1,gradePhaseBSlabs27,0,1⟩ 1 1
              (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBSlabs27,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseBSlabs27)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨1,gradePhaseBSlabs27,0,1⟩ rfl))))
            (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseBSlabs27,0,2⟩) (BoundCore.v s ⟨1,gradePhaseBSlabs28,0,1⟩) _
              (Nat.le_of_lt
                (lt_of_dom s ⟨1,gradePhaseBSlabs27,0,2⟩ ⟨1,gradePhaseBSlabs28,0,1⟩ rfl))
              (R_mul s false _ _ ⟨1,gradePhaseBSlabs27,0,1⟩ ⟨0,1,0,1⟩
                (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseBSlabs27,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseBSlabs27))) (R_of_eq false _ _ (v_B s 1))))))

abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv

theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end TensorSourceDiagonalPhaseBSlabs

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBRows.lean
section TensorSourceDiagonalPhaseBRows
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

variable {s : Scale}

def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]

def Anchor (t : E.Tile) := E.position t = some (first s)

abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl

theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this

private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl

theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)

variable {n : Index s}

private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _

theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => ite_eq_right fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)

theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def vote (z a : Bool) : ℤ := if z = a then 1 else 0

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    simp only [tensorJobsTotalApply,
      Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl

theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp

theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal

theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, tensorJobsTotalApply, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]

theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩

theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end TensorSourceDiagonalPhaseBRows
