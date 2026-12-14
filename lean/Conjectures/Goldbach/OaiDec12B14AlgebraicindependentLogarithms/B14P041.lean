import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P026
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P040
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Scale
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P024
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P027
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P036
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14. Expanded bound proofs into ordinary terms.

private def boundNat0 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat1 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat2 : ℕ := 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat3 : ℕ := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat4 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat5 : ℕ := 10000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat6 : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat7 : ℕ := 1000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat8 : ℕ := 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat9 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

-- Tensor.Diagonal.Jobs
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical
open scoped BigOperators

namespace Jobs

variable {Key Row Job : Type*}

section grouping

def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

variable (tag : Row → Key)

theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter

theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this

theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›

theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]

theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]

theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]

end grouping

def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)

abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val

def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)

variable {State : Job → Type*}

structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)

namespace Faithful

variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h

theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j

theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk

theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j

  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)

theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]

theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]

theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by

    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩

theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by

    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl

theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]

  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))

end Faithful

end Jobs

namespace Recut

structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet

namespace Capsule

variable {Key Packet : Type*} {b : ℕ}

abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)

abbrev length (C : Capsule Key Packet b) := C.index.val+1

abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length

instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}

theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]

theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]

theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl

theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))

  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h

end Capsule

variable {I α : Type*} [Fintype I]

def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]

theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))

theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp

theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => exact map_zero (Jobs.total f)
  | some a =>
    change (({a} : Multiset α).map f).sum = f a
    simp

theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v

theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))

variable [LinearOrder I] [LinearOrder (Option α)]

theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, ite_eq_right (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, ite_eq_left (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩

theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)

omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]

theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.HostSimulate
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable {s : Scale}

structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (((10^100)^6 * 10^10))) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact (Nat.le_trans (R_add s true (S.data.coord.len * arity s) (arity s) ⟨0,boundNat2,0,1⟩ 1 1 (BoundCore.R_mul s true S.data.coord.len (arity s) ⟨0,boundNat0,0,1⟩ ⟨0,boundNat0,0,1⟩ (R_trans true S.data.coord.len (arity s) (v s ⟨0,boundNat0,0,1⟩) S.data.coord_fast.len_le (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0))) (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0))) (R_trans true (arity s) (v s ⟨0,boundNat0,0,1⟩) (v s ⟨0,boundNat2,0,1⟩) (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat2,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat2,0,2⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))
    · exact ((r.dst_easy j).patch _).mono (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))
  · exact (r.amount_easy j).mono (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))))⟩

def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def base (s : Scale) : s.pid := fun _ => false

def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by exact (Nat.le_trans (BoundCore.L_mul s true s.N (s.B boundNat3) ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_trans true (s.B boundNat3) (Nat.pow 2 (v s ⟨0,0,1,boundNat3⟩)) (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (R_of_eq true (s.B boundNat3) (Nat.pow 2 (v s ⟨0,0,1,boundNat3⟩)) (L_B s boundNat3)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,1,boundNat3⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,boundNat1,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))))⟩

def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact (Nat.le_trans (R_trans true (s.D + 1) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D 1 (v s ⟨0,1000000,0,2⟩) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (R_trans true 1 (Nat.pow 2 (v s ⟨0,0,0,0⟩)) (Nat.pow 2 (v s ⟨0,1000000,0,2⟩)) (L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,1000000,0,2⟩ (Eq.refl true)))))) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,boundNat1,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (((10^100)^6 * 10^20))) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (BoundCore.v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (BoundCore.v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4))))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (span s + 2) (arity s + 3) ⟨0,boundNat1,0,2⟩ ⟨0,boundNat0,0,2⟩ (R_add s true (span s) 2 ⟨0,boundNat1,0,1⟩ 1 1 (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (BoundCore.v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)) (R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,boundNat1,0,1⟩) (R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))))) (R_add s true (arity s) 3 ⟨0,boundNat0,0,1⟩ 1 1 (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (BoundCore.v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat5,0,4⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (BoundCore.v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4))))))

theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (((10^100)^6 * 10^20))) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4)))))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact (Nat.le_trans (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat1,0,1⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4)))))⟩

theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (((10^100)^6 * 10^30))) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact (Nat.le_trans (R_add s true (s.pidCodec.len * (0 + 2) + s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 0) 1 ⟨0,boundNat4,0,2⟩ 2 1 (R_add s true (s.pidCodec.len * (0 + 2) + s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) 0 ⟨0,boundNat4,0,2⟩ 2 0 (R_add s true (s.pidCodec.len * (0 + 2)) (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) ⟨0,boundNat4,0,1⟩ 1 1 (R_trans true (s.pidCodec.len * (0 + 2)) (v s ⟨0,1000000,0,2⟩) (v s ⟨0,boundNat4,0,1⟩) (BoundCore.R_mul s true s.pidCodec.len (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_trans true s.pidCodec.len s.L (v s ⟨0,1000000,0,1⟩) (Eq.le (Scale.pid_len s)) (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000))) (R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)))) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,boundNat4,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,boundNat4,0,0⟩))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat4,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat4,0,3⟩ ⟨0,boundNat6,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 30)) (v s ⟨0,boundNat6,0,1⟩) (v_B s boundNat6)))))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (R_add s true 0 (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) ⟨0,boundNat1,0,0⟩ 0 1 (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,boundNat1,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,boundNat1,0,0⟩)) (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 10)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat1,0,1⟩ ⟨0,boundNat6,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 6 * 10 ^ 30)) (v s ⟨0,boundNat6,0,1⟩) (v_B s boundNat6)))))

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    exact (let bdPrf0 := (R_trans true (dataCodec s).len (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (v s ⟨0,boundNat4,0,1⟩) (fast_data s 0).len_le (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4))); let bdPrf1 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat7,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat7,0,1⟩ (Eq.refl true)))); Nat.le_trans (R_add s true ((dataCodec s).len * (0 + 2) + (0 + (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2) + 2)) + 1)) 1 ⟨0,boundNat7,0,7⟩ 7 1 (R_add s true ((dataCodec s).len * (0 + 2)) (0 + (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2) + 2)) + 1) ⟨0,boundNat7,0,1⟩ 1 6 (R_trans true ((dataCodec s).len * (0 + 2)) (v s ⟨0,boundNat4,0,2⟩) (v s ⟨0,boundNat7,0,1⟩) (BoundCore.R_mul s true (dataCodec s).len (0 + 2) ⟨0,boundNat4,0,1⟩ ⟨0,0,0,2⟩ bdPrf0 (R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)))) (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat4,0,2⟩ ⟨0,boundNat7,0,1⟩ (Eq.refl true)))) (R_add s true (0 + (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2) + 2))) 1 ⟨0,boundNat7,0,5⟩ 5 1 (R_add s true (0 + (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) + 2)) (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2) + 2)) ⟨0,boundNat7,0,1⟩ 1 4 (R_trans true (0 + (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) + 2)) (v s ⟨0,boundNat8,0,4⟩) (v s ⟨0,boundNat7,0,1⟩) (R_add s true 0 (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) + 2) ⟨0,boundNat8,0,0⟩ 0 4 (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,boundNat8,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,boundNat8,0,0⟩)) (R_add s true (arity s + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2)) 2 ⟨0,boundNat8,0,3⟩ 3 1 (R_add s true (arity s) ((dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2)) ⟨0,boundNat8,0,1⟩ 1 2 (R_trans true (arity s) (v s ⟨0,boundNat0,0,1⟩) (v s ⟨0,boundNat8,0,1⟩) (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 0)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat8,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true (dataCodec s).len (s.B ((10 ^ 100) ^ 6 * 10 ^ 20) + 2) ⟨0,boundNat4,0,1⟩ ⟨0,boundNat4,0,2⟩ bdPrf0 (R_add s true (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) 2 ⟨0,boundNat4,0,1⟩ 1 1 (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 20)) (v s ⟨0,boundNat4,0,1⟩) (v_B s boundNat4)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,boundNat4,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,boundNat4,0,1⟩ (Eq.refl true))))))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,boundNat8,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,boundNat8,0,1⟩ (Eq.refl true)))))) (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat8,0,4⟩ ⟨0,boundNat7,0,1⟩ (Eq.refl true)))) (R_add s true 0 (s.B (10 ^ 9) + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2) + 2) ⟨0,boundNat7,0,0⟩ 0 4 (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,boundNat7,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,boundNat7,0,0⟩)) (R_add s true (s.B (10 ^ 9) + (dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2)) 2 ⟨0,boundNat7,0,3⟩ 3 1 (R_add s true (s.B (10 ^ 9)) ((dataCodec s).len * (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2)) ⟨0,boundNat7,0,1⟩ 1 2 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,boundNat7,0,1⟩) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,boundNat7,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true (dataCodec s).len (s.B ((10 ^ 100) ^ 6 * 10 ^ 30) + 2) ⟨0,boundNat4,0,1⟩ ⟨0,boundNat6,0,2⟩ bdPrf0 (R_add s true (s.B ((10 ^ 100) ^ 6 * 10 ^ 30)) 2 ⟨0,boundNat6,0,1⟩ 1 1 (R_of_eq true (s.B ((10 ^ 100) ^ 6 * 10 ^ 30)) (v s ⟨0,boundNat6,0,1⟩) (v_B s boundNat6)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,boundNat6,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,boundNat6,0,1⟩ (Eq.refl true))))))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,boundNat7,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,boundNat7,0,1⟩ (Eq.refl true))))))) bdPrf1)) bdPrf1) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat7,0,8⟩ ⟨0,boundNat9,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B ((10 ^ 100) ^ 7 * 10 ^ 0)) (v s ⟨0,boundNat9,0,1⟩) (v_B s boundNat9)))))

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact (Nat.le_trans (R_of_eq true 4 (v s ⟨0,0,0,4⟩) (v_lit s 4)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4⟩ ⟨0,30000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 30000) (v s ⟨0,30000,0,1⟩) (v_B s 30000))))
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- Tensor.Diagonal.MesoSpec
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Codec

def port : Codec Port := Codec.fin 4

def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv

variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}

@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide

theorem fast_port : port.Fast w 3 := by
  simpa using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)

theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl

theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1

theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i

theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)

@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]

end Codec

namespace Scale

abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)

abbrev mesoShrink (s : Scale) := s.B (2*gap)

abbrev mesoSize (s : Scale) := s.B (((10^100)^9 * 10^50))

abbrev mesoBudget (s : Scale) := s.B (10^100)

abbrev mesoWidth (s : Scale) := s.B 1000

end Scale

structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test

class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end
