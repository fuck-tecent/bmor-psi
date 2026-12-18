import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part008


namespace Port322
section Source311
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section grouping
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp
variable (tag : Row → Key)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]
end grouping
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)
variable {State : Job → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet
namespace Capsule
variable {Key Packet : Type*} {b : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev length (C : Capsule Key Packet b) := C.index.val+1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {C D : Capsule Key Packet b} (hk : C.key = D.key)
    (hi : C.index = D.index) (hp : HEq C.packets D.packets) : C = D := by
  cases C
  cases D
  cases hk
  cases hi
  cases hp
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
  let : Finite target := Port322.Multiset.finite_of_cardBound t (fun _ h => h)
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
    Port322.Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h
end Capsule
variable {I α : Type*} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => exact map_zero (Jobs.total f)
  | some x =>
    change (({x} : Multiset α).map f).sum = f x
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).sum = ∑ i, (v i).elim 0 f :=
  total_contents f v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)
omit [LinearOrder (Option α)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
end Source311
section Source312
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)
namespace Sim
variable {A : Soup s} (S : Sim A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact ExplicitEstimates.estHostSimulate52 s))) c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)
section
variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact ExplicitEstimates.estHostSimulate64 s))⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (10^610)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact ExplicitEstimates.estHostSimulate82 s (S.data.coord_fast.len_le))
    · exact ((r.dst_easy j).patch _).mono (by exact ExplicitEstimates.estHostSimulate83 s)
  · exact (r.amount_easy j).mono (by exact ExplicitEstimates.estHostSimulate84 s)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowEm := let _ne := A.coord_ne; Classical.choice S.data.charge_emits.pad
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extEm := let _ne := A.coord_ne; Classical.choice S.data.ext_emits.pad
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unit : Weight := ⟨1, le_rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt, postAt_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact ExplicitEstimates.estHostSimulate111 s))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact ExplicitEstimates.estHostSimulate115 s))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (s : Scale) : s.pid := fun _ => false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by exact ExplicitEstimates.estHostSimulate140 s)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact ExplicitEstimates.estHostSimulate144 s)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (10^620)) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact ExplicitEstimates.estHostSimulate165 s))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact ExplicitEstimates.estHostSimulate166 s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (10^620)) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact ExplicitEstimates.estHostSimulate170 s)),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact ExplicitEstimates.estHostSimulate172 s)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (10^630)) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact ExplicitEstimates.estHostSimulate181 s (s.pid_len.le))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact ExplicitEstimates.estHostSimulate183 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
    exact ExplicitEstimates.estHostSimulate212 s ((fast_data s 0).len_le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact ExplicitEstimates.estHostSimulate223 s
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩
namespace Session
variable {S} (J : S.Session)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))
variable (i : s.Pin)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j
open Recut
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)
variable (a : Tape A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  rw [add_comm, sum_contents,
    ← (slot s (qh s)).sum_comp (fun k => Option.elim (a k) 0 (f ∘ S.row)),
    Fintype.sum_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    have hc (m : Multiset A.Row) : (m.map (fun _ => (1 : ℤ))).sum = (m.card : ℤ) := by simp
    exact congrArg (· + -(A.cap : ℤ)) (hc (contents a))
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      (let _ord := packetOrder s; Monotone (J.ord ∘ a)) ∧ J.Pinned i (contents a) := by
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GoodAt (I : Type) [Fintype I] [LinearOrder I] :=
  {a : I → Option A.Row // (let _ord := packetOrder s; Monotone (J.ord ∘ a)) ∧ J.Pinned i (contents a)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Good := J.GoodAt i (Pos (s.L + qh s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  let _fp := finitePacket s
  let _fr := A.row_fin
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tallyPinned {I : Type} [Fintype I] [LinearOrder I]
    (hI : A.cap ≤ Fintype.card I) :
    (∑ᶠ a : J.GoodAt i I, A.weights (contents a.val)) = A.pinCounts J.input i.val := by
  let _fr := A.row_fin
  let _fc := A.configFinite J.input
  let _ord := packetOrder s
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [Soup.pinCounts]
  symm
  let includeRows (a : J.GoodAt i I) : A.Config J.input := ⟨contents a.val, a.property.2.1⟩
  refine transport (f := fun a : J.GoodAt i I => A.weights (contents a.val))
    (g := fun m : A.Config J.input =>
      if A.exponent m.val = -(i.val : ℤ) then A.weights m.val else 0) includeRows ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (show contents a.val = contents b.val from
        congrArg (fun m : A.Config J.input => m.val) e)
  · intro a
    change (if A.exponent (contents a.val) = -(i.val : ℤ)
      then A.weights (contents a.val) else 0) = A.weights (contents a.val)
    rw [ite_eq_left a.property.2.2]
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card I := hm.size.trans hI
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  rw [score_eq]
  refine J.tallyPinned (I := Pos (s.L + qh s)) i ?_
  rw [Fintype.card_fin, pow_add, pow_qh]
  exact S.small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]
end Session
end Sim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end Source312
end Port322
namespace Port322
section Source323
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Loom (s : Scale) where
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
namespace Loom
variable {s : Scale} (L : Loom s) {V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Config (x : s.Input) := {m // L.Valid x m}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem configFinite (x : s.Input) : Finite (L.Config x) := by
  let := L.finite
  exact Multiset.finite_of_cardBound s.loomCap (fun _ h => h.size)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def term (m : Multiset L.R) : ℝ :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames
namespace CutParams
variable {L} (P : CutParams L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Alphabet := P.sep.alphabet
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Color := L.R × P.Alphabet
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Row := {e : Env P.Color // P.good e}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (r : P.Row) : L.R := r.val.self.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sock (r : P.Row) := r.val.sock
end CutParams
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)
namespace CutParams
variable {L} (P : CutParams L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  row_fin := by
    let := L.finite
    let := P.sep.finite
    let := @Env.finite
    infer_instance
  coord_fin := by
    let := L.finite
    let := L.finiteD
    let := P.sep.finite
    infer_instance
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key
end CutParams
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket, postAt_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp
namespace CutParams
variable {L} (P : CutParams L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem soup_term (m : Multiset P.Row) :
    P.soup.term m = L.term (m.map P.base) := by
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def label (r : P.Row) : P.Alphabet := r.val.self.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)
variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩
variable {x : s.Input}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_neat (P : CutParams L) [Finite V]
    (h : L.Neat G f) (hchecks : L.Checks x (Multiset.tab f)) :
    ∃ r : V → P.Row,
      ((Multiset.tab r).map P.base = Multiset.tab f) ∧
      P.soup.Valid x (Multiset.tab r) ∧ G.Match (onPorts P.sock r) ∧
      Cut G (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      ∀ m, P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  have hn : Function.Injective (P.name ∘ f) := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid G _ hn
  let r (v : V) : P.Row :=
    ⟨G.env (fun u => (f u, c u)) v, h.woven v, hc v⟩
  have hr : G.Match (onPorts P.sock r) := Map.match_env_of G (fun u => (f u, c u))
  have hb : (Multiset.tab r).map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, ?_, hr, P.sep.cut G _ hn c hc, ?_⟩
  · rw [P.soup_valid_iff, hb]
    exact ⟨hchecks, bal_tab.mpr ⟨G, hr⟩⟩
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp ((P.soup_valid_iff ..).mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc (v : V) : P.label (g v) = c v := congrFun (huniq _ hc') v
  congr 1
  funext v
  exact Subtype.ext (by simp only [he, hgc]; rfl)
variable (P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bijective_flatten (hL : L.Regular) (x : s.Input) :
    Function.Bijective (P.flatten (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨m,hm⟩
  obtain ⟨W,_,g,H,rfl,h⟩ := hL _ _ hm
  obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
  exact ⟨⟨_,hv⟩, Subtype.ext hb, fun m' hm' =>
    Subtype.ext (hu _ m'.property (congrArg Subtype.val hm'))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem soup_val (hL : L.Regular) (x : s.Input) :
    P.soup.val x = L.val x := by
  simp only [Soup.val, val, P.soup_term]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hL x))
    (f := fun m => L.term m.val)
end CutParams
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_key_load_le {Y K C : Type} [Finite C] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → C → ℤ) :
    (∑ k, load (((m.filter fun y => key y = k).map q).sum)) ≤ (m.map (load ∘ q)).sum := by
  refine (Finset.sum_le_sum (fun k _ => load_multiset_sum_le ..)).trans ?_
  simp_rw [sum_filter_post]
  rw [← Multiset.sum_map_sum]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem money_sparse {x : s.Input} {m : Multiset L.R} (hm : L.Inputs x m) :
    (m.map (load ∘ L.money)).sum ≤ s.N * 2 := by
  calc
    _ ≤ (m.map (fun r => if L.mark r then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      · exact (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
      · simp [ticket, postAt_zero, load_zero]
    _ = (m.filter fun r => L.mark r).card * 2 := by
      rw [← sum_filter_post]
      simp
    _ = _ := by
      rw [← Multiset.card_map L.label, hm, Multiset.card_tab]
      simp [Scale.pid, Scale.N]
namespace CutParams
variable {L} (P : CutParams L) [Finite V] {x : s.Input}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparsity_le {G : Map V} {r : V → P.Row}
    (hg : G.Match (onPorts P.sock r)) (hconn : G.Preconn)
    (hv : P.soup.Valid x (Multiset.tab r)) :
    P.soup.sparsity (Multiset.tab r) ≤
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s.N * 2 + G.cross (P.key ∘ r) * 2) := by
  let := L.finite
  let := L.finiteD
  let := P.sep.finite
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money k := load (((g k).map (L.money ∘ P.base)).sum)
  let socket k := load (((g k).map (socketCharge P.sock)).sum)
  let active (k : P.soup.Key) := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have hmoney : ∑ k, money k ≤ s.N * 2 := by
    have h := L.money_sparse (flatten_valid hv).inputs
    rw [Multiset.map_map] at h
    exact (sum_key_load_le m P.key (L.money ∘ P.base)).trans h
  have hsocket : ∑ k, socket k ≤ _ := socketCharge_sparse P.key hg
  have hactive : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D) := by
    calc
      _ = Nat.card (Set.range q) * (1 + Nat.card L.D) := by
        unfold active
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        change _ = Nat.card {k // k ∈ Set.range q}
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one hconn _)
  refine le_trans ?_ (Nat.add_le_add hactive (Nat.add_le_add hmoney hsocket))
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  change @ite _ (g k = 0) ?_ 0 1 + load (P.soup.charges (g k)) ≤ _
  split
  next h =>
    rw [h]
    simp [Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp only [Multiset.mem_filter] at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active k = 1 + Nat.card L.D := ite_eq_left ⟨v,hk⟩
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    change 1 + (money k + (?_ + socket k)) ≤ _
    calc
      _ ≤ 1 + (money k + (Nat.card L.D + socket k)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (load_le_card _) le_rfl))
      _ = _ := by ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} (hv : P.soup.Valid x m) :
    P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
    ∀ k, (P.soup.group m k).card ≤ s.mesoSize := by
  have raw := flatten_valid hv
  obtain ⟨W, _, f, G, he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  · have hsize : Nat.card W ≤ s.loomCap := (Multiset.card_tab f ▸ raw.size)
    have hc : G.cross (P.key ∘ r) ≤ s.N * s.B (peak - 3*gap/2) := by
      apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
      refine (cut.bound _ h.sparse).trans ?_
      exact ExplicitEstimates.estPhaseALoom417 s (hsize)
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    exact ExplicitEstimates.estPhaseALoom419 s (hc) (hd)
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2
end CutParams
end Loom
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source323
section Source324
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
namespace Scale
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev headerLen := s.headerCodec.len
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev arity := s.headerLen + s.L*s.n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def headerBit (h : s.Header) (i : Fin s.headerLen) : Bool :=
  let _finiteLocal := @Codec.finite
  s.headerCodec.val h ((Finite.equivFin _).symm i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def early (i : Fin s.headerLen) : Fin s.arity :=
  Fin.castAdd _ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev cable (i : Fin s.L) (j : Fin s.n) : Fin s.arity :=
  s.cableTerm s.headerLen i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ask (u : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases (s.headerBit u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ask_early (u : s.Invoc) (i : Fin s.headerLen) :
    s.ask u (s.early i) = s.headerBit u.1 i := by
  simp [ask, early]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ask_cable (u : s.Invoc) (i : Fin s.L) (j : Fin s.n) :
    s.ask u (s.cable i j) = u.2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_cases (t : Fin s.arity) :
    (∃ a, t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ask_inj : Function.Injective s.ask := by
  let := @Codec.finite
  intro x y h
  apply Prod.ext
  · apply s.headerCodec.inj
    funext i
    obtain ⟨a,rfl⟩ := (Finite.equivFin _).symm.surjective i
    exact (s.ask_early x a).symm.trans ((congrFun h (s.early a)).trans (s.ask_early y a))
  · funext i j
    simpa only [ask_cable] using congrFun h (s.cable i j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Call := s.Pin × s.Wiring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def header (x : s.Input) (c : s.Call) (p : s.pid) : s.Header :=
  (p, x p, c.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def invoke (x : s.Input) (c : s.Call) (p : s.pid) : s.Invoc :=
  (s.header x c p, c.2.val p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def query (x : s.Input) (c : s.Call) (p : s.pid) : Fin s.arity → Bool :=
  s.ask (s.invoke x c p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def origin : s.pid := fun _ => false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem query_inj (x : s.Input) : Function.Injective (s.query x) := by
  intro c d h
  have h' (p : s.pid) : s.invoke x c p = s.invoke x d p := s.ask_inj (congrFun h p)
  apply Prod.ext
  · exact congrArg (fun u => u.1.2.2) (h' s.origin)
  · exact Subtype.ext (funext fun p => congrArg Prod.snd (h' p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shift (i : s.Pin) : ℤ := -(i.val : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_nonpos (i : s.Pin) : s.shift i ≤ 0 := by simp [shift]
end Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D
namespace Bus
variable {s : Scale} (B : Bus s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Record := s.Header × B.kit.R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def root : Fin s.arity := ⟨0,B.kit.pos⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record) : α :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offset (i : s.Pin) (d : B.D) :=
  B.gate.slope d * s.shift i - B.gate.limit d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (s.early a) → B.kit.bit r.2 = s.headerBit r.1 a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (s.cable i j) ∧ d.2 = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bridge (d d' : Dart B.kit.R) (i : Fin s.L) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev loom : Loom s where
  R := B.Record
  finite := by
    let := B.kit.finite
    infer_instance
  finiteD := B.finite
  test e := B.Preamble e.self ∧ ∀ u, B.Linked (e.self,u) (e.nbr u)
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Deal (x : s.Input) :=
  Σ c : s.Call, ∀ p, B.kit.Cfg (s.query x c p)
variable {x : s.Input}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s.header x t.1 p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (s.shift t.1.1) (B.cost t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exponent (t : B.Deal x) :=
  B.gate.exponent (s.shift t.1.1) (B.cost t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bounded : Prop :=
  ∀ x (t : B.Deal x), B.Accepted t →
    (∑ p, (t.2 p).rows.card) ≤ s.loomCap ∧
    -(s.D : ℤ) ≤ B.exponent t ∧ B.exponent t ≤ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem mmap_sum {I A C : Type} (S : Finset I) (m : I → Multiset A) (f : A → C) :
    (∑ i ∈ S, m i).map f = ∑ i ∈ S, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem filter_sum {I A : Type} (S : Finset I) (m : I → Multiset A)
    (p : A → Prop) [DecidablePred p] :
    (∑ i ∈ S, m i).filter p = ∑ i ∈ S, (m i).filter p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem records_rows (t : B.Deal x) (p : s.pid) :
    ((B.records t).filter fun r => r.1.1 = p).map Prod.snd = (t.2 p).rows := by
  rw [records, filter_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map, Multiset.map_map]
    simp [Function.comp_def, Scale.header]
  · intro q _ h
    rw [Multiset.filter_map]
    simp [Function.comp_def, Scale.header, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem records_inj (x : s.Input) : Function.Injective (B.records (x := x)) := by
  intro t t' h
  have he (p) : (t.2 p).rows = (t'.2 p).rows := by
    rw [← B.records_rows, ← B.records_rows, h]
  have hcall : t.1 = t'.1 := by
    apply s.query_inj x
    funext p
    have h₁ := (t.2 p).valid
    have h₂ := (t'.2 p).valid
    rw [← he] at h₂
    have hne : (t.2 p).rows ≠ 0 := by
      intro h0
      simpa [h0, Knit.roots] using h₁.roots
    exact (Knit.existsUnique_valid h₁.bal h₁.roots.le hne).unique h₁ h₂
  rcases t with ⟨c,u⟩
  rcases t' with ⟨c',u'⟩
  change c = c' at hcall
  subst c'
  exact congrArg (Sigma.mk c) (funext fun p => Knit.Cfg.ext (he p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_marked (m : Multiset B.kit.R) :
    (m.filter fun t => B.marked t).card = B.kit.roots m := by
  rw [Knit.roots, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr (fun t _ => (B.marked_iff t).trans eq_comm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marks (t : B.Deal x) {A : Type} (f : s.Header → A) :
    ((B.records t).filter fun r => B.marked r.2).map (fun r => f r.1) =
      Multiset.tab fun p => f (s.header x t.1 p) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map, Multiset.map_map]
  change (((t.2 p).rows.filter fun r => B.marked r).map (fun _ => f (s.header x t.1 p))) = _
  simp [B.card_marked, (t.2 p).valid.roots]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_bonus (t : B.Deal x) {A : Type} [AddCommMonoid A] (f : s.Pin → A) :
    ((B.records t).map (B.bonus f)).sum = f t.1.1 := by
  let g (h : s.Header) := if h.1 = s.origin then f h.2.2 else 0
  have : B.bonus f = (fun r => if B.marked r.2 then g r.1 else 0) := by
    funext r
    simp [bonus, g, ite_and]
  rw [this, ← sum_filter_post, B.marks, Multiset.sum_tab]
  simp [g, Scale.header]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inputs (t : B.Deal x) : B.loom.Inputs x (B.records t) :=
  B.marks t (fun h => (h.1,h.2.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_cost (t : B.Deal x) :
    ((B.records t).map (fun r => B.kit.charge r.2)).sum = B.cost t := by
  simp only [records, mmap_sum, Multiset.sum_sum, Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_exp (t : B.Deal x) :
    ((B.records t).map B.loom.exp).sum = B.exponent t := by
  simp only [loom]
  rw [Multiset.sum_map_add, B.sum_bonus, exponent, CostGate.exponent, ← B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem accepted_iff (t : B.Deal x) :
    B.Accepted t ↔ ∀ d, ((B.records t).map B.loom.charge).sum d ≤ 0 := by
  simp only [Accepted, CostGate.Accept, loom]
  rw [Multiset.sum_map_add, B.sum_bonus, B.sum_cost]
  simp only [Pi.add_apply, offset, ← add_sub_assoc, sub_nonpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checks_iff (hb : B.Bounded) (t : B.Deal x) :
    B.loom.Checks x (B.records t) ↔ B.Accepted t := by
  refine ⟨fun h => (B.accepted_iff _).mpr h.charges, fun h => ?_⟩
  obtain ⟨size,lo,hi⟩ := hb _ _ h
  rw [← B.sum_exp] at lo hi
  exact ⟨B.inputs t, (B.accepted_iff _).mp h, by simpa [records, Multiset.card_sum], lo, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Correct : Prop where
  neat (x : s.Input) (t : B.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ B.loom.Neat G f
  extract (x : s.Input) (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular (h : B.Correct) : B.loom.Regular := by
  intro x m hm
  obtain ⟨t,rfl⟩ := h.extract _ _ hm
  exact h.neat x t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid_iff (hb : B.Bounded) (h : B.Correct) (t : B.Deal x) :
    B.loom.Valid x (B.records t) ↔ B.Accepted t := by
  rw [← B.checks_iff hb]
  obtain ⟨V,_,f,G,hf,hg⟩ := h.neat x t
  exact ⟨Loom.Valid.toChecks, fun hc => ⟨hc, V, _, f, G, hf, hg.woven⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem records_term (t : B.Deal x) :
    B.loom.term (B.records t) = (2 : ℝ) ^ B.exponent t *
      ((∏ p, B.kit.weight (t.2 p).rows : ℤ) : ℝ) := by
  rw [Loom.term, B.sum_exp, records, mmap_sum]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loom_val (hb : B.Bounded) (h : B.Correct) (x : s.Input) :
    B.loom.val x = ∑ c : s.Call,
      bundleValue (fun _ => B.kit) B.gate (s.query x c) (s.shift c.1) := by
  let := @Knit.cfgEnum
  let g (t : {t : B.Deal x // B.Accepted t}) : B.loom.Config x :=
    ⟨B.records t.1, (B.valid_iff hb h _).mpr t.2⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ e => Subtype.ext (B.records_inj x (congrArg Subtype.val e))
    · rintro ⟨m,hm⟩
      obtain ⟨t,rfl⟩ := h.extract _ _ hm
      exact ⟨⟨t,(B.valid_iff hb h _).mp hm⟩, rfl⟩
  rw [Loom.val, ← finsum_comp_equiv (Equiv.ofBijective _ hg), finsum_eq_sum_of_fintype]
  calc
    _ = ∑ t : B.Deal x, if B.Accepted t then B.loom.term (B.records t) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (fun t => B.loom.term (B.records t))).symm
    _ = _ := by
      simp_rw [B.records_term]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      unfold bundleValue
      apply Finset.sum_congr
      · ext; simp
      · intros; rfl
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source324
section Source325
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Bus
variable {s : Scale} {B : Bus s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)
namespace Snapshot
variable {x : s.Input} (S : Snapshot B x) (p : s.pid)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Local := {v : S.V // (S.f v).1.1 = p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev head (v : S.Local p) := (S.f v).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev tile (v : S.Local p) := (S.f v).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def inner : Map (S.Local p) := S.G.induce _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let := S.finite
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roots :
    let _fs := S.finite
    B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  intro _fs
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem panel : (S.inner p).Panel (S.terminal p) := by
  let := S.finite
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pin := (S.head p ((S.panel p).root B.root)).2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid :
    let _fs := S.finite
    B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  intro _fs
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deal : B.Deal x :=
  let _finiteLocal := S.finite
  ⟨S.call, fun p => ⟨_, S.valid p⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deal_records :
    let _fs := S.finite
    B.records S.deal = Multiset.tab S.f := by
  intro _fs
  let e : Sigma S.Local ≃ S.V := Equiv.sigmaFiberEquiv _
  rw [← Multiset.tab_reindex e S.f, Multiset.tab_sigma, Multiset.sum_tab, records]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (S.tile p)).map (Prod.mk (s.header x S.call p)) =
    Multiset.tab (fun v : S.Local p => S.f v)
  rw [Multiset.map_tab]
  apply congrArg
  funext v
  rw [← S.head_call p v]
end Snapshot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extract (x : s.Input) (m : Multiset B.Record)
    (hm : B.loom.Valid x m) : ∃ t : B.Deal x, B.records t = m := by
  obtain ⟨V,_,f,G,rfl,h⟩ := hm.weavable
  let S : Snapshot B x := ⟨V,G,f,h,hm.inputs⟩
  exact ⟨S.deal, S.deal_records⟩
variable {x : s.Input}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows
namespace Run
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_run (t : B.Deal x) : Nonempty (Run t) := by
  choose V _ f hf using (fun p => Multiset.exists_tab (t.2 p).rows)
  choose G hG using (fun p => (t.2 p).valid.exists_match (hf p))
  exact ⟨⟨V,f,G,hG,hf⟩⟩
open Map
variable {t : B.Deal x} (r : Run t) (p : s.pid)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tab_f :
    let _fr := r.finite
    Multiset.tab r.f = B.records t := by
  intro _fr
  rw [Multiset.tab_sigma, Multiset.sum_tab, records]
  simp_rw [← r.tab, Multiset.map_tab]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inj : Function.Injective r.f := by
  let := r.finite
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  have : p = q := congrArg (fun x => x.1.1) h
  subst q
  exact congrArg _ ((t.2 p).valid.inj (r.tab p) (congrArg Prod.snd h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  let _finiteLocal := r.finite
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev map : Map (Sigma r.V) := s.joinCables r.panel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit {v : r.V p} {a} (hv : B.kit.terminal (r.tile p v) = some a) :
    B.kit.bit (r.tile p v) = s.ask (s.invoke x t.1 p) a := by
  let := r.finite
  apply (t.2 p).valid.exposes _ _ a hv
  rw [← r.tab]
  exact Multiset.mem_tab.mpr ⟨v,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem preamble (v : Sigma r.V) : B.Preamble (r.f v) := by
  intro a hv
  exact (r.bit _ hv).trans (s.ask_early ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev stub := s.cableStub r.panel p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot (i j) :
    B.Slot (B.forget (r.plug p (r.stub p (i,j)))) i j :=
  ⟨(r.panel p).terminal_root _, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_stub {d : Dart (r.V p)} {i j}
    (hs : B.Slot (B.forget (r.plug p d)) i j) :
    d = r.stub p (i,j) :=
  Prod.ext ((r.panel p).eq_root hs.1) hs.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_stub (i j) :
    B.kit.bit (r.plug p (r.stub p (i,j))).1.2 = t.1.2.val p i j :=
  (r.bit _ (r.slot p i j).1).trans (s.ask_cable ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem link_forward (d : Dart (r.V p)) :
    B.Linked (r.plug p d) (onDart r.f (r.map.flip (embedDart p d))) := by
  by_cases hd : d ∈ Set.range (r.stub p)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hd
    rw [s.joinCables_flip_stub]
    let q := s.neighbor p i
    refine .inr ⟨i, ⟨⟨j,r.slot p i j,r.slot q i _⟩, ?_, ?_⟩, rfl,rfl⟩
    · exact (r.bit_stub p i j).trans ((t.1.2.property p i j).trans (r.bit_stub q i _).symm)
    · have h := r.fits p (r.stub p (i,j))
      rw [show (r.G p).flip (r.stub p (i,j)) = _ from (r.panel p).flip_root _] at h
      exact h
  · rw [s.joinCables_flip_other r.panel p d hd]
    refine .inl ⟨⟨?_, r.fits p d⟩,rfl⟩
    rintro ⟨i,j,h⟩
    exact hd ⟨_, (r.eq_stub p h).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem link_back {d : Dart (r.V p)} (q : s.pid) {d' : Dart (r.V q)}
    (h : B.Linked (r.plug p d) (r.plug q d')) :
    embedDart q d' = r.map.flip (embedDart p d) := by
  let := r.finite
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩
  · have : q = p := congrArg Prod.fst hh
    subst q
    have hn' : d ∉ Set.range (r.stub p) := by
      rintro ⟨⟨i,j⟩,rfl⟩
      exact hn ⟨i,j,r.slot p i j⟩
    rw [s.joinCables_flip_other r.panel p d hn']
    apply congrArg
    exact (t.2 p).valid.sock_inj (r.tab p) (Eq.trans hf (r.fits p d).symm)
  · change q = s.neighbor p i at hq
    subst q
    rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem woven : B.loom.Woven r.map r.f := by
  rintro ⟨p,v⟩
  exact ⟨r.preamble _, fun u => r.link_forward p (v,u)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unique (H : Map (Sigma r.V)) (h : B.loom.Woven H r.f) : H = r.map := by
  apply Map.ext
  funext d
  have h := linked h d
  generalize H.flip d = e at *
  rcases d with ⟨⟨p,v⟩,i⟩
  rcases e with ⟨⟨q,w⟩,j⟩
  exact r.link_back p (d := (v,i)) q (d' := (w,j)) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven := r.woven
  inj := r.inj
  unique := r.unique
  preconn := s.joinCables_preconn _
  sparse := by
    let := r.finite
    unfold Map.Sparse
    intro I hI p hp z
    exact SparseGenus.sparse (V := Sigma r.V) (G := r.map) (k := s.N * s.L)
      (s.joinCables_limited (V := r.V) (a := s.headerLen) (G := r.G) r.panel) p hp z
end Run
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem correct [SparseGenus] (B : Bus s) : B.Correct where
  neat x t := by
    obtain ⟨r⟩ := Run.exists_run t
    let := r.finite
    exact ⟨_, inferInstance, _, _, r.tab_f, r.neat⟩
  extract := extract
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source325
section Source326
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Scale.loomBudget (s : Scale) := s.B (10^20)
namespace Loom
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast (s.mesoWidth) (s.loomBudget)
  test : Test (s.mesoWidth) row.env.src (s.loomBudget) L.test
  mark : Bit (s.mesoWidth) row.src (s.loomBudget) L.mark
  label : (Soup.inputCodec s).Easy (s.mesoWidth) row.src (s.loomBudget) L.label
  weight : Digits (s.mesoWidth) row.src (s.loomBudget) L.weight
  exp : Digits (s.mesoWidth) row.src (s.loomBudget) L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^(s.loomBudget)
  charge (d) : Digits (s.mesoWidth) row.src (s.loomBudget) (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^(s.loomBudget)
variable {L : Loom s} {row : Codec L.R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast (s.mesoWidth) (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy (s.mesoWidth) src 0 id := .id _
  have first : row.env.Easy (s.mesoWidth) src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy (s.mesoWidth) src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact ExplicitEstimates.estPhaseASpeed68 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit (s.mesoWidth) S (s.loomBudget) b) (ha : (Soup.inputCodec s).Easy (s.mesoWidth) S (s.loomBudget) a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits (s.mesoWidth) S ((s.loomBudget)+1+((s.loomBudget)+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy (s.mesoWidth) S ((s.loomBudget)+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^((s.loomBudget)+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tiny_fast (h : L.Fast row) :
    let _fd := L.finiteD
    (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  intro _fd
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact ExplicitEstimates.estPhaseASpeed87 s).trans
    (le_max_right ..)))).mono (by exact ExplicitEstimates.estPhaseASpeed88 s (len))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let := L.finiteD
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact ExplicitEstimates.estPhaseASpeed99 s
  have input : rowC.Easy (s.mesoWidth) rowC.src 0 id := .id _
  have self : color.env.Easy (s.mesoWidth) rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy (s.mesoWidth) rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact ExplicitEstimates.estPhaseASpeed111 s)
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact ExplicitEstimates.estPhaseASpeed121 s (clog))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact ExplicitEstimates.estPhaseASpeed123 s)
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact ExplicitEstimates.estPhaseASpeed125 s)
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact ExplicitEstimates.estPhaseASpeed131 s (h.dim))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact ExplicitEstimates.estPhaseASpeed134 s)
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact ExplicitEstimates.estPhaseASpeed136 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩
end Loom
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source326
section Source327
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Bus
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D
variable {B : Bus s}
open Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev recordCodec (B : Bus s) : Codec B.Record :=
  let _finiteLocal := B.kit.finite
  s.headerCodec.prod (tiny _)
namespace Small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tile_len (h : B.Small) :
    let _ft := B.kit.finite
    (tiny B.kit.R).len ≤ s.B 200 := by
  intro _ft
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem narrow (h : B.Small) :
    let _ft := B.kit.finite
    (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact ExplicitEstimates.estPhaseALoomHost63 s (h.tile_len)) (le_max_right _ (s.mesoWidth))
variable {σ : Type} {S : Signals σ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact ExplicitEstimates.estPhaseALoomHost75 s (hl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  let := B.kit.finite
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      exact ExplicitEstimates.estPhaseALoomHost90 s (h.tile_len)) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact ExplicitEstimates.estPhaseALoomHost97 s (s.header_len) (s.pin_len) (s.pid_len.le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact ExplicitEstimates.estPhaseALoomHost104 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact ExplicitEstimates.estPhaseALoomHost137 s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact ExplicitEstimates.estPhaseALoomHost147 s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact ExplicitEstimates.estPhaseALoomHost157 s)
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact ExplicitEstimates.estPhaseALoomHost160 s))).mono (by exact ExplicitEstimates.estPhaseALoomHost160b s)
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact ExplicitEstimates.estPhaseALoomHost164 s))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact ExplicitEstimates.estPhaseALoomHost165 s))).mono
      (by exact ExplicitEstimates.estPhaseALoomHost166 s)
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact ExplicitEstimates.estPhaseALoomHost170 s
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact ExplicitEstimates.estPhaseALoomHost174 s (h.tile_len))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact ExplicitEstimates.estPhaseALoomHost178 s)
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact ExplicitEstimates.estPhaseALoomHost179 s)
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact ExplicitEstimates.estPhaseALoomHost186 s)
end Small
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source327
section Source328
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
variable {J : Type}
namespace WirePlan
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)
end WirePlan
open WirePlan (Ref read)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))
namespace WirePlan
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩
end WirePlan
open WirePlan in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩
namespace Codec.Fast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm
end Codec.Fast
variable {b n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j
namespace WirePlan
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Word (w : ℕ) := Slot w → Bool
variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev bitQ : Slot w := some (.inr (.inl ()))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end WirePlan
open WirePlan in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let := c.finite
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source328

end Port322
