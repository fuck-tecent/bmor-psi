import Conjectures.Erdos.P886.Part010

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P886.

-- From the 4.36.0 mathematical port, Part006Separation.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

/-  A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-  A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)

/-  Catalytic preorder. -/
def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma sup (h : R x a) (g : R y b) : R (x ⊔ y) (a ⊔ b) :=
  hR.sup_le (hR.trans h (hR.of_le le_sup_left)) (hR.trans g (hR.of_le le_sup_right))

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma prod {ι : Type*} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, R (f i) (g i)) :
    R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact hR.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact hR.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd

/-  Impose comparison `a ≤ b`. -/
def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

section Impose
variable [SupDistrib A]

lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _

lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)

/-  If a comparison follows from imposing in either direction, then it already holds,
assuming cancellation. -/
lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  -- Expand the join power on the left; each piece uses one or the other comparison.
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

end Impose

/-  Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)

/-! ### Normalization in a total preorder -/

/-  Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩

namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

/-! ### Comparison -/

lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩

lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)

/-  Tropical comparison principle. -/
theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

/-! ### Price extension -/

/-  Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩

/-  Tropical price extension principle. -/
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  -- The bounds follow by consistency on powers.
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _

/-! ### Special cases of extension -/

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

/-  If f preserves product, 1 and join, and reflects preorder, prices extend along f,
provided the image contains an order unit. -/
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

/-  Close upper bounds under joins. -/
inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig

/-  Suppose `r` is multiplicative (but needn't respect joins) and agrees with an old price
on old resources. We want to extend this price and stay bounded above by `r`. The key
assumption is relocation: a way `M` of moving new resources to old ones, closed under
joins, with

* transfer: if an old resource is dominated by a new one, and the latter is moved to an old
  resource, it still dominates (for the old preorder);
* each new resource can be moved cheaply: at old price at most the `r`-value.

We use this for `r` a convex combination of two prices (taking the cheaper of two movements). -/
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical

end
end
end
end

-- From the 4.36.0 mathematical port, Part084Duality.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality
section

/-!
# Dual bounds for words of tensors
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section ShortEntry

variable {x y : K} {a b : ℝ}

lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩

lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩

lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩

lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero]; positivity⟩

lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n : K) :=
  fun _ => ⟨isIntegral_intCast _,fun _ => by simpa using h⟩

lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)

end ShortEntry

section DualBound

variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}

lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he

lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩

lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..

lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi

lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi

lemma ticket_obj [Fintype X] (L : Layout S X) (t : X → K) :
    DualBound A c b (Raw.of L t).obj ↔ Tests A c b L t :=
  ⟨fun h => h _ _ _ rfl, Tests.ticket⟩

lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩

lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩

lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)

lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl

lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)

lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl

lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]

lemma DualBound.map (h : DualBound A c b x) (f : S → S') :
    DualBound (Obj.map f '' A) c b (Obj.map f x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  change DualBound _ _ _ (Raw.of (r.lay.map f) r.val).obj
  refine Tests.ticket ?_
  obtain ⟨W,hw,hA,hg⟩ := h.tests r rfl
  exact ⟨W,hw,fun w hm => ⟨_,hA w hm,rfl⟩,hg⟩

end DualBound

/-! ### Alphabet combinatorics -/

section

variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}

lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩

lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩

lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

lemma word_pow (h : x ∈ Words A m) (n : ℕ) : x^n ∈ Words A (m*n) := by
  induction n with
  | zero => rw [pow_zero,mul_zero]; exact word_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact word_mul ih h

lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g

lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩

lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih

lemma word_prod {J : Type*} (s : Finset J) (l : J → ℕ) (w : J → Obj K S)
    (h : ∀ i ∈ s, w i ∈ Words A (l i)) :
    (∏ i ∈ s, w i) ∈ Words A (∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact word_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact word_mul h.1 (ih h.2)

/-  The positive part as generators for the word monoid. -/
def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})

lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _

lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction (p := fun m x => (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators) h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g

lemma words_zero (A : Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp

lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm

lemma word_union (h : x ∈ Words (A ∪ B) m) :
    ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  refine word_induction (p := fun m x => ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j) h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩

lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    ∃ k ≤ m, m = n*k ∧ x = y^k := by
  refine word_induction (p := fun m x => ∃ k ≤ m, m = n*k ∧ x = y^k) h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩

lemma goods_of_word {U : Set (Obj K S)} (h : x ∈ Words (Packets U) m) : (m,x) ∈ Packets U := by
  refine word_induction h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨1,by simp,.refl _⟩
  · rintro m x n y ⟨a,ha,g⟩ ⟨b,hb,j⟩
    exact ⟨_,pow_add U m n ▸ Set.mul_mem_mul ha hb,g.mul j⟩

lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩

end

/-! ### Product of tickets -/

section

/-  Our weight bound. For the zero object any weight works. -/
def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)

def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c

variable {x y : Obj K S} {a b c : ℝ}

lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _

lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩

lemma Obj.Light.zero (a : ℝ) : (0 : Obj K S).Light a :=
  ⟨Raw.zero K S,rfl,1,one_ne_zero,fun i => by rw [one_mul]; exact ShortEntry.zero _⟩

lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩

lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)

lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

open NumberField in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le

private lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)

lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq

lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction (p := fun n x => x.Light (R*n)) g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b

end

/-! ### Exact-cost tickets -/

/-  DualBound at length m from a fixed finite subalphabet, passing at
every precision (for instance via an exact linear span). -/
def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x

/-  Exact fallback. -/
def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p

namespace Single

variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}

lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩

lemma one (A : Alpha K S) : Single A 0 1 0 :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,DualBound.refl word_one⟩

lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩

lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩

lemma mul (h : Single A m x p) (g : Single A n y q) :
    Single A (m+n) (x*y) (p+q) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨E,f',s',t'⟩ := g
  obtain ⟨_,_,ha⟩ := y.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D ∪ E,f.union f',Set.union_subset s s',fun c =>
    ((t _).mul (c := c) (t' _) ha (hb m)).mono ?_ le_rfl le_rfl⟩
  rintro _ ⟨_,a,_,b,rfl⟩
  exact word_mul (words_mono Set.subset_union_left a)
    (words_mono Set.subset_union_right b)

lemma word (h : x ∈ Words A m) : Single A m x 0 := by
  refine word_induction h (one _) (fun _ _ hm h => atom h hm)
    (fun _ _ _ _ h g => ?_)
  simpa using h.mul g

lemma pow (h : Single A m x p) (n : ℕ) : Single A (m*n) (x^n) (p*n) := by
  induction n with
  | zero => simpa using one A
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma powers (h : Single A m x p) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl

lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩

lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)

end Single

lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]

lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩

/-! ### Descending support on positive words -/

lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]

def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}

lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩

lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _

lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h

lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end
end

-- From the 4.36.0 mathematical port, Part093Menu.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition
section

/-!
# TensorPrice: amortized splicing and transactions

This file proves the part of the interface called `Laws.splice`,
and develops properties of transactions preparing for separation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)

/-  Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x

lemma Elastic.empty (A : Alpha K S) (r : ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
  intro N n _ x h
  cases n with
  | succ n =>
    rw [words_empty (Nat.succ_pos _)] at h
    exact h.elim
  | zero =>
    simp only [words_zero,Set.mem_singleton_iff] at h
    subst x
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)

lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) (by positivity)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N := by omega
  have hj : j ≤ N := by omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p)
      (words_mono Set.subset_union_right q)
  · rw [Nat.cast_add]
    apply le_of_eq; ring

lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he, mul_comm _ ε] at hM
  have hMp : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; linarith)
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε * M * k := by gcongr
      _ = ε * (M*k : ℕ) := by push_cast; ring
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr

lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      intro c hc ε he
      obtain ⟨D,f,s,t⟩ := ih c hc ε he
      refine ⟨D,f,s,?_⟩
      filter_upwards [t] with N t
      rintro n hn y ⟨I,fi,l,w,hl,hw,rfl,rfl⟩
      refine t _ hn _ ⟨I,fi,l,w,hl,fun i => ?_,rfl,rfl⟩
      rcases hw i with e|e
      · exact ((hl i).ne' (Prod.mk.inj e).1).elim
      · exact e
    · rw [← Set.singleton_union]
      exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf

lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity : 0 < ε/2), mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,Nat.mod N J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g : L ≤ 2 * (m * (J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2 * L + ε/2 * L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have : M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε * L := by ring

lemma rate_splice (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity : 0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl : N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)

lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩

lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate

lemma rate_of_exact (hc : Complete A) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])

lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) :
    Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩

variable {U V W : Set (Obj K S)}

lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩

lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)

lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)

lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa

/-  Scale lengths in an alphabet. -/
def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A

lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

lemma AsymptoticSpan.padded (h : AsymptoticSpan x (V ^ m)) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  obtain ⟨D,f,g,t⟩ := h (c*m) (ε*m) (by positivity)
  refine ⟨pad m D, f.image _, ?_, t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V ^ (m*n), w.Res y from
      ⟨z,by rw [pow_mul]; exact hz,r⟩
  · rw [Nat.cast_mul,mul_assoc]
  · rw [zero_add,mul_assoc,Nat.cast_mul]

lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) :
    AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)

lemma splice (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  exact ⟨J,hJ,D,f,fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le, by simpa only [one_mul]⟩

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.one : Live (1 : Set (Obj K S)) := ⟨1,rfl,one_ne_zero⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩

lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩

lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx

lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)

lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z : Obj K S} (g : (s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e, Set.image_id, pow_one] at h
  simpa using h hx _ _ g

lemma AsymptoticOrder.buy (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1) (z := x) (by rw [one_mul]; exact Obj.Res.refl _)

lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q

lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl

lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W

lemma AsymptoticOrder.mul {Z : Set (Obj K S)} (h : AsymptoticOrder U V) (g : AsymptoticOrder W Z) (l : Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) :=
  (h.mul_right W).trans (g.mul_left V) l

lemma mem_union_pow (h : x ∈ (U ∪ V)^m) :
    ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  induction m generalizing x with
  | zero => exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,u,hu,v,hv,rfl⟩ := ih a
    dsimp only
    rcases b with b|b
    · refine ⟨i+1,j,by omega,?_⟩
      rw [pow_succ,mul_right_comm u v y]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu b) hv
    · refine ⟨i,j+1,by omega,?_⟩
      rw [pow_succ,mul_assoc u v y]
      exact Set.mul_mem_mul hu (Set.mul_mem_mul hv b)

lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j)
    (((l.map f).pow i).mul ((l.map f).pow j))).run H r

/-! ### Exact sum-of-restrictions tickets -/

/-  Express x as sum of restrictions, with controlled bit count. -/
def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj

namespace Supplied

variable {p q : ℝ} {y : Obj K S}

lemma mono (h : Supplied x U p) (g : U ⊆ V) (l : p ≤ q) :
    Supplied x V q :=
  let ⟨r,e,J,f,n,b,t,j,z⟩ := h
  ⟨r,e,J,f,n,b.trans l,t,j,fun i =>
    let ⟨y,a,r⟩ := z i; ⟨y,g a,r⟩⟩

lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b

lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j * (if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩

end Supplied

lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    field_simp
    linarith
  gcongr

/-! ### Clearing a catalyst -/

/-  Purchase test with α overhead per slot for dropping a catalyst,
implemented by a bounded supply count. -/
lemma AsymptoticOrder.of_iterates {g : Obj K S} (l : Live V)
    (h : ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * ({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W : Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw : Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  apply rate_splice lw.complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd hj
  have a : AsymptoticSpan (z^k) (W^k * ({g'} : Set _)^(j*m)) := by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm _ _ m,pow_right_comm (Obj.map f '' V) _ m] at t
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    exact t _ (Set.pow_mem_pow hx) _ _ (by rw [← mul_pow]; exact r.pow _)
  obtain ⟨D,fd,sd,t⟩ := a (c*k) (ε*k) (by positivity)
  refine ⟨k,hk,pad k D,fd.image _,?_,?_⟩
  · intro n y hy hn
    obtain ⟨⟨i,v⟩,hv,e⟩ := hy
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    subst n v
    obtain ⟨u,hu,ru⟩ := sd hv
    change u ∈ (_ * _) ^ i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
    obtain ⟨x,hx,_,rfl,rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow,mul_one,zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m) * j * i := by ring
      _ ≤ (ε*d) * j * i := by gcongr
      _ = _ := by ring
  · filter_upwards [t] with n tn
    rw [one_mul,pow_mul]
    exact tn.mono (words_pad hk) (by rw [Nat.cast_mul,mul_assoc])
      (by rw [mul_assoc,← Nat.cast_mul])

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu
section

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier

namespace Menu

variable {x y : Obj K S}

instance : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

lemma ext {m n : Menu K S} (h : ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  SetLike.ext h

lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2

lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3

lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩

instance (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
instance (m : Menu K S) : Fintype m := m.finite.fintype

instance : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
instance : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
instance : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)

lemma le_iff {m n : Menu K S} : m ≤ n ↔ (m : Set (Obj K S)) ⊆ n := Iff.rfl

@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl

@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl

def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩

@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl

@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl

instance : One (Menu K S) := ⟨single 1 one_ne_zero⟩
instance : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩

lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs

instance : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩

instance : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Tropical.SupDistrib (Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩

def coeHom : Menu K S →* Set (Obj K S) := ⟨⟨SetLike.coe,rfl⟩,fun _ _ => rfl⟩

@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy
lemma pow_mem {m : Menu K S} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n :=
  Set.pow_mem_pow hx

@[simp] lemma coe_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    (↑(∏ i ∈ s, f i) : Set (Obj K S)) = ∏ i ∈ s, (f i : Set (Obj K S)) :=
  map_prod coeHom _ _

lemma single_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    single (x*y) (mul_ne_zero hx hy) = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm

/-  Site map, acting on menus. -/
def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl

lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

lemma map_sup (f : S → S') (m n : Menu K S) : map f (m ⊔ n) = map f m ⊔ map f n :=
  SetLike.coe_injective (Set.image_union ..)

lemma map_single (f : S → S') (hx : x ≠ 0) :
    map f (single x hx) = single (Obj.map f x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton

/-  Bundled-menu transactions. -/
def R (m n : Menu K S) := AsymptoticOrder (m : Set (Obj K S)) n

lemma compatible : Tropical.Compatible (R (K := K) (S := S)) where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g (live _)
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g (live _)
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)

end Menu

namespace Price

/-  Cost of a menu: maximum of the costs. -/
def pay (p : Price K S) (m : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)

lemma pay_continuous (m : Menu K S) : Continuous (fun p : Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _

variable (p : Price K S) {x : Obj K S}

lemma pay_le {m : Menu K S} {a : ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  simp [pay]

lemma le_pay {m : Menu K S} (hx : x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx

lemma pay_achieve (m : Menu K S) : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩

@[simp]
lemma pay_single (h : x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')

lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)

lemma pay_le_pay {m n : Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)

lemma pay_tx {m n : Menu K S} (h : AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))

lemma pay_mono : Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)

@[simp] lemma pay_mul (m n : Menu K S) : p.pay (m*n) = p.pay m + p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)

@[simp] lemma pay_sup (m n : Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)

/-  Prices induce tropical prices. -/
lemma tropical : Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩

@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one

@[simp] lemma pay_pow (m : Menu K S) (n : ℕ) : p.pay (m^n) = n * p.pay m :=
  p.tropical.pow _ _

lemma pay_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    p.pay (∏ i ∈ s, f i) = ∑ i ∈ s, p.pay (f i) :=
  p.tropical.prod _ _

@[simp]
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx

@[simp]
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx

@[simp]
lemma pay_zero (m : Menu K S) : (0 : Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e

lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  apply Price.ext; intro x
  by_cases h : x = 0
  · simp [h]
  · simpa using e (Menu.single x h)

end Price

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

namespace Menu
variable {v : Menu K S → ℝ} (hv : Tropical.IsPrice R v)
include hv

lemma single_le {x : Obj K S} {m : Menu K S} (hx : x ≠ 0) (h : x ∈ m) :
    v (single x hx) ≤ v m :=
  hv.mono (AsymptoticOrder.of_sub (Set.singleton_subset_iff.mpr h))

lemma achieve (m : Menu K S) :
    ∃ x ∈ m, ∃ hx, v m = v (single x hx) := by
  let T := {x : m // (x : Obj K S) ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : T := ⟨⟨_,hy⟩,y0⟩
  have : Nonempty T := ⟨y'⟩
  let f : T → Menu K S := fun x => single x.1 x.2
  let n := Finset.univ.sup' Finset.univ_nonempty f
  have mem (z : T) : (z.1 : Obj K S) ∈ n := by
    have le : f z ≤ n := Finset.le_sup' f (Finset.mem_univ _)
    exact le (Set.mem_singleton _)
  have r : R m n := Dominated.tx (by
    intro x hx
    by_cases z : x = 0
    · subst x; exact ⟨_,mem y', Obj.Res.zero _⟩
    · exact ⟨_,mem ⟨⟨_,hx⟩,z⟩,Obj.Res.refl _⟩)
  have k := hv.mono r
  dsimp only [n] at k
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v ∘ f)
  exact ⟨_, x.1.2, x.2, le_antisymm (k.trans e.le) (single_le hv _ x.1.2)⟩

end Menu

/-  Every tropical price is given by a price. -/
lemma Price.of_tropical {v : Menu K S → ℝ} (hv : Tropical.IsPrice Menu.R v) :
    ∃ p : Price K S, v = p.pay := by
  let f := fun x : Obj K S => if h : x ≠ 0 then v (Menu.single x h) else 0
  have z : f 0 = 0 := dite_eq_right (not_not.mpr rfl)
  have s {x} (h : x ≠ 0) : f x = v (Menu.single x h) := dite_eq_left h
  have nn (x) : 0 ≤ f x := by
    by_cases h : x = 0
    · rw [h,z]
    · rw [s h]
      exact hv.nonneg Menu.compatible _
  have hf : IsPrice f := {
    zero := z
    nonneg := nn
    mul := by
      intro x y hx hy
      rw [s hx,s hy,s (mul_ne_zero hx hy),Menu.single_mul,hv.mul]
    res := by
      intro x y h
      by_cases hy : y = 0
      · rw [hy,z]; exact nn x
      rw [s hy,s (h.ne hy)]
      exact hv.mono (Dominated.tx (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,h⟩))
    tx := by
      intro x V hf hl t
      let n : Menu K S := ⟨V,hf,hl⟩
      obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv n
      refine ⟨y,hy,?_⟩
      by_cases hx : x = 0
      · rw [hx,z]; exact nn y
      rw [s hx,s zy,←e]
      exact hv.mono t
  }
  let p : Price K S := ⟨f,hf⟩
  refine ⟨p, funext (fun m => ?_)⟩
  apply le_antisymm
  · obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
    rw [e,← s zx]
    exact p.le_pay hx
  · obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
    exact e.le.trans ((s zx).le.trans (Menu.single_le hv zx hx))

lemma Menu.compare_of_unit {g : Obj K S} (hg : g ≠ 0)
    (hu : Tropical.IsPowerUnit Menu.R (Menu.single g hg))
    {m n : Menu K S} (h : ∀ p : Price K S, p.pay m ≤ p.pay n) :
    AsymptoticOrder (m : Set (Obj K S)) n := by
  refine AsymptoticOrder.of_iterates (g := g) n.live (fun d _ => ?_)
  exact Menu.compatible.iterates (x := m) (y := n) hu (fun v hv => by
    obtain ⟨p,rfl⟩ := Price.of_tropical hv
    exact h p) d

/-  High-level API when the power order unit is available (finite sites). -/
lemma Menu.tx_iff [Laws] [Finite S] [Nonempty S] (m n : Menu K S) :
    AsymptoticOrder (m : Set (Obj K S)) n ↔ ∀ p : Price K S, p.pay m ≤ p.pay n :=
  ⟨fun h p => p.pay_tx h, fun h =>
    Laws.compare _ _ m.finite m.live n.finite n.live
      (fun p => p.pay_le_pay.mp (h p))⟩

lemma Price.pay_sup' {J : Type*} (p : Price K S) {s : Finset J} (hs : s.Nonempty)
    (f : J → Menu K S) :
    p.pay (s.sup' hs f) = s.sup' hs (p.pay ∘ f) :=
  Finset.apply_sup'_eq_sup'_comp _ _ p.pay_sup

lemma Menu.mem_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty)
    {f : J → Menu K S} {x : Obj K S} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s, x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx

/-  Site motion for a menu. Absolute value / reverse bounds may require
distance symmetry. -/
lemma Menu.motion [Laws] [Fintype S] (m : Menu K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p.pay (Menu.map f m) ≤ p.pay (Menu.map g m) + (∑ i, p.d (f i) (g i)) * C := by
  choose C nn h using fun x : m => obj_motion (x : Obj K S)
  obtain ⟨x,hx⟩ := Finite.exists_max C
  refine ⟨_,nn x,fun p f g => p.pay_le.mpr ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (h ⟨y,hy⟩ p f g).trans (add_le_add
    (p.le_pay (mem_map.mpr ⟨_,hy,rfl⟩))
    (mul_le_mul_of_nonneg_left (hx _) (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..))))

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end
end

