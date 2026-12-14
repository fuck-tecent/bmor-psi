import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- OAI/RingTheory/LogValuation/Basic.lean
section
section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure LogValuation (A Γ : Type*) [CommRing A] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  toFun : A → WithBot Γ
  map_zero' : toFun 0 = ⊥
  map_one' : toFun 1 = 0
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y
  map_add' : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)

namespace LogValuation

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : FunLike (LogValuation A Γ) A (WithBot Γ) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ext {v w : LogValuation A Γ} : (∀ x, v x = w x) → v = w := DFunLike.ext _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem toFun_eq_coe : v.toFun = v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem coe_mk (f : A → WithBot Γ) (h i j l) :
    ⇑(mk f h i j l) = f := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : PartialOrder (LogValuation A Γ) := .lift (⇑) DFunLike.coe_injective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_def {v w : LogValuation A Γ} : v ≤ w ↔ ∀ x, v x ≤ w x := Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] protected theorem map_zero : v 0 = ⊥ := v.map_zero'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] protected theorem map_one : v 1 = 0 := v.map_one'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] protected theorem map_mul (x y) : v (x * y) = v x + v y := v.map_mul' x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_add (x y) : v (x + y) ≤ max (v x) (v y) := v.map_add' x y

class Faithful : Prop where
  eq_bot_iff' {x : A} : v x = ⊥ ↔ x = 0

class Trivial (k : Type*) [Field k] [Algebra k A] : Prop where
  eq_zero' (c : k) : c ≠ 0 → v (algebraMap k A c) = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def value (x : A) : Γ := (v x).unbotD 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def toValuation : Valuation A Γᵐ⁰ where
  toFun := v
  map_one' := v.map_one
  map_zero' := v.map_zero
  map_mul' := v.map_mul
  map_add_le_max' := v.map_add

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def ofValuation (w : Valuation A Γᵐ⁰) : LogValuation A Γ where
  toFun := w
  map_zero' := w.map_zero
  map_one' := w.map_one
  map_mul' := w.map_mul
  map_add' := w.map_add

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem of_toValuation : ofValuation v.toValuation = v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem to_ofValuation (w : Valuation A Γᵐ⁰) : (ofValuation w).toValuation = w := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def comap (f : B →+* A) : LogValuation B Γ where
  toFun := fun x => v (f x)
  map_zero' := by rw [map_zero, v.map_zero]
  map_one' := by rw [map_one, v.map_one]
  map_mul' x y := by rw [map_mul, v.map_mul]
  map_add' x y := by rw [map_add]; exact v.map_add _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem comap_apply (f : B →+* A) (x : B) : (v.comap f) x = v (f x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def map (f : Γ →+o Δ) : LogValuation A Δ where
  toFun := fun x => WithBot.map f (v x)
  map_zero' := by rw [v.map_zero, WithBot.map_bot]
  map_one' := by rw [v.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  map_mul' x y := by rw [v.map_mul, WithBot.map_add]
  map_add' x y := by
    have h := (OrderHomClass.monotone f).withBot_map
    exact (h (v.map_add x y)).trans_eq (h.map_max)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem map_apply (f : Γ →+o Δ) (x : A) : v.map f x = WithBot.map f (v x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem eq_bot_iff [v.Faithful] : v x = ⊥ ↔ x = 0 := Faithful.eq_bot_iff'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne_bot_iff [v.Faithful] : v x ≠ ⊥ ↔ x ≠ 0 := v.eq_bot_iff.not

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne_bot [v.Faithful] (h : x ≠ 0) : v x ≠ ⊥ := v.ne_bot_iff.mpr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne_zero_of_apply_eq_zero (h : v x = 0) : x ≠ 0 := by
  rintro rfl
  exact WithBot.coe_ne_bot (h.symm.trans v.map_zero)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ne_bot_of_isUnit (h : IsUnit x) : v x ≠ ⊥ :=
  (h.map v.toValuation).ne_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance (w : LogValuation k Γ) : w.Faithful where
  eq_bot_iff' := w.toValuation.zero_iff

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] protected theorem map_neg (x : A) : v (-x) = v x := v.toValuation.map_neg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_sub (x y : A) : v (x - y) ≤ max (v x) (v y) :=
  v.toValuation.map_sub _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sub_swap (x y : A) : v (x - y) = v (y - x) := v.toValuation.map_sub_swap _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_add_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x + y) ≤ b :=
  v.toValuation.map_add_le hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_add_lt (hx : v x < b) (hy : v y < b) : v (x + y) < b :=
  v.toValuation.map_add_lt hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sub_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x - y) ≤ b :=
  v.toValuation.map_sub_le hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sub_lt (hx : v x < b) (hy : v y < b) : v (x - y) < b :=
  v.toValuation.map_sub_lt hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_add_eq_of_lt_right (h : v x < v y) : v (x + y) = v y :=
  v.toValuation.map_add_eq_of_lt_right h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_add_eq_of_lt_left (h : v y < v x) : v (x + y) = v x :=
  v.toValuation.map_add_eq_of_lt_left h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sub_eq_of_lt_right (h : v x < v y) : v (x - y) = v y :=
  v.toValuation.map_sub_eq_of_lt_right h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sub_eq_of_lt_left (h : v y < v x) : v (x - y) = v x :=
  v.toValuation.map_sub_eq_of_lt_left h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_add_of_distinct_val (h : v x ≠ v y) : v (x + y) = max (v x) (v y) :=
  v.toValuation.map_add_of_distinct_val h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_eq_of_sub_lt (h : v (y - x) < v x) : v y = v x :=
  v.toValuation.map_eq_of_sub_lt h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] protected theorem map_pow (x : A) (n : ℕ) : v (x ^ n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, succ_nsmul, v.map_mul, ih]

section
variable {ι : Type*} {s : Finset ι} {f : ι → A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sum_le (h : ∀ i ∈ s, v (f i) ≤ b) : v (∑ i ∈ s, f i) ≤ b :=
  v.toValuation.map_sum_le h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sum_lt (hb : b ≠ ⊥) (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b :=
  v.toValuation.map_sum_lt hb h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sum_eq_of_lt {j : ι} (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → v (f i) < v (f j)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.toValuation.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
  exact h i hi (by simpa using hj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_prod (f : ι → A) (s : Finset ι) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq_value_of_ne_bot (h : v x ≠ ⊥) : v x = v.value x := by
  unfold value
  generalize v x = y at *
  cases y <;> simp_all

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq_value [v.Faithful] (h : x ≠ 0) : v x = v.value x :=
  v.eq_value_of_ne_bot (v.ne_bot h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_value (x : A) : v x ≤ v.value x := by
  by_cases h : v x = ⊥
  · rw [h]; exact bot_le
  exact (v.eq_value_of_ne_bot h).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_eq (h : v x = g) : v.value x = g := by
  unfold value
  rw [h]
  exact WithBot.unbotD_coe _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_zero : v.value 0 = 0 := by simp [value]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_one : v.value 1 = 0 := v.value_eq v.map_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_neg (x : A) : v.value (-x) = v.value x := by simp [value]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_mul_of_ne_bot (hx : v x ≠ ⊥) (hy : v y ≠ ⊥) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_eq (by rw [v.map_mul, v.eq_value_of_ne_bot hx, v.eq_value_of_ne_bot hy,
                      WithBot.coe_add])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_mul [v.Faithful] (hx : x ≠ 0) (hy : y ≠ 0) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_mul_of_ne_bot (v.ne_bot hx) (v.ne_bot hy)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_eq_log (x : A) : v.value x = (v.toValuation x).log := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_pow (x : A) (n : ℕ) : v.value (x ^ n) = n • v.value x := by
  rw [v.value_eq_log, v.value_eq_log, map_pow, WithZero.log_pow]

section
variable (w : LogValuation k Γ) {a c : k}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_inv (a : k) : w.value (a⁻¹) = -w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_inv₀, WithZero.log_inv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_div (ha : a ≠ 0) (hc : c ≠ 0) : w.value (a / c) = w.value a - w.value c := by
  rw [div_eq_mul_inv, w.value_mul ha (inv_ne_zero hc), value_inv, sub_eq_add_neg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_zpow (a : k) (n : ℤ) : w.value (a ^ n) = n • w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_zpow₀, WithZero.log_zpow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_inv (ha : a ≠ 0) : w (a⁻¹) = ↑(-w.value a) := by
  rw [w.eq_value (inv_ne_zero ha), value_inv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_div (a : k) (hc : c ≠ 0) :
    w (a / c) = w a + ↑(-w.value c) := by
  rw [div_eq_mul_inv, w.map_mul, w.map_inv hc]

end

section
variable [Algebra k A] [v.Trivial k]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem trivial {c : k} (hc : c ≠ 0) : v (algebraMap k A c) = 0 :=
  Trivial.eq_zero' _ hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trivial_le (c : k) : v (algebraMap k A c) ≤ 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.trivial hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem value_algebraMap (c : k) : v.value (algebraMap k A c) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  exact v.value_eq (v.trivial hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_smul {c : k} (hc : c ≠ 0) (x : A) : v (c • x) = v x := by
  rw [Algebra.smul_def, v.map_mul, v.trivial hc, zero_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
protected theorem map_smul_le (c : k) (x : A) : v (c • x) ≤ v x := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.map_smul hc]

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem comap_id : v.comap (.id A) = v := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem comap_comap (f : B →+* A) (g : C →+* B) :
    (v.comap f).comap g = v.comap (f.comp g) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem comap_value (f : B →+* A) (x : B) : (v.comap f).value x = v.value (f x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem faithful_comap [v.Faithful] (f : B →+* A) (hf : Function.Injective f) :
    (v.comap f).Faithful where
  eq_bot_iff' := v.eq_bot_iff.trans (map_eq_zero_iff f hf)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trivial_comap (k : Type*) [Field k] [Algebra k A] [Algebra k B] [v.Trivial k]
    (f : B →+* A) (hf : ∀ c, f (algebraMap k B c) = algebraMap k A c) :
    (v.comap f).Trivial k where
  eq_zero' c hc := by rw [comap_apply, hf, v.trivial hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A] [v.Trivial k] :
    (v.comap (algebraMap B A)).Trivial k :=
  v.trivial_comap k _ (fun c => (IsScalarTower.algebraMap_apply k B A c).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem comap_mono (f : B →+* A) : Monotone (fun v : LogValuation A Γ => v.comap f) :=
  fun _ _ h x => h (f x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem map_id : v.map (.id Γ) = v := by
  apply LogValuation.ext
  intro x
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_map (f : Γ →+o Δ) (g : Δ →+o Ω) :
    (v.map f).map g = v.map (g.comp f) := by
  apply LogValuation.ext
  intro x
  exact WithBot.map_map _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem map_value (f : Γ →+o Δ) (x : A) : (v.map f).value x = f (v.value x) := by
  simp only [value, map_apply]
  cases v x <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [v.Faithful] (f : Γ →+o Δ) : (v.map f).Faithful where
  eq_bot_iff' := WithBot.map_eq_bot_iff.trans v.eq_bot_iff

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [Algebra k A] [v.Trivial k] (f : Γ →+o Δ) : (v.map f).Trivial k where
  eq_zero' c hc := by simp [v.trivial hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_mono (f : Γ →+o Δ) : Monotone (fun v : LogValuation A Γ => v.map f) :=
  fun _ _ h x => (OrderHomClass.monotone f).withBot_map (h x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_comap (f : Γ →+o Δ) (g : B →+* A) :
    (v.map f).comap g = (v.comap g).map f := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_le_of_le {v w : LogValuation A Γ} (h : v ≤ w) (hx : v x ≠ ⊥) :
    v.value x ≤ w.value x :=
  WithBot.coe_le_coe.mp ((v.eq_value_of_ne_bot hx).symm.le.trans ((h x).trans (w.le_value x)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem faithful_of_le {v w : LogValuation A Γ} [v.Faithful] (h : v ≤ w) : w.Faithful where
  eq_bot_iff' := ⟨fun hx => v.eq_bot_iff.mp (bot_unique ((h _).trans hx.le)), by
    rintro rfl; exact w.map_zero⟩

end LogValuation

end

namespace LogValuation

variable {A Γ k : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_of_mem_range {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
    {f : Γ →+o Δ} (hf : StrictMono f) (w : LogValuation A Δ)
    (h : ∀ x, w.value x ∈ Set.range f) :
    ∃ v : LogValuation A Γ, v.map f = w := by
  have hm := hf.withBot_map
  have H (x : A) : ∃ a, WithBot.map f a = w x := by
    by_cases hx : w x = ⊥
    · exact ⟨⊥, hx.symm⟩
    obtain ⟨a, ha⟩ := h x
    exact ⟨a, by rw [WithBot.map_coe, ha, ← w.eq_value_of_ne_bot hx]⟩
  choose u hu using H
  refine ⟨⟨u, ?_, ?_, ?_, ?_⟩, ext (fun x => hu x)⟩
  · apply hm.injective
    rw [hu, w.map_zero, WithBot.map_bot]
  · apply hm.injective
    rw [hu, w.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  · intro x y
    apply hm.injective
    rw [hu, w.map_mul, WithBot.map_add, hu, hu]
  · intro x y
    apply hm.le_iff_le.mp
    rw [hu, hm.monotone.map_max, hu, hu]
    exact w.map_add x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_eq_of_eq {B : Type*} [CommRing B] {v : LogValuation A Γ} {w : LogValuation B Γ}
    {x : A} {y : B} (h : v x = w y) : v.value x = w.value y :=
  congrArg (WithBot.unbotD 0) h

variable (v w : LogValuation A Γ) {x : A} {c : Γ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_prod_of_ne_bot {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≠ ⊥) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_eq (by
    rw [v.map_prod, WithBot.coe_sum]
    exact Finset.sum_congr rfl fun i hi => v.eq_value_of_ne_bot (h i hi))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_smul [Algebra k A] [v.Trivial k] {c : k} (hc : c ≠ 0) (x : A) :
    v.value (c • x) = v.value x :=
  value_eq_of_eq (v.map_smul hc x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_nonpos_iff : v.value x ≤ 0 ↔ v x ≤ 0 := by
  unfold value
  cases v x <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_pos_iff : 0 < v.value x ↔ 0 < v x := by
  rw [← not_le, value_nonpos_iff, not_le]

variable [v.Faithful] [w.Faithful]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_prod {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ≠ 0) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_prod_of_ne_bot fun _ hi => v.ne_bot (h _ hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_le_value_add_iff (hc : 0 ≤ c) :
    v.value x ≤ w.value x + c ↔ v x ≤ w x + ↑c := by
  by_cases hx : x = 0
  · simp [hx, hc]
  rw [v.eq_value hx, w.eq_value hx, ← WithBot.coe_add, WithBot.coe_le_coe]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_le_value_iff (x : A) : v.value x ≤ w.value x ↔ v x ≤ w x := by
  simpa using v.value_le_value_add_iff w (x := x) le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_lt_value_iff (x : A) : v.value x < w.value x ↔ v x < w x := by
  rw [← not_le, value_le_value_iff, not_le]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem value_eq_value_iff (x : A) : v.value x = w.value x ↔ v x = w x := by
  rw [le_antisymm_iff, value_le_value_iff, value_le_value_iff, ← le_antisymm_iff]

end LogValuation

end OAI.RingTheory
end
end

-- OAI/RingTheory/LogValuation/Gauss.lean
section
section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

namespace MonoidGauss

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def weightedSup (p : AddMonoidAlgebra A M) : WithBot Γ :=
  p.coeff.support.sup fun i => v (p.coeff i) + ↑(w i)

variable {p : AddMonoidAlgebra A M}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem term_le (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ weightedSup v w p := by
  by_cases h : i ∈ p.coeff.support
  · exact Finset.le_sup (f := fun i => v (p.coeff i) + ↑(w i)) h
  · simp [Finsupp.notMem_support_iff.mp h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_term_eq_weightedSup (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = weightedSup v w p := by
  have hn := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _ hn (fun i => v (p.coeff i) + ↑(w i))
  exact ⟨i, hi, h.symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_of_terms (h : ∀ i, v (p.coeff i) + ↑(w i) ≤ b) :
    weightedSup v w p ≤ b :=
  Finset.sup_le fun i _ => h i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weightedSup_single (i : M) (x : A) :
    weightedSup v w (single i x) = v x + ↑(w i) := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun j => ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst j; exact le_rfl
    · simp
  · simpa using term_le v w (single i x) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weightedSup_zero : weightedSup v w 0 = ⊥ := by
  simp [weightedSup]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_sum_shift_le {ι : Type*} {f : ι → A} {s : Finset ι} {g : WithBot Γ}
    (h : ∀ i ∈ s, v (f i) + g ≤ b) : v (∑ i ∈ s, f i) + g ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mul_term (p q : AddMonoidAlgebra A M) {i j t : M} (h : i + j = t) :
    v (p.coeff i * q.coeff j) + ↑(w t) =
      (v (p.coeff i) + ↑(w i)) + (v (q.coeff j) + ↑(w j)) := by
  rw [← h, v.map_mul, map_add, WithBot.coe_add, add_add_add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem weightedSup_mul [UniqueSums M] (p q : AddMonoidAlgebra A M) :
    weightedSup v w (p * q) = weightedSup v w p + weightedSup v w q := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun t => ?_
    rw [coeff_mul]
    unfold Finsupp.sum
    refine map_sum_shift_le v fun i _ => map_sum_shift_le v fun j _ => ?_
    dsimp only
    split
    · next h =>
        rw [mul_term v w p q h]
        exact add_le_add (term_le ..) (term_le ..)
    · simp
  by_cases hb : weightedSup v w p + weightedSup v w q = ⊥
  · exact hb.le.trans bot_le
  obtain ⟨hp, hq⟩ := WithBot.add_ne_bot.mp hb
  let top (r : AddMonoidAlgebra A M) := r.coeff.support.filter
    fun i => v (r.coeff i) + ↑(w i) = weightedSup v w r
  have ne {r : AddMonoidAlgebra A M} (hr : weightedSup v w r ≠ ⊥) :
      (top r).Nonempty := by
    have hr' : r ≠ 0 := fun h => hr (h ▸ weightedSup_zero ..)
    obtain ⟨i, hi⟩ := exists_term_eq_weightedSup v w hr'
    exact ⟨i, Finset.mem_filter.mpr hi⟩
  obtain ⟨a, ha, b, hb', hu⟩ := UniqueSums.uniqueAdd_of_nonempty (ne hp) (ne hq)
  obtain ⟨haMem, haEq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbMem, hbEq⟩ := Finset.mem_filter.mp hb'
  have he := mul_term v w p q (rfl : a + b = _)
  rw [haEq, hbEq] at he
  have hc : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b) := by
    simp only [coeff_mul, Finsupp.sum]
    rw [← Finset.sum_product']
    refine (v.map_sum_eq_of_lt (j := (a, b)) (Finset.mem_product.mpr ⟨haMem, hbMem⟩) ?_).trans ?_
    · rintro ⟨i, j⟩ hij hne
      dsimp only
      rw [ite_eq_left rfl]
      apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := w (a + b)))).mp
      rw [he]
      split
      · next h =>
          rw [mul_term v w p q h]
          rcases (term_le v w p i).lt_or_eq with hlt | hi
          · exact lt_of_le_of_lt (add_le_add_right (term_le v w q j) _)
              (WithBot.add_lt_add_right hq hlt)
          rw [hi]
          rcases (term_le v w q j).lt_or_eq with hlt | hj
          · exact WithBot.add_lt_add_left hp hlt
          obtain ⟨iMem, jMem⟩ := Finset.mem_product.mp hij
          obtain ⟨h₁, h₂⟩ := hu
            (Finset.mem_filter.mpr ⟨iMem, hi⟩) (Finset.mem_filter.mpr ⟨jMem, hj⟩) h
          exact (hne (Prod.ext h₁ h₂)).elim
      · rw [v.map_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr hb
    · simp
  rw [← he, ← hc]
  exact term_le ..

end MonoidGauss

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def monoidGauss : LogValuation (AddMonoidAlgebra A M) Γ where
  toFun := weightedSup v w
  map_zero' := weightedSup_zero ..
  map_one' := by rw [one_def, weightedSup_single]; simp
  map_add' p q := by
    refine le_of_terms _ _ fun i => ?_
    rw [coeff_add, Finsupp.add_apply]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le_max (term_le ..) (term_le ..)
  map_mul' := weightedSup_mul v w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem monoidGauss_apply (p : AddMonoidAlgebra A M) :
    v.monoidGauss w p = p.coeff.support.sup (fun i => v (p.coeff i) + ↑(w i)) := rfl

@[simp]
theorem monoidGauss_single (i : M) (x : A) :
    v.monoidGauss w (single i x) = v x + ↑(w i) :=
  weightedSup_single ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_monoidGauss (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ v.monoidGauss w p :=
  term_le ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem monoidGauss_le_iff :
    v.monoidGauss w p ≤ b ↔ ∀ i, v (p.coeff i) + ↑(w i) ≤ b :=
  ⟨fun h i => (v.le_monoidGauss w p i).trans h, le_of_terms v w⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_mem_eq_monoidGauss (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = v.monoidGauss w p :=
  exists_term_eq_weightedSup v w hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_eq_monoidGauss (p : AddMonoidAlgebra A M) :
    ∃ i, v (p.coeff i) + ↑(w i) = v.monoidGauss w p := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨i, _, h⟩ := v.exists_mem_eq_monoidGauss w hp
  exact ⟨i, h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem monoidGauss_lt_iff :
    v.monoidGauss w p < b ↔ ∀ i, v (p.coeff i) + ↑(w i) < b := by
  refine ⟨fun h i => (v.le_monoidGauss w p i).trans_lt h, fun h => ?_⟩
  obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
  exact hi.symm.trans_lt (h i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [v.Faithful] : (v.monoidGauss w).Faithful where
  eq_bot_iff' {p} := by
    refine ⟨fun h => ?_, by rintro rfl; simp⟩
    by_contra hp
    obtain ⟨i, hi, he⟩ := v.exists_mem_eq_monoidGauss w hp
    exact WithBot.add_ne_bot.mpr ⟨v.ne_bot (Finsupp.mem_support_iff.mp hi),
      WithBot.coe_ne_bot⟩ (he.trans h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_monoidGauss' (f : Γ →+o Δ) (w' : M →+ Δ) (hw : ∀ i, f (w i) = w' i) :
    (v.monoidGauss w).map f = (v.map f).monoidGauss w' := by
  apply LogValuation.ext
  intro p
  rw [map_apply]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
    rw [← hi, WithBot.map_add, WithBot.map_coe, hw, ← map_apply]
    exact le_monoidGauss ..
  · rw [monoidGauss_le_iff]
    intro i
    rw [map_apply, ← hw, ← WithBot.map_coe, ← WithBot.map_add]
    exact (OrderHomClass.monotone f).withBot_map (le_monoidGauss ..)

end Monoid

section Polynomial

open Polynomial

variable (g : Γ) {p : A[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def gauss : LogValuation A[X] Γ :=
  (v.monoidGauss (multiplesHom Γ g)).comap (toFinsuppIso A).toRingHom

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gauss_apply (p : A[X]) :
    v.gauss g p = p.support.sup fun i => v (p.coeff i) + ↑(i • g) := rfl

@[simp]
theorem gauss_monomial (i : ℕ) (x : A) :
    v.gauss g (monomial i x) = v x + ↑(i • g) :=
  v.monoidGauss_single (multiplesHom Γ g) i x

@[simp]
theorem gauss_C (x : A) : v.gauss g (C x) = v x := by
  simpa using v.gauss_monomial g 0 x

@[simp]
theorem gauss_X : v.gauss g X = ↑g := by
  simpa only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one,
    one_smul, v.map_one, zero_add] using v.gauss_monomial g 1 1

@[simp]
theorem comap_gauss_C : (v.gauss g).comap C = v :=
  LogValuation.ext fun x => v.gauss_C g x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_gauss (p : A[X]) (i : ℕ) :
    v (p.coeff i) + ↑(i • g) ≤ v.gauss g p :=
  v.le_monoidGauss (multiplesHom Γ g) p.toFinsupp i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gauss_le_iff :
    v.gauss g p ≤ b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) ≤ b :=
  v.monoidGauss_le_iff (multiplesHom Γ g) (p := p.toFinsupp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gauss_lt_iff :
    v.gauss g p < b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) < b :=
  v.monoidGauss_lt_iff (multiplesHom Γ g) (p := p.toFinsupp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_mem_eq_gauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_mem_eq_monoidGauss (multiplesHom Γ g) (p := p.toFinsupp) hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_eq_gauss (p : A[X]) :
    ∃ i : ℕ, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_eq_monoidGauss (multiplesHom Γ g) p.toFinsupp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [v.Faithful] : (v.gauss g).Faithful :=
  (v.monoidGauss (multiplesHom Γ g)).faithful_comap _ (toFinsuppIso A).injective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [Algebra k A] [v.Trivial k] : (v.gauss g).Trivial k where
  eq_zero' x hx := by
    change v.gauss g (C (algebraMap k A x)) = 0
    rw [gauss_C, v.trivial hx]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_gauss_iff {w : LogValuation A[X] Γ} :
    w ≤ v.gauss g ↔ w.comap C ≤ v ∧ w X ≤ ↑g := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (gauss_C ..), (h X).trans_eq (gauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [← sum_monomial_eq p]
    rw [sum]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_gauss g p i)
    rw [← C_mul_X_pow_eq_monomial, w.map_mul, w.map_pow, WithBot.coe_nsmul]
    exact add_le_add (hc _) (nsmul_le_nsmul_right hx _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gauss_mono {v w : LogValuation A Γ} {g h : Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.gauss g ≤ w.gauss h := by
  rw [le_gauss_iff, comap_gauss_C, gauss_X]
  exact ⟨hvw, WithBot.coe_le_coe.mpr hgh⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_gauss (f : Γ →+o Δ) : (v.gauss g).map f = (v.map f).gauss (f g) := by
  have h := v.map_monoidGauss' (multiplesHom Γ g) f (multiplesHom Δ (f g))
    (fun i => map_nsmul f i g)
  unfold gauss
  rw [← map_comap, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem gauss_map (f : B →+* A) (p : B[X]) :
    v.gauss g (p.map f) = (v.comap f).gauss g p := by
  apply le_antisymm
  · rw [gauss_le_iff]
    intro i
    rw [Polynomial.coeff_map]
    exact (v.comap f).le_gauss g p i
  · rw [gauss_le_iff]
    intro i
    rw [comap_apply, ← Polynomial.coeff_map]
    exact v.le_gauss g (p.map f) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem aeval_le_gauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : B} (hx : w x ≤ ↑g) (p : A[X]) :
    w (aeval x p) ≤ v.gauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.gauss g := by
    rw [le_gauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end Polynomial

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def mvGauss : LogValuation (MvPolynomial σ A) Γ :=
  v.monoidGauss (Finsupp.weight g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mvGauss_apply (p : MvPolynomial σ A) :
    v.mvGauss g p = p.support.sup fun i => v (p.coeff i) + ↑(Finsupp.weight g i) := rfl

@[simp]
theorem mvGauss_monomial (i : σ →₀ ℕ) (x : A) :
    v.mvGauss g (monomial i x) = v x + ↑(Finsupp.weight g i) :=
  v.monoidGauss_single (Finsupp.weight g) i x

@[simp]
theorem mvGauss_C (x : A) : v.mvGauss g (C x) = v x := by
  simpa using v.mvGauss_monomial g 0 x

@[simp]
theorem mvGauss_X (i : σ) : v.mvGauss g (X i) = ↑(g i) := by
  rw [X, mvGauss_monomial, Finsupp.weight_single, one_smul, v.map_one, zero_add]

@[simp]
theorem comap_mvGauss_C : (v.mvGauss g).comap C = v :=
  LogValuation.ext fun x => v.mvGauss_C g x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_mvGauss (p : MvPolynomial σ A) (i : σ →₀ ℕ) :
    v (p.coeff i) + ↑(Finsupp.weight g i) ≤ v.mvGauss g p :=
  v.le_monoidGauss (Finsupp.weight g) p i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mvGauss_le_iff :
    v.mvGauss g p ≤ b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) ≤ b :=
  v.monoidGauss_le_iff (Finsupp.weight g) (p := p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mvGauss_lt_iff :
    v.mvGauss g p < b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) < b :=
  v.monoidGauss_lt_iff (Finsupp.weight g) (p := p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_mem_eq_mvGauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_mem_eq_monoidGauss (Finsupp.weight g) (p := p) hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_eq_mvGauss (p : MvPolynomial σ A) :
    ∃ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_eq_monoidGauss (Finsupp.weight g) p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [v.Faithful] : (v.mvGauss g).Faithful :=
  inferInstanceAs (v.monoidGauss (M := σ →₀ ℕ) (Finsupp.weight g)).Faithful

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [Algebra k A] [v.Trivial k] : (v.mvGauss g).Trivial k where
  eq_zero' x hx := by
    change v.mvGauss g (C (algebraMap k A x)) = 0
    rw [mvGauss_C, v.trivial hx]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem le_mvGauss_iff {w : LogValuation (MvPolynomial σ A) Γ} :
    w ≤ v.mvGauss g ↔ w.comap C ≤ v ∧ ∀ i, w (X i) ≤ ↑(g i) := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (mvGauss_C ..), fun i => (h (X i)).trans_eq (mvGauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [as_sum p]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_mvGauss g p i)
    rw [monomial_eq, w.map_mul]
    refine add_le_add (hc _) ?_
    rw [Finsupp.prod, w.map_prod, Finsupp.weight_apply, Finsupp.sum]
    generalize i.support = s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, w.map_pow,
        WithBot.coe_add, WithBot.coe_nsmul]
      exact add_le_add (nsmul_le_nsmul_right (hx j) _) ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mvGauss_mono {v w : LogValuation A Γ} {g h : σ → Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.mvGauss g ≤ w.mvGauss h := by
  rw [le_mvGauss_iff, comap_mvGauss_C]
  refine ⟨hvw, fun i => ?_⟩
  rw [mvGauss_X]
  exact WithBot.coe_le_coe.mpr (hgh i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem map_mvGauss (f : Γ →+o Δ) : (v.mvGauss g).map f = (v.map f).mvGauss (f ∘ g) := by
  refine v.map_monoidGauss' (M := σ →₀ ℕ) (Finsupp.weight g) f
    (Finsupp.weight (f ∘ g)) fun i => ?_
  change f (Finsupp.weight g i) = Finsupp.weight (f ∘ g) i
  simp [Finsupp.weight_apply, Finsupp.sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mvGauss_map (f : B →+* A) (p : MvPolynomial σ B) :
    v.mvGauss g (MvPolynomial.map f p) = (v.comap f).mvGauss g p := by
  apply le_antisymm
  · rw [mvGauss_le_iff]
    intro i
    have eqc : MvPolynomial.coeff i (MvPolynomial.map f p) = f (MvPolynomial.coeff i p) := MvPolynomial.coeff_map f p i
    rw [eqc]
    exact (v.comap f).le_mvGauss g p i
  · rw [mvGauss_le_iff]
    intro i
    have eqc : MvPolynomial.coeff i (MvPolynomial.map f p) = f (MvPolynomial.coeff i p) := MvPolynomial.coeff_map f p i
    rw [comap_apply, ← eqc]
    exact v.le_mvGauss g (MvPolynomial.map f p) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem aeval_le_mvGauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : σ → B}
    (hx : ∀ i, w (x i) ≤ ↑(g i)) (p : MvPolynomial σ A) :
    w (aeval x p) ≤ v.mvGauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.mvGauss g := by
    rw [le_mvGauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end MvPolynomial

end

end OAI.RingTheory.LogValuation
end
end

-- OAI/RingTheory/LogValuation/Extension.lean
section
section

open OAI.RingTheory

variable {K L Γ Δ : Type*}
  [Field K] [Field L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

namespace OAI.RingTheory.LogValuation

section

open ValuationSubring

open IsLocalRing

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_subring_with_center {A : Type*} [CommRing A] (f : A →+* K)
    (P : Ideal A) [P.IsPrime] (h : RingHom.ker f ≤ P) :
    ∃ S : ValuationSubring K, (∀ x, f x ∈ S) ∧ (∀ x, f x ∈ S.nonunits ↔ x ∈ P) := by
  have hu : ∀ y : P.primeCompl, IsUnit (f y) :=
    fun y => isUnit_iff_ne_zero.mpr fun hy => y.property (h (RingHom.mem_ker.mpr hy))
  let g : Localization.AtPrime P →+* K := IsLocalization.lift hu
  have hfg (x) : g (algebraMap A _ x) = f x := IsLocalization.lift_eq hu _
  obtain ⟨S, hg, hg'⟩ := exists_factor_valuationRing g
  let φ : Localization.AtPrime P →+* S := g.codRestrict S hg
  have hφ : IsLocalHom φ := hg'
  refine ⟨S, fun x => hfg x ▸ (hg _ : g _ ∈ S), fun x => ?_⟩
  rw [← hfg]
  change ((φ _ : S) : K) ∈ S.nonunits ↔ _
  rw [coe_mem_nonunits_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime P) P x]
  simp [mem_maximalIdeal]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_subring_extension (R : ValuationSubring K) (f : K →+* L) :
    ∃ S : ValuationSubring L, S.comap f = R := by
  obtain ⟨S, h, h'⟩ := exists_subring_with_center (f.comp R.subtype) (maximalIdeal R)
    (by
      have h : Function.Injective (f.comp R.subtype) := f.injective.comp R.subtype_injective
      rw [RingHom.injective_iff_ker_eq_bot] at h
      rw [h]; exact bot_le)
  refine ⟨S, ValuationSubring.ext _ _ fun x => ⟨fun hx => ?_, fun hR => h ⟨x, hR⟩⟩⟩
  by_contra hxR
  have hinv := R.inv_mem_nonunits_iff.mpr (Or.inr hxR)
  obtain ⟨hx', hx''⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hinv
  have hf : f x⁻¹ ∈ S.nonunits := (h' _).mpr hx''
  rw [map_inv₀, inv_mem_nonunits_iff] at hf
  have heq := f.injective ((hf.resolve_right (not_not.mpr hx)).trans (map_zero f).symm)
  exact hxR (heq ▸ R.zero_mem)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
noncomputable def ofSubring (S : ValuationSubring K) :
    LogValuation K (Additive S.ValueGroupˣ) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  LogValuation.ofValuation (S.valuation.map ⟨e.toMonoidWithZeroHom, OrderHomClass.monotone e⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofSubring_surjective (S : ValuationSubring K) :
    Function.Surjective (ofSubring S) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  e.toEquiv.surjective.comp S.valuation_surjective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofSubring_le_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x ≤ 0 ↔ x ∈ S := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) ≤ 1 ↔ _
  rw [← map_one e, map_le_map_iff, S.valuation_le_one_iff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem ofSubring_lt_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x < 0 ↔ x ∈ S.nonunits := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) < 1 ↔ _
  rw [← map_one e, map_lt_map_iff]
  rfl

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_max_tie {A ι : Type*} [CommRing A] [LinearOrder ι]
    (v : LogValuation A Γ) {s : Finset ι} {f : ι → A}
    (h : ∃ k ∈ s, v (∑ i ∈ s, f i) < v (f k)) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ v (f i) = v (f j) ∧ ∀ k ∈ s, v (f k) ≤ v (f i) := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain ⟨i, hi, hi'⟩ := s.exists_max_image (fun x => v (f x)) ⟨k, hk⟩
  have hni : ¬ ∀ j ∈ s, j ≠ i → v (f j) < v (f i) :=
    fun h => (hlt.trans_le (hi' k hk)).ne (v.map_sum_eq_of_lt hi h)
  push Not at hni
  obtain ⟨j, hj, hji, hj'⟩ := hni
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hj, i, hi, h, le_antisymm (hi' _ hj) hj', fun _ hk => (hi' _ hk).trans hj'⟩
  · exact ⟨i, hi, j, hj, h, le_antisymm hj' (hi' _ hj), hi'⟩

open Polynomial

variable [Algebra K L]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_nsmul_value_of_root (w : LogValuation L Δ) {p : K[X]} (hp : p ≠ 0)
    {x : L} (hx : x ≠ 0) (h : aeval x p = 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ p.natDegree ∧
      ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  rw [aeval_def, eval₂_eq_sum, sum_def] at h
  have hc {i} (hi : i ∈ p.support) : algebraMap K L (p.coeff i) ≠ 0 :=
    fun he => (mem_support_iff.mp hi) ((algebraMap K L).injective (he.trans (map_zero _).symm))
  obtain ⟨i, hi, j, hj, hij, heq, -⟩ := w.exists_max_tie (s := p.support)
    (f := fun i => algebraMap K L (p.coeff i) * x ^ i) (by
      obtain ⟨k, hk⟩ := support_nonempty.mpr hp
      refine ⟨k, hk, ?_⟩
      rw [h, w.map_zero]
      exact bot_lt_iff_ne_bot.mpr (w.ne_bot (mul_ne_zero (hc hk) (pow_ne_zero _ hx))))
  have heq' := congrArg (·.unbotD 0) heq
  change w.value _ = w.value _ at heq'
  rw [w.value_mul (hc hi) (pow_ne_zero _ hx), w.value_mul (hc hj) (pow_ne_zero _ hx),
      w.value_pow, w.value_pow] at heq'
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le ..).trans (le_natDegree_of_mem_supp _ hj),
          p.coeff i / p.coeff j, div_ne_zero (mem_support_iff.mp hi) (mem_support_iff.mp hj), ?_⟩
  rw [map_div₀, w.value_div (hc hi) (hc hj), sub_nsmul _ hij.le, ← sub_eq_add_neg,
      sub_eq_sub_iff_add_eq_add]
  rw [add_comm, ← heq']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_nsmul_value_of_isAlgebraic (w : LogValuation L Δ)
    {x : L} (h : IsAlgebraic K x) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  by_cases hx : x = 0
  · exact ⟨1, Nat.one_pos, 1, one_ne_zero, by simp [hx]⟩
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨n, hn, -, hy⟩ := w.exists_nsmul_value_of_root hp hx hp'
  exact ⟨n, hn, hy⟩

variable [Module ℚ Γ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_embedding_of_span (w : LogValuation K Δ) (v : LogValuation K Γ)
    (hsame : ∀ x, w x ≤ 0 ↔ v x ≤ 0)
    (hspan : ∀ a : Δ, ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x) :
    ∃ e : Δ →+o Γ, StrictMono e ∧ w.map e = v := by
  let R (a : Δ) (b : Γ) :=
    ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x ∧ n • b = v.value x
  have sub {a b c d} : R a b → R c d → R (a - c) (b - d) := by
    rintro ⟨m, hm, x, hx, hxw, hxv⟩ ⟨n, hn, y, hy, hyw, hyv⟩
    have hx' := pow_ne_zero n hx
    have hy' := pow_ne_zero m hy
    refine ⟨m * n, mul_pos hm hn, x ^ n / y ^ m, div_ne_zero hx' hy', ?_, ?_⟩
    · rw [w.value_div hx' hy', w.value_pow, w.value_pow, ← hxw, ← hyw,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
    · rw [v.value_div hx' hy', v.value_pow, v.value_pow, ← hxv, ← hyv,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
  have le {a b c d} (hab : R a b) (hcd : R c d) : b ≤ d ↔ a ≤ c := by
    obtain ⟨n, hn, x, hx, hxw, hxv⟩ := sub hab hcd
    specialize hsame x
    rw [w.eq_value hx, v.eq_value hx, ← WithBot.coe_zero, ← WithBot.coe_zero,
        WithBot.coe_le_coe, WithBot.coe_le_coe, ← hxw, ← hxv] at hsame
    simpa only [nsmul_nonpos_iff hn.ne', sub_nonpos] using hsame.symm
  have uniq {a b c} (hab : R a b) (hac : R a c) : b = c :=
    le_antisymm ((le hab hac).mpr le_rfl) ((le hac hab).mpr le_rfl)
  have total (a) : ∃ b, R a b := by
    obtain ⟨n, hn, x, hx, hxw⟩ := hspan a
    exact ⟨(n : ℚ)⁻¹ • v.value x, n, hn, x, hx, hxw, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]⟩
  choose f hf using total
  have hlt : StrictMono f := fun a b hab =>
    not_le.mp ((le (hf b) (hf a)).not.mpr (not_le.mpr hab))
  let e : Δ →+o Γ :=
    ⟨.ofMapSub f (fun x y => uniq (hf _) (sub (hf x) (hf y))), hlt.monotone⟩
  refine ⟨e, hlt, LogValuation.ext fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [map_apply, v.eq_value hx, w.eq_value hx, WithBot.map_coe, WithBot.coe_eq_coe]
  exact uniq (hf _) ⟨1, Nat.one_pos, x, hx, one_smul .., one_smul ..⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_extension_of_ring (v : LogValuation K Γ) [Algebra.IsAlgebraic K L]
    (S : ValuationSubring L)
    (h : S.comap (algebraMap K L) = v.toValuation.valuationSubring) :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v ∧
      w.toValuation.valuationSubring = S := by
  obtain ⟨e, he, heq⟩ := ((ofSubring S).comap (algebraMap K L)).exists_embedding_of_span v
    (fun x => by
      rw [comap_apply, (ofSubring_le_zero_iff S), ← ValuationSubring.mem_comap, h]
      rfl)
    (fun a => by
      obtain ⟨x, hx⟩ := ofSubring_surjective S a
      rw [← (ofSubring S).value_eq hx]
      exact (ofSubring S).exists_nsmul_value_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x))
  refine ⟨(ofSubring S).map e, heq, ValuationSubring.ext _ _ fun x => ?_⟩
  change ((ofSubring S).map e) x ≤ 0 ↔ _
  rw [← ofSubring_le_zero_iff S]
  simpa only [map_apply, WithBot.map_zero, map_zero, WithBot.coe_zero] using
    (he.withBot_map.le_iff_le (a := ofSubring S x) (b := 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem exists_extension (v : LogValuation K Γ) (L : Type*) [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v := by
  obtain ⟨S, hS⟩ := exists_subring_extension v.toValuation.valuationSubring (algebraMap K L)
  obtain ⟨w, hw, -⟩ := v.exists_extension_of_ring S hS
  exact ⟨w, hw⟩

end OAI.RingTheory.LogValuation
end
end

-- OAI/RingTheory/LogValuation/Trivial.lean
section
section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

variable (A Γ) in

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def trivialValuation : LogValuation A Γ := by
  classical
  exact ofValuation 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance : (trivialValuation A Γ).Faithful where
  eq_bot_iff' := by
    classical
    exact Valuation.one_apply_eq_zero_iff (Γ₀ := Γᵐ⁰)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trivialValuation_apply_of_ne_zero {x : A} (hx : x ≠ 0) : trivialValuation A Γ x = 0 := by
  classical
  exact (Valuation.one_apply_eq_one_iff (Γ₀ := Γᵐ⁰)).mpr hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem trivialValuation_value (x : A) : (trivialValuation A Γ).value x = 0 := by
  by_cases hx : x = 0
  · rw [hx, value_zero]
  exact value_eq _ (trivialValuation_apply_of_ne_zero hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem trivialValuation_nonpos (x : A) : trivialValuation A Γ x ≤ 0 := by
  simpa using (trivialValuation A Γ).le_value x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance [Algebra k A] : (trivialValuation A Γ).Trivial k where
  eq_zero' _ hc := trivialValuation_apply_of_ne_zero ((map_ne_zero _).mpr hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq_trivialValuation_iff (v : LogValuation A Γ) :
    v = trivialValuation A Γ ↔ ∀ x, x ≠ 0 → v x = 0 := by
  refine ⟨by rintro rfl _ hx; exact trivialValuation_apply_of_ne_zero hx, fun h => ?_⟩
  apply LogValuation.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  rw [h x hx, trivialValuation_apply_of_ne_zero hx]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq_trivialValuation_iff_value (v : LogValuation A Γ) [v.Faithful] :
    v = trivialValuation A Γ ↔ ∀ x, v.value x = 0 := by
  constructor
  · intro h
    simp [h]
  exact fun h => v.eq_trivialValuation_iff.mpr fun _ hx => by rw [v.eq_value hx, h, WithBot.coe_zero]

end Trivial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trivial_iff_comap_eq_trivialValuation [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ v.comap (algebraMap k A) = trivialValuation k Γ := by
  rw [eq_trivialValuation_iff]
  exact ⟨fun _ _ hc => v.trivial hc, fun h => ⟨h⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem eq_trivialValuation_iff_nonpos (v : LogValuation k Γ) :
    v = trivialValuation k Γ ↔ ∀ x, v x ≤ 0 := by
  refine ⟨by rintro rfl; exact trivialValuation_nonpos, fun h => v.eq_trivialValuation_iff.mpr fun x hx => ?_⟩
  refine (h _).antisymm ?_
  simpa [← v.map_mul, hx] using add_le_add (h (x⁻¹)) (le_refl (v x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trivial_iff_nonpos [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ ∀ c, v (algebraMap k A c) ≤ 0 :=
  v.trivial_iff_comap_eq_trivialValuation.trans (eq_trivialValuation_iff_nonpos _)

end

end OAI.RingTheory.LogValuation
end
end
