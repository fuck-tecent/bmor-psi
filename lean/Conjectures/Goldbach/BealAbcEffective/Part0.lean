import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

-- Adapted for version 4.36 from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Apache License 2.0. Modules combined and local abbreviations expanded.

-- OAI.NumberTheory.ABC.Effective.Line.Statement
section


section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Vanishing Filter

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Nonvanishing : Prop :=
  ∀ {ε : ℝ} {s T : ℕ} [NeZero s], 0 < ε → ε ≤ 1/100 →
    40 ≤ ε * Real.log s → 2 ≤ s → s^6 + 2 ≤ T →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * d = 1) →
        ∀ x y : Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
end
end

-- OAI.RingTheory.LogValuation.Basic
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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
structure LogValuation (A Γ : Type*) [CommRing A] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  toFun : A → WithBot Γ
  map_zero' : toFun 0 = ⊥
  map_one' : toFun 1 = 0
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y
  map_add' : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)

namespace LogValuation

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance : FunLike (LogValuation A Γ) A (WithBot Γ) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ext {v w : LogValuation A Γ} : (∀ x, v x = w x) → v = w := DFunLike.ext _ _

@[simp] theorem toFun_eq_coe : v.toFun = v := rfl
@[simp] theorem coe_mk (f : A → WithBot Γ) (h i j l) :
    ⇑(mk f h i j l) = f := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance : PartialOrder (LogValuation A Γ) := .lift (⇑) DFunLike.coe_injective

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_def {v w : LogValuation A Γ} : v ≤ w ↔ ∀ x, v x ≤ w x := Iff.rfl

@[simp] protected theorem map_zero : v 0 = ⊥ := v.map_zero'
@[simp] protected theorem map_one : v 1 = 0 := v.map_one'
@[simp] protected theorem map_mul (x y) : v (x * y) = v x + v y := v.map_mul' x y
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_add (x y) : v (x + y) ≤ max (v x) (v y) := v.map_add' x y

class Faithful : Prop where
  eq_bot_iff' {x : A} : v x = ⊥ ↔ x = 0

class Trivial (k : Type*) [Field k] [Algebra k A] : Prop where
  eq_zero' (c : k) : c ≠ 0 → v (algebraMap k A c) = 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def value (x : A) : Γ := (v x).unbotD 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def toValuation : Valuation A Γᵐ⁰ where
  toFun := v
  map_one' := v.map_one
  map_zero' := v.map_zero
  map_mul' := v.map_mul
  map_add_le_max' := v.map_add

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def ofValuation (w : Valuation A Γᵐ⁰) : LogValuation A Γ where
  toFun := w
  map_zero' := w.map_zero
  map_one' := w.map_one
  map_mul' := w.map_mul
  map_add' := w.map_add

@[simp] theorem of_toValuation : ofValuation v.toValuation = v := rfl
@[simp] theorem to_ofValuation (w : Valuation A Γᵐ⁰) : (ofValuation w).toValuation = w := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def comap (f : B →+* A) : LogValuation B Γ where
  toFun := fun x => v (f x)
  map_zero' := by rw [map_zero, v.map_zero]
  map_one' := by rw [map_one, v.map_one]
  map_mul' x y := by rw [map_mul, v.map_mul]
  map_add' x y := by rw [map_add]; exact v.map_add _ _

@[simp] theorem comap_apply (f : B →+* A) (x : B) : (v.comap f) x = v (f x) := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def map (f : Γ →+o Δ) : LogValuation A Δ where
  toFun := fun x => WithBot.map f (v x)
  map_zero' := by rw [v.map_zero, WithBot.map_bot]
  map_one' := by rw [v.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  map_mul' x y := by rw [v.map_mul, WithBot.map_add]
  map_add' x y := by
    have h := (OrderHomClass.monotone f).withBot_map
    exact (h (v.map_add x y)).trans_eq (h.map_max)

@[simp] theorem map_apply (f : Γ →+o Δ) (x : A) : v.map f x = WithBot.map f (v x) := rfl

@[simp] theorem eq_bot_iff [v.Faithful] : v x = ⊥ ↔ x = 0 := Faithful.eq_bot_iff'

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ne_bot_iff [v.Faithful] : v x ≠ ⊥ ↔ x ≠ 0 := v.eq_bot_iff.not

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ne_bot [v.Faithful] (h : x ≠ 0) : v x ≠ ⊥ := v.ne_bot_iff.mpr h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ne_zero_of_apply_eq_zero (h : v x = 0) : x ≠ 0 := by
  rintro rfl
  exact WithBot.coe_ne_bot (h.symm.trans v.map_zero)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem ne_bot_of_isUnit (h : IsUnit x) : v x ≠ ⊥ :=
  (h.map v.toValuation).ne_zero

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance (w : LogValuation k Γ) : w.Faithful where
  eq_bot_iff' := w.toValuation.zero_iff

@[simp] protected theorem map_neg (x : A) : v (-x) = v x := v.toValuation.map_neg _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_sub (x y : A) : v (x - y) ≤ max (v x) (v y) :=
  v.toValuation.map_sub _ _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sub_swap (x y : A) : v (x - y) = v (y - x) := v.toValuation.map_sub_swap _ _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_add_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x + y) ≤ b :=
  v.toValuation.map_add_le hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_add_lt (hx : v x < b) (hy : v y < b) : v (x + y) < b :=
  v.toValuation.map_add_lt hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sub_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x - y) ≤ b :=
  v.toValuation.map_sub_le hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sub_lt (hx : v x < b) (hy : v y < b) : v (x - y) < b :=
  v.toValuation.map_sub_lt hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_add_eq_of_lt_right (h : v x < v y) : v (x + y) = v y :=
  v.toValuation.map_add_eq_of_lt_right h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_add_eq_of_lt_left (h : v y < v x) : v (x + y) = v x :=
  v.toValuation.map_add_eq_of_lt_left h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sub_eq_of_lt_right (h : v x < v y) : v (x - y) = v y :=
  v.toValuation.map_sub_eq_of_lt_right h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sub_eq_of_lt_left (h : v y < v x) : v (x - y) = v x :=
  v.toValuation.map_sub_eq_of_lt_left h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_add_of_distinct_val (h : v x ≠ v y) : v (x + y) = max (v x) (v y) :=
  v.toValuation.map_add_of_distinct_val h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_eq_of_sub_lt (h : v (y - x) < v x) : v y = v x :=
  v.toValuation.map_eq_of_sub_lt h

@[simp] protected theorem map_pow (x : A) (n : ℕ) : v (x ^ n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, succ_nsmul, v.map_mul, ih]

section
variable {ι : Type*} {s : Finset ι} {f : ι → A}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sum_le (h : ∀ i ∈ s, v (f i) ≤ b) : v (∑ i ∈ s, f i) ≤ b :=
  v.toValuation.map_sum_le h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sum_lt (hb : b ≠ ⊥) (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b :=
  v.toValuation.map_sum_lt hb h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_sum_eq_of_lt {j : ι} (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → v (f i) < v (f j)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.toValuation.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
  exact h i hi (by simpa using hj)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_prod (f : ι → A) (s : Finset ι) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eq_value_of_ne_bot (h : v x ≠ ⊥) : v x = v.value x := by
  unfold value
  generalize v x = y at *
  cases y <;> simp_all

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eq_value [v.Faithful] (h : x ≠ 0) : v x = v.value x :=
  v.eq_value_of_ne_bot (v.ne_bot h)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem le_value (x : A) : v x ≤ v.value x := by
  by_cases h : v x = ⊥
  · rw [h]; exact bot_le
  exact (v.eq_value_of_ne_bot h).le

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_eq (h : v x = g) : v.value x = g := by
  unfold value
  rw [h]
  exact WithBot.unbotD_coe _ _

@[simp] theorem value_zero : v.value 0 = 0 := by simp [value]
@[simp] theorem value_one : v.value 1 = 0 := v.value_eq v.map_one
@[simp] theorem value_neg (x : A) : v.value (-x) = v.value x := by simp [value]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_mul_of_ne_bot (hx : v x ≠ ⊥) (hy : v y ≠ ⊥) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_eq (by rw [v.map_mul, v.eq_value_of_ne_bot hx, v.eq_value_of_ne_bot hy,
                      WithBot.coe_add])

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_mul [v.Faithful] (hx : x ≠ 0) (hy : y ≠ 0) :
    v.value (x * y) = v.value x + v.value y :=
  v.value_mul_of_ne_bot (v.ne_bot hx) (v.ne_bot hy)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_eq_log (x : A) : v.value x = (v.toValuation x).log := rfl

@[simp] theorem value_pow (x : A) (n : ℕ) : v.value (x ^ n) = n • v.value x := by
  rw [v.value_eq_log, v.value_eq_log, map_pow, WithZero.log_pow]

section
variable (w : LogValuation k Γ) {a c : k}

@[simp] theorem value_inv (a : k) : w.value (a⁻¹) = -w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_inv₀, WithZero.log_inv]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_div (ha : a ≠ 0) (hc : c ≠ 0) : w.value (a / c) = w.value a - w.value c := by
  rw [div_eq_mul_inv, w.value_mul ha (inv_ne_zero hc), value_inv, sub_eq_add_neg]

@[simp] theorem value_zpow (a : k) (n : ℤ) : w.value (a ^ n) = n • w.value a := by
  rw [w.value_eq_log, w.value_eq_log, map_zpow₀, WithZero.log_zpow]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_inv (ha : a ≠ 0) : w (a⁻¹) = ↑(-w.value a) := by
  rw [w.eq_value (inv_ne_zero ha), value_inv]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_div (a : k) (hc : c ≠ 0) :
    w (a / c) = w a + ↑(-w.value c) := by
  rw [div_eq_mul_inv, w.map_mul, w.map_inv hc]

end

section
variable [Algebra k A] [v.Trivial k]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem trivial {c : k} (hc : c ≠ 0) : v (algebraMap k A c) = 0 :=
  Trivial.eq_zero' _ hc

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem trivial_le (c : k) : v (algebraMap k A c) ≤ 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.trivial hc]

@[simp] theorem value_algebraMap (c : k) : v.value (algebraMap k A c) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  exact v.value_eq (v.trivial hc)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_smul {c : k} (hc : c ≠ 0) (x : A) : v (c • x) = v x := by
  rw [Algebra.smul_def, v.map_mul, v.trivial hc, zero_add]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
protected theorem map_smul_le (c : k) (x : A) : v (c • x) ≤ v x := by
  by_cases hc : c = 0
  · simp [hc]
  rw [v.map_smul hc]

end

@[simp] theorem comap_id : v.comap (.id A) = v := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem comap_comap (f : B →+* A) (g : C →+* B) :
    (v.comap f).comap g = v.comap (f.comp g) := rfl

@[simp] theorem comap_value (f : B →+* A) (x : B) : (v.comap f).value x = v.value (f x) := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem faithful_comap [v.Faithful] (f : B →+* A) (hf : Function.Injective f) :
    (v.comap f).Faithful where
  eq_bot_iff' := v.eq_bot_iff.trans (map_eq_zero_iff f hf)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem trivial_comap (k : Type*) [Field k] [Algebra k A] [Algebra k B] [v.Trivial k]
    (f : B →+* A) (hf : ∀ c, f (algebraMap k B c) = algebraMap k A c) :
    (v.comap f).Trivial k where
  eq_zero' c hc := by rw [comap_apply, hf, v.trivial hc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A] [v.Trivial k] :
    (v.comap (algebraMap B A)).Trivial k :=
  v.trivial_comap k _ (fun c => (IsScalarTower.algebraMap_apply k B A c).symm)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem comap_mono (f : B →+* A) : Monotone (fun v : LogValuation A Γ => v.comap f) :=
  fun _ _ h x => h (f x)

@[simp] theorem map_id : v.map (.id Γ) = v := by
  apply LogValuation.ext
  intro x
  simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_map (f : Γ →+o Δ) (g : Δ →+o Ω) :
    (v.map f).map g = v.map (g.comp f) := by
  apply LogValuation.ext
  intro x
  exact WithBot.map_map _ _ _

@[simp] theorem map_value (f : Γ →+o Δ) (x : A) : (v.map f).value x = f (v.value x) := by
  simp only [value, map_apply]
  cases v x <;> simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [v.Faithful] (f : Γ →+o Δ) : (v.map f).Faithful where
  eq_bot_iff' := WithBot.map_eq_bot_iff.trans v.eq_bot_iff

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
instance [Algebra k A] [v.Trivial k] (f : Γ →+o Δ) : (v.map f).Trivial k where
  eq_zero' c hc := by simp [v.trivial hc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_mono (f : Γ →+o Δ) : Monotone (fun v : LogValuation A Γ => v.map f) :=
  fun _ _ h x => (OrderHomClass.monotone f).withBot_map (h x)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem map_comap (f : Γ →+o Δ) (g : B →+* A) :
    (v.map f).comap g = (v.comap g).map f := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_le_of_le {v w : LogValuation A Γ} (h : v ≤ w) (hx : v x ≠ ⊥) :
    v.value x ≤ w.value x :=
  WithBot.coe_le_coe.mp ((v.eq_value_of_ne_bot hx).symm.le.trans ((h x).trans (w.le_value x)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem faithful_of_le {v w : LogValuation A Γ} [v.Faithful] (h : v ≤ w) : w.Faithful where
  eq_bot_iff' := ⟨fun hx => v.eq_bot_iff.mp (bot_unique ((h _).trans hx.le)), by
    rintro rfl; exact w.map_zero⟩

end LogValuation

end

namespace LogValuation

variable {A Γ k : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_eq_of_eq {B : Type*} [CommRing B] {v : LogValuation A Γ} {w : LogValuation B Γ}
    {x : A} {y : B} (h : v x = w y) : v.value x = w.value y :=
  congrArg (WithBot.unbotD 0) h

variable (v w : LogValuation A Γ) {x : A} {c : Γ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_prod_of_ne_bot {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≠ ⊥) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_eq (by
    rw [v.map_prod, WithBot.coe_sum]
    exact Finset.sum_congr rfl fun i hi => v.eq_value_of_ne_bot (h i hi))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_smul [Algebra k A] [v.Trivial k] {c : k} (hc : c ≠ 0) (x : A) :
    v.value (c • x) = v.value x :=
  value_eq_of_eq (v.map_smul hc x)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_nonpos_iff : v.value x ≤ 0 ↔ v x ≤ 0 := by
  unfold value
  cases v x <;> simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_pos_iff : 0 < v.value x ↔ 0 < v x := by
  rw [← not_le, value_nonpos_iff, not_le]

variable [v.Faithful] [w.Faithful]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_prod {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ≠ 0) :
    v.value (∏ i ∈ s, f i) = ∑ i ∈ s, v.value (f i) :=
  v.value_prod_of_ne_bot fun _ hi => v.ne_bot (h _ hi)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_le_value_add_iff (hc : 0 ≤ c) :
    v.value x ≤ w.value x + c ↔ v x ≤ w x + ↑c := by
  by_cases hx : x = 0
  · simp [hx, hc]
  rw [v.eq_value hx, w.eq_value hx, ← WithBot.coe_add, WithBot.coe_le_coe]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_le_value_iff (x : A) : v.value x ≤ w.value x ↔ v x ≤ w x := by
  simpa using v.value_le_value_add_iff w (x := x) le_rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_lt_value_iff (x : A) : v.value x < w.value x ↔ v x < w x := by
  rw [← not_le, value_le_value_iff, not_le]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem value_eq_value_iff (x : A) : v.value x = w.value x ↔ v x = w x := by
  rw [le_antisymm_iff, value_le_value_iff, value_le_value_iff, ← le_antisymm_iff]

end LogValuation

end OAI.RingTheory
end
end

-- OAI.NumberTheory.ABC.Effective.Line.FrobeniusEstimate
section


section
namespace OAI.NumberTheory.ABC.Effective.Line.Root

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Compare : Prop :=
  ∀ {σ K Γ : Type} [Fintype σ] [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] [NeZero s]
    (k : Fin s)
    (v w : LogValuation (WP σ s K) Γ) {t u : WithBot Γ} (_ : 0 ≤ t) (_ : 0 ≤ u)
    (_ : ∀ j, v (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ j, w (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ i j f, w (D p i j f) ≤ w f + (p ^ j.val) • u)
    {f : WP σ s K} (_ : ∀ i, D p i k f = 0)
    {d : ℝ} (_ : Deg (wt p) (p * d) f),
    ∃ g, Deg (wt p) d g ∧
      v f ≤ p • v g + (Fintype.card σ * p ^ k.val) • t ∧
      p • w g ≤ w f + (Fintype.card σ * p ^ k.val) • (t + u)

end OAI.NumberTheory.ABC.Effective.Line.Root
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Tangent
section


section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Zero MvPolynomial

variable {σ R : Type*} [CommRing R] {s : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma eq_constant_of_degree {w : σ → ℝ} (hw : ∀ i, 0 < w i)
    {f : MvPolynomial σ R} (hf : Deg w 0 f) :
    f = C (constantCoeff f) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · subst m
    rw [constantCoeff_eq]
  apply hf.coeff_eq_zero
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (by ext; simp [h])
  exact (hw i).trans_le (Finsupp.le_weight_of_ne_zero (fun j => (hw j).le) hi)

variable (p : ℕ) [Fact p.Prime]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma D_degree {d : ℝ} {f : WP σ s R} (hf : Deg (wt p) d f) (i : σ) (j : Fin s) :
    Deg (wt p) (d - (p : ℝ) ^ j.val) (D p i j f) := by
  simpa only [D_apply, Finsupp.weight_single, one_smul, wt] using
    hf.invDeriv (Finsupp.single (i, j) 1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma D_X [DecidableEq σ] (i i' : σ) (j j' : Fin s) (hle : j' ≤ j) :
    D (R := R) p i j (X (i', j')) = if (i', j') = (i, j) then 1 else 0 := by
  have h : Deg (wt p) ((p : ℝ) ^ j.val) (X (R := R) (i', j')) := by
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
    exact Deg.X (pow_le_pow_right₀ hp (show j'.val ≤ j.val from hle))
  have hd := D_degree p h i j
  rw [sub_self] at hd
  rw [eq_constant_of_degree (wt_pos p) hd, D_apply, constantCoeff_invDeriv]
  simp [coeff_X, eq_comm, Finsupp.single_eq_single_iff]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma D_X_self (i : σ) (j : Fin s) :
    D (R := R) p i j (X (i, j)) = 1 := by
  classical
  rw [D_X p _ _ _ _ le_rfl, ite_eq_left rfl]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma D_X_zero (i i' : σ) (j j' : Fin s) (hle : j' ≤ j) (hne : (i', j') ≠ (i, j)) :
    D (R := R) p i j (X (i', j')) = 0 := by
  classical
  rw [D_X p _ _ _ _ hle, ite_eq_right hne]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma iterate_mul_linear {A : Type*} [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (f g : A) (hg : δ (δ g) = 0) (n : ℕ) :
    δ^[n + 1] (f * g) = δ^[n + 1] f * g + (n + 1) * (δ^[n] f * δ g) := by
  induction n with
  | zero =>
    simp [δ.leibniz, add_comm, mul_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (n + 1) f,
      ← Nat.cast_add_one, ← nsmul_eq_mul, map_add, map_nsmul, nsmul_eq_mul]
    rw [δ.leibniz, δ.leibniz, hg, ← Function.iterate_succ_apply' δ n f]
    simp only [smul_eq_mul]
    ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma iterate_D_mul_X (i : σ) (j : Fin s) (f : WP σ s R) (n : ℕ) :
    (D p i j)^[n + 1] (f * X (i, j)) =
      (D p i j)^[n + 1] f * X (i, j) + (n + 1 : WP σ s R) * (D p i j)^[n] f := by
  rw [iterate_mul_linear (hg := by simp [D_X_self]), D_X_self, mul_one]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
lemma iterate_D_last [CharP R p] (i : σ) (j : Fin s) (hj : j.val + 1 = s)
    (f : WP σ s R) :
    (D p i j)^[p] f = 0 := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out (p := p.Prime)).ne_zero
  change p = n + 1 at hn
  suffices (D p i j)^[n + 1] f = 0 by rwa [← hn] at this
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : D p i j (C a) = 0 := (D p i j).map_algebraMap a
    rw [Function.iterate_succ_apply, h, iterate_map_zero]
  | add f g hf hg => rw [iterate_map_add, hf, hg, add_zero]
  | mul_X f k hf =>
    obtain ⟨i', j'⟩ := k
    have he : D (R := R) p i j (D p i j (X (i', j'))) = 0 := by
      rw [D_X p i i' j j' (by omega)]
      split <;> simp
    rw [iterate_mul_linear _ _ _ he, hf, ← Nat.cast_add_one, ← hn,
      CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

end OAI.NumberTheory.ABC.Effective.Line
end
end

-- OAI.NumberTheory.ABC.Effective.Line.FrobeniusExtraction
section


section
namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt OAI.RingTheory MvPolynomial

variable {σ K Γ : Type} [Field K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {p s : ℕ} [Fact p.Prime]


variable (p) in

inductive Reach : ℕ → (WP σ s K) → (WP σ s K) → Prop
  | refl (c f) : Reach c f f
  | trans {c d f g h} : Reach c f g → Reach d g h → Reach (c + d) f h
  | op (f) (i : σ) (j : Fin s) (n a : ℕ) (ha : a ≤ n) :
      Reach (n * p ^ j.val) f ((D p i j)^[n] (f * X (i, j) ^ a))

section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma iter_degree {f : (WP σ s K)} {d : ℝ} (h : Deg (wt p) d f)
    (i : σ) (j : Fin s) (n : ℕ) :
    Deg (wt p) (d - n * (p : ℝ) ^ j.val) ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Reach.degree {c : ℕ} {f g : (WP σ s K)} (r : Reach p c f g)
    {d : ℝ} (h : Deg (wt p) d f) : Deg (wt p) d g := by
  induction r with
  | refl => exact h
  | trans _ _ u v => exact v (u h)
  | op f i j n a ha =>
    rw [← add_sub_cancel_right d (n * (p : ℝ) ^ j.val)]
    exact iter_degree (h.mul (((Deg.X le_rfl).pow a).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (wt_nonneg p _)))) i j n

variable (p) [CharP K p]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma v_cast (v : LogValuation (WP σ s K) Γ) (m : ℕ) (hm : 0 < m) (h : m < p) :
    v (m : (WP σ s K)) = 0 := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have h0 : (m : (WP σ s K)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact fun hd => h.not_ge (Nat.le_of_dvd hm hd)
  have he : (m : (WP σ s K)) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel hp.le, ← frobenius_def, map_natCast, one_mul]
  change v.toValuation (m : (WP σ s K)) = 1
  have he' : v.toValuation (m : (WP σ s K)) ^ (p - 1) = 1 := by rw [← map_pow, he, map_one]
  exact (pow_eq_one_iff.mp he').resolve_right (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma choose_power (i : σ) (j : Fin s) (v : LogValuation (WP σ s K) Γ) {t : WithBot Γ}
    (ht : 0 ≤ t) (hx : v (X (i, j)) ≤ t) (f : (WP σ s K)) (n : ℕ) (hn : n < p) :
    ∃ a ≤ n, v f ≤ v ((D p i j)^[n] (f * X (i, j) ^ a)) + n • t := by
  let δ := D (R := K) p i j
  let x : (WP σ s K) := X (i, j)
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih (by omega)
    let g := f * x ^ a
    have eq : ((n + 1 : ℕ) : (WP σ s K)) * δ^[n] g =
        δ^[n + 1] (g * x) - δ^[n + 1] g * x := by
      rw [eq_sub_iff_add_eq, add_comm, Nat.cast_add_one]
      exact (iterate_D_mul_X p i j g n).symm
    have h' := v.map_sub (δ^[n + 1] (g * x)) (δ^[n + 1] g * x)
    rw [← eq, v.map_mul, v_cast p v _ (by omega) hn, zero_add, v.map_mul] at h'
    rcases le_max_iff.mp h' with h' | h'
    · refine ⟨a + 1, Nat.succ_le_succ ha, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact h.trans (add_le_add h' (nsmul_le_nsmul_left ht (Nat.le_succ n)))
    · refine ⟨a, ha.trans (Nat.le_succ n), ?_⟩
      rw [succ_nsmul', ← add_assoc]
      exact h.trans (add_le_add_left (h'.trans (add_le_add_right hx _)) _)

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma chain {x y z t : WithBot Γ} {a b : ℕ}
    (hx : x ≤ y + a • t) (hy : y ≤ z + b • t) : x ≤ z + (a + b) • t := by
  rw [add_comm a b, add_smul, ← add_assoc]
  exact hx.trans (add_le_add_left hy _)

variable (p) in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private def Killed (k : ℕ) (f : (WP σ s K)) : Prop :=
  ∀ i (j : Fin s), j.val = k → D p i j f = 0

variable (p)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma kept_mult {g : (WP σ s K)} (a : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' (g * X (i, j) ^ a) = 0 := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, D_X_zero p _ _ _ _ hle hne, hz]
  simp only [smul_zero, add_zero]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma kept {g : (WP σ s K)} (a n : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' ((D p i j)^[n] (g * X (i, j) ^ a)) = 0 := by
  rw [(commute_D p _ _ _ _).iterate_right, kept_mult p _ hle hne hz, iterate_map_zero]

variable [CharP K p]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma removed {g : (WP σ s K)} (a : ℕ) (i : σ) (j : Fin s) (h : Killed p (j.val + 1) g) :
    D p i j ((D p i j)^[p - 1] (g * X (i, j) ^ a)) = 0 := by
  rw [← Function.iterate_succ_apply' (D p i j) (p - 1),
    show (p - 1).succ = p from Nat.sub_add_cancel (Fact.out (p := p.Prime)).pos]
  by_cases hj : j.val + 1 < s
  · let k : Fin s := ⟨_, hj⟩
    have hlt : j < k := Nat.lt_succ_self _
    rw [iterate_D p i j k rfl]
    exact kept_mult p _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (h i k rfl)
  · exact iterate_D_last p i j (by omega) _

variable (v : LogValuation (WP σ s K) Γ) {t : WithBot Γ}
variable (ht : 0 ≤ t) (hx : ∀ j : σ × Fin s, v (X j) ≤ p ^ j.2.val • t)
include ht hx

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma layer (f : (WP σ s K)) (j : Fin s) (hf : Killed p (j.val + 1) f) (I : Finset σ) :
    ∃ g,
      (Reach p (I.card * ((p - 1) * p ^ j.val)) f g) ∧
      v f ≤ v g + (I.card * ((p - 1) * p ^ j.val)) • t ∧
      Killed p (j.val + 1) g ∧
      ∀ i ∈ I, D p i j g = 0 := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨f, .refl _ _, by simp, hf, by simp⟩
  | @cons i I hi ih =>
    obtain ⟨g, r, hfg, kg, hg⟩ := ih
    obtain ⟨a, ha, hv⟩ := choose_power p i j v (nsmul_nonneg ht _) (hx (i, j)) g
      (p - 1) (Nat.sub_lt (Fact.out (p := p.Prime)).pos (by decide))
    rw [Finset.card_cons, add_mul, one_mul]
    refine ⟨_, r.trans (.op g i j _ a ha), ?_, ?_, ?_⟩
    · apply chain hfg
      rw [mul_smul]
      exact hv
    · intro i' j' hj
      have hlt : j < j' := by omega
      exact kept p _ _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (kg i' j' hj)
    · intro i' hi'
      rcases Finset.mem_cons.mp hi' with (rfl | h)
      · exact removed p _ _ _ kg
      · have hne : i ≠ i' := by rintro rfl; contradiction
        exact kept p _ _ le_rfl (fun e => hne (Prod.ext_iff.mp e).1) (hg i' h)

variable [Fintype σ] [PerfectRing K p] [NeZero s]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem greedy (k : ℕ) (hk : k ≤ s) (f : (WP σ s K))
    (hf : ∀ i (j : Fin s), j.val = k → D p i j f = 0) :
    ∃ g, Reach p (Fintype.card σ * p ^ k) f (g ^ p) ∧
      v f ≤ v (g ^ p) + (Fintype.card σ * p ^ k) • t := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ := root_of_D p f (fun i => hf i 0 rfl)
    exact ⟨g, .refl _ _, le_add_of_nonneg_right (nsmul_nonneg ht _)⟩
  | succ k ih =>
    let j : Fin s := ⟨k, hk⟩
    obtain ⟨f', r, h, -, kd⟩ := layer p v ht hx f j hf Finset.univ
    obtain ⟨g, r', h'⟩ := ih (by omega) f' fun i j' hj => by
      rw [show j' = j from Fin.ext hj]
      exact kd i (Finset.mem_univ i)
    have eq : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by
      nth_rw 2 [← one_mul (p ^ k)]
      rw [← add_mul, Nat.sub_add_cancel (show 1 ≤ p from (Fact.out (p := p.Prime)).pos), pow_succ']
    rw [eq, mul_add]
    exact ⟨g, r.trans r', chain h h'⟩

end OAI.NumberTheory.ABC.Effective.Line.Root
end
end

-- OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
section


namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt MvPolynomial OAI.RingTheory

section
variable {σ K Γ : Type} [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime]
    {w : LogValuation (WP σ s K) Γ} {t u : WithBot Γ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma iter_bound
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u)
    (i : σ) (j : Fin s) (n : ℕ) (f) :
    w ((D p i j)^[n] f) ≤ w f + n • (p ^ j.val • u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← add_assoc]
    exact (h i j _).trans (add_le_add_left ih _)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private lemma Reach.bound {c : ℕ} {f g} (r : Reach p c f g)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : ∀ j, w (X j) ≤ p ^ j.2.val • t)
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u) :
    w g ≤ w f + c • (t + u) := by
  induction r with
  | refl => exact le_add_of_nonneg_right (nsmul_nonneg (add_nonneg ht hu) _)
  | trans _ _ hab hbc =>
    rw [add_smul, ← add_assoc]
    exact hbc.trans (add_le_add_left hab _)
  | op f i j n a ha =>
    refine (iter_bound h i j n _).trans ?_
    rw [w.map_mul, w.map_pow, smul_add, mul_smul, mul_smul, ← add_assoc]
    refine add_le_add_left (add_le_add_right ?_ _) _
    exact (nsmul_le_nsmul_right (hx (i, j)) a).trans
      (nsmul_le_nsmul_left (nsmul_nonneg ht _) ha)

end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem comparison : Compare := by
  intro σ K Γ _ _ _ _ _ p s _ _ _ _ k v w t u ht hu hv hw hd f hf d hdeg
  obtain ⟨g, r, h⟩ := greedy p v ht hv k.val k.isLt.le f
    (fun i _ hj => by rw [Fin.ext hj]; exact hf i)
  refine ⟨g, (r.degree hdeg).of_frobenius, ?_, ?_⟩
  · rw [← v.map_pow]
    exact h
  · rw [← w.map_pow]
    exact r.bound ht hu hw hd

end OAI.NumberTheory.ABC.Effective.Line.Root
end

-- OAI.NumberTheory.ABC.Effective.Line.ValuationBounds
section


section

namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

open Filter

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
structure Data (σ : Type) (s M p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  t : WithBot Γ
  nonneg : 0 ≤ t
  μ : ℕ → LogValuation (WP σ s K) Γ
  faithful (n : ℕ) : (μ n).Faithful
  enlarge (k : Fin s) : μ s ≤ μ k.val
  slot (n : ℕ) (x : σ × Fin s) : μ n (MvPolynomial.X x) ≤ (p ^ x.2.val) • t
  tangent (i : σ) (k : Fin s) (f) : μ s (D p i k f) ≤ μ s f + (M * p ^ k.val) • t
  free (i : σ) (k : Fin s) (f) : μ k.val (D p i k f) ≤ μ k.val f
  base {f} {L : ℕ} (hL : L < p) (hf : f ≠ 0) (hd : Deg (wt p) L f) :
    0 ≤ μ s f ∧ μ 0 f ≤ 0
  recover (k : Fin s) {f} {L : ℕ} (hL : L < p)
      (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) (h : μ s f < μ k.val f) :
    ∃ i, μ k.val f ≤ μ k.val (D p i k f)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Estimate : Prop :=
  ∀ (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] (M L : ℕ) (k : Fin s),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K} [Field K] [CharP K p] [PerfectRing K p]
      {Γ} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (g : Data σ s M p K Γ) {f}, f ≠ 0 → Deg (wt p) (L * (p : ℝ) ^ k.val) f →
        max 0 (g.μ k.val f) ≤ g.μ s f + (p ^ k.val) • g.t

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

-- OAI.NumberTheory.ABC.Effective.Line.TangentSupport
section


section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {a f : WP σ s K} {k : Fin s}

variable (p) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Lower (k : Fin s) (a : WP σ s K) : Prop :=
  ∀ i, D p i k a = 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Lower.zero : Lower (σ := σ) (K := K) p k 0 := fun _ => map_zero _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Lower.one : Lower (σ := σ) (K := K) p k 1 := fun _ => Derivation.map_one_eq_zero _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Lower.neg (ha : Lower p k a) : Lower p k (-a) :=
  fun i => by rw [map_neg, ha, neg_zero]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Lower.tangent (ha : Lower p k a) (i : σ) (j : Fin s) :
    Lower p k (D p i j a) :=
  fun i' => by rw [commute_D, ha, map_zero]

variable (p) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def word (k : Fin s) : List σ → (WP σ s K →ₗ[K] WP σ s K)
  | [] => LinearMap.id
  | i :: w => (D p i k).toLinearMap.comp (word k w)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem word_nil : word p k [] f = f := by rw [word]; rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem word_cons (i : σ) (w : List σ) :
    word p k (i :: w) f = D p i k (word p k w f) := by rw [word]; rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Lower.word_mul (ha : Lower p k a) (w : List σ) :
    word p k w (a * f) = a * word p k w f := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i w ih =>
    rw [word_cons, word_cons, ih, Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem word_tangent (i : σ) (j : Fin s) (w : List σ) :
    word p k w (D p i j f) = D p i j (word p k w f) := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i' w ih => rw [word_cons, word_cons, ih, commute_D]

variable (p) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Supported (k : Fin s) (T : Finset (List σ)) (f : WP σ s K) : Prop :=
  ∀ w ∉ T, word p k w f = 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Supported.terminal {T : Finset (List σ)} (hs : Supported p k T f)
    (P : WP σ s K → Prop) (h0 : ¬P 0) (hf : P f) :
    ∃ w ∈ T, P (word p k w f) ∧ ∀ i, ¬ P (D p i k (word p k w f)) := by
  classical
  have mem (w : List σ) (hw : P (word p k w f)) : w ∈ T := by
    by_contra hn
    rw [hs w hn] at hw
    exact h0 hw
  let S := T.filter (fun w => P (word p k w f))
  have hS (w : List σ) : w ∈ S ↔ P (word p k w f) :=
    Finset.mem_filter.trans (and_iff_right_of_imp (mem w))
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image List.length
    ⟨[], (hS []).mpr (by rwa [word_nil])⟩
  rw [hS] at hw
  refine ⟨w, mem w hw, hw, fun i => ?_⟩
  rw [← word_cons]
  intro hn
  have := hmax (i :: w) ((hS _).mpr hn)
  simp at this

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Supported.top {T : Finset (List σ)} (hs : Supported p k T f) (h : f ≠ 0) :
    ∃ w ∈ T, word p k w f ≠ 0 ∧ Lower p k (word p k w f) := by
  simpa only [not_not, ne_eq, Lower] using hs.terminal (· ≠ 0) (not_not_intro rfl) h

variable {d : ℝ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem deg_tangent' (hd : Deg (wt p) d f) (i : σ) (k : Fin s) :
    Deg (wt p) d (D p i k f) :=
  (D_degree p hd i k).mono (sub_le_self _ (by positivity))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem deg_word (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) (d - w.length * (p : ℝ) ^ k.val) (word p k w f) := by
  induction w with
  | nil => simpa [word_nil]
  | cons i w ih =>
    rw [word_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i k

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem deg_word' (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) d (word p k w f) :=
  (deg_word hd w).mono (sub_le_self _ (by positivity))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def words (σ : Type) [Finite σ] (L : ℕ) : Finset (List σ) :=
  (List.finite_length_le σ L).toFinset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem mem_words [Finite σ] {L : ℕ} {w : List σ} :
    w ∈ words σ L ↔ w.length ≤ L := by
  simp [words]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem supported [Finite σ] {L : ℕ} (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) :
    Supported p k (words σ L) f := by
  intro w hw
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (deg_word hd w)
  rw [sub_neg]
  gcongr
  simpa [mem_words] using hw

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Saturation
section


section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {f h : WP σ s K}

local instance (d : Data σ s M p K Γ) (n : ℕ) : (d.μ n).Faithful := d.faithful n

variable (g j k i f) in

inductive Sat : WP σ s K → Prop
  | self : Sat f
  | tangent {x} : Sat x → Sat ((D p i j) x)
  | combine {u b c x y z} :
      Sat x → Sat y →
      Lower p k u → Lower p k b → Lower p k c →
      u ≠ 0 → (g.μ j.val) b ≤ (g.μ j.val) u → (g.μ j.val) c ≤ (g.μ j.val) u → u * z = b * x + c * y →
      Sat z

namespace Sat

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem zero : Sat g j k i f 0 :=
  combine self self Lower.one Lower.zero Lower.zero one_ne_zero
    (by simp) (by simp) (by simp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem add {x y} (hx : Sat g j k i f x) (hy : Sat g j k i f y) :
    Sat g j k i f (x + y) :=
  combine hx hy Lower.one Lower.one Lower.one one_ne_zero le_rfl le_rfl (by simp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem iterate (n : ℕ) : Sat g j k i f ((D p i j)^[n] f) := by
  induction n with
  | zero => exact self
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.tangent

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem plus (hh : Sat g j k i f h) : (g.μ j.val) h ≤ (g.μ j.val) f := by
  induction hh with
  | self => exact le_rfl
  | tangent _ ih => exact (g.free i j _).trans ih
  | combine _ _ _ _ _ hu hb hc he ih₁ ih₂ =>
    apply WithBot.le_of_add_le_add_left ((g.μ j.val).ne_bot hu)
    rw [← (g.μ j.val).map_mul, he]
    exact (g.μ j.val).map_add_le (by rw [(g.μ j.val).map_mul]; exact add_le_add hb ih₁)
      (by rw [(g.μ j.val).map_mul]; exact add_le_add hc ih₂)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eq_zero (hh : Sat g j k i f h) (hf : f = 0) : h = 0 :=
  (g.μ j.val).eq_bot_iff.mp (bot_unique (hh.plus.trans_eq (by rw [hf, (g.μ j.val).map_zero])))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem on_word (hh : Sat g j k i f h) (w : List σ) :
    Sat g j k i (word p k w f) (word p k w h) := by
  induction hh with
  | self => exact self
  | tangent _ ih => rw [word_tangent]; exact ih.tangent
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    rw [← hlu.word_mul, he, map_add, hlb.word_mul, hlc.word_mul]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem lower (hh : Sat g j k i f h) (hf : Lower p k f) : Lower p k h := by
  intro i'
  have hx := hh.on_word [i']
  simp only [word_cons, word_nil] at hx
  exact hx.eq_zero (hf i')

variable {w : List σ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem eliminate (hh : Sat g j k i f h) (ha : Lower p k ((word p k w) f)) (hne : (word p k w) f ≠ 0) :
    Sat g j k i ((word p k w) f * (D p i j) f - (D p i j) ((word p k w) f) * f) ((word p k w) f * h - (word p k w) h * f) := by
  induction hh with
  | self => rw [sub_self]; exact zero
  | @tangent h hh ih =>
    rw [word_tangent, ← add_sub_cancel ((D p i j) ((word p k w) f * h - (word p k w) h * f)) ((word p k w) f * (D p i j) h - (D p i j) ((word p k w) h) * f)]
    have hb := hh.on_word w
    refine ih.tangent.add (combine self ih ha (hb.lower ha) (ha.tangent i j).neg hne
      hb.plus (by rw [(g.μ j.val).map_neg]; exact g.free i j _) ?_)
    rw [map_sub, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    have hL := congrArg (word p k w) he
    rw [hlu.word_mul, map_add, hlb.word_mul, hlc.word_mul] at hL
    linear_combination (word p k w) f * he - f * hL

end Sat
end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.ValuationInduction
section


section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {a f h : WP σ s K}

local instance (d : Data σ s M p K Γ) (n : ℕ) : (d.μ n).Faithful := d.faithful n

variable {c : WithBot Γ} {d : ℝ}

variable (g j k) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
structure Stable (d : ℝ) (c : WithBot Γ) : Prop where
  cheap : (M * p ^ j.val) • g.t ≤ c
  lower {a : WP σ s K} (ha : Lower p k a) (hd : Deg (wt p) d a) (hne : a ≠ 0) :
    max 0 ((g.μ j.val) a) ≤ (g.μ s) a + c

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Stable.mono (st : Stable g j k d c) {d' : ℝ} (hle : d' ≤ d) :
    Stable g j k d' c :=
  ⟨st.cheap, fun ha hd => st.lower ha (hd.mono hle)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Stable.nonneg (st : Stable g j k d c) : 0 ≤ c :=
  le_trans (nsmul_nonneg g.nonneg _) st.cheap

variable {T : Finset (List σ)} {w : List σ}

open scoped Classical in
variable (i j) in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Supported.erase (hs : Supported p k T f) (ha : Lower p k a)
    (hw : word p k w f = a) :
    Supported p k (T.erase w) (a * (D p i j) f - (D p i j) a * f) := by
  intro l hl
  rw [map_sub, ha.word_mul, word_tangent, (ha.tangent i j).word_mul]
  by_cases he : l = w
  · rw [he, hw, mul_comm, sub_self]
  · rw [hs l (fun hl' => hl (Finset.mem_erase.mpr ⟨he, hl'⟩))]
    simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Sat.bound (hh : Sat g j k i f h) (hs : Supported p k T f)
    (hd0 : 0 ≤ d) (hf : Deg (wt p) d f) (st : Stable g j k (2 ^ T.card * d) c) :
    (g.μ s) h ≤ (g.μ s) f + T.card • c := by
  classical
  induction T using Finset.strongInductionOn generalizing d f h with
  | _ T ih =>
    by_cases hz : f = 0
    · rw [hh.eq_zero hz, ((g.μ s)).map_zero]
      exact bot_le
    obtain ⟨w, hw, hne, ha⟩ := hs.top hz
    let a := word p k w f
    let b := word p k w h
    let z := a * (D p i j) f - (D p i j) a * f
    have hda : Deg (wt p) d a := deg_word' hf w
    have hdz : Deg (wt p) (d + d) z :=
      (hda.mul (deg_tangent' hf i j)).sub ((deg_tangent' hda i j).mul hf)
    have he : (g.μ s) (a * h - b * f) ≤ (g.μ s) z + (T.erase w).card • c := by
      apply ih _ (Finset.erase_ssubset hw) (hh.eliminate ha hne) (hs.erase j i ha rfl)
        (add_nonneg hd0 hd0) hdz
      rwa [← two_mul, ← mul_assoc, ← pow_succ, Finset.card_erase_add_one hw]
    have hpow : d ≤ 2 ^ T.card * d := le_mul_of_one_le_left hd0 (one_le_pow₀ (by norm_num))
    have hba : (g.μ s) b ≤ (g.μ s) a + c := calc
      _ ≤ (g.μ j.val) b := g.enlarge j b
      _ ≤ (g.μ j.val) a := (hh.on_word w).plus
      _ ≤ _ := (le_max_right ..).trans ((st.mono hpow).lower ha hda hne)
    have cheap (x) : (g.μ s) ((D p i j) x) ≤ (g.μ s) x + c :=
      (g.tangent i j x).trans (add_le_add le_rfl st.cheap)
    have hvz : (g.μ s) z ≤ (g.μ s) a + ((g.μ s) f + c) := by
      apply ((g.μ s)).map_sub_le
      · rw [((g.μ s)).map_mul]
        exact add_le_add le_rfl (cheap f)
      · rw [((g.μ s)).map_mul, add_comm ((g.μ s) f), ← add_assoc]
        exact add_le_add (cheap a) le_rfl
    change a ≠ 0 at hne
    apply WithBot.le_of_add_le_add_left (((g.μ s)).ne_bot hne)
    rw [← ((g.μ s)).map_mul, ← Finset.card_erase_add_one hw, succ_nsmul',
      ← sub_add_cancel (a * h) (b * f)]
    apply ((g.μ s)).map_add_le
    · rw [← add_assoc ((g.μ s) f), ← add_assoc]
      exact he.trans (add_le_add hvz le_rfl)
    · rw [((g.μ s)).map_mul, add_comm ((g.μ s) f), ← add_assoc]
      exact add_le_add (hba.trans (add_le_add le_rfl
        (le_add_of_nonneg_right (nsmul_nonneg st.nonneg _)))) le_rfl

variable {L : ℕ} [Finite σ] [CharP K p]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Stable.word_bound (hj : k.val = j.val + 1) (hd : Deg (wt p) (L * ((p : ℝ) ^ k.val)) f)
    (st : Stable g j k (2 ^ (Finset.card (words σ L)) * (L * ((p : ℝ) ^ k.val))) c) (l : List σ) :
    (g.μ s) (word p k l f) ≤ (g.μ s) f + (l.length * (Finset.card (words σ L))) • c := by
  induction l with
  | nil => simp [word_nil]
  | cons i l ih =>
    have hx := deg_word' (k := k) hd l
    rw [word_cons, ← iterate_D p i j k hj, List.length_cons, add_mul,
      one_mul, add_smul, ← add_assoc]
    exact ((Sat.iterate p).bound (supported hx) (by positivity) hx st).trans
      (add_le_add ih le_rfl)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Stable.advance (hj : k.val = j.val + 1) (hL : L < p)
    (st : Stable g j k (2 ^ (Finset.card (words σ L)) * (L * ((p : ℝ) ^ k.val))) c)
    (hf : f ≠ 0) (hd : Deg (wt p) (L * ((p : ℝ) ^ k.val)) f) :
    max 0 (g.μ k.val f) ≤ (g.μ s) f + (L * (Finset.card (words σ L)) + 1) • c := by
  rw [succ_nsmul, ← add_assoc]
  have cost {l : List σ} (hl : l ∈ words σ L) :
      (g.μ s) (word p k l f) ≤ (g.μ s) f + (L * (Finset.card (words σ L))) • c :=
    (st.word_bound hj hd l).trans (add_le_add le_rfl
      (nsmul_le_nsmul_left st.nonneg (Nat.mul_le_mul_right _ (mem_words.mp hl))))
  refine max_le ?_ ?_
  · obtain ⟨l, hl, hne, hlo⟩ := (supported hd).top hf
    have st' := st.mono (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact le_trans ((le_max_left ..).trans (st'.lower hlo (deg_word' hd l) hne))
      (add_le_add (cost hl) le_rfl)
  · obtain ⟨l, hl, hpres, hlast⟩ := (supported hd).terminal
      (fun x => g.μ k.val f ≤ g.μ k.val x) (by simpa using hf) le_rfl
    apply hpres.trans
    refine le_trans ?_ ((cost hl).trans (le_add_of_nonneg_right st.nonneg))
    by_contra! h
    obtain ⟨i, hi⟩ := g.recover k hL (deg_word' hd l) h
    exact hlast i (hpres.trans hi)

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
end

-- OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
section


namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Fintype σ] [Field K]
variable {s p : ℕ} [NeZero s] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s}

local instance (d : Data σ s M p K Γ) (n : ℕ) : (d.μ n).Faithful := d.faithful n

variable (g j) in

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
def Bound (L : ℕ) : Prop :=
  ∀ ⦃f⦄, f ≠ 0 → Deg (wt p) (L * (p : ℝ) ^ j.val) f →
    max 0 ((g.μ j.val) f) ≤ (g.μ s) f + (p ^ j.val) • g.t

variable {f : WP σ s K}

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem scale_bot {n : ℕ} (hn : n ≠ 0) : n • (⊥ : WithBot Γ) = ⊥ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [succ_nsmul, WithBot.add_bot]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem cancel {a b : WithBot Γ} {n : ℕ} (hn : n ≠ 0) :
    n • a ≤ n • b → a ≤ b := by
  cases a with
  | bot => exact fun _ => bot_le
  | coe a =>
    rw [← WithBot.coe_nsmul]
    cases b with
    | bot =>
      rw [scale_bot hn]
      intro h
      exact (WithBot.coe_ne_bot (bot_unique h)).elim
    | coe b => rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, WithBot.coe_le_coe,
        nsmul_le_nsmul_iff_right hn]; exact id

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem scale_max (x : WithBot Γ) (n : ℕ) :
    n • max 0 x = max 0 (n • x) := by
  have mono : Monotone (fun y : WithBot Γ => n • y) := fun _ _ h => nsmul_le_nsmul_right h _
  simpa using mono.map_max (a := 0) (b := x)


set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem extract (root : Root.Compare) {L : ℕ} (hj : k.val = j.val + 1)
    (ih : Bound g j L) (h : Lower p k f)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) (hn : f ≠ 0) :
    max 0 ((g.μ j.val) f) ≤ (g.μ s) f + ((1 + (Fintype.card σ) * (2 + M)) * (p ^ k.val)) • g.t := by
  have tangent (i l x) : (g.μ s) (D p i l x) ≤ (g.μ s) x + p ^ l.val • (M • g.t) := by
    rw [← mul_smul, mul_comm]
    exact g.tangent i l x
  rw [hj, pow_succ', mul_left_comm] at hd
  obtain ⟨x, hx, hplus, hord⟩ := root k (g.μ j.val) (g.μ s) g.nonneg (nsmul_nonneg g.nonneg M)
    (g.slot _) (g.slot _) tangent h hd
  have hne : x ≠ 0 := by
    intro hz
    rw [hz, (g.μ j.val).map_zero, scale_bot (Fact.out (p := p.Prime)).ne_zero, WithBot.bot_add] at hplus
    exact (g.μ j.val).ne_bot hn (bot_unique hplus)
  have step : p • max 0 ((g.μ j.val) x) ≤ p • (g.μ s) x + (p ^ k.val) • g.t := by
    rw [hj, pow_succ', mul_smul, ← smul_add]
    exact nsmul_le_nsmul_right (ih hne hx) _
  calc
    _ ≤ p • max 0 ((g.μ j.val) x) + ((Fintype.card σ) * (p ^ k.val)) • g.t :=
      max_le (add_nonneg (nsmul_nonneg (le_max_left ..) _) (nsmul_nonneg g.nonneg _))
        (hplus.trans (add_le_add (nsmul_le_nsmul_right (le_max_right ..) p) le_rfl))
    _ ≤ (g.μ s) f + ((Fintype.card σ) * (p ^ k.val)) • (g.t + M • g.t) + (p ^ k.val) • g.t + ((Fintype.card σ) * (p ^ k.val)) • g.t :=
      by exact add_le_add (step.trans (add_le_add hord le_rfl)) le_rfl
    _ = _ := by
      rw [smul_add, ← mul_smul, ← add_smul]
      simp only [add_assoc, ← add_smul]
      ring_nf

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem amplify (root : Root.Compare) {L H C : ℕ} (hj : k.val = j.val + 1)
    (hpos : H ≠ 0) (hcost : M * p ^ j.val ≤ C) (hampl : (1 + (Fintype.card σ) * (2 + M)) * (p ^ k.val) ≤ H * C)
    (ih : Bound g j (H * L)) :
    Stable g j k (L * (p : ℝ) ^ k.val) (C • g.t) := by
  refine ⟨nsmul_le_nsmul_left g.nonneg hcost, ?_⟩
  intro x h hd hn
  have hl : Lower p k (x ^ H) := fun i => by
    rw [Derivation.leibniz_pow, h]
    simp
  apply cancel hpos
  rw [scale_max, smul_add, ← (g.μ j.val).map_pow, ← ((g.μ s)).map_pow, ← mul_smul]
  exact (extract root hj ih hl (by rw [Nat.cast_mul, mul_assoc]; exact hd.pow H)
    (pow_ne_zero H hn)).trans (add_le_add le_rfl (nsmul_le_nsmul_left g.nonneg hampl))

variable {L : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem Bound.step (root : Root.Compare) (hj : k.val = j.val + 1)
    (hL : L < p) (hp : (M + 1) * (L * (Finset.card (words σ L)) + 1) ≤ p)
    (ih : Bound g j (((1 + (Fintype.card σ) * (2 + M)) * 2 * (L * (Finset.card (words σ L)) + 1)) * (2 ^ (Finset.card (words σ L)) * L))) :
    Bound g k L := by
  have hB : 0 < (L * (Finset.card (words σ L)) + 1) := by omega
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).pos
  have hc : (M + 1) * p ^ j.val ≤ (p ^ k.val) / (L * (Finset.card (words σ L)) + 1) := by
    rw [Nat.le_div_iff_mul_le hB, mul_right_comm, hj, pow_succ']
    exact Nat.mul_le_mul_right _ hp
  have hbig : 1 ≤ (p ^ k.val) / (L * (Finset.card (words σ L)) + 1) := le_trans (Nat.mul_pos (Nat.zero_lt_succ M) (pow_pos hp1 _)) hc
  have hround : (p ^ k.val) ≤ 2 * ((L * (Finset.card (words σ L)) + 1) * ((p ^ k.val) / (L * (Finset.card (words σ L)) + 1))) := by
    have hb := Nat.mul_le_mul_left (L * (Finset.card (words σ L)) + 1) hbig
    have := Nat.mod_add_div (p ^ k.val) (L * (Finset.card (words σ L)) + 1)
    have := Nat.mod_lt (p ^ k.val) hB
    omega
  have hcost : M * p ^ j.val ≤ (p ^ k.val) / (L * (Finset.card (words σ L)) + 1) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ M)) hc
  have hampl : (1 + (Fintype.card σ) * (2 + M)) * (p ^ k.val) ≤ (1 + (Fintype.card σ) * (2 + M)) * 2 * (L * (Finset.card (words σ L)) + 1) * ((p ^ k.val) / (L * (Finset.card (words σ L)) + 1)) := by
    rw [mul_assoc ((1 + (Fintype.card σ) * (2 + M)) * 2), mul_assoc]
    exact Nat.mul_le_mul_left _ hround
  have st := amplify root hj (by positivity) hcost hampl ih
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at st
  intro x hn hd
  apply (st.advance hj hL hn hd).trans
  rw [← mul_smul]
  exact add_le_add le_rfl (nsmul_le_nsmul_left g.nonneg (Nat.mul_div_le _ _))

open Filter

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem estimate (root : Root.Compare) : Estimate := by
  intro τ _ s _ m l k
  induction k using WellFoundedLT.induction generalizing l with
  | ind k ih =>
    by_cases hz : k.val = 0
    · filter_upwards [eventually_gt_atTop l] with p hp
      intro _ K _ _ _ Γ _ _ _ g f hn hd
      rw [hz, pow_zero, mul_one] at hd
      obtain ⟨ha, hb⟩ := g.base hp hn hd
      rw [hz]
      exact (max_le le_rfl hb).trans (add_nonneg ha (nsmul_nonneg g.nonneg _))
    · let j : Fin s := ⟨k.val - 1, by omega⟩
      have hj : k.val = j.val + 1 := by dsimp [j]; omega
      let a := 1 + Fintype.card τ * (2 + m)
      let n := (words τ l).card
      let b := l * n + 1
      filter_upwards [eventually_gt_atTop l, eventually_ge_atTop ((m + 1) * b),
        ih j (by omega) (a * 2 * b * (2 ^ n * l))] with p hl hp h
      intro _ K _ _ _ Γ _ _ _ g f hn hd
      exact Bound.step root hj hl hp (fun {_} => h g) hn hd

end OAI.NumberTheory.ABC.Effective.Line.Valued
end
