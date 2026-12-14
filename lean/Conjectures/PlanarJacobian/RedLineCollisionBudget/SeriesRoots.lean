import Mathlib
import Conjectures.PlanarJacobian.RedLineCollisionBudget.MinimalPoly

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

/-! ### 1. Valuation helpers on `LaurentSeries k` (`HahnSeries ℤ k`) -/

/-- `valGe f r` means all coefficients of `f` at exponents `< r` vanish, i.e., `v_s(f) ≥ r`. -/
def valGe {k : Type*} [Field k] (f : LaurentSeries k) (r : ℤ) : Prop :=
  ∀ j : ℤ, j < r → f.coeff j = 0

lemma valGe_zero {k : Type*} [Field k] (r : ℤ) : valGe (0 : LaurentSeries k) r :=
  fun _ _ => rfl

lemma valGe_mono {k : Type*} [Field k] {f : LaurentSeries k} {r₁ r₂ : ℤ}
    (h : valGe f r₁) (hle : r₂ ≤ r₁) : valGe f r₂ :=
  fun j hj => h j (lt_of_lt_of_le hj hle)

lemma valGe_add {k : Type*} [Field k] {f g : LaurentSeries k} {r : ℤ}
    (hf : valGe f r) (hg : valGe g r) : valGe (f + g) r := by
  intro j hj
  rw [HahnSeries.coeff_add, hf j hj, hg j hj, add_zero]

lemma valGe_neg {k : Type*} [Field k] {f : LaurentSeries k} {r : ℤ}
    (hf : valGe f r) : valGe (-f) r := by
  intro j hj
  rw [HahnSeries.coeff_neg, hf j hj, neg_zero]

lemma valGe_sub {k : Type*} [Field k] {f g : LaurentSeries k} {r : ℤ}
    (hf : valGe f r) (hg : valGe g r) : valGe (f - g) r := by
  rw [sub_eq_add_neg]; exact valGe_add hf (valGe_neg hg)

lemma valGe_sum {k ι : Type*} [Field k] (s : Finset ι) (f : ι → LaurentSeries k) (r : ℤ)
    (h : ∀ i ∈ s, valGe (f i) r) : valGe (∑ i ∈ s, f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valGe_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valGe_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma valGe_iff_orderTop {k : Type*} [Field k] (f : LaurentSeries k) (r : ℤ) :
    valGe f r ↔ (r : WithTop ℤ) ≤ f.orderTop := by
  constructor
  · intro h
    by_cases hf : f = 0
    · simp [hf]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_le_coe]
      by_contra hlt
      push Not at hlt
      have hne : f.coeff f.order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hf
      exact hne (h f.order hlt)
  · intro h j hj
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hj) h)

lemma valGe_of_ne_zero {k : Type*} [Field k] {f : LaurentSeries k} (hf : f ≠ 0) :
    valGe f f.order := by
  rw [valGe_iff_orderTop, HahnSeries.order_eq_orderTop_of_ne_zero hf]

lemma order_ge_of_valGe {k : Type*} [Field k] {f : LaurentSeries k} {r : ℤ}
    (hf : f ≠ 0) (h : valGe f r) : r ≤ f.order := by
  rw [valGe_iff_orderTop, ← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_le_coe] at h
  exact h

lemma order_eq_of_valGe_and_ne {k : Type*} [Field k] {f : LaurentSeries k} {r : ℤ}
    (hge : valGe f r) (hne : f.coeff r ≠ 0) : f ≠ 0 ∧ f.order = r := by
  have hf : f ≠ 0 := fun h0 => hne (by simp [h0])
  refine ⟨hf, le_antisymm ?_ (order_ge_of_valGe hf hge)⟩
  exact HahnSeries.order_le_of_coeff_ne_zero hne

lemma valGe_mul {k : Type*} [Field k] {f g : LaurentSeries k} {r₁ r₂ : ℤ}
    (hf : valGe f r₁) (hg : valGe g r₂) : valGe (f * g) (r₁ + r₂) := by
  rw [valGe_iff_orderTop] at hf hg ⊢
  calc ((r₁ + r₂ : ℤ) : WithTop ℤ) = (r₁ : WithTop ℤ) + (r₂ : WithTop ℤ) := rfl
    _ ≤ f.orderTop + g.orderTop := add_le_add hf hg
    _ ≤ (f * g).orderTop := HahnSeries.orderTop_add_le_mul

lemma valGe_C {k : Type*} [Field k] (c : k) : valGe (HahnSeries.C c) 0 := by
  intro j hj
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h
  · omega
  · rfl

lemma valGe_C_mul {k : Type*} [Field k] (c : k) {f : LaurentSeries k} {r : ℤ}
    (hf : valGe f r) : valGe (HahnSeries.C c * f) r := by
  simpa using valGe_mul (valGe_C c) hf

lemma valGe_pow {k : Type*} [Field k] {f : LaurentSeries k} {r : ℤ}
    (hf : valGe f r) (d : ℕ) : valGe (f ^ d) (d * r) := by
  induction d with
  | zero =>
    simpa [pow_zero] using valGe_C (1 : k)
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact valGe_mul ih hf

lemma valGe_prod {k ι : Type*} [Field k] (s : Finset ι) (f : ι → LaurentSeries k) (r : ι → ℤ)
    (h : ∀ i ∈ s, valGe (f i) (r i)) : valGe (∏ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valGe_C (1 : k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact valGe_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma order_mul_eq {k : Type*} [Field k] {f g : LaurentSeries k} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order + g.order := by
  have h1 := HahnSeries.orderTop_mul f g
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hf hg),
    ← HahnSeries.order_eq_orderTop_of_ne_zero hf,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hg] at h1
  exact WithTop.coe_eq_coe.mp h1

lemma order_pow_eq {k : Type*} [Field k] {f : LaurentSeries k} (hf : f ≠ 0) (d : ℕ) :
    (f ^ d).order = d * f.order := by
  induction d with
  | zero => simp [HahnSeries.order_one]
  | succ d ih =>
    rw [pow_succ, order_mul_eq (pow_ne_zero d hf) hf, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

lemma order_prod_eq {k ι : Type*} [Field k] (s : Finset ι) (f : ι → LaurentSeries k)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.order_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [order_mul_eq (hf a (Finset.mem_insert_self a s)) hprod_ne,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma order_inv_eq {k : Type*} [Field k] {f : LaurentSeries k} (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h1 := order_mul_eq hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h1
  omega

lemma valGe_div {k : Type*} [Field k] {f g : LaurentSeries k} {r₁ r₂ : ℤ}
    (hf : valGe f r₁) (hg : g ≠ 0) (hgo : g.order = r₂) :
    valGe (f / g) (r₁ - r₂) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  have hinv : valGe g⁻¹ (-r₂) := by
    rw [← hgo, ← order_inv_eq hg]
    exact valGe_of_ne_zero (inv_ne_zero hg)
  exact valGe_mul hf hinv

lemma order_add_eq_left_of_valGe {k : Type*} [Field k] {f g : LaurentSeries k}
    (hf : f ≠ 0) (hg : valGe g (f.order + 1)) :
    f + g ≠ 0 ∧ (f + g).order = f.order := by
  have hge : valGe (f + g) f.order := valGe_add (valGe_of_ne_zero hf) (valGe_mono hg (by omega))
  have hne : (f + g).coeff f.order ≠ 0 := by
    rw [HahnSeries.coeff_add, hg f.order (by omega), add_zero, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hf
  exact order_eq_of_valGe_and_ne hge hne

lemma algebraMap_laurent_eq_C {k : Type*} [Field k] (c : k) :
    algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
  change HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) c) = HahnSeries.C c
  rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

lemma aeval_laurent_eq_sum_range {k : Type*} [Field k] (t : LaurentSeries k) (f : Polynomial k) :
    Polynomial.aeval t f =
      ∑ i ∈ Finset.range (f.natDegree + 1), HahnSeries.C (f.coeff i) * t ^ i := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [algebraMap_laurent_eq_C]

lemma order_aeval_poly {k : Type*} [Field k] {t : LaurentSeries k}
    (ht : t ≠ 0) (hto : t.order = -1) (f : Polynomial k) (hf : f ≠ 0) :
    Polynomial.aeval t f ≠ 0 ∧ (Polynomial.aeval t f).order = -(f.natDegree : ℤ) := by
  let d := f.natDegree
  have hlead : (Polynomial.aeval t f).coeff (-(d : ℤ)) =
      f.leadingCoeff * t.leadingCoeff ^ d := by
    rw [aeval_laurent_eq_sum_range]
    have hcoeff_sum : (∑ i ∈ Finset.range (d + 1),
        HahnSeries.C (f.coeff i) * t ^ i).coeff (-(d : ℤ)) =
        (HahnSeries.C (f.coeff d) * t ^ d).coeff (-(d : ℤ)) := by
      rw [HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single d]
      · intro i hi hid
        have hilt : i < d := by have := Finset.mem_range.mp hi; omega
        have hv : valGe (HahnSeries.C (f.coeff i) * t ^ i) (-(i : ℤ)) := by
          have := valGe_pow (valGe_of_ne_zero ht) i
          rw [hto] at this
          simpa using valGe_C_mul (f.coeff i) this
        exact hv (-(d : ℤ)) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    rw [hcoeff_sum]
    have htpow : (t ^ d).order = -(d : ℤ) := by rw [order_pow_eq ht d, hto]; ring
    have hcoeff_C : (HahnSeries.C (f.coeff d) * t ^ d).coeff (-(d : ℤ)) =
        f.coeff d * (t ^ d).coeff (-(d : ℤ)) := by
      simp
    rw [hcoeff_C, ← htpow, ← HahnSeries.leadingCoeff_eq]
    have hlc_pow : (t ^ d).leadingCoeff = t.leadingCoeff ^ d := by
      induction d with
      | zero => simp [HahnSeries.leadingCoeff_one]
      | succ d ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]
    rw [hlc_pow]; rfl
  have hge : valGe (Polynomial.aeval t f) (-(d : ℤ)) := by
    rw [aeval_laurent_eq_sum_range]
    apply valGe_sum
    intro i hi
    have hle : i ≤ d := by have := Finset.mem_range.mp hi; omega
    have hv : valGe (HahnSeries.C (f.coeff i) * t ^ i) (-(i : ℤ)) := by
      have := valGe_pow (valGe_of_ne_zero ht) i
      rw [hto] at this
      simpa using valGe_C_mul (f.coeff i) this
    exact valGe_mono hv (by omega)
  have hne : (Polynomial.aeval t f).coeff (-(d : ℤ)) ≠ 0 := by
    rw [hlead]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (pow_ne_zero d (HahnSeries.leadingCoeff_ne_zero.mpr ht))
  exact order_eq_of_valGe_and_ne hge hne

/-! ### 2. Scaling automorphism `s ↦ ζ s` on `LaurentSeries k` -/

def scaleSeries {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0) :
    LaurentSeries k →+* LaurentSeries k where
  toFun f :=
    { coeff := fun j => ζ ^ j * f.coeff j
      isPWO_support' := by
        apply f.isPWO_support.mono
        intro j hj
        simp only [Function.mem_support, ne_eq] at hj ⊢
        intro h0; exact hj (by simp [h0]) }
  map_one' := by
    ext j
    simp only [HahnSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' f g := by
    ext n
    simp only [HahnSeries.coeff_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr
    · ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, mul_eq_zero,
        zpow_ne_zero _ hζ, false_or]
    · rintro ⟨i, j⟩ hij
      have hadd : i + j = n := (Finset.mem_antidiagonal.mp hij).2.2
      rw [← hadd, zpow_add₀ hζ]
      ring
  map_zero' := by ext j; simp
  map_add' f g := by ext j; simp [mul_add]

@[simp] lemma scaleSeries_coeff {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0)
    (f : LaurentSeries k) (j : ℤ) :
    (scaleSeries ζ hζ f).coeff j = ζ ^ j * f.coeff j := rfl

lemma scaleSeries_C {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0) (c : k) :
    scaleSeries ζ hζ (HahnSeries.C c) = HahnSeries.C c := by
  ext j
  rw [scaleSeries_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

lemma scaleSeries_single {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0) (r : ℤ) (c : k) :
    scaleSeries ζ hζ (HahnSeries.single r c) = HahnSeries.single r (ζ ^ r * c) := by
  ext j
  rw [scaleSeries_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · simp

lemma scaleSeries_order {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0) {f : LaurentSeries k}
    (hf : f ≠ 0) :
    scaleSeries ζ hζ f ≠ 0 ∧ (scaleSeries ζ hζ f).order = f.order := by
  apply order_eq_of_valGe_and_ne
  · intro j hj
    rw [scaleSeries_coeff, valGe_of_ne_zero hf j hj, mul_zero]
  · rw [scaleSeries_coeff, ← HahnSeries.leadingCoeff_eq]
    exact mul_ne_zero (zpow_ne_zero _ hζ) (HahnSeries.leadingCoeff_ne_zero.mpr hf)

lemma scaleSeries_valGe {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0) {f : LaurentSeries k}
    {r : ℤ} (hf : valGe f r) : valGe (scaleSeries ζ hζ f) r := by
  intro j hj
  rw [scaleSeries_coeff, hf j hj, mul_zero]

lemma scaleSeries_aeval {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0)
    (t : LaurentSeries k) (f : Polynomial k) :
    scaleSeries ζ hζ (Polynomial.aeval t f) = Polynomial.aeval (scaleSeries ζ hζ t) f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_laurent_eq_C]
    congr 1
    exact scaleSeries_C ζ hζ c

lemma scaleSeries_evalB {k : Type*} [Field k] (ζ : k) (hζ : ζ ≠ 0)
    (x y : LaurentSeries k) (F : B k) :
    scaleSeries ζ hζ (evalB x y F) = evalB (scaleSeries ζ hζ x) (scaleSeries ζ hζ y) F := by
  induction F using Polynomial.induction_on' with
  | add A B hA hB => simp [map_add, hA, hB]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleSeries_aeval]

lemma evalB_aeval_t {k : Type*} [Field k] (p q : Polynomial k) (t : LaurentSeries k) (F : B k) :
    Polynomial.aeval t (evalB p q F) = evalB (Polynomial.aeval t p) (Polynomial.aeval t q) F := by
  induction F using Polynomial.induction_on' with
  | add A B hA hB => simp [map_add, hA, hB]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalB_C, evalB_X,
      aeval_eq_comp]
    congr 1
    rw [Polynomial.aeval_comp]

/-! ### 3. Constructing `t(s) ∈ LaurentSeries k` with `p(t(s)) = s^{-n}` -/

private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma poly_pow_add_monomial_coeff {k : Type*} [CommRing k]
    (V : Polynomial k) (hV0 : V.coeff 0 = 1) (c : k) (m : ℕ) (hm : 1 ≤ m) :
    ∀ (d r : ℕ), r ≤ m →
      ((V + Polynomial.C c * Polynomial.X ^ m) ^ d).coeff r =
        (V ^ d).coeff r + if r = m then (d : k) * c else 0 := by
  intro d
  induction d with
  | zero =>
    intro r _; simp
  | succ d ih =>
    intro r hr
    let w := Polynomial.C c * Polynomial.X ^ m
    have hV_pow0 : ∀ j, ((V + w) ^ j).coeff 0 = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, Polynomial.mul_coeff_zero, ihj, Polynomial.coeff_add, hV0]
        have hw0 : w.coeff 0 = 0 := by
          simp only [w, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [ite_eq_right (by omega), mul_zero]
        rw [hw0, add_zero, one_mul]
    rw [pow_succ, pow_succ, mul_add, Polynomial.coeff_add]
    -- Term 1: ((V + w)^d * V).coeff r
    have hterm1 : ((V + w) ^ d * V).coeff r =
        (V ^ d * V).coeff r + if r = m then (d : k) * c else 0 := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, ((V + w) ^ d).coeff x.1 * V.coeff x.2 =
          (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, (V ^ d).coeff x.1 * V.coeff x.2) +
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, (if x.1 = m then (d : k) * c else 0) * V.coeff x.2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        rintro ⟨a, b⟩ hab
        have hle : a ≤ m := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
        rw [ih a hle, add_mul]
      rw [hsplit]
      congr 1
      by_cases hrm : r = m
      · subst hrm
        rw [ite_eq_left rfl, Finset.sum_eq_single (r, 0)]
        · simp [hV0]
        · rintro ⟨a, b⟩ hab hne
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have ham : a ≠ r := by
            intro h; apply hne; ext <;> dsimp <;> omega
          simp [ham]
        · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero r)) h
      · rw [ite_eq_right hrm]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ham : a ≠ m := by omega
        simp [ham]
    -- Term 2: ((V + w)^d * w).coeff r
    have hterm2 : ((V + w) ^ d * w).coeff r = if r = m then c else 0 := by
      simp only [w]
      rw [mul_left_comm, Polynomial.coeff_C_mul, mul_comm ((V + w) ^ d), Polynomial.coeff_X_pow_mul']
      by_cases hrm : r = m
      · subst hrm
        rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, hV_pow0 d, mul_one]
      · have hlt : ¬ m ≤ r := by omega
        rw [ite_eq_right hlt, ite_eq_right hrm, mul_zero]
    rw [hterm1, hterm2]
    split_ifs with hrm
    · push_cast; ring
    · simp

private lemma poly_pow_coeff_congr {k : Type*} [CommRing k] {f g : Polynomial k} {m : ℕ}
    (h : ∀ r ≤ m, f.coeff r = g.coeff r) :
    ∀ (d r : ℕ), r ≤ m → (f ^ d).coeff r = (g ^ d).coeff r := by
  intro d
  induction d with
  | zero => intro r _; simp
  | succ d ih =>
    intro r hr
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [ih a (by omega), h b (by omega)]

private lemma powerSeries_pow_coeff_eq_poly {k : Type*} [CommRing k]
    (v : PowerSeries k) (V : Polynomial k) (m : ℕ)
    (h : ∀ r ≤ m, PowerSeries.coeff r v = V.coeff r) :
    ∀ (d r : ℕ), r ≤ m → PowerSeries.coeff r (v ^ d) = (V ^ d).coeff r := by
  intro d
  induction d with
  | zero => intro r _; simp [PowerSeries.coeff_one, Polynomial.coeff_one]
  | succ d ih =>
    intro r hr
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [ih a (by omega), h b (by omega)]

theorem exists_series_param {k : Type*} [Field k] [CharZero k]
    (p : Polynomial k) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ t : LaurentSeries k,
      t ≠ 0 ∧
      t.order = -1 ∧
      t.leadingCoeff = 1 ∧
      Polynomial.aeval t p = HahnSeries.single (-(p.natDegree : ℤ)) 1 := by
  set n := p.natDegree
  let P_step : Polynomial k → Polynomial k := fun V =>
    V ^ n - ∑ j ∈ Finset.Icc 1 n, Polynomial.C (p.coeff (n - j)) * Polynomial.X ^ j * V ^ j
  let Vseq : ℕ → Polynomial k := fun m => Nat.rec (1 : Polynomial k)
    (fun m' V => V + Polynomial.C (-(n : k)⁻¹ * (P_step V).coeff (m' + 1)) * Polynomial.X ^ (m' + 1)) m
  have hV0 : ∀ m, (Vseq m).coeff 0 = 1 := by
    intro m
    induction m with
    | zero => simp [Vseq]
    | succ m ih =>
      simp only [Vseq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ih, ite_eq_right (Nat.succ_ne_zero m).symm, mul_zero, add_zero]
  have hV_agree : ∀ m r, r ≤ m → (Vseq (m + 1)).coeff r = (Vseq m).coeff r := by
    intro m r hr
    simp only [Vseq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), mul_zero, add_zero]
  have hV_agree_le : ∀ {m₁ m₂ r}, r ≤ m₁ → m₁ ≤ m₂ → (Vseq m₂).coeff r = (Vseq m₁).coeff r := by
    intro m₁ m₂ r hr hle
    induction hle with
    | refl => rfl
    | @step m' hle' ih => rw [hV_agree m' r (le_trans hr hle'), ih]
  have hPstep : ∀ m r, r ≤ m → (P_step (Vseq m)).coeff r = if r = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      have hVseq0 : Vseq 0 = 1 := rfl
      rw [hVseq0]
      simp only [P_step, one_pow, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
        poly_finset_sum_coeff, ite_true, sub_eq_self]
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    | succ m ih =>
      intro r hr
      let V := Vseq m
      let c := -(n : k)⁻¹ * (P_step V).coeff (m + 1)
      have hVsucc : Vseq (m + 1) = V + Polynomial.C c * Polynomial.X ^ (m + 1) := rfl
      have hpow_n : ((Vseq (m + 1)) ^ n).coeff r =
          (V ^ n).coeff r + if r = m + 1 then (n : k) * c else 0 := by
        rw [hVsucc]
        exact poly_pow_add_monomial_coeff V (hV0 m) c (m + 1) (by omega) n r hr
      have hsum_eq : (∑ j ∈ Finset.Icc 1 n, Polynomial.C (p.coeff (n - j)) *
            Polynomial.X ^ j * (Vseq (m + 1)) ^ j).coeff r =
          (∑ j ∈ Finset.Icc 1 n, Polynomial.C (p.coeff (n - j)) *
            Polynomial.X ^ j * V ^ j).coeff r := by
        rw [poly_finset_sum_coeff, poly_finset_sum_coeff]
        apply Finset.sum_congr rfl
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
        split_ifs with hjr
        · congr 1
          exact poly_pow_coeff_congr (fun i hi => hV_agree m i (by omega)) j (r - j) (by omega)
        · rfl
      have hdiff : (P_step (Vseq (m + 1))).coeff r =
          (P_step V).coeff r + if r = m + 1 then (n : k) * c else 0 := by
        simp only [P_step, Polynomial.coeff_sub]
        rw [hpow_n, hsum_eq]; ring
      rw [hdiff]
      by_cases hrm : r = m + 1
      · subst hrm
        rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero m)]
        dsimp only [c]
        have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]; ring
      · rw [ite_eq_right hrm, add_zero]
        exact ih r (by omega)
  -- Build PowerSeries v from diagonal coefficients `(Vseq m).coeff m`
  let v : PowerSeries k := PowerSeries.mk fun m => (Vseq m).coeff m
  have hv_agree : ∀ m r, r ≤ m → PowerSeries.coeff r v = (Vseq m).coeff r := by
    intro m r hr
    rw [PowerSeries.coeff_mk]
    exact (hV_agree_le le_rfl hr).symm
  have hv_eq : v ^ n - ∑ j ∈ Finset.Icc 1 n,
      PowerSeries.C (p.coeff (n - j)) * PowerSeries.X ^ j * v ^ j = 1 := by
    ext m
    rw [map_sub, map_sum, PowerSeries.coeff_one]
    have h1 : PowerSeries.coeff m (v ^ n) = ((Vseq m) ^ n).coeff m :=
      powerSeries_pow_coeff_eq_poly v (Vseq m) m (hv_agree m) n m le_rfl
    have h2 : ∑ j ∈ Finset.Icc 1 n,
        PowerSeries.coeff m (PowerSeries.C (p.coeff (n - j)) * PowerSeries.X ^ j * v ^ j) =
        (∑ j ∈ Finset.Icc 1 n,
          Polynomial.C (p.coeff (n - j)) * Polynomial.X ^ j * (Vseq m) ^ j).coeff m := by
      rw [poly_finset_sum_coeff]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, Polynomial.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
      split_ifs with hjm
      · congr 1
        exact powerSeries_pow_coeff_eq_poly v (Vseq m) m (hv_agree m) j (m - j) (by omega)
      · rfl
    rw [h1, h2]
    have hp := hPstep m m le_rfl
    simpa [P_step, Polynomial.coeff_sub] using hp
  -- Lift to LaurentSeries k
  let vL : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k v
  let s : LaurentSeries k := HahnSeries.single (1 : ℤ) (1 : k)
  have hvL_ord : vL ≠ 0 ∧ vL.order = 0 := by
    apply order_eq_of_valGe_and_ne
    · intro j hj
      have hneg : ¬ (0 ≤ j) := by omega
      change (HahnSeries.ofPowerSeries ℤ k v).coeff j = 0
      rw [HahnSeries.ofPowerSeries_apply]
      simp [HahnSeries.embDomain_of_notMem_range, hneg]
    · have h0 : vL.coeff 0 = PowerSeries.coeff 0 v := HahnSeries.ofPowerSeries_apply_coeff v 0
      rw [h0, hv_agree 0 0 le_rfl, hV0 0]
      exact one_ne_zero
  have hvL_lc : vL.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hvL_ord.2]
    have h0 : vL.coeff 0 = PowerSeries.coeff 0 v := HahnSeries.ofPowerSeries_apply_coeff v 0
    rw [h0, hv_agree 0 0 le_rfl, hV0 0]
  have hs_ne : s ≠ 0 := by
    intro h0; have := congrArg (fun f : LaurentSeries k => f.coeff 1) h0
    simp [s] at this
  have hs_ord : s.order = 1 := HahnSeries.order_single one_ne_zero
  have hs_lc : s.leadingCoeff = 1 := HahnSeries.leadingCoeff_of_single
  let t : LaurentSeries k := (s * vL)⁻¹
  have hsv_ne : s * vL ≠ 0 := mul_ne_zero hs_ne hvL_ord.1
  have ht_ne : t ≠ 0 := inv_ne_zero hsv_ne
  have ht_ord : t.order = -1 := by
    rw [order_inv_eq hsv_ne, order_mul_eq hs_ne hvL_ord.1, hs_ord, hvL_ord.2, add_zero]
  have ht_lc : t.leadingCoeff = 1 := by
    have h1 := HahnSeries.leadingCoeff_mul (s * vL) t
    rw [mul_inv_cancel₀ hsv_ne, HahnSeries.leadingCoeff_one,
      HahnSeries.leadingCoeff_mul, hs_lc, hvL_lc, one_mul, one_mul] at h1
    exact h1.symm
  have hvL_eq : vL ^ n - ∑ j ∈ Finset.Icc 1 n,
      HahnSeries.C (p.coeff (n - j)) * s ^ j * vL ^ j = 1 := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ k) hv_eq
    simpa [vL, s, map_sub, map_sum, map_mul, map_pow, map_one,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] using h
  have haeval : Polynomial.aeval t p = HahnSeries.single (-(n : ℤ)) 1 := by
    have h1 : vL ^ n = 1 + ∑ j ∈ Finset.Icc 1 n,
        HahnSeries.C (p.coeff (n - j)) * (s * vL) ^ j := by
      have hmul : ∀ j, HahnSeries.C (p.coeff (n - j)) * s ^ j * vL ^ j =
          HahnSeries.C (p.coeff (n - j)) * (s * vL) ^ j := fun j => by rw [mul_pow]; ring
      simp_rw [hmul] at hvL_eq
      linear_combination hvL_eq
    have ht_inv : s * vL = t⁻¹ := (inv_inv (s * vL)).symm
    have hs_inv_n : s⁻¹ ^ n = HahnSeries.single (-(n : ℤ)) 1 := by
      have hsinv : s⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
        apply inv_eq_of_mul_eq_one_right
        simp [s, HahnSeries.single_mul_single]
      rw [hsinv, HahnSeries.single_pow]
      simp
    have htn : t ^ n * vL ^ n = HahnSeries.single (-(n : ℤ)) 1 := by
      calc t ^ n * vL ^ n = ((s * vL)⁻¹ * vL) ^ n := by rw [← mul_pow]
        _ = (s⁻¹ * (vL⁻¹ * vL)) ^ n := by rw [mul_inv, mul_assoc]
        _ = s⁻¹ ^ n := by rw [inv_mul_cancel₀ hvL_ord.1, mul_one]
        _ = HahnSeries.single (-(n : ℤ)) 1 := hs_inv_n
    rw [← htn, h1, mul_add, mul_one, Finset.mul_sum]
    rw [aeval_laurent_eq_sum_range]
    have hlead : p.coeff n = 1 := hp.leadingCoeff
    rw [Finset.sum_range_succ, hlead, map_one, one_mul, add_comm]
    congr 1
    -- Reindex j ∈ Icc 1 n <-> i = n - j ∈ range n
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hsub : n - (n - i) = i := by omega
      rw [hsub, ht_inv, show t⁻¹ ^ (n - i) = (t ^ (n - i))⁻¹ from inv_pow t (n - i)]
      have hsplit : t ^ n = t ^ i * t ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
      rw [hsplit]
      have hpow_ne : t ^ (n - i) ≠ 0 := pow_ne_zero _ ht_ne
      calc HahnSeries.C (p.coeff i) * t ^ i
          = HahnSeries.C (p.coeff i) * t ^ i * (t ^ (n - i) * (t ^ (n - i))⁻¹) := by
            rw [mul_inv_cancel₀ hpow_ne, mul_one]
        _ = t ^ i * t ^ (n - i) * (HahnSeries.C (p.coeff i) * (t ^ (n - i))⁻¹) := by ring
  exact ⟨t, ht_ne, ht_ord, ht_lc, haeval⟩

/-! ### 4. Primitive root of unity, root factorization, and characteristic sequence -/

lemma exists_primitive_root_of_isAlgClosed {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (n : ℕ) (hn : 0 < n) : ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n k).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic n k]
    have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr hn
    exact_mod_cast hpos.ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n k) hdeg
  have : NeZero (n : k) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := n) (R := k)).mp hζ⟩

lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (x : R) (s : Finset ι)
    (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

lemma derivative_prod_X_sub_C {K ι : Type*} [CommRing K] [DecidableEq ι]
    (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).derivative =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (f j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]

lemma monic_eq_prod_of_distinct_roots {K : Type*} [Field K] {n : ℕ}
    (P : Polynomial K) (hPmon : P.Monic) (hPdeg : P.natDegree = n)
    (r : Fin n → K) (hr_inj : Function.Injective r) (hr_root : ∀ i, P.eval (r i) = 0) :
    P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  classical
  have hdvd : ∀ s : Finset (Fin n), (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (r a))
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) := by
        apply IsCoprime.prod_right
        intro i hi
        have hne : r a ≠ r i := fun heq => ha (hr_inj heq ▸ hi)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      have ha_dvd : (Polynomial.X - Polynomial.C (r a)) ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr (hr_root a)
      exact hcop.mul_dvd ha_dvd ih
  obtain ⟨Q, hQ⟩ := hdvd Finset.univ
  have hprod_mon : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hprod_deg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  have hQ_ne : Q ≠ 0 := fun h0 => hPmon.ne_zero (by simp [hQ, h0])
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hPdeg, Polynomial.natDegree_mul hprod_mon.ne_zero hQ_ne, hprod_deg] at hd
    omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hPmon.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ1 : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg]
    have : Q.coeff 0 = 1 := by rw [← hQ_deg]; exact hQ_lc
    rw [this, map_one]
  rw [hQ, hQ1, mul_one]

private lemma char_div_step {n d : ℕ} (hn_pos : 0 < n) (hd : d ∣ n) (hgt : 1 < d)
    (m₁ : ℤ) (i : ℕ) (hid : (n / d) ∣ i) (hndvd_im : (n : ℤ) ∣ (i : ℤ) * m₁) :
    (n / Nat.gcd d m₁.natAbs) ∣ i := by
  let d₁ := Nat.gcd d m₁.natAbs
  have hd₁_dvd : d₁ ∣ d := Nat.gcd_dvd_left d m₁.natAbs
  have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero (fun h0 => by
    have : d = 0 := by simpa [d₁] using (Nat.gcd_eq_zero_iff.mp h0).1
    omega)
  have hd₁_dvd_n : d₁ ∣ n := dvd_trans hd₁_dvd hd
  obtain ⟨t₀, ht₀⟩ := hid
  have hnd : (n / d) * d = n := Nat.div_mul_cancel hd
  have hd_dvd_tm : (d : ℤ) ∣ (t₀ : ℤ) * m₁ := by
    obtain ⟨q₀, hq₀⟩ := hndvd_im
    have h1 : ((n / d : ℕ) : ℤ) * ((d : ℤ) * q₀) = ((n / d : ℕ) : ℤ) * ((t₀ : ℤ) * m₁) := by
      have hndz : ((n / d : ℕ) : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hnd
      have hiz : (i : ℤ) = ((n / d : ℕ) : ℤ) * (t₀ : ℤ) := by exact_mod_cast ht₀
      linear_combination q₀ * hndz - hq₀ + m₁ * hiz
    have hnd_ne : ((n / d : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hn_pos hd) (by omega)).ne'
    exact ⟨q₀, (mul_left_cancel₀ hnd_ne h1).symm⟩
  have hd_nat : d ∣ t₀ * m₁.natAbs := by
    have := Int.natCast_dvd.mp hd_dvd_tm
    simpa [Int.natAbs_mul] using this
  have hdd₁ : (d / d₁) ∣ t₀ := by
    have hcop : Nat.Coprime (d / d₁) (m₁.natAbs / d₁) :=
      Nat.coprime_div_gcd_div_gcd (by omega)
    have h1 : (d / d₁) ∣ t₀ * (m₁.natAbs / d₁) := by
      have hmul_d1 : d₁ * (d / d₁) ∣ d₁ * (t₀ * (m₁.natAbs / d₁)) := by
        rw [Nat.mul_div_cancel' hd₁_dvd, mul_left_comm,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right d m₁.natAbs)]
        exact hd_nat
      exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hmul_d1
    exact hcop.dvd_of_dvd_mul_right h1
  obtain ⟨u₀, hu₀⟩ := hdd₁
  refine ⟨u₀, ?_⟩
  have hdiv_eq : n / d₁ = (n / d) * (d / d₁) := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < d₁)
    rw [Nat.div_mul_cancel hd₁_dvd_n, mul_assoc, Nat.div_mul_cancel hd₁_dvd,
      Nat.div_mul_cancel hd]
  rw [ht₀, hu₀, hdiv_eq, mul_assoc]

private lemma char_sum_step {k : Type*} [Field k] {n : ℕ} (hn_pos : 0 < n)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (hζ_ne : ζ ≠ 0) (ψ : LaurentSeries k)
    (hex_not_dvd : ∀ d : ℕ, d ∣ n → 1 < d → ∃ j ∈ ψ.support, ¬ ((d : ℤ) ∣ j))
    (d : ℕ) (hd : d ∣ n) (hgt : 1 < d) :
    let σ : Fin n → LaurentSeries k →+* LaurentSeries k :=
      fun i => scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ hζ_ne)
    ∃ (m₁ : ℤ) (d₁ : ℕ),
      (∀ j : ℤ, j < m₁ → ψ.coeff j ≠ 0 → (d : ℤ) ∣ j) ∧
      ψ.coeff m₁ ≠ 0 ∧ ¬ ((d : ℤ) ∣ m₁) ∧
      d₁ = Nat.gcd d m₁.natAbs ∧ d₁ ∣ d ∧ d₁ < d ∧ 1 ≤ d₁ ∧
      (∀ i : Fin n, (n / d) ∣ i.1 → ¬ ((n / d₁) ∣ i.1) → (ψ - σ i ψ).order = m₁) ∧
      (Finset.card ((Finset.univ : Finset (Fin n)).filter
        (fun i => (n / d) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1))) = d - d₁) := by
  classical
  intro σ
  have hcoeff_diff : ∀ (i : Fin n) (j : ℤ),
      (ψ - σ i ψ).coeff j = (1 - ζ ^ ((i : ℕ) * j)) * ψ.coeff j := by
    intro i j
    rw [HahnSeries.coeff_sub, scaleSeries_coeff]
    have hz : (ζ ^ (i : ℕ)) ^ j = ζ ^ ((i : ℕ) * j) := by rw [← zpow_natCast, ← zpow_mul]
    rw [hz]; ring
  have hζ_zpow_eq_one : ∀ a : ℤ, ζ ^ a = 1 ↔ (n : ℤ) ∣ a := fun a => hζ.zpow_eq_one_iff_dvd a
  let S : Set ℤ := {j ∈ ψ.support | ¬ ((d : ℤ) ∣ j)}
  have hSne : S.Nonempty := hex_not_dvd d hd hgt
  have hSpwo : S.IsPWO := ψ.isPWO_support.mono (fun j hj => hj.1)
  let m₁ : ℤ := hSpwo.isWF.min hSne
  have hm₁_mem : m₁ ∈ S := hSpwo.isWF.min_mem hSne
  have hm₁_supp : ψ.coeff m₁ ≠ 0 := (HahnSeries.mem_support ψ m₁).mp hm₁_mem.1
  have hm₁_ndvd : ¬ ((d : ℤ) ∣ m₁) := hm₁_mem.2
  have hm₁_min : ∀ j : ℤ, j < m₁ → ψ.coeff j ≠ 0 → (d : ℤ) ∣ j := by
    intro j hj hne
    by_contra hnd
    have hjS : j ∈ S := ⟨(HahnSeries.mem_support ψ j).mpr hne, hnd⟩
    exact hSpwo.isWF.not_lt_min hSne hjS hj
  let d₁ : ℕ := Nat.gcd d m₁.natAbs
  have hd₁_dvd : d₁ ∣ d := Nat.gcd_dvd_left d m₁.natAbs
  have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero (fun h0 => by
    have : d = 0 := by simpa [d₁] using (Nat.gcd_eq_zero_iff.mp h0).1
    omega)
  have hd₁_lt : d₁ < d := by
    have hle : d₁ ≤ d := Nat.le_of_dvd (by omega) hd₁_dvd
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have : d ∣ m₁.natAbs := heq ▸ Nat.gcd_dvd_right d m₁.natAbs
      exact hm₁_ndvd (Int.natCast_dvd.mpr this)
    · exact hlt
  have hd₁_dvd_n : d₁ ∣ n := dvd_trans hd₁_dvd hd
  have hord_eq : ∀ i : Fin n, (n / d) ∣ i.1 → ¬ ((n / d₁) ∣ i.1) → (ψ - σ i ψ).order = m₁ := by
    intro i hid hid₁
    have hge : valGe (ψ - σ i ψ) m₁ := by
      intro j hj
      rw [hcoeff_diff]
      by_cases hψj : ψ.coeff j = 0
      · simp [hψj]
      · have hdj : (d : ℤ) ∣ j := hm₁_min j hj hψj
        obtain ⟨q₀, hq₀⟩ := hdj
        obtain ⟨t₀, ht₀⟩ := hid
        have hmul : (n : ℤ) ∣ ((i : ℕ) : ℤ) * j := by
          have h2 : (n / d) * d = n := Nat.div_mul_cancel hd
          refine ⟨(t₀ : ℤ) * q₀, ?_⟩
          have h1z : ((i : ℕ) : ℤ) = ((n / d : ℕ) : ℤ) * (t₀ : ℤ) := by exact_mod_cast ht₀
          have h2z : ((n / d : ℕ) : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast h2
          rw [h1z, hq₀]; linear_combination (t₀ : ℤ) * q₀ * h2z
        rw [(hζ_zpow_eq_one _).mpr hmul, sub_self, zero_mul]
    have hne_m₁ : (ψ - σ i ψ).coeff m₁ ≠ 0 := by
      rw [hcoeff_diff]
      apply mul_ne_zero _ hm₁_supp
      rw [sub_ne_zero, ne_comm, ne_eq, hζ_zpow_eq_one]
      intro hndvd_im
      exact hid₁ (char_div_step hn_pos hd hgt m₁ i.1 hid hndvd_im)
    exact (order_eq_of_valGe_and_ne hge hne_m₁).2
  have hcard : Finset.card ((Finset.univ : Finset (Fin n)).filter
      (fun i => (n / d) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1))) = d - d₁ := by
    have hcount : ∀ k : ℕ, k ∣ n → 1 ≤ k →
        Finset.card ((Finset.univ : Finset (Fin n)).filter (fun i => (n / k) ∣ i.1)) = k := by
      intro k hk hk1
      let f : Fin k → Fin n := fun r => ⟨r.1 * (n / k), by
        have h1 : r.1 * (n / k) < k * (n / k) :=
          Nat.mul_lt_mul_of_pos_right r.isLt (Nat.div_pos (Nat.le_of_dvd hn_pos hk) hk1)
        rwa [Nat.mul_div_cancel' hk] at h1⟩
      have hcard_eq : (Finset.univ : Finset (Fin n)).filter (fun i => (n / k) ∣ i.1) =
          Finset.univ.image f := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨r, hr⟩
          have hr_lt : r < k := by
            by_contra hge
            have h1 : k * (n / k) ≤ r * (n / k) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.mul_div_cancel' hk] at h1
            have hi := i.isLt
            rw [hr, mul_comm] at hi; omega
          exact ⟨⟨r, hr_lt⟩, Fin.ext (by simp [f, hr, mul_comm])⟩
        · rintro ⟨r, rfl⟩
          exact ⟨r.1, by simp [f, mul_comm]⟩
      rw [hcard_eq, Finset.card_image_of_injective]
      · exact Fintype.card_fin k
      · intro a b hab
        have h1 : a.1 * (n / k) = b.1 * (n / k) := congrArg Fin.val hab
        have hpos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn_pos hk) hk1
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos h1)
    have hsub : (Finset.univ : Finset (Fin n)).filter (fun i => (n / d₁) ∣ i.1) ⊆
        (Finset.univ : Finset (Fin n)).filter (fun i => (n / d) ∣ i.1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hdiv_dvd : (n / d) ∣ (n / d₁) := by
        refine ⟨d / d₁, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < d₁)
        rw [Nat.div_mul_cancel hd₁_dvd_n, mul_assoc, Nat.div_mul_cancel hd₁_dvd,
          Nat.div_mul_cancel hd]
      exact dvd_trans hdiv_dvd hi
    have hsdiff : (Finset.univ : Finset (Fin n)).filter
          (fun i => (n / d) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1)) =
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d) ∣ i.1)) \
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d₁) ∣ i.1)) := by
      ext i; simp
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      hcount d hd (by omega), hcount d₁ hd₁_dvd_n hd₁_pos]
  exact ⟨m₁, d₁, hm₁_min, hm₁_supp, hm₁_ndvd, rfl, hd₁_dvd, hd₁_lt, hd₁_pos, hord_eq, hcard⟩

private lemma char_descent {k : Type*} [Field k] {n : ℕ} (hn_pos : 0 < n)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (hζ_ne : ζ ≠ 0) (ψ : LaurentSeries k)
    (hex_not_dvd : ∀ d : ℕ, d ∣ n → 1 < d → ∃ j ∈ ψ.support, ¬ ((d : ℤ) ∣ j)) :
    let σ : Fin n → LaurentSeries k →+* LaurentSeries k :=
      fun i => scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ hζ_ne)
    ∀ (d : ℕ) (_hd : d ∣ n) (_hgt : 1 < d) (m_prev : ℤ),
      (∀ i : Fin n, (∀ r : ℤ, r ≤ m_prev → ψ.coeff r ≠ 0 → (n : ℤ) ∣ (i : ℤ) * r) →
        (n / d) ∣ i.1) →
      (∀ r : ℤ, r ≤ m_prev → ψ.coeff r ≠ 0 → (d : ℤ) ∣ r) →
      ∃ (d_last : ℕ) (m_last : ℤ),
        d_last ∣ d ∧ 2 ≤ d_last ∧
        (∀ j : ℤ, j < m_last → ψ.coeff j ≠ 0 → (d_last : ℤ) ∣ j) ∧
        ψ.coeff m_last ≠ 0 ∧ ¬ ((d_last : ℤ) ∣ m_last) ∧
        Nat.gcd d_last m_last.natAbs = 1 ∧
        (∀ i : Fin n, (∀ r : ℤ, r < m_last → ψ.coeff r ≠ 0 → (n : ℤ) ∣ (i : ℤ) * r) →
          (n / d_last) ∣ i.1) ∧
        (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => (n / d) ∣ i.1 ∧ i.1 ≠ 0),
            (ψ - σ i ψ).order) ≤ (d - 1 : ℤ) * m_last := by
  classical
  intro σ d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd hgt m_prev hinv_prev hd_prev
    obtain ⟨m₁, d₁, hm₁_min, hm₁_supp, hm₁_ndvd, hd₁_eq, hd₁_dvd, hd₁_lt, hd₁_pos, hord_eq, hcard⟩ :=
      char_sum_step hn_pos hζ hζ_ne ψ hex_not_dvd d hd hgt
    have hm_prev_lt : m_prev < m₁ := by
      by_contra hle; push Not at hle
      exact hm₁_ndvd (hd_prev m₁ hle hm₁_supp)
    have hpart : (Finset.univ : Finset (Fin n)).filter (fun i => (n / d) ∣ i.1 ∧ i.1 ≠ 0) =
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1))) ∪
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d₁) ∣ i.1 ∧ i.1 ≠ 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hdiv_dvd : (n / d) ∣ (n / d₁) := by
        refine ⟨d / d₁, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < d₁)
        rw [Nat.div_mul_cancel (dvd_trans hd₁_dvd hd), mul_assoc, Nat.div_mul_cancel hd₁_dvd,
          Nat.div_mul_cancel hd]
      constructor
      · intro ⟨h1, h2⟩
        by_cases h3 : (n / d₁) ∣ i.1
        · exact Or.inr ⟨h3, h2⟩
        · exact Or.inl ⟨h1, h3⟩
      · rintro (⟨h1, h3⟩ | ⟨h1, h2⟩)
        · refine ⟨h1, fun hi0 => h3 (by simp [hi0])⟩
        · exact ⟨dvd_trans hdiv_dvd h1, h2⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1)))
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d₁) ∣ i.1 ∧ i.1 ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2 h2.1
    have hsum_left : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i => (n / d) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1)), (ψ - σ i ψ).order =
        ((d - d₁ : ℕ) : ℤ) * m₁ := by
      rw [Finset.sum_congr rfl (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2; exact hord_eq i h.1 h.2)]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    by_cases hd₁1 : d₁ = 1
    · have hempty : (Finset.univ : Finset (Fin n)).filter
          (fun i => (n / d₁) ∣ i.1 ∧ i.1 ≠ 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd₁1, Nat.div_one] at hi
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi.2) hi.1
        omega
      refine ⟨d, m₁, dvd_rfl, hgt, hm₁_min, hm₁_supp, hm₁_ndvd, hd₁_eq ▸ hd₁1, ?_, ?_⟩
      · intro i hi
        exact hinv_prev i (fun r hr hψr => hi r (lt_of_le_of_lt hr hm_prev_lt) hψr)
      · rw [hpart, hempty, Finset.union_empty, hsum_left, hd₁1]
        have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        rw [hcast]
    · have hd₁_gt : 1 < d₁ := by omega
      have hinv₁ : ∀ i : Fin n,
          (∀ r : ℤ, r ≤ m₁ → ψ.coeff r ≠ 0 → (n : ℤ) ∣ (i : ℤ) * r) →
          (n / d₁) ∣ i.1 := by
        intro i hi
        have hid : (n / d) ∣ i.1 :=
          hinv_prev i (fun r hr hψr => hi r (le_of_lt (lt_of_le_of_lt hr hm_prev_lt)) hψr)
        have him₁ : (n : ℤ) ∣ (i : ℤ) * m₁ := hi m₁ le_rfl hm₁_supp
        rw [hd₁_eq]
        exact char_div_step hn_pos hd hgt m₁ i.1 hid him₁
      have hd₁_le_m₁ : ∀ r : ℤ, r ≤ m₁ → ψ.coeff r ≠ 0 → (d₁ : ℤ) ∣ r := by
        intro r hr hψr
        rcases eq_or_lt_of_le hr with rfl | hlt
        · exact Int.natCast_dvd.mpr (hd₁_eq ▸ Nat.gcd_dvd_right d r.natAbs)
        · exact dvd_trans (Int.ofNat_dvd.mpr hd₁_dvd) (hm₁_min r hlt hψr)
      obtain ⟨d_last, m_last, hdl_dvd, hdl_ge, hml_min, hml_supp, hml_ndvd, hgcd1, hinv_last, hsum_rec⟩ :=
        ih d₁ hd₁_lt (dvd_trans hd₁_dvd hd) hd₁_gt m₁ hinv₁ hd₁_le_m₁
      have hm₁_lt : m₁ < m_last := by
        by_contra hle; push Not at hle
        exact hml_ndvd (dvd_trans (Int.ofNat_dvd.mpr hdl_dvd) (hd₁_le_m₁ m_last hle hml_supp))
      refine ⟨d_last, m_last, dvd_trans hdl_dvd hd₁_dvd, hdl_ge, hml_min, hml_supp, hml_ndvd,
        hgcd1, hinv_last, ?_⟩
      rw [hpart, Finset.sum_union hdisj, hsum_left]
      have hsub_cast : ((d - d₁ : ℕ) : ℤ) = (d : ℤ) - (d₁ : ℤ) := by omega
      rw [hsub_cast]
      nlinarith

private lemma char_mh_pos_arith {n m d₁ : ℕ} {m_h : ℤ}
    (hd₁_gt1 : 1 < d₁) (hd₁_dvd_n : d₁ ∣ n) (hd₁_lt_n : d₁ < n)
    (hd₁_dvd_m : d₁ ∣ m) (hd₁_lt_m : d₁ < m)
    (hsum_split : (1 - (n : ℤ)) ≤ ((n - d₁ : ℕ) : ℤ) * (-(m : ℤ)) + (d₁ - 1 : ℤ) * m_h) :
    0 < m_h + 1 - (n : ℤ) := by
  have hsub_cast : ((n - d₁ : ℕ) : ℤ) = (n : ℤ) - (d₁ : ℤ) := by omega
  rw [hsub_cast] at hsum_split
  have ha_ge : 2 * d₁ ≤ n := by
    obtain ⟨a, ha⟩ := hd₁_dvd_n
    have : 2 ≤ a := by
      by_contra h; have : n ≤ d₁ := by nlinarith
      omega
    nlinarith
  have hb_ge : 2 * d₁ ≤ m := by
    obtain ⟨b, hb⟩ := hd₁_dvd_m
    have : 2 ≤ b := by
      by_contra h; have : m ≤ d₁ := by nlinarith
      omega
    nlinarith
  have h1 : (2 : ℤ) * (d₁ : ℤ) ≤ (n : ℤ) := by exact_mod_cast ha_ge
  have h2 : (2 : ℤ) * (d₁ : ℤ) ≤ (m : ℤ) := by exact_mod_cast hb_ge
  have h3 : (2 : ℤ) ≤ (d₁ : ℤ) := by exact_mod_cast hd₁_gt1
  have hkey : (0 : ℤ) < ((n : ℤ) - (d₁ : ℤ)) * (m : ℤ) - (d₁ : ℤ) * ((n : ℤ) - 1) := by nlinarith
  have hprod_pos : (0 : ℤ) < (d₁ - 1 : ℤ) * (m_h + 1 - (n : ℤ)) := by nlinarith
  nlinarith

private lemma fin_idx_lt {e d n : ℕ} (hed : e * d = n) (j : Fin e) (ℓ : Fin d) :
    j.1 + ℓ.1 * e < n := by
  have h1 : ℓ.1 + 1 ≤ d := ℓ.isLt
  have h2 : (ℓ.1 + 1) * e ≤ d * e := Nat.mul_le_mul_right e h1
  have h3 : j.1 < e := j.isLt
  rw [mul_comm] at hed
  linarith

/-- Key theorem of `SeriesRoots`: given `p, q` monic of degrees `n, m ≥ 2` with `n ∤ m`, `m ∤ n`
and `k[p, q] = k[t]`, produces `F`, `t`, `ζ`, `ψ = q(t)`, last characteristic divisor `d ≥ 2`
with `e * d = n`, `1 < e < n`, last characteristic exponent `m_h`, truncation `ψ₀`,
and positive integer `L = M + m_h > 0` with `d * L = m_h + 1 - n`. -/
theorem exists_last_char_data {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {p q : Polynomial k} (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hndvd1 : ¬ p.natDegree ∣ q.natDegree) (hndvd2 : ¬ q.natDegree ∣ p.natDegree)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k))) :
    ∃ (F : B k) (t : LaurentSeries k) (ζ : k) (hζ : IsPrimitiveRoot ζ p.natDegree)
      (d e : ℕ) (m_h : ℤ),
      F.Monic ∧
      F.natDegree = p.natDegree ∧
      (∀ G : B k, G ≠ 0 → G.natDegree < p.natDegree → evalB p q G ≠ 0) ∧
      t ≠ 0 ∧ t.order = -1 ∧ t.leadingCoeff = 1 ∧
      Polynomial.aeval t p = HahnSeries.single (-(p.natDegree : ℤ)) 1 ∧
      substX (HahnSeries.single (-(p.natDegree : ℤ)) 1) F =
        ∏ i : Fin p.natDegree, (Polynomial.X -
          Polynomial.C (scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ (hζ.ne_zero (by omega)))
            (Polynomial.aeval t q))) ∧
      2 ≤ d ∧ d < p.natDegree ∧ 2 ≤ e ∧ e < p.natDegree ∧ e * d = p.natDegree ∧
      (∀ j : ℤ, j < m_h → (Polynomial.aeval t q).coeff j ≠ 0 → (d : ℤ) ∣ j) ∧
      (Polynomial.aeval t q).coeff m_h ≠ 0 ∧
      ¬ ((d : ℤ) ∣ m_h) ∧
      0 < m_h + 1 - (p.natDegree : ℤ) ∧
      (d : ℤ) ∣ (m_h + 1 - (p.natDegree : ℤ)) ∧
      (∀ j : Fin e, j.1 ≠ 0 →
        ∃ (r : ℤ), r < m_h ∧
          (Polynomial.aeval t q -
            scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ (hζ.ne_zero (by omega)))
              (Polynomial.aeval t q)) ≠ 0 ∧
          (Polynomial.aeval t q -
            scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ (hζ.ne_zero (by omega)))
              (Polynomial.aeval t q)).order = r) ∧
      (∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
        (Polynomial.aeval t q -
          scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ (hζ.ne_zero (by omega)))
            (Polynomial.aeval t q)).order) + m_h = (m_h + 1 - (p.natDegree : ℤ)) / (d : ℤ) := by
  classical
  set n := p.natDegree
  set m := q.natDegree
  have hn_pos : 0 < n := by omega
  obtain ⟨F, H, hFmon, hFdeg, hFev, hHev, _, hFmin, hFY_ne, hFY_deg⟩ :=
    exists_minimal_poly hp hn_pos hX
  obtain ⟨t, ht_ne, ht_ord, ht_lc, ht_p⟩ := exists_series_param p hp hn_pos
  obtain ⟨ζ, hζ⟩ := exists_primitive_root_of_isAlgClosed (k := k) n hn_pos
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn_pos.ne'
  let σ : Fin n → LaurentSeries k →+* LaurentSeries k :=
    fun i => scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ hζ_ne)
  let sNegN : LaurentSeries k := HahnSeries.single (-(n : ℤ)) 1
  have hσ_sNegN : ∀ i : Fin n, σ i sNegN = sNegN := by
    intro i
    dsimp only [σ, sNegN]
    rw [scaleSeries_single]
    congr 1
    have hpow : (ζ ^ (i : ℕ)) ^ (-(n : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    rw [hpow, one_mul]
  let ψ : LaurentSeries k := Polynomial.aeval t q
  have hψ_ord : ψ ≠ 0 ∧ ψ.order = -(m : ℤ) := order_aeval_poly ht_ne ht_ord q hq.ne_zero
  -- σ i ψ are n distinct roots of substX sNegN F
  have hroots : ∀ i : Fin n, (substX sNegN F).eval (σ i ψ) = 0 := by
    intro i
    rw [eval_substX, ← hσ_sNegN i, ← scaleSeries_evalB]
    dsimp only [sNegN, ψ]
    rw [← ht_p, ← evalB_aeval_t, hFev, map_zero, map_zero]
  have hroots_inj : Function.Injective (fun i : Fin n => σ i ψ) := by
    intro i j hij
    dsimp only at hij
    have h1 : σ i (evalB sNegN ψ H) = σ j (evalB sNegN ψ H) := by
      rw [scaleSeries_evalB, scaleSeries_evalB, hσ_sNegN i, hσ_sNegN j, hij]
    have hev_t : evalB sNegN ψ H = t := by
      dsimp only [sNegN, ψ]
      rw [← ht_p, ← evalB_aeval_t, hHev, Polynomial.aeval_X]
    rw [hev_t] at h1
    have hc := congrArg (fun f : LaurentSeries k => f.coeff (-1)) h1
    simp only [σ, scaleSeries_coeff] at hc
    have ht_c : t.coeff (-1) = 1 := by rw [← ht_ord, ← HahnSeries.leadingCoeff_eq, ht_lc]
    rw [ht_c, mul_one, mul_one, zpow_neg_one, zpow_neg_one] at hc
    have hpow : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := inv_injective hc
    exact Fin.ext (hζ.injOn_pow (by simp [i.isLt]) (by simp [j.isLt]) hpow)
  have hF_fac : substX sNegN F = ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i ψ)) :=
    monic_eq_prod_of_distinct_roots (substX sNegN F) (substX_monic sNegN hFmon)
      (by rw [substX_natDegree_of_monic sNegN hFmon, hFdeg]) (fun i => σ i ψ) hroots_inj hroots
  -- Compute (substX sNegN F).derivative.eval ψ
  have hF'_eval : (substX sNegN F).derivative.eval ψ =
      ∏ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩, (ψ - σ i ψ) := by
    have hder := derivative_prod_X_sub_C (Finset.univ : Finset (Fin n)) (fun i => σ i ψ)
    rw [hF_fac, hder, eval_finset_sum]
    have hσ0 : σ ⟨0, hn_pos⟩ ψ = ψ := by
      ext j; simp [σ]
    rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
    · rw [Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro i _; simp
    · intro b _ hb
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ _⟩)
      simp [hσ0]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Order of (substX sNegN F).derivative.eval ψ is -(n - 1) = 1 - n
  have hF'_ord : (substX sNegN F).derivative.eval ψ ≠ 0 ∧
      ((substX sNegN F).derivative.eval ψ).order = 1 - (n : ℤ) := by
    rw [substX_derivative, eval_substX]
    dsimp only [sNegN, ψ]
    rw [← ht_p, ← evalB_aeval_t]
    have h := order_aeval_poly ht_ne ht_ord (evalB p q F.derivative) hFY_ne
    refine ⟨h.1, ?_⟩
    rw [h.2, hFY_deg]
    omega
  have hdiff_ne : ∀ i : Fin n, i ≠ ⟨0, hn_pos⟩ → ψ - σ i ψ ≠ 0 := by
    intro i hi h0
    apply hi
    have hσ0 : σ ⟨0, hn_pos⟩ ψ = ψ := by ext j; simp [σ]
    exact (hroots_inj (by dsimp only; rw [hσ0]; exact sub_eq_zero.mp h0)).symm
  have hsum_ord : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩, (ψ - σ i ψ).order =
      1 - (n : ℤ) := by
    rw [← order_prod_eq _ _ (fun i hi => hdiff_ne i (Finset.mem_erase.mp hi).1), ← hF'_eval,
      hF'_ord.2]
  -- Helper: order(ψ - σ i ψ) characterization via n ∣ i * j
  have hcoeff_diff : ∀ (i : Fin n) (j : ℤ),
      (ψ - σ i ψ).coeff j = (1 - ζ ^ ((i : ℕ) * j)) * ψ.coeff j := by
    intro i j
    rw [HahnSeries.coeff_sub, scaleSeries_coeff]
    have hz : (ζ ^ (i : ℕ)) ^ j = ζ ^ ((i : ℕ) * j) := by
      rw [← zpow_natCast, ← zpow_mul]
    rw [hz]; ring
  have hζ_zpow_eq_one : ∀ a : ℤ, ζ ^ a = 1 ↔ (n : ℤ) ∣ a := by
    intro a
    exact hζ.zpow_eq_one_iff_dvd a
  -- For any divisor d ∣ n with 1 < d, there exists a least exponent in ψ.support not divisible by d
  have hex_not_dvd : ∀ d : ℕ, d ∣ n → 1 < d → ∃ j ∈ ψ.support, ¬ ((d : ℤ) ∣ j) := by
    intro d hd hgt
    have hi_lt : n / d < n := Nat.div_lt_self hn_pos hgt
    have hi_ne : (⟨n / d, hi_lt⟩ : Fin n) ≠ ⟨0, hn_pos⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this
      have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd) (by omega)
      omega
    have hne := hdiff_ne ⟨n / d, hi_lt⟩ hi_ne
    let j := (ψ - σ ⟨n / d, hi_lt⟩ ψ).order
    have hj_ne : (ψ - σ ⟨n / d, hi_lt⟩ ψ).coeff j ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hne
    rw [hcoeff_diff] at hj_ne
    refine ⟨j, (HahnSeries.mem_support ψ j).mpr (right_ne_zero_of_mul hj_ne), ?_⟩
    intro hdvd
    apply left_ne_zero_of_mul hj_ne
    rw [sub_eq_zero]
    symm
    rw [hζ_zpow_eq_one]
    obtain ⟨q₀, hq₀⟩ := hdvd
    obtain ⟨k₀, hk₀⟩ := hd
    have hdiv : n / d = k₀ := by
      rw [hk₀, mul_comm, Nat.mul_div_cancel _ (by omega)]
    change (n : ℤ) ∣ (((n / d : ℕ) : ℤ) * j)
    rw [hdiv, hq₀]
    refine ⟨q₀, ?_⟩
    have hnz : (n : ℤ) = (d : ℤ) * (k₀ : ℤ) := by exact_mod_cast hk₀
    rw [hnz]; ring
  -- Step 1 from d₀ = n: first jump is m₁ = -m, d₁ = gcd(n, m)!
  obtain ⟨m₁, d₁, hm₁_min, hm₁_supp, hm₁_ndvd, hd₁_eq, hd₁_dvd, hd₁_lt, hd₁_pos, hord_eq, hcard⟩ :=
    char_sum_step hn_pos hζ hζ_ne ψ hex_not_dvd n dvd_rfl (by omega)
  have hm₁_eq : m₁ = -(m : ℤ) := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hψm : ψ.coeff (-(m : ℤ)) ≠ 0 := by
        rw [← hψ_ord.2, ← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hψ_ord.1
      have hdvd_m : (n : ℤ) ∣ (-(m : ℤ)) := hm₁_min (-(m : ℤ)) hgt hψm
      exact hndvd1 (Int.ofNat_dvd.mp (dvd_neg.mp hdvd_m))
    · have := HahnSeries.order_le_of_coeff_ne_zero hm₁_supp
      omega
  have hd₁_gcd : d₁ = Nat.gcd n m := by
    rw [hd₁_eq, hm₁_eq]; simp
  have hd₁_gt1 : 1 < d₁ := by
    by_contra hle
    have hd₁1 : d₁ = 1 := by omega
    have hall : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩, (ψ - σ i ψ).order =
        ((n - 1 : ℕ) : ℤ) * (-(m : ℤ)) := by
      have hfilt : (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩ =
          (Finset.univ : Finset (Fin n)).filter (fun i => (n / n) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1)) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
          Nat.div_self hn_pos, one_dvd, true_and, hd₁1, Nat.div_one]
        constructor
        · intro hi hdvd
          have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
          omega
        · intro hnd hi; subst hi; exact hnd (dvd_zero n)
      rw [hfilt, Finset.sum_congr rfl (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2; rw [hord_eq i h.1 h.2, hm₁_eq])]
      rw [Finset.sum_const, hcard, hd₁1, nsmul_eq_mul]
    rw [hall] at hsum_ord
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hcast] at hsum_ord
    nlinarith
  have hinv_d₁ : ∀ i : Fin n,
      (∀ r : ℤ, r ≤ m₁ → ψ.coeff r ≠ 0 → (n : ℤ) ∣ (i : ℤ) * r) →
      (n / d₁) ∣ i.1 := by
    intro i hi
    have him₁ : (n : ℤ) ∣ (i : ℤ) * m₁ := hi m₁ le_rfl hm₁_supp
    rw [hd₁_eq]
    exact char_div_step hn_pos dvd_rfl (by omega) m₁ i.1
      (by rw [Nat.div_self hn_pos]; exact one_dvd _) him₁
  have hd₁_le_m₁ : ∀ r : ℤ, r ≤ m₁ → ψ.coeff r ≠ 0 → (d₁ : ℤ) ∣ r := by
    intro r hr hψr
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact Int.natCast_dvd.mpr (hd₁_eq ▸ Nat.gcd_dvd_right n r.natAbs)
    · exact dvd_trans (Int.ofNat_dvd.mpr hd₁_dvd) (hm₁_min r hlt hψr)
  obtain ⟨d, m_h, hd_dvd_d₁, hd_ge2, hmh_min, hmh_supp, hmh_ndvd, hgcd_dh, hinv_d, hsum_d₁⟩ :=
    char_descent hn_pos hζ hζ_ne ψ hex_not_dvd d₁ hd₁_dvd hd₁_gt1 m₁ hinv_d₁ hd₁_le_m₁
  have hd_dvd_n : d ∣ n := dvd_trans hd_dvd_d₁ hd₁_dvd
  have hd_lt_n : d < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_dvd_d₁) hd₁_lt
  let e : ℕ := n / d
  have hed : e * d = n := Nat.div_mul_cancel hd_dvd_n
  have he_ge2 : 2 ≤ e := by
    by_contra hlt
    have h0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) (by omega)
    have : e = 1 := by omega
    rw [this, one_mul] at hed; omega
  have he_lt_n : e < n := Nat.div_lt_self hn_pos (by omega)
  have hsum_split : (1 - (n : ℤ)) ≤ ((n - d₁ : ℕ) : ℤ) * (-(m : ℤ)) + (d₁ - 1 : ℤ) * m_h := by
    have hpart : (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩ =
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / n) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1))) ∪
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d₁) ∣ i.1 ∧ i.1 ≠ 0)) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, Nat.div_self hn_pos, one_dvd, true_and]
      constructor
      · intro hi
        by_cases h : (n / d₁) ∣ i.1
        · exact Or.inr ⟨h, fun h0 => hi (Fin.ext h0)⟩
        · exact Or.inl h
      · rintro (h | ⟨_, h⟩)
        · intro hi; subst hi; exact h (dvd_zero _)
        · intro hi; exact h (congrArg Fin.val hi)
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / n) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1)))
        ((Finset.univ : Finset (Fin n)).filter (fun i => (n / d₁) ∣ i.1 ∧ i.1 ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2 h2.1
    rw [← hsum_ord, hpart, Finset.sum_union hdisj]
    have hleft : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i => (n / n) ∣ i.1 ∧ ¬ ((n / d₁) ∣ i.1)), (ψ - σ i ψ).order =
        ((n - d₁ : ℕ) : ℤ) * (-(m : ℤ)) := by
      rw [Finset.sum_congr rfl (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2; rw [hord_eq i h.1 h.2, hm₁_eq])]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    linarith
  have hmh_pos : 0 < m_h + 1 - (n : ℤ) := by
    have hd₁_dvd_m : d₁ ∣ m := hd₁_gcd ▸ Nat.gcd_dvd_right n m
    have hd₁_lt_m : d₁ < m := by
      have hle : d₁ ≤ m := Nat.le_of_dvd (by omega) hd₁_dvd_m
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso; exact hndvd2 (heq ▸ hd₁_dvd)
      · exact hlt
    exact char_mh_pos_arith hd₁_gt1 hd₁_dvd hd₁_lt hd₁_dvd_m hd₁_lt_m hsum_split
  -- Now prove the exact order classification modulo e!
  have hord_e_dvd : ∀ i : Fin n, e ∣ i.1 → i.1 ≠ 0 → (ψ - σ i ψ).order = m_h := by
    intro i hei hi0
    apply (order_eq_of_valGe_and_ne _ _).2
    · intro j hj
      rw [hcoeff_diff]
      by_cases hψj : ψ.coeff j = 0
      · simp [hψj]
      · have hdj : (d : ℤ) ∣ j := hmh_min j hj hψj
        obtain ⟨q₀, hq₀⟩ := hdj
        obtain ⟨t₀, ht₀⟩ := hei
        have hmul : (n : ℤ) ∣ ((i : ℕ) : ℤ) * j := by
          refine ⟨(t₀ : ℤ) * q₀, ?_⟩
          have h1 : ((i : ℕ) : ℤ) = (e : ℤ) * (t₀ : ℤ) := by exact_mod_cast ht₀
          have h2 : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
          rw [h1, hq₀]; linear_combination (t₀ : ℤ) * q₀ * h2
        rw [(hζ_zpow_eq_one _).mpr hmul, sub_self, zero_mul]
    · rw [hcoeff_diff]
      apply mul_ne_zero _ hmh_supp
      rw [sub_ne_zero, ne_comm, ne_eq, hζ_zpow_eq_one]
      intro hndvd_im
      have hdiv_n := char_div_step hn_pos hd_dvd_n hd_ge2 m_h i.1 hei hndvd_im
      rw [hgcd_dh, Nat.div_one] at hdiv_n
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdiv_n
      omega
  have hord_not_e_dvd : ∀ i : Fin n, ¬ (e ∣ i.1) → (ψ - σ i ψ).order < m_h := by
    intro i hne
    by_contra hge; push Not at hge
    apply hne
    apply hinv_d i
    intro r hr hψr
    have hc0 : (ψ - σ i ψ).coeff r = 0 :=
      valGe_of_ne_zero (hdiff_ne i (fun h0 => hne (by subst h0; exact dvd_zero e))) r
        (lt_of_lt_of_le hr hge)
    rw [hcoeff_diff] at hc0
    have h1 : 1 - ζ ^ ((i : ℕ) * r) = 0 := (mul_eq_zero.mp hc0).resolve_right hψr
    exact (hζ_zpow_eq_one _).mp (sub_eq_zero.mp h1).symm
  have hord_mod_e : ∀ (j : Fin e) (hj : j.1 ≠ 0) (ℓ : Fin d),
      (ψ - σ ⟨j.1 + ℓ.1 * e, fin_idx_lt hed j ℓ⟩ ψ).order =
      (ψ - σ ⟨j.1, lt_trans j.isLt he_lt_n⟩ ψ).order := by
    intro j hj ℓ
    let iL : Fin n := ⟨j.1 + ℓ.1 * e, fin_idx_lt hed j ℓ⟩
    let jN : Fin n := ⟨j.1, lt_trans j.isLt he_lt_n⟩
    have hj_ndvd : ¬ (e ∣ jN.1) := by
      intro h; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h; have := j.isLt; omega
    have hj_lt : (ψ - σ jN ψ).order < m_h := hord_not_e_dvd jN hj_ndvd
    have hj_ne : ψ - σ jN ψ ≠ 0 := hdiff_ne jN (fun h => hj (congrArg Fin.val h))
    have hcoeff_eq : ∀ r : ℤ, r < m_h → (ψ - σ iL ψ).coeff r = (ψ - σ jN ψ).coeff r := by
      intro r hr
      rw [hcoeff_diff, hcoeff_diff]
      by_cases hψr : ψ.coeff r = 0
      · simp [hψr]
      · congr 2
        have hdj : (d : ℤ) ∣ r := hmh_min r hr hψr
        obtain ⟨q₀, hq₀⟩ := hdj
        have hmul_eq : ((iL : ℕ) : ℤ) * r = ((jN : ℕ) : ℤ) * r + (n : ℤ) * ((ℓ : ℤ) * q₀) := by
          have h1 : ((iL : ℕ) : ℤ) = ((jN : ℕ) : ℤ) + (ℓ : ℤ) * (e : ℤ) := by
            simp only [iL, jN]; push_cast; ring
          have h2 : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
          rw [h1, hq₀]; linear_combination (ℓ : ℤ) * q₀ * h2
        rw [hmul_eq, zpow_add₀ hζ_ne, (hζ_zpow_eq_one _).mpr (dvd_mul_right _ _), mul_one]
    apply (order_eq_of_valGe_and_ne _ _).2
    · intro r hr
      rw [hcoeff_eq r (lt_trans hr hj_lt)]
      exact valGe_of_ne_zero hj_ne r hr
    · rw [hcoeff_eq _ hj_lt, ← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hj_ne
  -- Partition Fin n \ {0} into {e ∣ i} and {¬ e ∣ i} to get exact identity d * (M + m_h) = m_h + 1 - n!
  let M : ℤ := ∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
    (ψ - σ ⟨j.1, lt_trans j.isLt he_lt_n⟩ ψ).order
  have hsum_exact : ((d - 1 : ℕ) : ℤ) * m_h + (d : ℤ) * M = 1 - (n : ℤ) := by
    have hsplit : (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩ =
        ((Finset.univ : Finset (Fin n)).filter (fun i => e ∣ i.1 ∧ i.1 ≠ 0)) ∪
        ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ (e ∣ i.1))) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      constructor
      · intro hi
        by_cases h : e ∣ i.1
        · exact Or.inl ⟨h, fun h0 => hi (Fin.ext h0)⟩
        · exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · intro hi; exact h (congrArg Fin.val hi)
        · intro hi; subst hi; exact h (dvd_zero e)
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter (fun i => e ∣ i.1 ∧ i.1 ≠ 0))
        ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ (e ∣ i.1))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1.1
    rw [← hsum_ord, hsplit, Finset.sum_union hdisj]
    congr 1
    · -- First sum: e ∣ i ∧ i ≠ 0 -> card = d - 1, each term = m_h
      rw [Finset.sum_congr rfl (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2; exact hord_e_dvd i h.1 h.2)]
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 2
      -- Count {i : Fin n | e ∣ i.1 ∧ i.1 ≠ 0} = d - 1
      let g : Fin (d - 1) → Fin n := fun r => ⟨(r.1 + 1) * e, by
        have h1 : (r.1 + 1) * e < d * e :=
          Nat.mul_lt_mul_of_pos_right (by have := r.isLt; omega) (by omega)
        rw [mul_comm] at hed; omega⟩
      have heq : (Finset.univ : Finset (Fin n)).filter (fun i => e ∣ i.1 ∧ i.1 ≠ 0) =
          Finset.univ.image g := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨r, hr⟩, hi0⟩
          have hr_pos : 1 ≤ r := by
            by_contra h0; have : r = 0 := by omega
            simp [this] at hr; exact hi0 hr
          have hr_lt : r - 1 < d - 1 := by
            have hi := i.isLt
            rw [hr] at hi
            have hr_lt_d : r < d := by
              by_contra h
              have : e * d ≤ e * r := Nat.mul_le_mul_left e (by omega)
              omega
            omega
          refine ⟨⟨r - 1, hr_lt⟩, Fin.ext ?_⟩
          simp only [g, Nat.sub_add_cancel hr_pos, hr, mul_comm]
        · rintro ⟨r, rfl⟩
          exact ⟨⟨r.1 + 1, by simp [g, mul_comm]⟩, by simp [g]; omega⟩
      rw [heq, Finset.card_image_of_injective]
      · exact (Fintype.card_fin (d - 1)).symm
      · intro a b hab
        have h1 : (a.1 + 1) * e = (b.1 + 1) * e := congrArg Fin.val hab
        have h2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < e) h1
        exact Fin.ext (by omega)
    · -- Second sum: ¬ (e ∣ i) <-> Fin e \ {0} × Fin d
      let P_set : Finset (Fin e × Fin d) :=
        ((Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0)) ×ˢ (Finset.univ : Finset (Fin d))
      let f : Fin e × Fin d → Fin n := fun p => ⟨p.1.1 + p.2.1 * e, fin_idx_lt hed p.1 p.2⟩
      have hbij : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => ¬ (e ∣ i.1)),
          (ψ - σ i ψ).order =
          ∑ p ∈ P_set, (ψ - σ (f p) ψ).order := by
        symm
        refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
        · intro ⟨j, ℓ⟩ hp
          simp only [P_set, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true] at hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          intro hdvd
          have h1 : (j.1 + ℓ.1 * e) % e = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] at h1
          exact hp h1
        · intro ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ heq
          have hv : j₁.1 + ℓ₁.1 * e = j₂.1 + ℓ₂.1 * e := congrArg Fin.val heq
          have hj_eq : j₁.1 = j₂.1 := by
            have := congrArg (· % e) hv
            simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.isLt,
              Nat.mod_eq_of_lt j₂.isLt] using this
          have hℓ_eq : ℓ₁.1 = ℓ₂.1 := by
            have : ℓ₁.1 * e = ℓ₂.1 * e := by omega
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < e) this
          exact Prod.ext (Fin.ext hj_eq) (Fin.ext hℓ_eq)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hmod_ne : i.1 % e ≠ 0 := fun h => hi (Nat.dvd_of_mod_eq_zero h)
          have hdiv_lt : i.1 / e < d := by
            have h1 : i.1 < d * e := by rw [mul_comm] at hed; omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          refine ⟨(⟨i.1 % e, Nat.mod_lt i.1 (by omega)⟩, ⟨i.1 / e, hdiv_lt⟩), ?_, ?_⟩
          · simp [P_set, hmod_ne]
          · apply Fin.ext; simp only [f]
            have := Nat.mod_add_div i.1 e
            rw [mul_comm]; omega
        · intro p _; rfl
      rw [hbij, Finset.sum_product]
      have hinner : ∀ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
          ∑ ℓ : Fin d, (ψ - σ (f (j, ℓ)) ψ).order =
            (d : ℤ) * (ψ - σ ⟨j.1, lt_trans j.isLt he_lt_n⟩ ψ).order := by
        intro j hj
        have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
        rw [Finset.sum_congr rfl (fun ℓ _ => hord_mod_e j hj0 ℓ)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hd_mul_L : (d : ℤ) * (M + m_h) = m_h + 1 - (n : ℤ) := by
    have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    rw [hcast] at hsum_exact
    linarith
  have hd_dvd_L : (d : ℤ) ∣ (m_h + 1 - (n : ℤ)) := ⟨M + m_h, hd_mul_L.symm⟩
  have hM_eq : M + m_h = (m_h + 1 - (n : ℤ)) / (d : ℤ) := by
    rw [← hd_mul_L, Int.mul_ediv_cancel_left _ (by omega : (d : ℤ) ≠ 0)]
  refine ⟨F, t, ζ, hζ, d, e, m_h, hFmon, hFdeg, hFmin, ht_ne, ht_ord, ht_lc, ht_p, hF_fac,
    hd_ge2, hd_lt_n, he_ge2, he_lt_n, hed, hmh_min, hmh_supp, hmh_ndvd, hmh_pos, hd_dvd_L,
    ?_, hM_eq⟩
  intro j hj
  let jN : Fin n := ⟨j.1, lt_trans j.isLt he_lt_n⟩
  have hj_ndvd : ¬ (e ∣ jN.1) := by
    intro h; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h; have := j.isLt; omega
  exact ⟨(ψ - σ jN ψ).order, hord_not_e_dvd jN hj_ndvd,
    hdiff_ne jN (fun h => hj (congrArg Fin.val h)), rfl⟩

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux
