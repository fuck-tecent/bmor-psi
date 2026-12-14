import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decimal Digital Fourier Analysis and Lemma 10.1 (Maynard 2019)

Foundational base-10 digital Fourier analysis for Maynard (2019), Theorem 1.1:
- `missingDigitPred` and `digitSet10`: exact cardinality `9 ^ k` and inclusion bridges
  handling both `a₀ = 0` and `a₀ ≠ 0`.
- Exact product factorization of `digitSum10` and multiplicative splitting of `F10`.
- Distance-to-nearest-integer `distInt` and Maynard Lemma 10.1 (`F10_linfty_bound`).
- Discrete Fourier expansions for divisibility and residue-class counts in `digitSet10`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Complex Finset

section DigitSet10

/-- Predicate that no non-leading decimal digit of `n` equals `a₀`. -/
def missingDigitPred (a₀ n : ℕ) : Prop :=
  ∀ j : ℕ, 10 ^ j ≤ n → (n / 10 ^ j) % 10 ≠ a₀

/-- The set of allowed decimal digits `{0, ..., 9} \ {a₀}`. -/
def allowedDigits10 (a₀ : ℕ) : Finset ℕ :=
  (Finset.range 10).erase a₀

lemma mem_allowedDigits10_iff {a₀ d : ℕ} :
    d ∈ allowedDigits10 a₀ ↔ d ≠ a₀ ∧ d < 10 := by
  simp [allowedDigits10]

lemma card_allowedDigits10 {a₀ : ℕ} (ha₀ : a₀ < 10) :
    (allowedDigits10 a₀).card = 9 := by
  rw [allowedDigits10, Finset.card_erase_of_mem (Finset.mem_range.mpr ha₀), Finset.card_range]

/-- Integers in `[0, 10^k)` whose first `k` decimal digits (positions `0, ..., k - 1`)
all avoid `a₀`. -/
def digitSet10 (a₀ k : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ k)).filter (fun n => ∀ j < k, (n / 10 ^ j) % 10 ≠ a₀)

lemma mem_digitSet10_iff {a₀ k n : ℕ} :
    n ∈ digitSet10 a₀ k ↔ n < 10 ^ k ∧ ∀ j < k, (n / 10 ^ j) % 10 ≠ a₀ := by
  simp [digitSet10]

lemma digitSet10_zero (a₀ : ℕ) : digitSet10 a₀ 0 = {0} := by
  ext n
  simp [digitSet10]

/-- Recursive decomposition of `digitSet10 a₀ (k + 1)` by splitting off the units digit. -/
lemma digitSet10_succ_eq_biUnion (a₀ k : ℕ) :
    digitSet10 a₀ (k + 1) =
      (digitSet10 a₀ k).biUnion (fun a => (allowedDigits10 a₀).image (fun d => a * 10 + d)) := by
  ext n
  simp only [mem_digitSet10_iff, Finset.mem_biUnion, Finset.mem_image, mem_allowedDigits10_iff]
  constructor
  · intro ⟨hn, hdig⟩
    refine ⟨n / 10, ⟨?_, ?_⟩, n % 10, ⟨?_, Nat.mod_lt n (by norm_num)⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)]
      simpa [pow_succ] using hn
    · intro j hj
      have hj1 : j + 1 < k + 1 := Nat.succ_lt_succ hj
      have h := hdig (j + 1) hj1
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at h
    · have h0 := hdig 0 (Nat.succ_pos k)
      simpa using h0
    · linarith [Nat.div_add_mod n 10]
  · rintro ⟨a, ⟨ha, hdig⟩, d, ⟨hdne, hdlt⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      omega
    · intro j hj
      cases j with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdlt]
        exact hdne
      | succ j' =>
        have hj' : j' < k := Nat.lt_of_succ_lt_succ hj
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv : (a * 10 + d) / 10 = a := by
          rw [Nat.mul_comm, Nat.mul_add_div (by norm_num : 0 < 10), Nat.div_eq_of_lt hdlt]
          omega
        rw [hdiv]
        exact hdig j' hj'

/-- Exact cardinality: `#(digitSet10 a₀ k) = 9 ^ k` for every `a₀ < 10`. -/
lemma card_digitSet10 {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) :
    (digitSet10 a₀ k).card = 9 ^ k := by
  induction k with
  | zero => simp [digitSet10_zero]
  | succ k ih =>
    rw [digitSet10_succ_eq_biUnion, Finset.card_biUnion]
    · trans ∑ _a ∈ digitSet10 a₀ k, 9
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.card_image_of_injective]
        · exact card_allowedDigits10 ha₀
        · intro d₁ d₂ h; dsimp at h; omega
      · rw [Finset.sum_const, smul_eq_mul, ih, pow_succ]
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        rcases Finset.mem_image.mp hx₁ with ⟨d₁, hd₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨d₂, hd₂, heq⟩
        have h1 : d₁ < 10 := (mem_allowedDigits10_iff.mp hd₁).2
        have h2 : d₂ < 10 := (mem_allowedDigits10_iff.mp hd₂).2
        apply hne
        omega

/-- Every element of `digitSet10 a₀ k` satisfies `missingDigitPred a₀` (for any `a₀`). -/
lemma mem_digitSet10_imp_missingDigitPred {a₀ k n : ℕ} (hn : n ∈ digitSet10 a₀ k) :
    missingDigitPred a₀ n := by
  rcases mem_digitSet10_iff.mp hn with ⟨hlt, hdig⟩
  intro j hj
  have hjk : j < k := by
    by_contra hge
    have hpow : 10 ^ k ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
    omega
  exact hdig j hjk

/-- When `a₀ ≠ 0`, `missingDigitPred a₀` coincides with `digitSet10 a₀ k` on `[0, 10^k)`. -/
lemma missingDigitPred_imp_mem_digitSet10_of_ne_zero {a₀ k n : ℕ}
    (ha₀ : a₀ ≠ 0) (hlt : n < 10 ^ k) (hpred : missingDigitPred a₀ n) :
    n ∈ digitSet10 a₀ k := by
  rw [mem_digitSet10_iff]
  refine ⟨hlt, fun j _ => ?_⟩
  by_cases hj : 10 ^ j ≤ n
  · exact hpred j hj
  · have hdiv : n / 10 ^ j = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hj)
    rw [hdiv, Nat.zero_mod]
    exact ha₀.symm

/-- Every element of `digitSet10 0 (k + 1)` has no leading zero, hence `10 ^ k ≤ n`. -/
lemma digitSet10_zero_ge {k n : ℕ} (hn : n ∈ digitSet10 0 (k + 1)) :
    10 ^ k ≤ n := by
  rcases mem_digitSet10_iff.mp hn with ⟨_, hdig⟩
  have hk := hdig k (Nat.lt_succ_self k)
  by_contra hlt
  have hdiv : n / 10 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
  rw [hdiv, Nat.zero_mod] at hk
  exact hk rfl

/-- When `a₀ = 0`, any `n ∈ [1, 10^k)` with `missingDigitPred 0 n` lies in `digitSet10 0 m`
for some `1 ≤ m ≤ k`. -/
lemma missingDigitPred_zero_imp_exists_digitSet10 {k n : ℕ}
    (hn1 : 1 ≤ n) (hlt : n < 10 ^ k) (hpred : missingDigitPred 0 n) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ n ∈ digitSet10 0 m := by
  have hex : ∃ m ≤ k, n < 10 ^ m := ⟨k, le_rfl, hlt⟩
  let m := Nat.find hex
  have hm_spec : m ≤ k ∧ n < 10 ^ m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hlt0 := hm_spec.2
    rw [hm0, pow_zero] at hlt0
    omega
  refine ⟨m, hm_pos, hm_spec.1, ?_⟩
  rw [mem_digitSet10_iff]
  refine ⟨hm_spec.2, fun j hj => ?_⟩
  have hpow : 10 ^ j ≤ n := by
    have hjlt : j < m := hj
    have hnot : ¬(j ≤ k ∧ n < 10 ^ j) := Nat.find_min hex hjlt
    have hjk : j ≤ k := le_trans (le_of_lt hjlt) hm_spec.1
    omega
  exact hpred j hpow

/-- Number of allowed decimal digits coprime to `10`. -/
def coprimeAllowedDigits10 (a₀ : ℕ) : Finset ℕ :=
  (allowedDigits10 a₀).filter (fun d => Nat.Coprime d 10)

lemma card_coprimeAllowedDigits10_bounds {a₀ : ℕ} (ha₀ : a₀ < 10) :
    3 ≤ (coprimeAllowedDigits10 a₀).card ∧ (coprimeAllowedDigits10 a₀).card ≤ 4 := by
  interval_cases a₀ <;> decide

/-- Exact count of elements in `digitSet10 a₀ (k + 1)` coprime to `10`. -/
lemma card_digitSet10_coprime10 {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) :
    ((digitSet10 a₀ (k + 1)).filter (fun n => Nat.Coprime n 10)).card =
      (coprimeAllowedDigits10 a₀).card * 9 ^ k := by
  have hEq : (digitSet10 a₀ (k + 1)).filter (fun n => Nat.Coprime n 10) =
      (digitSet10 a₀ k).biUnion
        (fun a => (coprimeAllowedDigits10 a₀).image (fun d => a * 10 + d)) := by
    ext n
    simp only [Finset.mem_filter, digitSet10_succ_eq_biUnion, Finset.mem_biUnion,
      Finset.mem_image, coprimeAllowedDigits10]
    constructor
    · rintro ⟨⟨a, ha, d, hd, rfl⟩, hcop⟩
      refine ⟨a, ha, d, ⟨hd, ?_⟩, rfl⟩
      have hmod : (a * 10 + d) % 10 = d % 10 := by rw [Nat.mul_add_mod_self_right]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod,
        ← Nat.gcd_rec, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one] at hcop
    · rintro ⟨a, ha, d, ⟨hd, hcop⟩, rfl⟩
      refine ⟨⟨a, ha, d, hd, rfl⟩, ?_⟩
      have hmod : (a * 10 + d) % 10 = d % 10 := by rw [Nat.mul_add_mod_self_right]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod,
        ← Nat.gcd_rec, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
  rw [hEq, Finset.card_biUnion]
  · trans ∑ _a ∈ digitSet10 a₀ k, (coprimeAllowedDigits10 a₀).card
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.card_image_of_injective]
      intro d₁ d₂ h; dsimp at h; omega
    · rw [Finset.sum_const, smul_eq_mul, card_digitSet10 ha₀ k, mul_comm]
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      rcases Finset.mem_image.mp hx₁ with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨d₂, hd₂, heq⟩
      have h1 : d₁ < 10 := (mem_allowedDigits10_iff.mp (Finset.mem_filter.mp hd₁).1).2
      have h2 : d₂ < 10 := (mem_allowedDigits10_iff.mp (Finset.mem_filter.mp hd₂).1).2
      apply hne
      omega

end DigitSet10

section DigitalFourier

/-- The additive character `e(x) = exp(2πi x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [Complex.ofReal_intCast, h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_nat (n : ℕ) : e (n : ℝ) = 1 := by
  simpa using e_int (n : ℤ)

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_sub_int (x : ℝ) (n : ℤ) : e (x - n) = e x := by
  have h := e_add_int x (-n)
  simpa [sub_eq_add_neg] using h

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_mul_nat (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, e_add, ih, pow_succ]

/-- Single-digit exponential sum over `{0, ..., 9} \ {a₀}`. -/
noncomputable def digitFactor10 (a₀ : ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * θ)

/-- Exponential sum over `digitSet10 a₀ k`. -/
noncomputable def digitSum10 (a₀ k : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ digitSet10 a₀ k, e ((n : ℝ) * θ)

/-- Normalized modulus `F_{10^k}(θ) = ‖digitSum10 a₀ k θ‖ / 9^k` (Maynard eq. (3.1)). -/
noncomputable def F10 (a₀ k : ℕ) (θ : ℝ) : ℝ :=
  ‖digitSum10 a₀ k θ‖ / (9 : ℝ) ^ k

lemma digitFactor10_eq_geom_sub {a₀ : ℕ} (ha₀ : a₀ < 10) (θ : ℝ) :
    digitFactor10 a₀ θ = (∑ d ∈ Finset.range 10, e ((d : ℝ) * θ)) - e ((a₀ : ℝ) * θ) := by
  unfold digitFactor10 allowedDigits10
  have hmem : a₀ ∈ Finset.range 10 := Finset.mem_range.mpr ha₀
  have h := Finset.add_sum_erase (Finset.range 10) (fun d => e ((d : ℝ) * θ)) hmem
  linear_combination h

lemma norm_digitFactor10_le {a₀ : ℕ} (ha₀ : a₀ < 10) (θ : ℝ) :
    ‖digitFactor10 a₀ θ‖ ≤ 9 := by
  calc
    ‖digitFactor10 a₀ θ‖ ≤ ∑ d ∈ allowedDigits10 a₀, ‖e ((d : ℝ) * θ)‖ :=
      norm_sum_le _ _
    _ = ∑ _d ∈ allowedDigits10 a₀, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun d _ => norm_e _)
    _ = 9 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_allowedDigits10 ha₀]
      norm_num

lemma digitFactor10_periodic (a₀ : ℕ) (θ : ℝ) (n : ℤ) :
    digitFactor10 a₀ (θ + n) = digitFactor10 a₀ θ := by
  unfold digitFactor10
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [mul_add]
  have h : (d : ℝ) * (n : ℝ) = ((d * n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add_int]

lemma digitSum10_zero (a₀ : ℕ) (θ : ℝ) : digitSum10 a₀ 0 θ = 1 := by
  simp [digitSum10, digitSet10_zero, e_zero]

lemma digitSum10_succ (a₀ k : ℕ) (θ : ℝ) :
    digitSum10 a₀ (k + 1) θ = digitSum10 a₀ k (10 * θ) * digitFactor10 a₀ θ := by
  unfold digitSum10 digitFactor10
  rw [digitSet10_succ_eq_biUnion, Finset.sum_biUnion]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      push_cast
      rw [add_mul, e_add]
      congr 1
      ring_nf
    · intro d₁ _ d₂ _ h; dsimp at h; omega
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      rcases Finset.mem_image.mp hx₁ with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨d₂, hd₂, heq⟩
      have h1 : d₁ < 10 := (mem_allowedDigits10_iff.mp hd₁).2
      have h2 : d₂ < 10 := (mem_allowedDigits10_iff.mp hd₂).2
      apply hne
      omega

/-- Exact product factorization of `digitSum10` (Maynard eq. (10.2)). -/
theorem digitSum10_eq_prod (a₀ k : ℕ) (θ : ℝ) :
    digitSum10 a₀ k θ = ∏ j ∈ Finset.range k, digitFactor10 a₀ ((10 : ℝ) ^ j * θ) := by
  induction k generalizing θ with
  | zero => simp [digitSum10_zero]
  | succ k ih =>
    rw [digitSum10_succ, ih (10 * θ), Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hprod : ∏ j ∈ Finset.range k, digitFactor10 a₀ ((10 : ℝ) ^ j * (10 * θ)) =
        ∏ j ∈ Finset.range k, digitFactor10 a₀ ((10 : ℝ) ^ (j + 1) * θ) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [pow_succ, mul_assoc]
    rw [hprod]

/-- Multiplicative splitting of `digitSum10` across digit blocks (Maynard eq. (10.3)). -/
theorem digitSum10_add (a₀ k₁ k₂ : ℕ) (θ : ℝ) :
    digitSum10 a₀ (k₁ + k₂) θ =
      digitSum10 a₀ k₁ θ * digitSum10 a₀ k₂ ((10 : ℝ) ^ k₁ * θ) := by
  rw [digitSum10_eq_prod, digitSum10_eq_prod, digitSum10_eq_prod, Finset.prod_range_add]
  have h2 : ∏ j ∈ Finset.range k₂, digitFactor10 a₀ ((10 : ℝ) ^ (k₁ + j) * θ) =
      ∏ j ∈ Finset.range k₂, digitFactor10 a₀ ((10 : ℝ) ^ j * ((10 : ℝ) ^ k₁ * θ)) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [pow_add, mul_comm ((10 : ℝ) ^ k₁) ((10 : ℝ) ^ j), mul_assoc]
  rw [h2]

theorem F10_eq_prod (a₀ k : ℕ) (θ : ℝ) :
    F10 a₀ k θ = ∏ j ∈ Finset.range k, (‖digitFactor10 a₀ ((10 : ℝ) ^ j * θ)‖ / 9) := by
  unfold F10
  rw [digitSum10_eq_prod, norm_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

theorem F10_add (a₀ k₁ k₂ : ℕ) (θ : ℝ) :
    F10 a₀ (k₁ + k₂) θ = F10 a₀ k₁ θ * F10 a₀ k₂ ((10 : ℝ) ^ k₁ * θ) := by
  unfold F10
  rw [digitSum10_add, norm_mul, pow_add, mul_div_mul_comm]

lemma F10_nonneg (a₀ k : ℕ) (θ : ℝ) : 0 ≤ F10 a₀ k θ := by
  unfold F10
  positivity

lemma F10_le_one {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ : ℝ) : F10 a₀ k θ ≤ 1 := by
  unfold F10
  rw [div_le_one (by positivity : (0 : ℝ) < (9 : ℝ) ^ k)]
  calc
    ‖digitSum10 a₀ k θ‖ ≤ ∑ n ∈ digitSet10 a₀ k, ‖e ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ digitSet10 a₀ k, (1 : ℝ) := Finset.sum_congr rfl (fun _ _ => norm_e _)
    _ = (9 : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_digitSet10 ha₀ k]; norm_num

lemma F10_periodic (a₀ k : ℕ) (θ : ℝ) (n : ℤ) : F10 a₀ k (θ + n) = F10 a₀ k θ := by
  rw [F10_eq_prod, F10_eq_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 2
  rw [mul_add]
  have h : (10 : ℝ) ^ j * (n : ℝ) = (((10 : ℤ) ^ j * n : ℤ) : ℝ) := by push_cast; ring
  rw [h, digitFactor10_periodic]

lemma digitSum10_zero_arg {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) :
    digitSum10 a₀ k 0 = (9 : ℂ) ^ k := by
  unfold digitSum10
  simp [e_zero, card_digitSet10 ha₀ k]

lemma F10_zero_arg {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) : F10 a₀ k 0 = 1 := by
  unfold F10
  rw [digitSum10_zero_arg ha₀ k, norm_pow]
  have h9 : ‖(9 : ℂ)‖ = (9 : ℝ) := by norm_num
  rw [h9, div_self (by positivity)]

end DigitalFourier

section DistIntAndLInfty

/-- Distance to the nearest integer `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  unfold distInt
  by_cases hm : m = round x
  · rw [hm]
  · have h1 : (1 : ℝ) ≤ |((round x - m : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have htri : |((round x - m : ℤ) : ℝ)| ≤ |x - (round x : ℝ)| + |x - (m : ℝ)| := by
      have heq : ((round x - m : ℤ) : ℝ) = -(x - (round x : ℝ)) + (x - (m : ℝ)) := by
        push_cast; ring
      rw [heq]
      calc
        |-(x - (round x : ℝ)) + (x - (m : ℝ))|
            ≤ |-(x - (round x : ℝ))| + |x - (m : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (m : ℝ)| := by rw [abs_neg]
    linarith

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc
      distInt (-x) ≤ |-x - (-(round x) : ℤ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := by rw [abs_neg]; rfl
  · calc
      distInt x ≤ |x - (-(round (-x)) : ℤ)| := distInt_le_abs_sub_int x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := by rw [abs_neg]; rfl

lemma distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + m) = distInt x := by
  apply le_antisymm
  · calc
      distInt (x + m) ≤ |(x + m) - ((round x + m : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (x + m) (round x + m)
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distInt x := rfl
  · calc
      distInt x ≤ |x - ((round (x + m) - m : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int x (round (x + m) - m)
      _ = |(x + m) - (round (x + m) : ℝ)| := by push_cast; ring_nf
      _ = distInt (x + m) := rfl

lemma distInt_triangle (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc
    distInt (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
      distInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma distInt_sub_ge (x y : ℝ) : distInt x - |y| ≤ distInt (x + y) := by
  have h1 : distInt x = distInt ((x + y) + (-y)) := by ring_nf
  have h2 : distInt ((x + y) + (-y)) ≤ distInt (x + y) + distInt (-y) :=
    distInt_triangle (x + y) (-y)
  have h3 : distInt (-y) ≤ |y| := by
    rw [distInt_neg]
    simpa using distInt_le_abs_sub_int y 0
  linarith

/-- If `distInt x < 1 / 20`, multiplying by `10` scales `distInt` by exactly `10`. -/
lemma distInt_mul_ten_of_lt {x : ℝ} (hx : distInt x < 1 / 20) :
    distInt (10 * x) = 10 * distInt x := by
  let δ := x - (round x : ℝ)
  have hδ : |δ| = distInt x := rfl
  have h10δ : |10 * δ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith
  have hle : distInt (10 * x) ≤ 10 * distInt x := by
    calc
      distInt (10 * x) ≤ |10 * x - ((10 * round x : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (10 * x) (10 * round x)
      _ = |10 * δ| := by
        congr 1; simp only [δ]; push_cast; ring
      _ = 10 * distInt x := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), hδ]
  have hge : 10 * distInt x ≤ distInt (10 * x) := by
    have hm : round (10 * x) = 10 * round x := by
      have hdiff : |((round (10 * x) - 10 * round x : ℤ) : ℝ)| < 1 := by
        have h1 : |10 * x - (round (10 * x) : ℝ)| ≤ 1 / 2 := distInt_le_half (10 * x)
        have h2 : ((round (10 * x) - 10 * round x : ℤ) : ℝ) =
            10 * δ - (10 * x - (round (10 * x) : ℝ)) := by
          push_cast; simp only [δ]; ring
        rw [h2]
        calc
          |10 * δ - (10 * x - (round (10 * x) : ℝ))|
              ≤ |10 * δ| + |10 * x - (round (10 * x) : ℝ)| := abs_sub _ _
          _ < 1 / 2 + 1 / 2 := by linarith
          _ = 1 := by norm_num
      have hzero : round (10 * x) - 10 * round x = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((round (10 * x) - 10 * round x : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hne
        linarith
      omega
    unfold distInt
    rw [hm]
    have hEq : 10 * x - ((10 * round x : ℤ) : ℝ) = 10 * δ := by
      push_cast; simp only [δ]; ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), hδ]
  exact le_antisymm hle hge

/-- Cosine upper bound: for `0 ≤ t ≤ π`, `cos t ≤ 1 - t^2 / 2 + t^4 / 24`. -/
private lemma cos_le_taylor4 {t : ℝ} (ht0 : 0 ≤ t) (_htpi : t ≤ Real.pi) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h1 : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => Real.sin_le hu
  have h2 : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu
    have hf : ∀ x ∈ Set.Icc (0 : ℝ) u, 0 ≤ deriv (fun y => Real.cos y - (1 - y ^ 2 / 2)) x := by
      intro x hx
      have hd : HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x + x) x := by
        have hcos := Real.hasDerivAt_cos x
        have hpoly : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
          have hp := (hasDerivAt_pow 2 x).div_const 2
          have hs := (hasDerivAt_const x (1 : ℝ)).sub hp
          convert hs using 1; ring
        convert hcos.sub hpoly using 1; ring
      rw [hd.deriv]
      linarith [h1 x hx.1]
    have hcont : ContinuousOn (fun y => Real.cos y - (1 - y ^ 2 / 2)) (Set.Icc 0 u) := by
      fun_prop
    have hdiff :
        DifferentiableOn ℝ (fun y => Real.cos y - (1 - y ^ 2 / 2)) (interior (Set.Icc 0 u)) := by
      fun_prop
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff
      (fun x hx => hf x (interior_subset hx))
    have hle := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    simp at hle
    linarith
  have h3 : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
    intro u hu
    have hf : ∀ x ∈ Set.Icc (0 : ℝ) u, 0 ≤ deriv (fun y => Real.sin y - (y - y ^ 3 / 6)) x := by
      intro x hx
      have hd : HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have hsin := Real.hasDerivAt_sin x
        have hpoly : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
          have hp := (hasDerivAt_pow 3 x).div_const 6
          have hs := (hasDerivAt_id' x).sub hp
          convert hs using 1
          norm_num; ring
        exact hsin.sub hpoly
      rw [hd.deriv]
      linarith [h2 x hx.1]
    have hcont : ContinuousOn (fun y => Real.sin y - (y - y ^ 3 / 6)) (Set.Icc 0 u) := by
      fun_prop
    have hdiff :
        DifferentiableOn ℝ (fun y => Real.sin y - (y - y ^ 3 / 6)) (interior (Set.Icc 0 u)) := by
      fun_prop
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff
      (fun x hx => hf x (interior_subset hx))
    have hle := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    simp at hle
    linarith
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) t,
      0 ≤ deriv (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) x := by
    intro x hx
    have hd : HasDerivAt (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
        (Real.sin x - (x - x ^ 3 / 6)) x := by
      have hcos := Real.hasDerivAt_cos x
      have hpoly : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x := by
        have hp2 := (hasDerivAt_pow 2 x).div_const 2
        have hp4 := (hasDerivAt_pow 4 x).div_const 24
        have hs := ((hasDerivAt_const x (1 : ℝ)).sub hp2).add hp4
        convert hs using 1
        norm_num; ring
      convert hpoly.sub hcos using 1; ring
    rw [hd.deriv]
    linarith [h3 x hx.1]
  have hcont : ContinuousOn (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) (Set.Icc 0 t) := by
    fun_prop
  have hdiff :
      DifferentiableOn ℝ (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
        (interior (Set.Icc 0 t)) := by
    fun_prop
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff
    (fun x hx => hf x (interior_subset hx))
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  simp at hle
  linarith

/-- Pair cancellation: `‖e(n θ) + e((n + 1) θ)‖ ≤ 2 exp(-‖θ‖^2 / 2)` (Maynard p. 33). -/
lemma norm_e_pair_le (n : ℕ) (θ : ℝ) :
    ‖e ((n : ℝ) * θ) + e (((n + 1 : ℕ) : ℝ) * θ)‖ ≤ 2 * Real.exp (-(distInt θ) ^ 2 / 2) := by
  have hfact : e ((n : ℝ) * θ) + e (((n + 1 : ℕ) : ℝ) * θ) = e ((n : ℝ) * θ) * (1 + e θ) := by
    push_cast
    rw [add_mul, one_mul, e_add]
    ring
  rw [hfact, norm_mul, norm_e, one_mul]
  let δ := θ - (round θ : ℝ)
  have heθ : e θ = e δ := by
    have h : θ = δ + (round θ : ℝ) := by simp only [δ]; ring
    rw [h, e_add_int]
  rw [heθ]
  have hnorm_sq : ‖1 + e δ‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * δ) := by
    unfold e
    have harg : (2 : ℂ) * Real.pi * Complex.I * (δ : ℂ) = ((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * δ)
    nlinarith
  have hcos_abs : Real.cos (2 * Real.pi * δ) = Real.cos (2 * Real.pi * distInt θ) := by
    have hδ : |δ| = distInt θ := rfl
    rcases le_or_gt 0 δ with h | h
    · rw [← hδ, abs_of_nonneg h]
    · rw [← hδ, abs_of_neg h, mul_neg, Real.cos_neg]
  have hd0 : 0 ≤ distInt θ := distInt_nonneg θ
  have hd_half : distInt θ ≤ 1 / 2 := distInt_le_half θ
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have ht0 : 0 ≤ 2 * Real.pi * distInt θ := by positivity
  have htpi : 2 * Real.pi * distInt θ ≤ Real.pi := by nlinarith
  have hcos_le : Real.cos (2 * Real.pi * distInt θ) ≤
      1 - (2 * Real.pi * distInt θ) ^ 2 / 2 + (2 * Real.pi * distInt θ) ^ 4 / 24 :=
    cos_le_taylor4 ht0 htpi
  have hd_sq_le : (distInt θ) ^ 2 ≤ 1 / 4 := by nlinarith
  have hpoly : 2 + 2 * Real.cos (2 * Real.pi * δ) ≤ 4 - 4 * (distInt θ) ^ 2 := by
    rw [hcos_abs]
    have hpi2_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi4_lt : Real.pi ^ 4 < 100 := by
      have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith
      nlinarith
    have hcoeff : 4 * Real.pi ^ 2 - (4 / 3) * Real.pi ^ 4 * (distInt θ) ^ 2 ≥ 4 := by
      have : (4 / 3) * Real.pi ^ 4 * (distInt θ) ^ 2 ≤ (4 / 3) * 100 * (1 / 4) := by
        nlinarith [hd_sq_le, hpi4_lt, sq_nonneg (distInt θ)]
      nlinarith [hpi2_gt]
    have hrew : 2 + 2 * (1 - (2 * Real.pi * distInt θ) ^ 2 / 2 +
        (2 * Real.pi * distInt θ) ^ 4 / 24) =
        4 - (4 * Real.pi ^ 2 - (4 / 3) * Real.pi ^ 4 * (distInt θ) ^ 2) * (distInt θ) ^ 2 := by
      ring
    nlinarith [sq_nonneg (distInt θ)]
  have hexp : 1 - (distInt θ) ^ 2 ≤ Real.exp (-(distInt θ) ^ 2) := by
    have := Real.add_one_le_exp (-(distInt θ) ^ 2)
    linarith
  have hsq : ‖1 + e δ‖ ^ 2 ≤ (2 * Real.exp (-(distInt θ) ^ 2 / 2)) ^ 2 := by
    have hsq_exp : (2 * Real.exp (-(distInt θ) ^ 2 / 2)) ^ 2 = 4 * Real.exp (-(distInt θ) ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
      ring_nf
    rw [hsq_exp, hnorm_sq]
    linarith
  nlinarith [norm_nonneg (1 + e δ), Real.exp_pos (-(distInt θ) ^ 2 / 2)]

/-- Single-digit factor decay (Maynard p. 34):
`‖digitFactor10 a₀ θ‖ ≤ 9 * exp(-distInt(θ)^2 / 20)`. -/
theorem norm_digitFactor10_le_exp {a₀ : ℕ} (ha₀ : a₀ < 10) (θ : ℝ) :
    ‖digitFactor10 a₀ θ‖ ≤ 9 * Real.exp (-(distInt θ) ^ 2 / 20) := by
  have hpair : ∃ d : ℕ, d ∈ allowedDigits10 a₀ ∧ d + 1 ∈ allowedDigits10 a₀ := by
    by_cases h01 : a₀ = 0 ∨ a₀ = 1
    · refine ⟨2, ?_, ?_⟩ <;> (rw [mem_allowedDigits10_iff]; omega)
    · refine ⟨0, ?_, ?_⟩ <;> (rw [mem_allowedDigits10_iff]; omega)
  rcases hpair with ⟨d, hd0, hd1⟩
  have hne : d ≠ d + 1 := by omega
  let rest := ((allowedDigits10 a₀).erase d).erase (d + 1)
  have hhd1 : d + 1 ∈ (allowedDigits10 a₀).erase d := Finset.mem_erase.mpr ⟨hne.symm, hd1⟩
  have hsplit : digitFactor10 a₀ θ =
      (e ((d : ℝ) * θ) + e (((d + 1 : ℕ) : ℝ) * θ)) + ∑ r ∈ rest, e ((r : ℝ) * θ) := by
    unfold digitFactor10
    have h1 := Finset.add_sum_erase (allowedDigits10 a₀) (fun r => e ((r : ℝ) * θ)) hd0
    have h2 := Finset.add_sum_erase ((allowedDigits10 a₀).erase d) (fun r => e ((r : ℝ) * θ)) hhd1
    linear_combination -h1 - h2
  have hcard_rest : rest.card = 7 := by
    have h1 : ((allowedDigits10 a₀).erase d).card = 8 := by
      rw [Finset.card_erase_of_mem hd0, card_allowedDigits10 ha₀]
    rw [Finset.card_erase_of_mem hhd1, h1]
  have hrest_le : ‖∑ r ∈ rest, e ((r : ℝ) * θ)‖ ≤ 7 := by
    calc
      ‖∑ r ∈ rest, e ((r : ℝ) * θ)‖ ≤ ∑ r ∈ rest, ‖e ((r : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _r ∈ rest, (1 : ℝ) := Finset.sum_congr rfl (fun r _ => norm_e _)
      _ = 7 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_rest]; norm_num
  have hstep1 : ‖digitFactor10 a₀ θ‖ ≤ 7 + 2 * Real.exp (-(distInt θ) ^ 2 / 2) := by
    rw [hsplit]
    calc
      ‖(e ((d : ℝ) * θ) + e (((d + 1 : ℕ) : ℝ) * θ)) + ∑ r ∈ rest, e ((r : ℝ) * θ)‖
          ≤ ‖e ((d : ℝ) * θ) + e (((d + 1 : ℕ) : ℝ) * θ)‖ + ‖∑ r ∈ rest, e ((r : ℝ) * θ)‖ :=
        norm_add_le _ _
      _ ≤ 2 * Real.exp (-(distInt θ) ^ 2 / 2) + 7 := by linarith [norm_e_pair_le d θ, hrest_le]
      _ = 7 + 2 * Real.exp (-(distInt θ) ^ 2 / 2) := by ring
  have hu0 : 0 ≤ (distInt θ) ^ 2 := sq_nonneg _
  have hu1 : (distInt θ) ^ 2 ≤ 1 / 4 := by
    have h := distInt_le_half θ
    have h0 := distInt_nonneg θ
    nlinarith
  have hstep2 : 7 + 2 * Real.exp (-(distInt θ) ^ 2 / 2) ≤ 9 * Real.exp (-(distInt θ) ^ 2 / 20) := by
    let u := (distInt θ) ^ 2
    have hexp_lo : 1 - u / 20 ≤ Real.exp (-u / 20) := by
      have := Real.add_one_le_exp (-u / 20)
      linarith
    have hexp_hi : Real.exp (-u / 2) ≤ 1 - u / 2 + u ^ 2 / 8 := by
      have hpos : 0 ≤ u / 2 := by positivity
      have h1 : Real.exp (u / 2) ≥ 1 + u / 2 + (u / 2) ^ 2 / 2 := by
        have hsum := Real.sum_le_exp_of_nonneg hpos 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hmul : (1 - u / 2 + u ^ 2 / 8) * Real.exp (u / 2) ≥ 1 := by
        have hpos_left : 0 ≤ 1 - u / 2 + u ^ 2 / 8 := by nlinarith
        have hprod : (1 - u / 2 + u ^ 2 / 8) * (1 + u / 2 + (u / 2) ^ 2 / 2) ≥ 1 := by
          nlinarith [hu0, hu1]
        nlinarith [h1, hpos_left]
      have hexp_pos : 0 < Real.exp (u / 2) := Real.exp_pos _
      rw [show -u / 2 = -(u / 2) by ring, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀' hexp_pos]
      linarith
    nlinarith [hu0, hu1, hexp_lo, hexp_hi]
  exact hstep1.trans hstep2

/-- Product exponential decay for `F10` (Maynard p. 34). -/
theorem F10_le_exp_neg_sum_sq {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ : ℝ) :
    F10 a₀ k θ ≤ Real.exp (-(1 / 20) * ∑ j ∈ Finset.range k, (distInt ((10 : ℝ) ^ j * θ)) ^ 2) := by
  rw [F10_eq_prod]
  have h1 : ∏ j ∈ Finset.range k, (‖digitFactor10 a₀ ((10 : ℝ) ^ j * θ)‖ / 9) ≤
      ∏ j ∈ Finset.range k, Real.exp (-(distInt ((10 : ℝ) ^ j * θ)) ^ 2 / 20) := by
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hterm : ‖digitFactor10 a₀ ((10 : ℝ) ^ k' * θ)‖ / 9 ≤
          Real.exp (-(distInt ((10 : ℝ) ^ k' * θ)) ^ 2 / 20) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9)]
        linarith [norm_digitFactor10_le_exp ha₀ ((10 : ℝ) ^ k' * θ)]
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range k', (‖digitFactor10 a₀ ((10 : ℝ) ^ j * θ)‖ / 9) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      exact mul_le_mul ih hterm (by positivity) (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
  refine h1.trans_eq ?_
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => by ring)

/-- If `distInt θ ≥ δ`, within `L` steps of multiplying by `10` where `10^L * δ ≥ 1/20`,
some `10^j * θ` has `distInt (10^j * θ) ≥ 1 / 200`. -/
lemma exists_large_distInt_in_block {θ δ : ℝ} {L : ℕ}
    (hθ : δ ≤ distInt θ) (hL : 1 / 20 ≤ (10 : ℝ) ^ L * δ) :
    ∃ j < L + 1, (1 / 200 : ℝ) ≤ distInt ((10 : ℝ) ^ j * θ) := by
  by_contra hall
  push Not at hall
  have hscale : ∀ j ≤ L, distInt ((10 : ℝ) ^ j * θ) = (10 : ℝ) ^ j * distInt θ := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ L := Nat.le_of_succ_le hj
      have hsmall : distInt ((10 : ℝ) ^ j * θ) < 1 / 20 := by
        have hlt := hall j (Nat.lt_succ_of_le hj')
        linarith
      have hmul := distInt_mul_ten_of_lt hsmall
      rw [pow_succ', mul_assoc, hmul, ih hj', ← mul_assoc]
  have hlast := hscale L le_rfl
  have hltL := hall L (Nat.lt_succ_self L)
  have hge : (1 / 20 : ℝ) ≤ (10 : ℝ) ^ L * distInt θ :=
    hL.trans (mul_le_mul_of_nonneg_left hθ (by positivity))
  linarith

/-- Lower bound on `distInt (10^j * (a / q))` when `q = q₁ * q₂`, `1 < q₁`, `(q₁, 10) = 1`, `(a, q) = 1`. -/
lemma distInt_pow10_rat_ge {q₁ q₂ : ℕ} {a : ℤ} (hq₁ : 1 < q₁) (hq₂ : 0 < q₂)
    (hcop10 : Nat.Coprime q₁ 10) (hcopa : Int.gcd a (q₁ * q₂) = 1) (j : ℕ) :
    (1 : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) ≤ distInt ((10 : ℝ) ^ j * ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) := by
  let q := q₁ * q₂
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let m : ℤ := round ((10 : ℝ) ^ j * ((a : ℝ) / (q : ℝ)))
  have hne : ((10 : ℤ) ^ j * a - m * (q : ℤ)) ≠ 0 := by
    intro heq
    have hdvd : (q : ℤ) ∣ (10 : ℤ) ^ j * a := ⟨m, by linarith⟩
    have hq1_dvd_q : (q₁ : ℤ) ∣ (q : ℤ) := ⟨(q₂ : ℤ), by push_cast [q]; ring⟩
    have hq1_dvd : (q₁ : ℤ) ∣ (10 : ℤ) ^ j * a := dvd_trans hq1_dvd_q hdvd
    have hcop10_pow : IsCoprime (q₁ : ℤ) ((10 : ℤ) ^ j) := by
      exact (Nat.isCoprime_iff_coprime.mpr hcop10).pow_right
    have hq1_dvd_a : (q₁ : ℤ) ∣ a := hcop10_pow.dvd_of_dvd_mul_left hq1_dvd
    have hq1_dvd_gcd : q₁ ∣ Int.gcd a (q₁ * q₂) := by
      refine Nat.dvd_gcd ?_ ⟨q₂, rfl⟩
      exact Int.natCast_dvd.mp hq1_dvd_a
    rw [hcopa] at hq1_dvd_gcd
    have := Nat.le_of_dvd (by norm_num) hq1_dvd_gcd
    omega
  have habs_ge : (1 : ℝ) ≤ |(((10 : ℤ) ^ j * a - m * (q : ℤ)) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  unfold distInt
  have hrew : (10 : ℝ) ^ j * ((a : ℝ) / (q : ℝ)) - (m : ℝ) =
      (((10 : ℤ) ^ j * a - m * (q : ℤ)) : ℝ) / (q : ℝ) := by
    push_cast
    field_simp [hq_pos.ne']
  change (1 : ℝ) / (q : ℝ) ≤ |(10 : ℝ) ^ j * ((a : ℝ) / (q : ℝ)) - (m : ℝ)|
  rw [hrew, abs_div, abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right habs_ge hq_pos.le

/-- Maynard Lemma 10.1 (`ℓ∞` bound, restated Lemma 8.2):
If `q = q₁ * q₂` with `1 < q₁`, `(q₁, 10) = 1`, `(a, q) = 1`, `q < 10^(k / 3)`,
and `|η| ≤ (1 / 2) * (10^(k/3))⁻²`, then for `q ≤ 10^L`,
`F10 a₀ k (a / q + η) ≤ exp(-((k / 3) / (L + 1)) / 800000)`. -/
theorem F10_linfty_bound {a₀ k q₁ q₂ : ℕ} {a : ℤ} {η : ℝ}
    (ha₀ : a₀ < 10) (hq₁ : 1 < q₁) (hq₂ : 0 < q₂)
    (hcop10 : Nat.Coprime q₁ 10) (hcopa : Int.gcd a (q₁ * q₂) = 1)
    (hq_lt : ((q₁ * q₂ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (k / 3))
    (hη : |η| ≤ (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹)
    (L : ℕ) (hL : (q₁ * q₂ : ℝ) ≤ (10 : ℝ) ^ L) :
    F10 a₀ k ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) + η) ≤
      Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
  let q := q₁ * q₂
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let θ := (a : ℝ) / (q : ℝ) + η
  have hdist_ge : ∀ j ≤ k / 3, (1 : ℝ) / (2 * (q : ℝ)) ≤ distInt ((10 : ℝ) ^ j * θ) := by
    intro j hj
    have hpow_le : (10 : ℝ) ^ j ≤ (10 : ℝ) ^ (k / 3) :=
      pow_le_pow_right₀ (by norm_num) hj
    have hpert : |(10 : ℝ) ^ j * η| ≤ 1 / (2 * (q : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ j)]
      have h10pos : (0 : ℝ) < (10 : ℝ) ^ (k / 3) := by positivity
      calc
        (10 : ℝ) ^ j * |η|
            ≤ (10 : ℝ) ^ (k / 3) * ((1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹) :=
          mul_le_mul hpow_le hη (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ := by
          field_simp [h10pos.ne']
        _ ≤ (1 / 2 : ℝ) * (q : ℝ)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hq_pos hq_lt) (by norm_num)
        _ = 1 / (2 * (q : ℝ)) := by ring
    have hrat : (1 : ℝ) / (q : ℝ) ≤ distInt ((10 : ℝ) ^ j * ((a : ℝ) / (q : ℝ))) :=
      distInt_pow10_rat_ge hq₁ hq₂ hcop10 hcopa j
    have htri := distInt_sub_ge ((10 : ℝ) ^ j * ((a : ℝ) / (q : ℝ))) ((10 : ℝ) ^ j * η)
    have hrew : (10 : ℝ) ^ j * θ = (10 : ℝ) ^ j * ((a : ℝ) / (q : ℝ)) + (10 : ℝ) ^ j * η := by
      simp only [θ]; ring
    rw [hrew]
    have hhalf_q : (1 : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
      field_simp [hq_pos.ne']; ring
    linarith
  let m := (k / 3) / (L + 1)
  have hm_bound : m * (L + 1) ≤ k / 3 := Nat.div_mul_le_self (k / 3) (L + 1)
  have hk3_le : k / 3 ≤ k := Nat.div_le_self k 3
  have hblock_sum : ∀ b < m,
      (1 / 40000 : ℝ) ≤
        ∑ t ∈ Finset.range (L + 1), (distInt ((10 : ℝ) ^ (b * (L + 1) + t) * θ)) ^ 2 := by
    intro b hb
    have hb_le : b * (L + 1) ≤ k / 3 := by
      have : b * (L + 1) ≤ m * (L + 1) := Nat.mul_le_mul_right _ (le_of_lt hb)
      omega
    have hθb := hdist_ge (b * (L + 1)) hb_le
    have hLcond : (1 / 20 : ℝ) ≤ (10 : ℝ) ^ L * (1 / (2 * (q : ℝ))) := by
      have hq_cast : (q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by push_cast [q]; ring
      rw [hq_cast]
      have hstep : (1 : ℝ) / 2 ≤ (10 : ℝ) ^ L / (2 * ((q₁ : ℝ) * (q₂ : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith [show (10 : ℝ) ^ L * (1 / (2 * ((q₁ : ℝ) * (q₂ : ℝ)))) =
        (10 : ℝ) ^ L / (2 * ((q₁ : ℝ) * (q₂ : ℝ))) by ring]
    obtain ⟨t, ht, hlarge⟩ := exists_large_distInt_in_block hθb hLcond
    have hmem : t ∈ Finset.range (L + 1) := Finset.mem_range.mpr ht
    have hsq_ge : (1 / 40000 : ℝ) ≤ (distInt ((10 : ℝ) ^ (b * (L + 1) + t) * θ)) ^ 2 := by
      have hrew : (10 : ℝ) ^ (b * (L + 1) + t) * θ =
          (10 : ℝ) ^ t * ((10 : ℝ) ^ (b * (L + 1)) * θ) := by
        rw [pow_add]; ring
      rw [hrew]
      nlinarith
    have hsingle : (distInt ((10 : ℝ) ^ (b * (L + 1) + t) * θ)) ^ 2 ≤
        ∑ x ∈ Finset.range (L + 1), (distInt ((10 : ℝ) ^ (b * (L + 1) + x) * θ)) ^ 2 :=
      Finset.single_le_sum (f := fun x => (distInt ((10 : ℝ) ^ (b * (L + 1) + x) * θ)) ^ 2)
        (fun _ _ => sq_nonneg _) hmem
    exact hsq_ge.trans hsingle
  have hsum_ge : (m : ℝ) * (1 / 40000 : ℝ) ≤
      ∑ j ∈ Finset.range k, (distInt ((10 : ℝ) ^ j * θ)) ^ 2 := by
    have hsub : Finset.range (m * (L + 1)) ⊆ Finset.range k :=
      Finset.range_mono (le_trans hm_bound hk3_le)
    have hle1 : ∑ j ∈ Finset.range (m * (L + 1)), (distInt ((10 : ℝ) ^ j * θ)) ^ 2 ≤
        ∑ j ∈ Finset.range k, (distInt ((10 : ℝ) ^ j * θ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    have hsplit : ∑ j ∈ Finset.range (m * (L + 1)), (distInt ((10 : ℝ) ^ j * θ)) ^ 2 =
        ∑ b ∈ Finset.range m,
          ∑ t ∈ Finset.range (L + 1), (distInt ((10 : ℝ) ^ (b * (L + 1) + t) * θ)) ^ 2 := by
      clear hle1 hsub hblock_sum
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ (n := m'), ← ih, ← Finset.sum_range_add, ← Nat.succ_mul]
    calc
      (m : ℝ) * (1 / 40000 : ℝ) = ∑ _b ∈ Finset.range m, (1 / 40000 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Finset.range m,
            ∑ t ∈ Finset.range (L + 1), (distInt ((10 : ℝ) ^ (b * (L + 1) + t) * θ)) ^ 2 :=
        Finset.sum_le_sum (fun b hb => hblock_sum b (Finset.mem_range.mp hb))
      _ = ∑ j ∈ Finset.range (m * (L + 1)), (distInt ((10 : ℝ) ^ j * θ)) ^ 2 := hsplit.symm
      _ ≤ ∑ j ∈ Finset.range k, (distInt ((10 : ℝ) ^ j * θ)) ^ 2 := hle1
  have hF := F10_le_exp_neg_sum_sq ha₀ k θ
  refine hF.trans (Real.exp_le_exp.mpr ?_)
  linarith

end DistIntAndLInfty

section DiscreteFourierOrthogonality

/-- Discrete orthogonality of additive characters modulo `q > 0`. -/
lemma sum_e_div_eq_ite {q : ℕ} (hq : 0 < q) (n : ℤ) :
    (∑ r ∈ Finset.range q, e ((n : ℝ) * (r : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  by_cases hdvd : (q : ℤ) ∣ n
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨m, rfl⟩
    have hterm : ∀ r ∈ Finset.range q, e (((q : ℤ) * m : ℤ) * (r : ℝ) / (q : ℝ)) = 1 := by
      intro r _
      have harg : (((q : ℤ) * m : ℤ) : ℝ) * (r : ℝ) / (q : ℝ) = ((m * (r : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hqR.ne']
      rw [harg, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    let ζ : ℂ := e ((n : ℝ) / (q : ℝ))
    have hpow : ∀ r : ℕ, e ((n : ℝ) * (r : ℝ) / (q : ℝ)) = ζ ^ r := by
      intro r
      have harg : (n : ℝ) * (r : ℝ) / (q : ℝ) = (r : ℝ) * ((n : ℝ) / (q : ℝ)) := by ring
      rw [harg, e_mul_nat]
    have hsum : ∑ r ∈ Finset.range q, e ((n : ℝ) * (r : ℝ) / (q : ℝ)) =
        ∑ r ∈ Finset.range q, ζ ^ r :=
      Finset.sum_congr rfl (fun r _ => hpow r)
    rw [hsum]
    have hζ_ne : ζ ≠ 1 := by
      intro heq
      have hlog := Complex.exp_eq_one_iff.mp heq
      rcases hlog with ⟨m, hm⟩
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (((n : ℝ) / (q : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        linear_combination hm
      have hratR : (n : ℝ) / (q : ℝ) = (m : ℝ) := by exact_mod_cast hrat
      have hmul : (n : ℝ) = (q : ℝ) * (m : ℝ) := by
        field_simp [hqR.ne'] at hratR
        linarith
      have hmulZ : n = (q : ℤ) * m := by exact_mod_cast hmul
      exact hdvd ⟨m, hmulZ⟩
    have hgeom := geom_sum_mul ζ q
    have hζq : ζ ^ q = 1 := by
      rw [← hpow q]
      have harg : (n : ℝ) * (q : ℝ) / (q : ℝ) = (n : ℝ) := by field_simp [hqR.ne']
      rw [harg, e_int]
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Exact Fourier expansion for the count of elements in `digitSet10 a₀ k` congruent to `b (mod q)`. -/
theorem card_digitSet10_mod_eq_fourier {a₀ k q : ℕ} (hq : 0 < q) (b : ℤ) :
    (((digitSet10 a₀ k).filter (fun (n : ℕ) => (q : ℤ) ∣ ((n : ℤ) - b))).card : ℂ) =
      (1 / (q : ℂ)) *
        ∑ r ∈ Finset.range q, e (-b * (r : ℝ) / (q : ℝ)) * digitSum10 a₀ k ((r : ℝ) / (q : ℝ)) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : ∑ r ∈ Finset.range q, e (-b * (r : ℝ) / (q : ℝ)) * digitSum10 a₀ k ((r : ℝ) / (q : ℝ)) =
      ∑ n ∈ digitSet10 a₀ k, ∑ r ∈ Finset.range q, e ((((n : ℤ) - b : ℤ) : ℝ) * (r : ℝ) / (q : ℝ)) := by
    unfold digitSum10
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [h1]
  have h2 : ∑ n ∈ digitSet10 a₀ k,
        ∑ r ∈ Finset.range q, e ((((n : ℤ) - b : ℤ) : ℝ) * (r : ℝ) / (q : ℝ)) =
      ∑ n ∈ digitSet10 a₀ k, if (q : ℤ) ∣ ((n : ℤ) - b) then (q : ℂ) else 0 :=
    Finset.sum_congr rfl (fun n _ => sum_e_div_eq_ite hq ((n : ℤ) - b))
  rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp [hqC]

/-- Exact Fourier expansion for divisibility counts in `digitSet10 a₀ k`. -/
theorem card_digitSet10_dvd_eq_fourier {a₀ k q : ℕ} (hq : 0 < q) :
    (((digitSet10 a₀ k).filter (fun (n : ℕ) => q ∣ n)).card : ℂ) =
      (1 / (q : ℂ)) * ∑ r ∈ Finset.range q, digitSum10 a₀ k ((r : ℝ) / (q : ℝ)) := by
  have h := card_digitSet10_mod_eq_fourier (a₀ := a₀) (k := k) hq 0
  have hfilt : (digitSet10 a₀ k).filter (fun (n : ℕ) => (q : ℤ) ∣ ((n : ℤ) - 0)) =
      (digitSet10 a₀ k).filter (fun (n : ℕ) => q ∣ n) := by
    ext n
    simp [Int.ofNat_dvd]
  rw [hfilt] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [e_zero]

end DiscreteFourierOrthogonality

end Maynard2019PrimesMissingDecimalDigit
