import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieveCore
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieveLower
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalUpperBound

/-!
# Top-Level Base-10 Harman Sieve Assembly for Maynard (2019) Theorem 1.1

Unifies `DecimalHarmanSieveCore` and `DecimalHarmanSieveLower` and completes the base-10
Harman sieve reduction pipeline:
1. Unconditional lower bound and `o(X / log X)` model decay for `harmanBoundarySum`,
   completely eliminating the `n = 1` boundary hypothesis `hBdry` for arbitrary target sets `A`.
2. Verification that `maynardParamCutoffs θ₁ θ₂` (for all `1 / 3 ≤ θ₁ ≤ 2 / 5`, including
   `maynardCutoffs` at `(9 / 25, 17 / 40)`) satisfies the boundary-elimination conditions.
3. Exact base-10 local coprimality factor `kappa10 a₀` (Maynard eq. (1.1)), weighted difference
   `decimalHarmanWeight a₀ k`, and specialized Harman lower-bound theorem
   `harman_sieve_lower_bound_digitSet10_kappa_no_bdry`.
4. Continuous scale bridge `lower_bound_primes_missing_digit_of_digitSet10` and two-sided
   `theorem_1_1_of_digitSet10_lower` (handling both `a₀ = 0` and `a₀ ≠ 0` uniformly).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter Asymptotics

section BoundaryElimination

/-- Pointwise lower bound `-(α * oneWeight m) ≤ indSet A m - α * oneWeight m`. -/
lemma diff_weight_ge_neg_oneWeight (A : Finset ℕ) (α : ℝ) (m : ℕ) :
    -(α * oneWeight m) ≤ indSet A m - α * oneWeight m := by
  have hnn : 0 ≤ indSet A m := by
    unfold indSet
    split_ifs <;> norm_num
  linarith

/-- Dropping `indSet A ≥ 0` in `harmanBoundary4Sum` bounds it below by the negated `oneWeight` sum. -/
lemma harmanBoundary4Sum_diff_ge_neg (C : HarmanCutoffs) (S : Finset (ℕ × ℕ))
    (A : Finset ℕ) (α : ℝ) :
    -(α * harmanBoundary4Sum C S oneWeight) ≤
      harmanBoundary4Sum C S (fun n => indSet A n - α * oneWeight n) := by
  unfold harmanBoundary4Sum
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  exact diff_weight_ge_neg_oneWeight A α (x.1 * x.2 * r * s)

/-- Dropping `indSet A ≥ 0` in `harmanBoundarySum` bounds it below by `-(α * harmanBoundarySum C oneWeight)`. -/
lemma harmanBoundarySum_diff_ge_neg (C : HarmanCutoffs) (A : Finset ℕ) (α : ℝ) :
    -(α * harmanBoundarySum C oneWeight) ≤
      harmanBoundarySum C (fun n => indSet A n - α * oneWeight n) := by
  unfold harmanBoundarySum
  have h1 :
      -(α * ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
          oneWeight (x.1 * x.2)) ≤
        ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
          (indSet A (x.1 * x.2) - α * oneWeight (x.1 * x.2)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => diff_weight_ge_neg_oneWeight A α (x.1 * x.2)
  have h2 :
      -(α * ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
          oneWeight (x.1 * x.2)) ≤
        ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
          (indSet A (x.1 * x.2) - α * oneWeight (x.1 * x.2)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => diff_weight_ge_neg_oneWeight A α (x.1 * x.2)
  have h3 := harmanBoundary4Sum_diff_ge_neg C (reg5Base C) A α
  have h4 := harmanBoundary4Sum_diff_ge_neg C (reg6Base C) A α
  have h5 := harmanBoundary4Sum_diff_ge_neg C (reg9Base C) A α
  linarith

/-- Any `pairSet C a b` with `b ≤ C.z₄` has cardinality at most `(Nat.primeCounting (Nat.sqrt C.X))^2`. -/
lemma card_pairSet_le_primeCounting_sq (C : HarmanCutoffs) {a b : ℕ} (hb : b ≤ C.z₄) :
    ((pairSet C a b).card : ℝ) ≤ (Nat.primeCounting (Nat.sqrt C.X) : ℝ) ^ 2 := by
  let P : Finset ℕ := (Finset.range (Nat.sqrt C.X + 1)).filter Nat.Prime
  have hsub : pairSet C a b ⊆ P ×ˢ P := by
    intro x hx
    rcases mem_pairSet.mp hx with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_prime⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hq_prime⟩
    have hp_lt_b : x.1 < b := (Finset.mem_Ico.mp hp_ico).2
    have hq_lt_p : x.2 < x.1 := (Finset.mem_Ico.mp hq_ico).2
    have hz4 : C.z₄ = Nat.sqrt C.X + 1 := C.hz₄_eq
    have hp_lt : x.1 < Nat.sqrt C.X + 1 := by omega
    have hq_lt : x.2 < Nat.sqrt C.X + 1 := by omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp_prime⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_prime⟩⟩
  have hP_card : P.card = Nat.primeCounting (Nat.sqrt C.X) := by
    dsimp [P]
    rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
  have hnat : (pairSet C a b).card ≤ Nat.primeCounting (Nat.sqrt C.X) * Nat.primeCounting (Nat.sqrt C.X) := by
    calc (pairSet C a b).card
        ≤ (P ×ˢ P).card := Finset.card_le_card hsub
      _ = P.card * P.card := Finset.card_product P P
      _ = Nat.primeCounting (Nat.sqrt C.X) * Nat.primeCounting (Nat.sqrt C.X) := by rw [hP_card]
  rw [sq]
  exact_mod_cast hnat

/-- When `C.z₂ ^ 5 ≤ C.X ^ 2`, the 4-tuple boundary sum over `reg6Base C` vanishes identically. -/
lemma harmanBoundary4Sum_reg6Base_eq_zero (C : HarmanCutoffs) (w : ℕ → ℝ)
    (hz₂ : C.z₂ ^ 5 ≤ C.X ^ 2) :
    harmanBoundary4Sum C (reg6Base C) w = 0 := by
  unfold harmanBoundary4Sum
  refine Finset.sum_eq_zero fun x hx => ?_
  refine Finset.sum_eq_zero fun r hr => ?_
  refine Finset.sum_eq_zero fun s hs => ?_
  exfalso
  have hx' := Finset.mem_filter.mp hx
  have hpq_lt : x.1 * x.2 < C.z₂ := hx'.2.2
  have hm := mem_pairSet.mp hx'.1
  have hq_lt_p : x.2 < x.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm.2).1).2
  have hr_lt_q : r < x.2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
  have hs' := Finset.mem_filter.mp hs
  have hs_lt_r : s < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs'.1).1).2
  have hX_le : C.X ≤ x.1 * x.2 * r * s * s := hs'.2.1
  have hq_sq : x.2 * x.2 < C.z₂ := lt_of_le_of_lt (Nat.mul_le_mul_right x.2 (by omega : x.2 ≤ x.1)) hpq_lt
  have hprod_le : x.1 * x.2 * r * s * s ≤ (x.1 * x.2) * (x.2 * x.2) * x.2 := by
    have hrs : r * s * s ≤ x.2 * x.2 * x.2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    calc x.1 * x.2 * r * s * s
        = (x.1 * x.2) * (r * s * s) := by ring
      _ ≤ (x.1 * x.2) * (x.2 * x.2 * x.2) := Nat.mul_le_mul_left _ hrs
      _ = (x.1 * x.2) * (x.2 * x.2) * x.2 := by ring
  have hsq_lt : (x.1 * x.2 * r * s * s) ^ 2 < C.z₂ ^ 5 := by
    have h1 : (x.1 * x.2 * r * s * s) ^ 2 ≤ ((x.1 * x.2) * (x.2 * x.2) * x.2) ^ 2 :=
      Nat.pow_le_pow_left hprod_le 2
    have h2 : ((x.1 * x.2) * (x.2 * x.2) * x.2) ^ 2 = (x.1 * x.2) ^ 2 * (x.2 * x.2) ^ 3 := by ring
    have h3 : (x.1 * x.2) ^ 2 ≤ (C.z₂ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (x.2 * x.2) ^ 3 ≤ (C.z₂ - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hz2_pos : 1 ≤ C.z₂ := le_trans (by have := C.hz₁; omega : 1 ≤ C.z₁) C.h12
    have h5 : (C.z₂ - 1) ^ 2 * (C.z₂ - 1) ^ 3 < C.z₂ ^ 5 := by
      have hpow : (C.z₂ - 1) ^ 2 * (C.z₂ - 1) ^ 3 = (C.z₂ - 1) ^ 5 := by ring
      rw [hpow]
      exact Nat.pow_lt_pow_left (by omega : C.z₂ - 1 < C.z₂) (by omega : 5 ≠ 0)
    calc (x.1 * x.2 * r * s * s) ^ 2
        ≤ (x.1 * x.2) ^ 2 * (x.2 * x.2) ^ 3 := by rw [← h2]; exact h1
      _ ≤ (C.z₂ - 1) ^ 2 * (C.z₂ - 1) ^ 3 := Nat.mul_le_mul h3 h4
      _ < C.z₂ ^ 5 := h5
  have hX_sq : C.X ^ 2 ≤ (x.1 * x.2 * r * s * s) ^ 2 := Nat.pow_le_pow_left hX_le 2
  omega

/-- Elementary counting bound on `harmanBoundary4Sum C S oneWeight` for any base pair set `S`
satisfying `p * q^2 < C.z₆` with `(C.z₆ : ℝ) ≤ (C.X : ℝ) ^ (2 / 3)`:
since `q^3 < p * q^2 < z₆ ≤ X^(2/3)` implies `q ≤ floor(X^(2/9))` and `p ≤ z₆ / q^2`,
and `s < r < q` gives at most `q^2` inner pairs `(r, s)`, the sum is at most `X^(8/9)`. -/
lemma harmanBoundary4Sum_le_rpow_of_pq2_lt (C : HarmanCutoffs) (S : Finset (ℕ × ℕ))
    (hX1 : 1 ≤ C.X)
    (hS : ∀ x ∈ S, x.1 ∈ primeIco C.z₁ C.X ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆)
    (hz₆ : (C.z₆ : ℝ) ≤ (C.X : ℝ) ^ ((2 : ℝ) / 3)) :
    harmanBoundary4Sum C S oneWeight ≤ (C.X : ℝ) ^ ((8 : ℝ) / 9) := by
  let K : ℕ := ⌊(C.X : ℝ) ^ ((2 : ℝ) / 9)⌋₊
  have hinner : ∀ x ∈ S,
      ∑ r ∈ primeIco C.z₁ x.2,
        ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
          C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X),
          oneWeight (x.1 * x.2 * r * s) ≤ (x.2 : ℝ) * (x.2 : ℝ) := by
    intro x _
    have hr_sub : primeIco C.z₁ x.2 ⊆ Finset.range x.2 := by
      intro r hr
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
    calc ∑ r ∈ primeIco C.z₁ x.2,
          ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
            C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X),
            oneWeight (x.1 * x.2 * r * s)
        ≤ ∑ r ∈ primeIco C.z₁ x.2, (x.2 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_lt : r < x.2 := Finset.mem_range.mp (hr_sub hr)
          have hs_sub :
              (primeIco C.z₁ r).filter (fun s =>
                C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X) ⊆
              Finset.range x.2 := by
            intro s hs
            have hs_lt : s < r :=
              (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).2
            exact Finset.mem_range.mpr (lt_trans hs_lt hr_lt)
          calc ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
                C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X),
                oneWeight (x.1 * x.2 * r * s)
              ≤ ∑ _s ∈ Finset.range x.2, (1 : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => ?_
                unfold oneWeight; norm_num
            _ = (x.2 : ℝ) := by simp
      _ ≤ ∑ _r ∈ Finset.range x.2, (x.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hr_sub fun _ _ _ => by positivity
      _ = (x.2 : ℝ) * (x.2 : ℝ) := by simp
  let U : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 K).sigma (fun q => Finset.Icc 1 (C.z₆ / (q * q)))).image
      (fun y => (y.2, y.1))
  have hS_sub : S ⊆ U := by
    intro x hx
    rcases hS x hx with ⟨hp, hq, hpq2⟩
    have hp_prime : x.1.Prime := (Finset.mem_filter.mp hp).2
    have hq_prime : x.2.Prime := (Finset.mem_filter.mp hq).2
    have hq_lt_p : x.2 < x.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    have hq1 : 1 ≤ x.2 := hq_prime.one_le
    have hp1 : 1 ≤ x.1 := hp_prime.one_le
    have hq3_le : x.2 ^ 3 ≤ C.z₆ := by
      have h1 : x.2 * x.2 * x.2 ≤ x.1 * x.2 * x.2 :=
        Nat.mul_le_mul_right x.2 (Nat.mul_le_mul_right x.2 (le_of_lt hq_lt_p))
      have h2 : x.2 ^ 3 = x.2 * x.2 * x.2 := by ring
      omega
    have hq_le_K : x.2 ≤ K := by
      apply Nat.le_floor
      by_contra hgt
      push Not at hgt
      have hpow3 : ((C.X : ℝ) ^ ((2 : ℝ) / 9)) ^ (3 : ℕ) < (x.2 : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hgt (by positivity) (by omega)
      have hrpow_eq : ((C.X : ℝ) ^ ((2 : ℝ) / 9)) ^ (3 : ℕ) = (C.X : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hq3_real : (x.2 : ℝ) ^ (3 : ℕ) ≤ (C.z₆ : ℝ) := by exact_mod_cast hq3_le
      linarith
    have hp_le_div : x.1 ≤ C.z₆ / (x.2 * x.2) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hq1 hq1)]
      have heq : x.1 * (x.2 * x.2) = x.1 * x.2 * x.2 := by ring
      omega
    refine Finset.mem_image.mpr ⟨⟨x.2, x.1⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_le_K⟩, Finset.mem_Icc.mpr ⟨hp1, hp_le_div⟩⟩
  have hsum_U :
      ∑ x ∈ U, (x.2 : ℝ) * (x.2 : ℝ) ≤ (K : ℝ) * (C.z₆ : ℝ) := by
    dsimp [U]
    rw [Finset.sum_image (fun a _ b _ h => by
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1))]
    rw [Finset.sum_sigma]
    calc ∑ q ∈ Finset.Icc 1 K, ∑ _p ∈ Finset.Icc 1 (C.z₆ / (q * q)), (q : ℝ) * (q : ℝ)
        = ∑ q ∈ Finset.Icc 1 K, ((C.z₆ / (q * q) : ℕ) : ℝ) * ((q : ℝ) * (q : ℝ)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          simp
      _ ≤ ∑ _q ∈ Finset.Icc 1 K, (C.z₆ : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hnat : (C.z₆ / (q * q)) * (q * q) ≤ C.z₆ := Nat.div_mul_le_self C.z₆ (q * q)
          exact_mod_cast hnat
      _ = (K : ℝ) * (C.z₆ : ℝ) := by simp
  have hKZ : (K : ℝ) * (C.z₆ : ℝ) ≤ (C.X : ℝ) ^ ((8 : ℝ) / 9) := by
    have hK_le : (K : ℝ) ≤ (C.X : ℝ) ^ ((2 : ℝ) / 9) := Nat.floor_le (by positivity)
    have hX_pos : (0 : ℝ) < (C.X : ℝ) := by exact_mod_cast hX1
    calc (K : ℝ) * (C.z₆ : ℝ)
        ≤ (C.X : ℝ) ^ ((2 : ℝ) / 9) * (C.X : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul hK_le hz₆ (by positivity) (by positivity)
      _ = (C.X : ℝ) ^ ((8 : ℝ) / 9) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
  unfold harmanBoundary4Sum
  calc ∑ x ∈ S, ∑ r ∈ primeIco C.z₁ x.2,
        ∑ s ∈ (primeIco C.z₁ r).filter (fun s =>
          C.X ≤ x.1 * x.2 * r * s * s ∧ x.1 * x.2 * r * s < C.X),
          oneWeight (x.1 * x.2 * r * s)
      ≤ ∑ x ∈ S, (x.2 : ℝ) * (x.2 : ℝ) := Finset.sum_le_sum hinner
    _ ≤ ∑ x ∈ U, (x.2 : ℝ) * (x.2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
    _ ≤ (K : ℝ) * (C.z₆ : ℝ) := hsum_U
    _ ≤ (C.X : ℝ) ^ ((8 : ℝ) / 9) := hKZ

/-- Master explicit upper bound on `harmanBoundarySum C oneWeight`:
`harmanBoundarySum C oneWeight ≤ 2 * (Nat.primeCounting (Nat.sqrt C.X))^2 + 2 * X^(8/9)`
whenever `C.z₂ ^ 5 ≤ C.X ^ 2` and `(C.z₆ : ℝ) ≤ (C.X : ℝ) ^ (2 / 3)`. -/
lemma harmanBoundarySum_oneWeight_le (C : HarmanCutoffs)
    (hX1 : 1 ≤ C.X)
    (hz₄_le_X : C.z₄ ≤ C.X)
    (hz₂ : C.z₂ ^ 5 ≤ C.X ^ 2)
    (hz₆ : (C.z₆ : ℝ) ≤ (C.X : ℝ) ^ ((2 : ℝ) / 3)) :
    harmanBoundarySum C oneWeight ≤
      2 * (Nat.primeCounting (Nat.sqrt C.X) : ℝ) ^ 2 + 2 * (C.X : ℝ) ^ ((8 : ℝ) / 9) := by
  unfold harmanBoundarySum
  have hp1 :
      ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
        oneWeight (x.1 * x.2) ≤ (Nat.primeCounting (Nat.sqrt C.X) : ℝ) ^ 2 := by
    calc ∑ x ∈ (pairSet C C.z₁ C.z₂).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
          oneWeight (x.1 * x.2)
        ≤ ∑ _x ∈ pairSet C C.z₁ C.z₂, (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          unfold oneWeight; norm_num
      _ = ((pairSet C C.z₁ C.z₂).card : ℝ) := by simp
      _ ≤ (Nat.primeCounting (Nat.sqrt C.X) : ℝ) ^ 2 :=
          card_pairSet_le_primeCounting_sq C (le_trans C.h23 C.h34)
  have hp2 :
      ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
        oneWeight (x.1 * x.2) ≤ (Nat.primeCounting (Nat.sqrt C.X) : ℝ) ^ 2 := by
    calc ∑ x ∈ (pairSet C C.z₃ C.z₄).filter (fun x => C.X ≤ x.1 * x.2 * x.2 ∧ x.1 * x.2 < C.X),
          oneWeight (x.1 * x.2)
        ≤ ∑ _x ∈ pairSet C C.z₃ C.z₄, (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          unfold oneWeight; norm_num
      _ = ((pairSet C C.z₃ C.z₄).card : ℝ) := by simp
      _ ≤ (Nat.primeCounting (Nat.sqrt C.X) : ℝ) ^ 2 :=
          card_pairSet_le_primeCounting_sq C (le_refl _)
  have h5_spec : ∀ x ∈ reg5Base C,
      x.1 ∈ primeIco C.z₁ C.X ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases mem_pairSet.mp hx'.1 with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_prime⟩
    have hz2_le_X : C.z₂ ≤ C.X := le_trans (le_trans C.h23 C.h34) hz₄_le_X
    have hp_in : x.1 ∈ primeIco C.z₁ C.X :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp_ico).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hp_ico).2 hz2_le_X⟩, hp_prime⟩
    exact ⟨hp_in, hq, hx'.2.2.2.2⟩
  have h9_spec : ∀ x ∈ reg9Base C,
      x.1 ∈ primeIco C.z₁ C.X ∧ x.2 ∈ primeIco C.z₁ x.1 ∧ x.1 * x.2 * x.2 < C.z₆ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases mem_pairSet.mp hx'.1 with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_prime⟩
    have hz1_le_z3 : C.z₁ ≤ C.z₃ := le_trans C.h12 C.h23
    have hp_in : x.1 ∈ primeIco C.z₁ C.X :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_trans hz1_le_z3 (Finset.mem_Ico.mp hp_ico).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hp_ico).2 hz₄_le_X⟩, hp_prime⟩
    exact ⟨hp_in, hq, hx'.2.2.2.2⟩
  have hb5 := harmanBoundary4Sum_le_rpow_of_pq2_lt C (reg5Base C) hX1 h5_spec hz₆
  have hb6 := harmanBoundary4Sum_reg6Base_eq_zero C oneWeight hz₂
  have hb9 := harmanBoundary4Sum_le_rpow_of_pq2_lt C (reg9Base C) hX1 h9_spec hz₆
  linarith

/-- Asymptotic `o(X / log X)` decay of `harmanBoundarySum (C k) oneWeight` along any sequence
`X k -> infty` whenever `(C k).z₂ ^ 5 ≤ (X k) ^ 2` and `((C k).z₆ : ℝ) ≤ (X k : ℝ) ^ (2 / 3)`. -/
theorem eventually_harmanBoundarySum_oneWeight_le
    {X : ℕ → ℕ} {C : ℕ → HarmanCutoffs} {ε₃ : ℝ} (hε₃ : 0 < ε₃)
    (hX_top : Tendsto X atTop atTop)
    (hCX : ∀ᶠ k in atTop, (C k).X = X k)
    (hz₂ : ∀ᶠ k in atTop, (C k).z₂ ^ 5 ≤ (C k).X ^ 2)
    (hz₆ : ∀ᶠ k in atTop, ((C k).z₆ : ℝ) ≤ ((C k).X : ℝ) ^ ((2 : ℝ) / 3)) :
    ∀ᶠ k in atTop,
      harmanBoundarySum (C k) oneWeight ≤ ε₃ * (X k : ℝ) / Real.log (X k : ℝ) := by
  have hsqrt_top : Tendsto (fun k : ℕ => ((Nat.sqrt (X k) : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    let M : ℕ := (Nat.ceil (max B 0) + 1) ^ 2
    filter_upwards [hX_top.eventually (eventually_ge_atTop M)] with k hk
    have hsq : Nat.ceil (max B 0) + 1 ≤ Nat.sqrt (X k) := by
      rw [Nat.le_sqrt]
      dsimp [M] at hk
      nlinarith
    have h1 : (Nat.ceil (max B 0) : ℝ) ≤ (Nat.sqrt (X k) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max B 0) ≤ Nat.sqrt (X k))
    linarith [Nat.le_ceil (max B 0), le_max_left B 0]
  have hpi_ev := hsqrt_top.eventually (eventually_pi_bounds (by norm_num : (0 : ℝ) < 1))
  have hlog_large : ∀ᶠ k in atTop, (256 : ℝ) / ε₃ ≤ Real.log (X k : ℝ) := by
    have hlog_top : Tendsto (fun k : ℕ => Real.log (X k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hX_top)
    exact hlog_top.eventually (eventually_ge_atTop (256 / ε₃))
  have hrpow_small : ∀ᶠ k in atTop,
      2 * (X k : ℝ) ^ ((8 : ℝ) / 9) ≤ (ε₃ / 2) * (X k : ℝ) / Real.log (X k : ℝ) := by
    have ht : Tendsto (fun x : ℝ => 2 * Real.log x / x ^ ((1 : ℝ) / 9)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (36 : ℝ))).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 18)))
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hlog_le : Real.log x ≤ 18 * x ^ ((1 : ℝ) / 18) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 18))
        rw [Real.log_rpow hx_pos] at h
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hnum : 2 * Real.log x ≤ 36 * x ^ ((1 : ℝ) / 18) := by linarith
      have hsplit : x ^ ((1 : ℝ) / 9) = x ^ ((1 : ℝ) / 18) * x ^ ((1 : ℝ) / 18) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hp : x ^ ((1 : ℝ) / 18) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      calc 2 * Real.log x / x ^ ((1 : ℝ) / 9)
          ≤ (36 * x ^ ((1 : ℝ) / 18)) / x ^ ((1 : ℝ) / 9) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 36 / x ^ ((1 : ℝ) / 18) := by rw [hsplit]; field_simp [hp]
    have hcomp := ht.comp (tendsto_natCast_atTop_atTop.comp hX_top)
    filter_upwards [(tendsto_order.1 hcomp).2 (ε₃ / 2) (by positivity),
      hX_top.eventually (eventually_ge_atTop 4)] with k hlt hX4
    dsimp [Function.comp] at hlt
    have hX_pos : (0 : ℝ) < (X k : ℝ) := by exact_mod_cast (by omega : 0 < X k)
    have hlog_pos : 0 < Real.log (X k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X k))
    have h19_pos : 0 < (X k : ℝ) ^ ((1 : ℝ) / 9) := Real.rpow_pos_of_pos hX_pos _
    have hmul1 : 2 * Real.log (X k : ℝ) < (ε₃ / 2) * (X k : ℝ) ^ ((1 : ℝ) / 9) :=
      (div_lt_iff₀ h19_pos).mp hlt
    have hmul2 := mul_le_mul_of_nonneg_right hmul1.le (Real.rpow_pos_of_pos hX_pos ((8 : ℝ) / 9)).le
    have hpow_add : (X k : ℝ) ^ ((1 : ℝ) / 9) * (X k : ℝ) ^ ((8 : ℝ) / 9) = (X k : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    rw [le_div_iff₀ hlog_pos]
    calc 2 * (X k : ℝ) ^ ((8 : ℝ) / 9) * Real.log (X k : ℝ)
        = (2 * Real.log (X k : ℝ)) * (X k : ℝ) ^ ((8 : ℝ) / 9) := by ring
      _ ≤ ((ε₃ / 2) * (X k : ℝ) ^ ((1 : ℝ) / 9)) * (X k : ℝ) ^ ((8 : ℝ) / 9) := hmul2
      _ = (ε₃ / 2) * ((X k : ℝ) ^ ((1 : ℝ) / 9) * (X k : ℝ) ^ ((8 : ℝ) / 9)) := by ring
      _ = (ε₃ / 2) * (X k : ℝ) := by rw [hpow_add]
  filter_upwards [hCX, hz₂, hz₆, hpi_ev, hlog_large, hrpow_small,
    hX_top.eventually (eventually_ge_atTop 16)] with k hCXk hz₂k hz₆k hpik hlogk hrpowk hX16
  have hX1 : 1 ≤ (C k).X := by rw [hCXk]; omega
  have hz4_le_X : (C k).z₄ ≤ (C k).X := le_trans (le_trans (C k).h45 (C k).h56) (C k).h6X
  have hbd := harmanBoundarySum_oneWeight_le (C k) hX1 hz4_le_X hz₂k hz₆k
  rw [hCXk] at hbd
  have hsq_ge2 : 2 ≤ Nat.sqrt (X k) := by
    rw [Nat.le_sqrt]; omega
  have hX_le_sq4 : (X k : ℝ) ≤ (Nat.sqrt (X k) : ℝ) ^ (4 : ℕ) := by
    have hlt_succ : X k < (Nat.sqrt (X k) + 1) * (Nat.sqrt (X k) + 1) := Nat.lt_succ_sqrt (X k)
    have h1 : Nat.sqrt (X k) + 1 ≤ 2 * Nat.sqrt (X k) := by omega
    have h2 : (Nat.sqrt (X k) + 1) * (Nat.sqrt (X k) + 1) ≤ (2 * Nat.sqrt (X k)) * (2 * Nat.sqrt (X k)) :=
      Nat.mul_le_mul h1 h1
    have h3 : 4 ≤ Nat.sqrt (X k) * Nat.sqrt (X k) := Nat.mul_le_mul hsq_ge2 hsq_ge2
    have h4 : (2 * Nat.sqrt (X k)) * (2 * Nat.sqrt (X k)) ≤ (Nat.sqrt (X k)) ^ 4 := by
      calc (2 * Nat.sqrt (X k)) * (2 * Nat.sqrt (X k))
          = 4 * (Nat.sqrt (X k) * Nat.sqrt (X k)) := by ring
        _ ≤ (Nat.sqrt (X k) * Nat.sqrt (X k)) * (Nat.sqrt (X k) * Nat.sqrt (X k)) :=
            Nat.mul_le_mul_right _ h3
        _ = (Nat.sqrt (X k)) ^ 4 := by ring
    exact_mod_cast le_trans (le_of_lt hlt_succ) (le_trans h2 h4)
  have hlogX_pos : 0 < Real.log (X k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X k))
  have hlog_sq_pos : 0 < Real.log (Nat.sqrt (X k) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt (X k)))
  have hlog_rel : (1 / 4 : ℝ) * Real.log (X k : ℝ) ≤ Real.log (Nat.sqrt (X k) : ℝ) := by
    have h1 : Real.log (X k : ℝ) ≤ Real.log ((Nat.sqrt (X k) : ℝ) ^ (4 : ℕ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < X k)) hX_le_sq4
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hpi_upper : (Nat.primeCounting (Nat.sqrt (X k)) : ℝ) ≤
      2 * (Nat.sqrt (X k) : ℝ) / Real.log (Nat.sqrt (X k) : ℝ) := by
    have h2 := hpik.2
    unfold piReal at h2
    rw [Nat.floor_natCast] at h2
    linarith
  have hsq_le_X : (Nat.sqrt (X k) : ℝ) ^ 2 ≤ (X k : ℝ) := by
    rw [sq]; exact_mod_cast Nat.sqrt_le (X k)
  have h2pi_sq :
      2 * (Nat.primeCounting (Nat.sqrt (X k)) : ℝ) ^ 2 ≤
        (ε₃ / 2) * (X k : ℝ) / Real.log (X k : ℝ) := by
    have hsq1 : (Nat.primeCounting (Nat.sqrt (X k)) : ℝ) ^ 2 ≤
        (2 * (Nat.sqrt (X k) : ℝ) / Real.log (Nat.sqrt (X k) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpi_upper 2
    have hsq2 : (2 * (Nat.sqrt (X k) : ℝ) / Real.log (Nat.sqrt (X k) : ℝ)) ^ 2 =
        4 * (Nat.sqrt (X k) : ℝ) ^ 2 / (Real.log (Nat.sqrt (X k) : ℝ)) ^ 2 := by ring
    have hden_ge : ((1 / 4 : ℝ) * Real.log (X k : ℝ)) ^ 2 ≤ (Real.log (Nat.sqrt (X k) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_rel 2
    have hstep1 : 2 * (Nat.primeCounting (Nat.sqrt (X k)) : ℝ) ^ 2 ≤
        8 * (X k : ℝ) / ((1 / 4 : ℝ) * Real.log (X k : ℝ)) ^ 2 := by
      calc 2 * (Nat.primeCounting (Nat.sqrt (X k)) : ℝ) ^ 2
          ≤ 2 * (4 * (Nat.sqrt (X k) : ℝ) ^ 2 / (Real.log (Nat.sqrt (X k) : ℝ)) ^ 2) := by
            rw [← hsq2]; exact mul_le_mul_of_nonneg_left hsq1 (by norm_num)
        _ = 8 * (Nat.sqrt (X k) : ℝ) ^ 2 / (Real.log (Nat.sqrt (X k) : ℝ)) ^ 2 := by ring
        _ ≤ 8 * (X k : ℝ) / (Real.log (Nat.sqrt (X k) : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le_X (by norm_num)) (by positivity)
        _ ≤ 8 * (X k : ℝ) / ((1 / 4 : ℝ) * Real.log (X k : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have hstep2 : 8 * (X k : ℝ) / ((1 / 4 : ℝ) * Real.log (X k : ℝ)) ^ 2 =
        128 * (X k : ℝ) / (Real.log (X k : ℝ)) ^ 2 := by
      field_simp [hlogX_pos.ne']
      ring
    have hstep3 : 128 * (X k : ℝ) / (Real.log (X k : ℝ)) ^ 2 ≤
        (ε₃ / 2) * (X k : ℝ) / Real.log (X k : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogX_pos) hlogX_pos]
      have hmul_log : (256 : ℝ) ≤ ε₃ * Real.log (X k : ℝ) := by
        have := (div_le_iff₀ hε₃).mp hlogk
        linarith
      have hX_nn : (0 : ℝ) ≤ (X k : ℝ) := by positivity
      have h1 : (256 : ℝ) * ((X k : ℝ) * Real.log (X k : ℝ)) ≤
          (ε₃ * Real.log (X k : ℝ)) * ((X k : ℝ) * Real.log (X k : ℝ)) :=
        mul_le_mul_of_nonneg_right hmul_log (by positivity)
      nlinarith
    linarith
  have hsum_eps :
      (ε₃ / 2) * (X k : ℝ) / Real.log (X k : ℝ) + (ε₃ / 2) * (X k : ℝ) / Real.log (X k : ℝ) =
        ε₃ * (X k : ℝ) / Real.log (X k : ℝ) := by ring
  linarith

/-- `maynardParamCutoffs θ₁ θ₂` satisfies `z₂ ^ 5 ≤ X ^ 2` whenever `θ₁ ≤ 2 / 5`. -/
lemma maynardParamCutoffs_z2_pow5_le {θ₁ θ₂ : ℝ}
    (hθ₁_pos : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂_half : θ₂ < 1 / 2)
    (hgap : θ₂ - θ₁ ≤ θ₁) (hθ₁_ub : θ₁ ≤ 2 / 5)
    (X : ℕ) (hX1 : 2 ≤ X)
    (hz₁_lo : (2 : ℝ) ≤ (X : ℝ) ^ (θ₂ - θ₁))
    (hz₄₅ : (Nat.sqrt X + 1 : ℝ) ≤ (X : ℝ) ^ (1 - θ₂)) :
    (maynardParamCutoffs θ₁ θ₂ hθ₁_pos hθ₁₂ hθ₂_half hgap X hX1 hz₁_lo hz₄₅).z₂ ^ 5 ≤ X ^ 2 := by
  dsimp [maynardParamCutoffs]
  have hz2_le : (⌊(X : ℝ) ^ θ₁⌋₊ : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) :=
    le_trans (Nat.floor_le (by positivity))
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hθ₁_ub)
  have hpow5 : (⌊(X : ℝ) ^ θ₁⌋₊ : ℝ) ^ (5 : ℕ) ≤ ((X : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hz2_le 5
  have heq : ((X : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (X : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    norm_num
  rw [heq] at hpow5
  exact_mod_cast hpow5

/-- `maynardParamCutoffs θ₁ θ₂` satisfies `(z₆ : ℝ) ≤ X ^ (2 / 3)` whenever `1 / 3 ≤ θ₁`. -/
lemma maynardParamCutoffs_z6_le_rpow {θ₁ θ₂ : ℝ}
    (hθ₁_pos : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂_half : θ₂ < 1 / 2)
    (hgap : θ₂ - θ₁ ≤ θ₁) (hθ₁_lb : (1 : ℝ) / 3 ≤ θ₁)
    (X : ℕ) (hX1 : 2 ≤ X)
    (hz₁_lo : (2 : ℝ) ≤ (X : ℝ) ^ (θ₂ - θ₁))
    (hz₄₅ : (Nat.sqrt X + 1 : ℝ) ≤ (X : ℝ) ^ (1 - θ₂)) :
    ((maynardParamCutoffs θ₁ θ₂ hθ₁_pos hθ₁₂ hθ₂_half hgap X hX1 hz₁_lo hz₄₅).z₆ : ℝ) ≤
      (X : ℝ) ^ ((2 : ℝ) / 3) := by
  dsimp [maynardParamCutoffs]
  exact le_trans (Nat.floor_le (by positivity))
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith))

/-- Boundary-free Asymptotic Harman Sieve Lower Bound:
requiring ONLY Type I (`ε₁`), Type II (`ε₂`), and model dropped-mass (`c_drop`) bounds with
`c_drop + ε₁ + ε₂ < 1` (no boundary hypothesis `hBdry` needed!). -/
theorem harman_sieve_lower_bound_no_bdry
    {X : ℕ → ℕ} {A : ℕ → Finset ℕ} {α : ℕ → ℝ} {C : ℕ → HarmanCutoffs}
    {c_drop ε₁ ε₂ : ℝ}
    (hX_top : Tendsto X atTop atTop)
    (hCX : ∀ᶠ k in atTop, (C k).X = X k)
    (hz₂ : ∀ᶠ k in atTop, (C k).z₂ ^ 5 ≤ (C k).X ^ 2)
    (hz₆ : ∀ᶠ k in atTop, ((C k).z₆ : ℝ) ≤ ((C k).X : ℝ) ^ ((2 : ℝ) / 3))
    (hα_pos : ∀ᶠ k in atTop, 0 < α k)
    (hscale_top : Tendsto (fun k => α k * (X k : ℝ) / Real.log (X k : ℝ)) atTop atTop)
    (hdrop : ∀ᶠ k in atTop,
      harmanDroppedModelSum (C k) ≤ c_drop * (X k : ℝ) / Real.log (X k : ℝ))
    (hTypeI : ∀ᶠ k in atTop,
      |harmanTypeISum (C k) (fun n => indSet (A k) n - α k * oneWeight n)| ≤
        ε₁ * α k * (X k : ℝ) / Real.log (X k : ℝ))
    (hTypeII : ∀ᶠ k in atTop,
      |harmanTypeIISum (C k) (fun n => indSet (A k) n - α k * oneWeight n)| ≤
        ε₂ * α k * (X k : ℝ) / Real.log (X k : ℝ))
    (hmargin : c_drop + ε₁ + ε₂ < 1) :
    ∀ᶠ k in atTop,
      ((1 - (c_drop + ε₁ + ε₂)) / 4) * α k * (X k : ℝ) / Real.log (X k : ℝ) ≤
        (((A k).filter (fun p => p.Prime ∧ p < X k)).card : ℝ) := by
  set δ : ℝ := 1 - (c_drop + ε₁ + ε₂)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hmain := hX_top.eventually (eventually_siftSum_oneWeight_sqrt_ge (by linarith : 0 < δ / 4))
  have hone := hscale_top.eventually (eventually_ge_atTop (4 / δ))
  have hbdry_one := eventually_harmanBoundarySum_oneWeight_le
    (by linarith : 0 < δ / 4) hX_top hCX hz₂ hz₆
  filter_upwards [hCX, hα_pos, hmain, hdrop, hTypeI, hTypeII, hbdry_one, hone] with
    k hCXk hαk hmaink hdropk hI hII hBk honek
  have hcomb := harman_sieve_combinatorial_lower (C k) (A k) (α k) hαk.le
  rw [hCXk] at hcomb
  have hmain_z4 : (1 - δ / 4) * (X k : ℝ) / Real.log (X k : ℝ) ≤
      siftSum oneWeight (X k) 1 (C k).z₄ := by
    rw [(C k).hz₄_eq, hCXk]
    exact hmaink
  have hdiff_model :
      (1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ) ≤
        siftSum oneWeight (X k) 1 (C k).z₄ - harmanDroppedModelSum (C k) := by
    have hsplit : (1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ) =
        (1 - δ / 4) * (X k : ℝ) / Real.log (X k : ℝ) - c_drop * (X k : ℝ) / Real.log (X k : ℝ) := by
      ring
    linarith
  have hmul_model :
      α k * ((1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ)) ≤
        α k * (siftSum oneWeight (X k) 1 (C k).z₄ - harmanDroppedModelSum (C k)) :=
    mul_le_mul_of_nonneg_left hdiff_model hαk.le
  have hI_lo : -(ε₁ * α k * (X k : ℝ) / Real.log (X k : ℝ)) ≤
      harmanTypeISum (C k) (fun n => indSet (A k) n - α k * oneWeight n) :=
    (abs_le.mp hI).1
  have hII_lo : -(ε₂ * α k * (X k : ℝ) / Real.log (X k : ℝ)) ≤
      harmanTypeIISum (C k) (fun n => indSet (A k) n - α k * oneWeight n) :=
    (abs_le.mp hII).1
  have hB_lo : -((δ / 4) * α k * (X k : ℝ) / Real.log (X k : ℝ)) ≤
      harmanBoundarySum (C k) (fun n => indSet (A k) n - α k * oneWeight n) := by
    have h1 := harmanBoundarySum_diff_ge_neg (C k) (A k) (α k)
    have h2 := mul_le_mul_of_nonneg_left hBk hαk.le
    have h3 : α k * ((δ / 4) * (X k : ℝ) / Real.log (X k : ℝ)) =
        (δ / 4) * α k * (X k : ℝ) / Real.log (X k : ℝ) := by ring
    linarith
  have hone_le : (1 : ℝ) ≤ (δ / 4) * (α k * (X k : ℝ) / Real.log (X k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left honek (by linarith : 0 ≤ δ / 4)
    have heq : (δ / 4) * (4 / δ) = 1 := by field_simp [hδ_pos.ne']
    linarith
  have hident :
      α k * ((1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ))
      - ε₁ * α k * (X k : ℝ) / Real.log (X k : ℝ)
      - ε₂ * α k * (X k : ℝ) / Real.log (X k : ℝ)
      - (δ / 4) * α k * (X k : ℝ) / Real.log (X k : ℝ)
      - (δ / 4) * (α k * (X k : ℝ) / Real.log (X k : ℝ)) =
      (δ / 4) * α k * (X k : ℝ) / Real.log (X k : ℝ) := by
    dsimp [δ]; ring
  linarith

end BoundaryElimination

section DecimalTheorem1_1Bridge

/-- Maynard's base-10 local coprimality density factor `κ_A` (equation (1.1)):
equals `5 / 6` when `Nat.Coprime a₀ 10` (`3` allowed digits coprime to `10`) and
`10 / 9` otherwise (`4` allowed digits coprime to `10`). -/
noncomputable def kappa10 (a₀ : ℕ) : ℝ :=
  5 * ((coprimeAllowedDigits10 a₀).card : ℝ) / 18

lemma kappa10_bounds {a₀ : ℕ} (ha₀ : a₀ < 10) :
    (5 : ℝ) / 6 ≤ kappa10 a₀ ∧ kappa10 a₀ ≤ 10 / 9 := by
  rcases card_coprimeAllowedDigits10_bounds ha₀ with ⟨hlo, hhi⟩
  have hlo' : (3 : ℝ) ≤ ((coprimeAllowedDigits10 a₀).card : ℝ) := by exact_mod_cast hlo
  have hhi' : ((coprimeAllowedDigits10 a₀).card : ℝ) ≤ 4 := by exact_mod_cast hhi
  unfold kappa10
  constructor <;> linarith

lemma kappa10_pos {a₀ : ℕ} (ha₀ : a₀ < 10) : 0 < kappa10 a₀ :=
  lt_of_lt_of_le (by norm_num) (kappa10_bounds ha₀).1

/-- Maynard's Section 6 comparison weight `w_n = 1_A(n) - κ_A * (9 / 10)^k * 1_B(n)`
for `A = digitSet10 a₀ k` and `X = 10^k`. -/
noncomputable def decimalHarmanWeight (a₀ k n : ℕ) : ℝ :=
  indSet (digitSet10 a₀ k) n - (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) * oneWeight n

/-- Boundary-free Harman Sieve Lower Bound specialized to `digitSet10 a₀ k` with local
factor `kappa10 a₀` (`decimalHarmanWeight a₀ k`). -/
theorem harman_sieve_lower_bound_digitSet10_kappa_no_bdry
    {a₀ : ℕ} (ha₀ : a₀ < 10) {c_drop ε₁ ε₂ : ℝ}
    (C : ℕ → HarmanCutoffs)
    (hCX : ∀ᶠ k in atTop, (C k).X = 10 ^ k)
    (hz₂ : ∀ᶠ k in atTop, (C k).z₂ ^ 5 ≤ (C k).X ^ 2)
    (hz₆ : ∀ᶠ k in atTop, ((C k).z₆ : ℝ) ≤ ((C k).X : ℝ) ^ ((2 : ℝ) / 3))
    (hdrop : ∀ᶠ k in atTop,
      harmanDroppedModelSum (C k) ≤ c_drop * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hTypeI : ∀ᶠ k in atTop,
      |harmanTypeISum (C k) (decimalHarmanWeight a₀ k)| ≤
        ε₁ * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hTypeII : ∀ᶠ k in atTop,
      |harmanTypeIISum (C k) (decimalHarmanWeight a₀ k)| ≤
        ε₂ * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hmargin : c_drop + ε₁ + ε₂ < 1) :
    ∀ᶠ k in atTop,
      ((1 - (c_drop + ε₁ + ε₂)) / 4) * kappa10 a₀ *
          ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) ≤
        (((digitSet10 a₀ k).filter (fun p => p.Prime ∧ p < 10 ^ k)).card : ℝ) := by
  have hκ_pos : 0 < kappa10 a₀ := kappa10_pos ha₀
  have hX_top : Tendsto (fun k : ℕ => 10 ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B =>
      ⟨B, fun k hk => le_trans hk (le_trans Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_left (by omega : 2 ≤ 10) k))⟩
  have hα_pos : ∀ᶠ k : ℕ in atTop, 0 < kappa10 a₀ * ((9 : ℝ) / 10) ^ k :=
    Eventually.of_forall fun k => mul_pos hκ_pos (by positivity)
  have hscale_top :
      Tendsto (fun k : ℕ =>
        (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
        atTop atTop := by
    have hmul := Tendsto.const_mul_atTop hκ_pos tendsto_digitSet10_main_scale
    refine hmul.congr fun k => by ring
  have hres := harman_sieve_lower_bound_no_bdry
    (X := fun k => 10 ^ k) (A := fun k => digitSet10 a₀ k)
    (α := fun k => kappa10 a₀ * ((9 : ℝ) / 10) ^ k) (C := C)
    hX_top hCX hz₂ hz₆ hα_pos hscale_top hdrop hTypeI hTypeII hmargin
  filter_upwards [hres] with k hk
  have heq :
      ((1 - (c_drop + ε₁ + ε₂)) / 4) *
          (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) =
        ((1 - (c_drop + ε₁ + ε₂)) / 4) * kappa10 a₀ *
          ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) := by
    push_cast
    rw [div_pow]
    have hmul : ((9 : ℝ) ^ k / (10 : ℝ) ^ k) * (10 : ℝ) ^ k = (9 : ℝ) ^ k :=
      div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))
    calc ((1 - (c_drop + ε₁ + ε₂)) / 4) *
            (kappa10 a₀ * ((9 : ℝ) ^ k / (10 : ℝ) ^ k)) * (10 : ℝ) ^ k / Real.log ((10 : ℝ) ^ k)
        = ((1 - (c_drop + ε₁ + ε₂)) / 4) * kappa10 a₀ *
            (((9 : ℝ) ^ k / (10 : ℝ) ^ k) * (10 : ℝ) ^ k) / Real.log ((10 : ℝ) ^ k) := by
          ring
      _ = ((1 - (c_drop + ε₁ + ε₂)) / 4) * kappa10 a₀ * (9 : ℝ) ^ k / Real.log ((10 : ℝ) ^ k) := by
          rw [hmul]
      _ = ((1 - (c_drop + ε₁ + ε₂)) / 4) * kappa10 a₀ *
            ((9 : ℝ) ^ k / Real.log ((10 : ℝ) ^ k)) := by ring
  linarith

/-- Scale bridge from a lower bound on primes in `digitSet10 a₀ k` along powers `10^k`
to the continuous Theorem 1.1 lower bound for all `X ≥ X₀` (valid uniformly for `a₀ = 0`
and `a₀ ≠ 0` because every element of `digitSet10 0 k` has nonzero leading digit). -/
theorem lower_bound_primes_missing_digit_of_digitSet10 {a₀ : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdigit : ∀ᶠ k : ℕ in atTop,
      c₀ * ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) ≤
        (((digitSet10 a₀ k).filter (fun p => p.Prime ∧ p < 10 ^ k)).card : ℝ)) :
    letI := Classical.propDecidable;
    ∃ (c₁ X₀ : ℝ), 0 < c₁ ∧ 10 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c₁ * (X ^ (Real.log 9 / Real.log 10)) / Real.log X ≤
          ((((Finset.Icc 2 ⌊X⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧
                (∀ j : ℕ, 10 ^ j ≤ p → (p / (10 ^ j)) % 10 ≠ a₀))).card : ℝ)) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hdigit
  let k₀ : ℕ := max K₀ 2
  refine ⟨c₀ / 9, (10 : ℝ) ^ k₀, by positivity, ?_, fun X hX => ?_⟩
  · have hk₀2 : 2 ≤ k₀ := le_max_right K₀ 2
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℕ) := (pow_one (10 : ℝ)).symm
      _ ≤ (10 : ℝ) ^ k₀ := pow_le_pow_right₀ (by norm_num) (by omega)
  · have hk₀2 : 2 ≤ k₀ := le_max_right K₀ 2
    have hX100 : (100 : ℝ) ≤ X := by
      have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ k₀ := by
        calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (10 : ℝ) ^ k₀ := pow_le_pow_right₀ (by norm_num) hk₀2
      linarith
    let N : ℕ := ⌊X⌋₊
    have hpow_k₀_N : 10 ^ k₀ ≤ N := by
      apply Nat.le_floor
      push_cast
      exact hX
    let k : ℕ := Nat.log 10 N
    have hk_ge_k₀ : k₀ ≤ k := Nat.le_log_of_pow_le (by norm_num) hpow_k₀_N
    have hk_ge_K₀ : K₀ ≤ k := le_trans (le_max_left K₀ 2) hk_ge_k₀
    have hk1 : 1 ≤ k := by omega
    have h10k_le_N : 10 ^ k ≤ N := by
      have hN_ne : N ≠ 0 := by
        have hpos : 0 < 10 ^ k₀ := Nat.pow_pos (by norm_num)
        omega
      exact Nat.pow_log_le_self 10 hN_ne
    have hN_lt_10k1 : N < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h10k_le_X : ((10 ^ k : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast h10k_le_N) (Nat.floor_le (by linarith))
    have hX_lt_10k1 : X < (10 : ℝ) ^ (k + 1) := by
      have h1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
      have h2 : (N : ℝ) + 1 ≤ ((10 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hN_lt_10k1
      push_cast at h2
      linarith
    have h10k_gt1 : (1 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by
      have h10 : 10 ≤ 10 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
      exact_mod_cast (by omega : 1 < 10 ^ k)
    have hlog10k_pos : 0 < Real.log ((10 ^ k : ℕ) : ℝ) := Real.log_pos h10k_gt1
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have hlog_le : Real.log ((10 ^ k : ℕ) : ℝ) ≤ Real.log X :=
      Real.log_le_log (by positivity) h10k_le_X
    have h9pow : X ^ (Real.log 9 / Real.log 10) ≤ 9 * (9 : ℝ) ^ k := by
      have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
      have hlog9_nn : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
      have h1 : X ^ (Real.log 9 / Real.log 10) ≤ ((10 : ℝ) ^ (k + 1)) ^ (Real.log 9 / Real.log 10) :=
        Real.rpow_le_rpow (by linarith) hX_lt_10k1.le (div_nonneg hlog9_nn hlog10_pos.le)
      have h2 : ((10 : ℝ) ^ (k + 1)) ^ (Real.log 9 / Real.log 10) = (9 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast (10 : ℝ) (k + 1), ← Real.rpow_mul (by positivity),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
          show Real.log 10 * (((k + 1 : ℕ) : ℝ) * (Real.log 9 / Real.log 10)) =
            ((k + 1 : ℕ) : ℝ) * Real.log 9 by field_simp [hlog10_pos.ne'],
          mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9), Real.rpow_natCast]
      have h3 : (9 : ℝ) ^ (k + 1) = 9 * (9 : ℝ) ^ k := by ring
      linarith
    let Sk : Finset ℕ := (digitSet10 a₀ k).filter (fun p => p.Prime ∧ p < 10 ^ k)
    have hk_card : c₀ * ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) ≤ (Sk.card : ℝ) :=
      hK₀ k hk_ge_K₀
    have hcalc : (c₀ / 9) * (X ^ (Real.log 9 / Real.log 10)) / Real.log X ≤ (Sk.card : ℝ) := by
      calc (c₀ / 9) * (X ^ (Real.log 9 / Real.log 10)) / Real.log X
          ≤ (c₀ / 9) * (9 * (9 : ℝ) ^ k) / Real.log X :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h9pow (by positivity)) hlogX_pos.le
        _ = c₀ * (9 : ℝ) ^ k / Real.log X := by ring
        _ ≤ c₀ * (9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog10k_pos hlog_le
        _ = c₀ * ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) := by ring
        _ ≤ (Sk.card : ℝ) := hk_card
    refine le_trans hcalc (Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_))
    dsimp [Sk] at hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hp_dig, hp_prime, hp_lt⟩
    exact (@Finset.mem_filter ℕ _ (fun a => Classical.propDecidable _) (Finset.Icc 2 N) p).mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, le_trans (le_of_lt hp_lt) h10k_le_N⟩,
       hp_prime, mem_digitSet10_imp_missingDigitPred hp_dig⟩

/-- Complete two-sided Theorem 1.1 assembly from a `digitSet10 a₀ k` prime lower bound
combined with `upper_bound_primes_missing_digit` (`DecimalUpperBound.lean`). -/
theorem theorem_1_1_of_digitSet10_lower {a₀ : ℕ} (ha₀ : a₀ < 10) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdigit : ∀ᶠ k : ℕ in atTop,
      c₀ * ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) ≤
        (((digitSet10 a₀ k).filter (fun p => p.Prime ∧ p < 10 ^ k)).card : ℝ)) :
    letI := Classical.propDecidable;
    ∃ (c₁ c₂ X₀ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 10 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        (let cnt : ℝ :=
           ((((Finset.Icc 2 ⌊X⌋₊).filter
               (fun p : ℕ =>
                 p.Prime ∧
                 (∀ j : ℕ, 10 ^ j ≤ p → (p / (10 ^ j)) % 10 ≠ a₀))).card : ℝ));
         c₁ * (X ^ (Real.log 9 / Real.log 10)) / Real.log X ≤ cnt ∧
         cnt ≤ c₂ * (X ^ (Real.log 9 / Real.log 10)) / Real.log X) := by
  obtain ⟨c₁, X₀, hc₁_pos, hX₀_ge, hlo⟩ := lower_bound_primes_missing_digit_of_digitSet10 hc₀ hdigit
  obtain ⟨c₂', hc₂'_pos, hhi⟩ := upper_bound_primes_missing_digit ha₀
  refine ⟨c₁, max c₁ c₂', X₀, hc₁_pos, le_max_left c₁ c₂', hX₀_ge, fun X hX => ?_⟩
  refine ⟨hlo X hX, ?_⟩
  have hX10 : 10 ≤ X := le_trans hX₀_ge hX
  have hhi_X := hhi X hX10
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hrpow_nn : 0 ≤ X ^ (Real.log 9 / Real.log 10) := by positivity
  refine le_trans hhi_X ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂') hrpow_nn) hlogX_pos.le

end DecimalTheorem1_1Bridge

end Maynard2019PrimesMissingDecimalDigit
