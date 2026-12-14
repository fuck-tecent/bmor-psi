import Mathlib
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanTypeI
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanTypeII2b

/-!
# Maynard (2019), Theorem 1.1: Primes with a Missing Decimal Digit

Assembles the complete proof of James Maynard's (2019, *Invent. Math.* 217, Theorem 1.1)
two-sided asymptotic bound for primes missing an arbitrary decimal digit `a₀ < 10`:

1. **Upper bound** (`DecimalUpperBound.lean`): Selberg sieve + base-10 Fourier mean bounds.
2. **Harman sieve reduction** (`DecimalHarmanSieve.lean`, `DecimalHarmanSieveLower.lean`):
   reduces the lower bound on `digitSet10 a₀ k` to bounding `harmanDroppedModelSum`,
   `harmanTypeISum`, and `harmanTypeIISum` for `decimalHarmanWeight a₀ k`.
3. **Dropped Buchstab mass** (`DecimalHarmanDropBound.lean`):
   `harmanDroppedModelSum ≤ (999 / 1000) * X / log X`.
4. **Type I & Type II error cancellation** (`DecimalHarmanTypeI.lean`, `DecimalHarmanTypeII2b.lean`):
   both `|harmanTypeISum|` and `|harmanTypeIISum|` are eventually
   `≤ (1 / 20000) * (9^k / k) ≤ (1 / 4000) * kappa10 a₀ * (9/10)^k * 10^k / log (10^k)`.
-/

open Filter
open Maynard2019PrimesMissingDecimalDigit

private lemma scale_comparison_maynard {a₀ k : ℕ} (ha₀ : a₀ < 10) (hk1 : 1 ≤ k) :
    ((1 : ℝ) / 20000) * ((9 : ℝ) ^ k / (k : ℝ)) ≤
      ((1 : ℝ) / 4000) * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) *
        ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hlog10_le : Real.log (10 : ℝ) ≤ 3 := by
    have he : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h10_lt : (10 : ℝ) < Real.exp 3 := by
      have hpow : ((27 : ℝ) / 10) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp3] at hpow
      linarith [show (10 : ℝ) < ((27 : ℝ) / 10) ^ 3 by norm_num]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h10_lt.le
  have hnum : ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) = (9 : ℝ) ^ k := by
    push_cast
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
  have hden : Real.log ((10 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (10 : ℝ) := by
    push_cast
    rw [Real.log_pow]
  have hrhs_eq :
      ((1 : ℝ) / 4000) * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) *
          ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) =
        ((1 : ℝ) / 4000 * kappa10 a₀ / Real.log (10 : ℝ)) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    rw [hden]
    calc ((1 : ℝ) / 4000) * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) *
            ((10 ^ k : ℕ) : ℝ) / ((k : ℝ) * Real.log (10 : ℝ))
        = ((1 : ℝ) / 4000) * kappa10 a₀ * (((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ)) /
            ((k : ℝ) * Real.log (10 : ℝ)) := by ring
      _ = ((1 : ℝ) / 4000) * kappa10 a₀ * (9 : ℝ) ^ k / ((k : ℝ) * Real.log (10 : ℝ)) := by
            rw [hnum]
      _ = ((1 : ℝ) / 4000 * kappa10 a₀ / Real.log (10 : ℝ)) * ((9 : ℝ) ^ k / (k : ℝ)) := by
            ring
  rw [hrhs_eq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hκ : (5 : ℝ) / 6 ≤ kappa10 a₀ := (kappa10_bounds ha₀).1
  rw [le_div_iff₀ hlog10_pos]
  nlinarith

theorem Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit : (letI := Classical.propDecidable;
∀ a₀ : ℕ, a₀ < 10 →
  ∃ (c₁ c₂ X₀ : ℝ),
    0 < c₁ ∧ c₁ ≤ c₂ ∧ 10 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      (let cnt : ℝ :=
         ((((Finset.Icc 2 ⌊X⌋₊).filter
             (fun p : ℕ =>
               p.Prime ∧
               (∀ j : ℕ, 10 ^ j ≤ p → (p / (10 ^ j)) % 10 ≠ a₀))).card : ℝ));
       c₁ * (X ^ (Real.log 9 / Real.log 10)) / Real.log X ≤ cnt ∧
       cnt ≤ c₂ * (X ^ (Real.log 9 / Real.log 10)) / Real.log X)) := by
  intro a₀ ha₀
  let C : ℕ → HarmanCutoffs := fun k =>
    if hX : 2 ^ 40 ≤ 10 ^ k then maynardDecimalCutoffs (10 ^ k) hX
    else maynardDecimalCutoffs (2 ^ 40) le_rfl
  have hpow_ge : ∀ k : ℕ, 13 ≤ k → 2 ^ 40 ≤ 10 ^ k := fun k hk =>
    le_trans (by norm_num : 2 ^ 40 ≤ 10 ^ 13) (Nat.pow_le_pow_right (by norm_num) hk)
  have hC_eq : ∀ {k : ℕ} (hX : 2 ^ 40 ≤ 10 ^ k), C k = maynardDecimalCutoffs (10 ^ k) hX := by
    intro k hX
    dsimp only [C]
    simp only [hX, ↓reduceDIte]
  have hCX : ∀ᶠ k in atTop, (C k).X = 10 ^ k := by
    refine eventually_atTop.mpr ⟨13, fun k hk => ?_⟩
    rw [hC_eq (hpow_ge k hk)]
    rfl
  obtain ⟨K_cut, hK_cut500, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds
  have hz₂ : ∀ᶠ k in atTop, (C k).z₂ ^ 5 ≤ (C k).X ^ 2 := by
    refine eventually_atTop.mpr ⟨max K_cut 13, fun k hk => ?_⟩
    have hX := hpow_ge k (le_trans (le_max_right _ _) hk)
    rw [hC_eq hX]
    exact (hK_cut k (le_trans (le_max_left _ _) hk) hX).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz₆ : ∀ᶠ k in atTop, ((C k).z₆ : ℝ) ≤ ((C k).X : ℝ) ^ ((2 : ℝ) / 3) := by
    refine eventually_atTop.mpr ⟨max K_cut 13, fun k hk => ?_⟩
    have hX := hpow_ge k (le_trans (le_max_right _ _) hk)
    rw [hC_eq hX]
    exact (hK_cut k (le_trans (le_max_left _ _) hk) hX).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdrop : ∀ᶠ k in atTop,
      harmanDroppedModelSum (C k) ≤
        ((999 : ℝ) / 1000) * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) := by
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp eventually_harmanDroppedModelSum_le
    refine eventually_atTop.mpr ⟨max X₀ 13, fun k hk => ?_⟩
    have h10k_ge : X₀ ≤ 10 ^ k := le_trans (le_trans (le_max_left _ _) hk)
      (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num : 2 ≤ 10) k))
    obtain ⟨hX, hbd⟩ := hX₀ (10 ^ k) h10k_ge
    rw [hC_eq hX]
    linarith [hbd, mul_div_assoc ((999 : ℝ) / 1000) ((10 ^ k : ℕ) : ℝ) (Real.log ((10 ^ k : ℕ) : ℝ))]
  have hTypeI : ∀ᶠ k in atTop,
      |harmanTypeISum (C k) (decimalHarmanWeight a₀ k)| ≤
        ((1 : ℝ) / 4000) * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) *
          ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) := by
    obtain ⟨K₁, hK₁500, hK₁⟩ := eventually_harmanTypeISum_le ha₀
    refine eventually_atTop.mpr ⟨max K₁ 13, fun k hk => ?_⟩
    have hX := hpow_ge k (le_trans (le_max_right _ _) hk)
    rw [hC_eq hX]
    exact le_trans (hK₁ k (le_trans (le_max_left _ _) hk) hX)
      (scale_comparison_maynard ha₀ (by omega))
  have hTypeII : ∀ᶠ k in atTop,
      |harmanTypeIISum (C k) (decimalHarmanWeight a₀ k)| ≤
        ((1 : ℝ) / 4000) * (kappa10 a₀ * ((9 : ℝ) / 10) ^ k) *
          ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) := by
    obtain ⟨K₂, hK₂500, hK₂⟩ := eventually_harmanTypeIISum_le ha₀ (ε := (1 : ℝ) / 20000) (by norm_num)
    refine eventually_atTop.mpr ⟨max K₂ 13, fun k hk => ?_⟩
    have hX := hpow_ge k (le_trans (le_max_right _ _) hk)
    rw [hC_eq hX]
    exact le_trans (hK₂ k (le_trans (le_max_left _ _) hk) hX)
      (scale_comparison_maynard ha₀ (by omega))
  have hdigit := harman_sieve_lower_bound_digitSet10_kappa_no_bdry ha₀
    (c_drop := (999 : ℝ) / 1000) (ε₁ := (1 : ℝ) / 4000) (ε₂ := (1 : ℝ) / 4000)
    C hCX hz₂ hz₆ hdrop hTypeI hTypeII (by norm_num)
  have hc₀_pos : 0 < ((1 - ((999 : ℝ) / 1000 + (1 : ℝ) / 4000 + (1 : ℝ) / 4000)) / 4) * kappa10 a₀ :=
    mul_pos (by norm_num) (kappa10_pos ha₀)
  exact theorem_1_1_of_digitSet10_lower ha₀ hc₀_pos hdigit
