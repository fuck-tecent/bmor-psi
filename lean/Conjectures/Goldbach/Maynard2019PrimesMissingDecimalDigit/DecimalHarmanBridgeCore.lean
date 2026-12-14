import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIEngine
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound1

/-!
# Shared Bridge Toolkit for Harman Type I and Type II Closure

Provides uniform cutoff inequalities at `maynardDecimalCutoffs (10 ^ k)`, prime reciprocal sums on
short geometric strips (from `sum_primeIco_inv_le` and `eventually_pi_bounds`), squarefree smooth
reciprocal product bounds, cutoff-decoupling splits for `siftSum`, `n = 1` / small-integer bounds,
geometric bucket partitions, and the fiber-indexed Brun diagonal wrapper `diag_indexed_brun_le`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset Filter

section CutoffsAndRough

/-- `2 ^ 40 ≤ 10 ^ k` for `k ≥ 13`. -/
lemma pow10_ge_2pow40 {k : ℕ} (hk : 13 ≤ k) : 2 ^ 40 ≤ 10 ^ k := by
  calc 2 ^ 40 ≤ 10 ^ 13 := by norm_num
    _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- A prime `p ≥ z` is `z`-rough. -/
lemma prime_isRough_of_ge {z p : ℕ} (hp : p.Prime) (hzp : z ≤ p) : isRough z p := by
  intro q hq hdvd
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  omega

/-- Product of `z`-rough integers is `z`-rough (re-exported cleanly). -/
lemma isRough_mul_of {z a b : ℕ} (ha : isRough z a) (hb : isRough z b) : isRough z (a * b) :=
  isRough_mul ha hb

/-- Any `z`-rough integer `n` with `1 ≤ n < 10^k` and `z ≥ (10^k)^(1/20)` has at most `20`
prime factors counted with multiplicity. -/
lemma primeFactorsList_length_le_20 {k z n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ)) (hr : isRough z n) :
    n.primeFactorsList.length ≤ 20 := by
  by_contra hgt
  push_neg at hgt
  have h21 : 21 ≤ n.primeFactorsList.length := hgt
  have hprod_eq : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  have hge_pow : z ^ n.primeFactorsList.length ≤ n := by
    conv_rhs => rw [← hprod_eq]
    have hge : ∀ p ∈ n.primeFactorsList, z ≤ p := fun p hp =>
      hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    have haux : ∀ l : List ℕ, (∀ p ∈ l, z ≤ p) → z ^ l.length ≤ l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hmem a (by simp)) (ih fun p hp => hmem p (by simp [hp]))
    exact haux n.primeFactorsList hge
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
    have hX1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
    exact (Real.one_le_rpow hX1 (by norm_num)).trans hz
  have hpow20 : ((10 ^ k : ℕ) : ℝ) ≤ (z : ℝ) ^ (20 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hz 20
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have hexp : ((1 : ℝ) / 20) * ((20 : ℕ) : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h1
  have hpow21 : (z : ℝ) ^ (20 : ℕ) ≤ (z : ℝ) ^ n.primeFactorsList.length :=
    pow_le_pow_right₀ hz1 (by omega)
  have hgeR : (z : ℝ) ^ n.primeFactorsList.length ≤ (n : ℝ) := by exact_mod_cast hge_pow
  have hltR : (n : ℝ) < ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_lt
  linarith

/-- Consequently, `n.primeFactors.card ≤ 20` for `(10^k)^(1/20)`-rough `1 ≤ n < 10^k`. -/
lemma primeFactors_card_le_20 {k z n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ)) (hr : isRough z n) :
    n.primeFactors.card ≤ 20 := by
  have hsub : n.primeFactors = n.primeFactorsList.toFinset := rfl
  rw [hsub]
  exact (List.toFinset_card_le _).trans (primeFactorsList_length_le_20 hn1 hn_lt hz hr)

/-- Standard cutoff inequalities for `C = maynardDecimalCutoffs (10^k) hX` at large `k`. -/
theorem maynardDecimalCutoffs_eventually_bounds :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (hX : 2 ^ 40 ≤ 10 ^ k),
      let X : ℝ := ((10 ^ k : ℕ) : ℝ)
      let C : HarmanCutoffs := maynardDecimalCutoffs (10 ^ k) hX
      let z₀ : ℕ := ⌊X ^ ((1 : ℝ) / 2000)⌋₊
      X ^ ((1 : ℝ) / 2500) ≤ (z₀ : ℝ) ∧
      11 ≤ z₀ ∧
      z₀ < C.z₁ ∧
      X ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ) ∧
      X ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ) ∧
      (C.z₁ : ℝ) ≤ X ^ ((648 : ℝ) / 10000) ∧
      X ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ) ∧
      (C.z₂ : ℝ) ≤ X ^ ((3601 : ℝ) / 10000) ∧
      X ^ ((42485 : ℝ) / 100000) ≤ (C.z₃ : ℝ) ∧
      (C.z₃ : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) ∧
      X ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ) ∧
      (C.z₅ : ℝ) ≤ X ^ ((5751 : ℝ) / 10000) ∧
      X ^ ((63985 : ℝ) / 100000) ≤ (C.z₆ : ℝ) ∧
      (C.z₆ : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) ∧
      C.z₂ * C.z₁ ≤ C.z₃ ∧
      C.z₅ * C.z₁ ≤ C.z₆ ∧
      C.z₂ ^ 5 ≤ C.X ^ 2 ∧
      (C.z₆ : ℝ) ≤ (C.X : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨K₁, hK₁⟩ := eventually_poly_le_pow10_rpow (20 : ℝ) 0 (show (0 : ℝ) < 1 / 2000 - 1 / 2500 by norm_num)
  obtain ⟨K₂, hK₂⟩ := eventually_poly_le_pow10_rpow (20 : ℝ) 0 (show (0 : ℝ) < 1 / 100000 by norm_num)
  refine ⟨max (max K₁ K₂) 500000, le_max_right _ _, fun k hk hX => ?_⟩
  intro X C z₀
  have hk₁ : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk₂ : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) hk
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hgap1 : (20 : ℝ) ≤ X ^ ((1 : ℝ) / 2000 - 1 / 2500) := by
    have h := hK₁ k hk₁; rwa [pow_zero, mul_one] at h
  have hgap2 : (20 : ℝ) ≤ X ^ ((1 : ℝ) / 100000) := by
    have h := hK₂ k hk₂; rwa [pow_zero, mul_one] at h
  have hfloor_gap : ∀ {α β : ℝ}, 0 ≤ α → α + 1 / 100000 ≤ β →
      X ^ α ≤ (⌊X ^ β⌋₊ : ℝ) := fun {α β} hα hle => by
    have h1 : 20 * X ^ α ≤ X ^ β := by
      have hmul := mul_le_mul_of_nonneg_right hgap2 (Real.rpow_nonneg hXpos.le α)
      rw [← Real.rpow_add hXpos] at hmul
      exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hXα1 : 1 ≤ X ^ α := Real.one_le_rpow hX1 hα
    have hfl := Nat.lt_floor_add_one (X ^ β)
    linarith
  have hz₀_lo : X ^ ((1 : ℝ) / 2500) ≤ (z₀ : ℝ) := by
    have h1 : 20 * X ^ ((1 : ℝ) / 2500) ≤ X ^ ((1 : ℝ) / 2000) := by
      have hmul := mul_le_mul_of_nonneg_right hgap1 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2500))
      rwa [← Real.rpow_add hXpos, sub_add_cancel] at hmul
    have hX1' : 1 ≤ X ^ ((1 : ℝ) / 2500) := Real.one_le_rpow hX1 (by norm_num)
    have hfl := Nat.lt_floor_add_one (X ^ ((1 : ℝ) / 2000))
    dsimp [z₀]; linarith
  have hz₀_11 : 11 ≤ z₀ := by
    have h1 : (20 : ℝ) ≤ X ^ ((1 : ℝ) / 2500) :=
      hgap2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    exact_mod_cast (by linarith : (11 : ℝ) ≤ (z₀ : ℝ))
  have hz1_eq : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
    dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
  have hz2_eq : C.z₂ = ⌊X ^ ((3601 : ℝ) / 10000)⌋₊ := rfl
  have hz3_eq : C.z₃ = ⌊X ^ ((4249 : ℝ) / 10000)⌋₊ := rfl
  have hz5_eq : C.z₅ = ⌊X ^ ((5751 : ℝ) / 10000)⌋₊ := by
    dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
  have hz6_eq : C.z₆ = ⌊X ^ ((6399 : ℝ) / 10000)⌋₊ := by
    dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
  have hz1_lo : X ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ) := by
    rw [hz1_eq]; exact hfloor_gap (by norm_num) (by norm_num)
  have hz1_hi : (C.z₁ : ℝ) ≤ X ^ ((648 : ℝ) / 10000) := by
    rw [hz1_eq]; exact Nat.floor_le (by positivity)
  have hz₀_lt_z1 : z₀ < C.z₁ := by
    have h1 : (z₀ : ℝ) ≤ X ^ ((1 : ℝ) / 2000) := Nat.floor_le (by positivity)
    have h2 : 20 * X ^ ((1 : ℝ) / 2000) ≤ X ^ ((647 : ℝ) / 10000) := by
      have hmul := mul_le_mul_of_nonneg_right hgap2 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2000))
      rw [← Real.rpow_add hXpos] at hmul
      exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hX1' : 1 ≤ X ^ ((1 : ℝ) / 2000) := Real.one_le_rpow hX1 (by norm_num)
    exact_mod_cast (by linarith : (z₀ : ℝ) < (C.z₁ : ℝ))
  have hz1_20 : X ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hz1_lo
  have hz2_lo : X ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ) := by
    rw [hz2_eq]; exact hfloor_gap (by norm_num) (by norm_num)
  have hz2_hi : (C.z₂ : ℝ) ≤ X ^ ((3601 : ℝ) / 10000) := by
    rw [hz2_eq]; exact Nat.floor_le (by positivity)
  have hz3_lo : X ^ ((42485 : ℝ) / 100000) ≤ (C.z₃ : ℝ) := by
    rw [hz3_eq]; exact hfloor_gap (by norm_num) (by norm_num)
  have hz3_hi0 : (C.z₃ : ℝ) ≤ X ^ ((4249 : ℝ) / 10000) := by
    rw [hz3_eq]; exact Nat.floor_le (by positivity)
  have hz3_hi : (C.z₃ : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) :=
    hz3_hi0.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hz5_lo : X ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ) := by
    rw [hz5_eq]; exact hfloor_gap (by norm_num) (by norm_num)
  have hz5_hi : (C.z₅ : ℝ) ≤ X ^ ((5751 : ℝ) / 10000) := by
    rw [hz5_eq]; exact Nat.floor_le (by positivity)
  have hz6_lo : X ^ ((63985 : ℝ) / 100000) ≤ (C.z₆ : ℝ) := by
    rw [hz6_eq]; exact hfloor_gap (by norm_num) (by norm_num)
  have hz6_hi0 : (C.z₆ : ℝ) ≤ X ^ ((6399 : ℝ) / 10000) := by
    rw [hz6_eq]; exact Nat.floor_le (by positivity)
  have hz6_hi : (C.z₆ : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) :=
    hz6_hi0.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hz21 : C.z₂ * C.z₁ ≤ C.z₃ := by
    rw [hz3_eq]
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc (C.z₂ : ℝ) * (C.z₁ : ℝ) ≤ X ^ ((3601 : ℝ) / 10000) * X ^ ((648 : ℝ) / 10000) :=
          mul_le_mul hz2_hi hz1_hi (by positivity) (by positivity)
      _ = X ^ ((4249 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
  have hz51 : C.z₅ * C.z₁ ≤ C.z₆ := by
    rw [hz6_eq]
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc (C.z₅ : ℝ) * (C.z₁ : ℝ) ≤ X ^ ((5751 : ℝ) / 10000) * X ^ ((648 : ℝ) / 10000) :=
          mul_le_mul hz5_hi hz1_hi (by positivity) (by positivity)
      _ = X ^ ((6399 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
  have hz2_5 : C.z₂ ^ 5 ≤ C.X ^ 2 := by
    have hR : ((C.z₂ ^ 5 : ℕ) : ℝ) ≤ ((C.X ^ 2 : ℕ) : ℝ) := by
      have hCX : (C.X : ℝ) = X := rfl
      rw [Nat.cast_pow, Nat.cast_pow, hCX]
      calc (C.z₂ : ℝ) ^ (5 : ℕ) ≤ (X ^ ((3601 : ℝ) / 10000)) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hz2_hi 5
        _ = X ^ (((3601 : ℝ) / 10000) * ((5 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        _ ≤ X ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X ^ (2 : ℕ) := Real.rpow_natCast X 2
    exact_mod_cast hR
  have hz6_23 : (C.z₆ : ℝ) ≤ (C.X : ℝ) ^ ((2 : ℝ) / 3) :=
    hz6_hi0.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  exact ⟨hz₀_lo, hz₀_11, hz₀_lt_z1, hz1_20, hz1_lo, hz1_hi, hz2_lo, hz2_hi,
    hz3_lo, hz3_hi, hz5_lo, hz5_hi, hz6_lo, hz6_hi, hz21, hz51, hz2_5, hz6_23⟩

end CutoffsAndRough

section PrimeReciprocalSums

/-- Eventual PNT-based prime reciprocal sum bounds for intervals `[A, B)` inside `[X^{1/2000}, X]`. -/
theorem eventually_primeIco_inv_bounds :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      let X : ℝ := ((10 ^ k : ℕ) : ℝ)
      let z₀ : ℕ := ⌊X ^ ((1 : ℝ) / 2000)⌋₊
      let z₁ : ℕ := ⌊X ^ ((648 : ℝ) / 10000)⌋₊
      (∀ (A B : ℕ) (c : ℝ), 0 ≤ c → X ^ ((1 : ℝ) / 2500) ≤ (A : ℝ) → A ≤ B → B ≤ 10 ^ k →
        (B : ℝ) ≤ (A : ℝ) * X ^ c →
        ∑ p ∈ primeIco A B, (1 : ℝ) / (p : ℝ) ≤ 6000 * c + 6000 / (k : ℝ)) ∧
      (∑ p ∈ primeIco z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4) ∧
      (∑ p ∈ primeIco z₀ z₁, (1 : ℝ) / (p : ℝ) ≤ 6) := by
  have hpi_ev := eventually_pi_bounds (ε := (1 : ℝ) / 10) (by norm_num)
  rw [Filter.eventually_atTop] at hpi_ev
  obtain ⟨Y₀, hY₀⟩ := hpi_ev
  obtain ⟨K_Y, hK_Y⟩ := eventually_poly_le_pow10_rpow (max Y₀ 1000) 0 (show (0 : ℝ) < 1 / 2500 by norm_num)
  obtain ⟨K_cut, _, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds
  refine ⟨max (max K_Y K_cut) 500000, le_max_right _ _, fun k hk => ?_⟩
  intro X z₀ z₁
  have hk_Y : K_Y ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) hk
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk500R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
  have hKY : max Y₀ 1000 ≤ X ^ ((1 : ℝ) / 2500) := by
    have h := hK_Y k hk_Y; rwa [pow_zero, mul_one] at h
  have hlogX : Real.log X = (k : ℝ) * Real.log 10 := by
    dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog10_ge2 : (2 : ℝ) ≤ Real.log 10 := two_le_log_ten
  have hlogX_pos : 0 < Real.log X := by rw [hlogX]; positivity
  have hpi_nat : ∀ n : ℕ, X ^ ((1 : ℝ) / 2500) ≤ (n : ℝ) →
      (Nat.primeCounting n : ℝ) ≤ (11 / 10 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := fun n hn => by
    have hnY : Y₀ ≤ (n : ℝ) := le_trans (le_max_left Y₀ 1000) (hKY.trans hn)
    have h := (hY₀ (n : ℝ) hnY).2
    have hpi_eq : piReal (n : ℝ) = (Nat.primeCounting n : ℝ) := by
      unfold piReal; rw [Nat.floor_natCast]
    rw [hpi_eq] at h
    linarith
  have hratio_A : ∀ A : ℕ, (1000 : ℝ) ≤ (A : ℝ) →
      Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) ≤ 101 / 100 := fun A hA => by
    have hApos : (0 : ℝ) < (A : ℝ) := by linarith
    have hlogA_ge : (1 : ℝ) ≤ Real.log (A : ℝ) := by
      have h1 : Real.exp 1 ≤ (A : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hdiff : Real.log ((A : ℝ) + 1) - Real.log (A : ℝ) ≤ 1 / (A : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((A : ℝ) + 1) / (A : ℝ) by positivity)
      rw [Real.log_div (by positivity) hApos.ne'] at h1
      have h2 : ((A : ℝ) + 1) / (A : ℝ) - 1 = 1 / (A : ℝ) := by field_simp [hApos.ne']; ring
      linarith
    have h1A : 1 / (A : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hApos (by norm_num)]; linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hgeneral : ∀ (A B : ℕ) (c : ℝ), 0 ≤ c → X ^ ((1 : ℝ) / 2500) ≤ (A : ℝ) → A ≤ B → B ≤ 10 ^ k →
      (B : ℝ) ≤ (A : ℝ) * X ^ c →
      ∑ p ∈ primeIco A B, (1 : ℝ) / (p : ℝ) ≤ 6000 * c + 6000 / (k : ℝ) := by
    intro A B c hc hA hAB hBX hBA
    by_cases hEq : A = B
    · subst hEq; simp [primeIco]; positivity
    have hAltB : A < B := lt_of_le_of_ne hAB hEq
    have hA1000 : (1000 : ℝ) ≤ (A : ℝ) := le_trans (le_max_right Y₀ 1000) (hKY.trans hA)
    have hA3 : 3 ≤ A := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (A : ℝ))
    have h1 := sum_primeIco_inv_le hA3 hAltB (by norm_num : (0 : ℝ) ≤ 11 / 10)
      (fun n hn _ => hpi_nat n (hA.trans (by exact_mod_cast hn)))
    have hlogA_lo : (1 / 2500 : ℝ) * Real.log X ≤ Real.log (A : ℝ) := by
      have h := Real.log_le_log (by positivity) hA
      rwa [Real.log_rpow hXpos] at h
    have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
    have hB1_le_B : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
    have hB1_ge_A : (A : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ B - 1 by omega)
    have hlogB1_ge : (1 / 2500 : ℝ) * Real.log X ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
      hlogA_lo.trans (Real.log_le_log (by positivity) hB1_ge_A)
    have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) := by linarith
    have hlogB1_le : Real.log ((B - 1 : ℕ) : ℝ) ≤ Real.log (A : ℝ) + c * Real.log X := by
      have h2 := Real.log_le_log (by exact_mod_cast (show 0 < B - 1 by omega)) (hB1_le_B.trans hBA)
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hXpos] at h2
    have hloglog : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) ≤ 2500 * c := by
      have hq := Real.log_le_sub_one_of_pos (div_pos hlogB1_pos hlogA_pos)
      rw [Real.log_div hlogB1_pos.ne' hlogA_pos.ne'] at hq
      have hsub : Real.log ((B - 1 : ℕ) : ℝ) / Real.log (A : ℝ) - 1 =
          (Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp [hlogA_pos.ne']
      rw [hsub] at hq
      have hnum_le : Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤ c * Real.log X := by linarith
      have hdiv_le : (Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤
          (c * Real.log X) / ((1 / 2500 : ℝ) * Real.log X) := by
        calc (Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ)
            ≤ (c * Real.log X) / Real.log (A : ℝ) := div_le_div_of_nonneg_right hnum_le hlogA_pos.le
          _ ≤ (c * Real.log X) / ((1 / 2500 : ℝ) * Real.log X) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_lo
      have hsimp : (c * Real.log X) / ((1 / 2500 : ℝ) * Real.log X) = 2500 * c := by
        field_simp [hlogX_pos.ne']
      linarith
    have hinv_logB1 : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 2500 / (k : ℝ) := by
      have hlo : (k : ℝ) / 2500 ≤ Real.log ((B - 1 : ℕ) : ℝ) := by
        have : (k : ℝ) ≤ Real.log X := by rw [hlogX]; nlinarith
        linarith
      calc 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) / 2500) :=
            one_div_le_one_div_of_le (by positivity) hlo
        _ = 2500 / (k : ℝ) := by field_simp [hkpos.ne']
    have hrat := hratio_A A hA1000
    have hll_nn : 0 ≤ Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) := by
      have := Real.log_le_log hlogA_pos (Real.log_le_log (by positivity) hB1_ge_A)
      linarith
    have hmul_ll : (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
        (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) ≤ (101 / 100) * (2500 * c) :=
      mul_le_mul hrat hloglog hll_nn (by norm_num)
    have hsum_in : 1 / Real.log ((B - 1 : ℕ) : ℝ) +
        (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
          (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) ≤
        2500 / (k : ℝ) + (101 / 100) * (2500 * c) := by linarith
    have hmul11 := mul_le_mul_of_nonneg_left hsum_in (by norm_num : (0 : ℝ) ≤ 11 / 10)
    have hkinv_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have hbd2 : (11 / 10 : ℝ) * (2500 / (k : ℝ) + (101 / 100) * (2500 * c)) ≤ 6000 * c + 6000 / (k : ℝ) := by
      have hrew1 : (2500 : ℝ) / (k : ℝ) = 2500 * (1 / (k : ℝ)) := by ring
      have hrew2 : (6000 : ℝ) / (k : ℝ) = 6000 * (1 / (k : ℝ)) := by ring
      linarith
    linarith
  have hcut := hK_cut k hk_cut (pow10_ge_2pow40 (by omega))
  have hz₀_lo : X ^ ((1 : ℝ) / 2500) ≤ (z₀ : ℝ) := hcut.1
  have hz1_eq_C : (maynardDecimalCutoffs (10 ^ k) (pow10_ge_2pow40 (by omega))).z₁ = z₁ := by
    dsimp [maynardDecimalCutoffs, maynardParamCutoffs, z₁, X]; congr 2; norm_num
  have hz1_lo : X ^ ((647 : ℝ) / 10000) ≤ (z₁ : ℝ) := by
    rw [← hz1_eq_C]; exact hcut.2.2.2.2.1
  have hz1_hi : (z₁ : ℝ) ≤ X ^ ((648 : ℝ) / 10000) := Nat.floor_le (by positivity)
  have hlog_inv_interval : ∀ {A B : ℕ} {α β : ℝ},
      0 < α → α < β → X ^ ((1 : ℝ) / 2500) ≤ (A : ℝ) →
      X ^ α ≤ (A : ℝ) → (B : ℝ) ≤ X ^ β → A < B →
      ∑ p ∈ primeIco A B, (1 : ℝ) / (p : ℝ) ≤
        (11 / 10 : ℝ) * (2500 / (k : ℝ) + (101 / 100 : ℝ) * Real.log (β / α)) := by
    intro A B α β hα hαβ hA2500 hAα hBβ hAltB
    have hA1000 : (1000 : ℝ) ≤ (A : ℝ) := le_trans (le_max_right Y₀ 1000) (hKY.trans hA2500)
    have hA3 : 3 ≤ A := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (A : ℝ))
    have h1 := sum_primeIco_inv_le hA3 hAltB (by norm_num : (0 : ℝ) ≤ 11 / 10)
      (fun n hn _ => hpi_nat n (hA2500.trans (by exact_mod_cast hn)))
    have hlogA_lo : α * Real.log X ≤ Real.log (A : ℝ) := by
      have h := Real.log_le_log (by positivity) hAα; rwa [Real.log_rpow hXpos] at h
    have hlogB1_le : Real.log ((B - 1 : ℕ) : ℝ) ≤ β * Real.log X := by
      have hB1 : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
      have h := Real.log_le_log (by exact_mod_cast (show 0 < B - 1 by omega)) (hB1.trans hBβ)
      rwa [Real.log_rpow hXpos] at h
    have hlogB1_lo : (k : ℝ) / 2500 ≤ Real.log ((B - 1 : ℕ) : ℝ) := by
      have hA_le_B1 : (A : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ B - 1 by omega)
      have h := Real.log_le_log (by positivity) (hA2500.trans hA_le_B1)
      rw [Real.log_rpow hXpos, hlogX] at h
      nlinarith
    have hinv_B1 : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 2500 / (k : ℝ) := by
      calc 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) / 2500) :=
            one_div_le_one_div_of_le (by positivity) hlogB1_lo
        _ = 2500 / (k : ℝ) := by field_simp [hkpos.ne']
    have hll_le : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) ≤ Real.log (β / α) := by
      have hlogA_pos : 0 < Real.log (A : ℝ) := lt_of_lt_of_le (by positivity) hlogA_lo
      have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlogB1_lo
      have h1' : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) ≤ Real.log (β * Real.log X) :=
        Real.log_le_log hlogB1_pos hlogB1_le
      have h2' : Real.log (α * Real.log X) ≤ Real.log (Real.log (A : ℝ)) :=
        Real.log_le_log (by positivity) hlogA_lo
      have h3' : Real.log (β * Real.log X) - Real.log (α * Real.log X) = Real.log (β / α) := by
        rw [Real.log_mul (by linarith) hlogX_pos.ne', Real.log_mul hα.ne' hlogX_pos.ne',
          Real.log_div (by linarith) hα.ne']
        ring
      linarith
    have hll_nn : 0 ≤ Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) := by
      have hA_le_B1 : (A : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ B - 1 by omega)
      have hlogA_pos : 0 < Real.log (A : ℝ) := lt_of_lt_of_le (by positivity) hlogA_lo
      linarith [Real.log_le_log hlogA_pos (Real.log_le_log (by positivity) hA_le_B1)]
    have hrat := hratio_A A hA1000
    have hmul_ll := mul_le_mul hrat hll_le hll_nn (by norm_num)
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hsum_z1_X : ∑ p ∈ primeIco z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4 := by
    have hz1_lt : z₁ < 10 ^ k := by
      have hX_gt1 : 1 < X := by
        dsimp [X]; exact_mod_cast (show 1 < 10 ^ k by
          calc 1 < 10 ^ 1 := by norm_num
            _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
      have h1 : X ^ ((648 : ℝ) / 10000) < X := by
        have hlt := Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (show ((648 : ℝ) / 10000) < 1 by norm_num)
        rwa [Real.rpow_one] at hlt
      have h2 : (z₁ : ℝ) < ((10 ^ k : ℕ) : ℝ) := hz1_hi.trans_lt h1
      exact_mod_cast h2
    have h1 := hlog_inv_interval (A := z₁) (B := 10 ^ k) (α := 647 / 10000) (β := 1)
      (by norm_num) (by norm_num) ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hz1_lo)
      hz1_lo (by rw [Real.rpow_one]) hz1_lt
    have hlog_bd : Real.log ((1 : ℝ) / (647 / 10000)) ≤ 3 := by
      have hexp3 : (1 : ℝ) / (647 / 10000) ≤ Real.exp 3 := by
        have he2 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : ((27 : ℝ) / 10) ^ (3 : ℕ) ≤ Real.exp 3 := by
          have := pow_le_pow_left₀ (by norm_num) he2 3
          rw [← Real.exp_nat_mul] at this
          exact this.trans_eq (by congr 1; norm_num)
        linarith [show (1 : ℝ) / (647 / 10000) ≤ ((27 : ℝ) / 10) ^ (3 : ℕ) by norm_num]
      have h2 := Real.log_le_log (by norm_num) hexp3
      rwa [Real.log_exp] at h2
    have h2500k : (2500 : ℝ) / (k : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hkpos (by norm_num)]; linarith
    refine h1.trans ?_
    nlinarith
  have hsum_z0_z1 : ∑ p ∈ primeIco z₀ z₁, (1 : ℝ) / (p : ℝ) ≤ 6 := by
    have hz0_lt_z1 : z₀ < z₁ := by
      rw [← hz1_eq_C]; exact hcut.2.2.1
    have h1 := hlog_inv_interval (A := z₀) (B := z₁) (α := 1 / 2500) (β := 648 / 10000)
      (by norm_num) (by norm_num) hz₀_lo hz₀_lo hz1_hi hz0_lt_z1
    have hlog_bd : Real.log (((648 : ℝ) / 10000) / (1 / 2500)) ≤ 52 / 10 := by
      have hexp52 : ((648 : ℝ) / 10000) / (1 / 2500) ≤ Real.exp (52 / 10) := by
        have he2 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5 : ((27 : ℝ) / 10) ^ (5 : ℕ) ≤ Real.exp 5 := by
          have := pow_le_pow_left₀ (by norm_num) he2 5
          rw [← Real.exp_nat_mul] at this
          exact this.trans_eq (by congr 1; norm_num)
        have h02 : (12 : ℝ) / 10 ≤ Real.exp (2 / 10) := by
          linarith [Real.add_one_le_exp ((2 : ℝ) / 10)]
        have h52 : ((27 : ℝ) / 10) ^ (5 : ℕ) * ((12 : ℝ) / 10) ≤ Real.exp (52 / 10) := by
          have hmul := mul_le_mul h5 h02 (by norm_num) (Real.exp_pos 5).le
          rw [← Real.exp_add] at hmul
          exact hmul.trans_eq (by congr 1; norm_num)
        have hnum : ((648 : ℝ) / 10000) / (1 / 2500) ≤ ((27 : ℝ) / 10) ^ (5 : ℕ) * ((12 : ℝ) / 10) := by norm_num
        linarith
      have h2 := Real.log_le_log (by norm_num) hexp52
      rwa [Real.log_exp] at h2
    have h2500k : (2500 : ℝ) / (k : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hkpos (by norm_num)]; linarith
    refine h1.trans ?_
    nlinarith
  exact ⟨hgeneral, hsum_z1_X, hsum_z0_z1⟩

/-- Reciprocal sum over all squarefree products of primes from a finite set `P` is bounded by
`exp (∑ p ∈ P, 1 / p)`. -/
lemma sum_powerset_prod_inv_le_exp (P : Finset ℕ) :
    ∑ S ∈ P.powerset, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
  have h1 : ∑ S ∈ P.powerset, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  rw [h1, Real.exp_sum]
  clear h1
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    exact mul_le_mul (by linarith [Real.add_one_le_exp ((1 : ℝ) / (p : ℝ))]) ih
      (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le

/-- Numeric helper: `exp 6 ≤ 450`. -/
lemma exp_six_le_450 : Real.exp 6 ≤ 450 := by
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  calc (Real.exp 1) ^ (6 : ℕ) ≤ ((272 : ℝ) / 100) ^ (6 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 6
    _ ≤ 450 := by norm_num

end PrimeReciprocalSums

section CutoffDecouplingAndBrun

/-- Split `siftSum f X d s` at a larger cutoff `L ≥ s` into `n = 1`, the `L`-rough piece
`(siftSet X d L).erase 1`, and the difference `(siftSet X d s \ siftSet X d L).erase 1`. -/
lemma siftSum_split_cutoff (f : ℕ → ℝ) {X d s L : ℕ} (hd : 1 ≤ d) (hsL : s ≤ L) :
    siftSum f X d s =
      (if d < X then f d else 0) +
      (∑ n ∈ (siftSet X d L).erase 1, f (d * n)) +
      (∑ n ∈ (siftSet X d s \ siftSet X d L).erase 1, f (d * n)) := by
  unfold siftSum
  have hsub : siftSet X d L ⊆ siftSet X d s := fun n hn => by
    rcases mem_siftSet.mp hn with ⟨hn1, hdn, hlt, hr⟩
    exact mem_siftSet.mpr ⟨hn1, hdn, hlt, isRough_of_le hsL hr⟩
  have hpart : siftSet X d s = siftSet X d L ∪ (siftSet X d s \ siftSet X d L) :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint (siftSet X d L) (siftSet X d s \ siftSet X d L) :=
    Finset.disjoint_sdiff
  have h1_not_sdiff : (1 : ℕ) ∉ siftSet X d s \ siftSet X d L := by
    intro hmem
    rcases Finset.mem_sdiff.mp hmem with ⟨hs, hnotL⟩
    rcases mem_siftSet.mp hs with ⟨_, hdn, hlt, _⟩
    exact hnotL (mem_siftSet.mpr ⟨le_rfl, hdn, hlt, isRough_one L⟩)
  have herase_sdiff : (siftSet X d s \ siftSet X d L).erase 1 = siftSet X d s \ siftSet X d L :=
    Finset.erase_eq_of_notMem h1_not_sdiff
  conv_lhs => rw [hpart, Finset.sum_union hdisj, ← herase_sdiff]
  by_cases hlt : d < X
  · have h1mem : (1 : ℕ) ∈ siftSet X d L :=
      mem_siftSet.mpr ⟨le_rfl, by omega, by rw [mul_one]; exact hlt, isRough_one L⟩
    rw [if_pos hlt, ← Finset.add_sum_erase _ _ h1mem, mul_one]
  · have h1not : (1 : ℕ) ∉ siftSet X d L := fun h => hlt (by simpa using (mem_siftSet.mp h).2.2.1)
    rw [if_neg hlt, Finset.erase_eq_of_notMem h1not, zero_add]

/-- Every element `n ∈ (siftSet X d s \ siftSet X d L).erase 1` factors uniquely via `p = n.minFac`
and `m = n / p` with `p ∈ primeIco s L` and `m ∈ siftSet X (d * p) s`, giving an absolute upper
bound by the double sum over `p ∈ primeIco s L` and `m ∈ siftSet X (d * p) s`. -/
lemma abs_sum_siftSet_sdiff_le (f : ℕ → ℝ) {X d s L : ℕ} (hd : 1 ≤ d) :
    |∑ n ∈ (siftSet X d s \ siftSet X d L).erase 1, f (d * n)| ≤
      ∑ p ∈ primeIco s L, ∑ m ∈ siftSet X (d * p) s, |f (d * p * m)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set S := (siftSet X d s \ siftSet X d L).erase 1
  set T := (primeIco s L).sigma (fun p => siftSet X (d * p) s)
  have hT_eq : ∑ p ∈ primeIco s L, ∑ m ∈ siftSet X (d * p) s, |f (d * p * m)| =
      ∑ y ∈ T, |f (d * y.1 * y.2)| := (Finset.sum_sigma (primeIco s L) (fun p => siftSet X (d * p) s) (fun y => |f (d * y.1 * y.2)|)).symm
  rw [hT_eq]
  have hmaps : ∀ n ∈ S, (⟨n.minFac, n / n.minFac⟩ : Σ _p : ℕ, ℕ) ∈ T := by
    intro n hn
    have hne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2 with ⟨hs, hnotL⟩
    rcases mem_siftSet.mp hs with ⟨hn1, hnX, hlt, hr_s⟩
    have hp_prime : n.minFac.Prime := Nat.minFac_prime hne1
    have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hp_ge : s ≤ n.minFac := hr_s n.minFac hp_prime hp_dvd
    have hp_lt : n.minFac < L := by
      by_contra hge
      push_neg at hge
      apply hnotL
      refine mem_siftSet.mpr ⟨hn1, hnX, hlt, fun q hq hqdvd => ?_⟩
      exact hge.trans (Nat.minFac_le_of_dvd hq.two_le hqdvd)
    have hnm_eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hp_dvd
    have hm1 : 1 ≤ n / n.minFac := by
      rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
      · rw [h0, mul_zero] at hnm_eq; omega
      · exact hpos
    have hm_rough : isRough s (n / n.minFac) := fun q hq hqdvd =>
      hr_s q hq (dvd_trans hqdvd (Nat.div_dvd_of_dvd hp_dvd))
    have hprod_lt : d * n.minFac * (n / n.minFac) < X := by
      rw [mul_assoc, hnm_eq]; exact hlt
    have hm_lt : n / n.minFac < X :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hp_prime.one_le)) hprod_lt
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge, hp_lt⟩, hp_prime⟩,
      mem_siftSet.mpr ⟨hm1, hm_lt, hprod_lt, hm_rough⟩⟩
  have hinj : Set.InjOn (fun n : ℕ => (⟨n.minFac, n / n.minFac⟩ : Σ _p : ℕ, ℕ)) (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Nat.mul_div_cancel' (Nat.minFac_dvd n₁)
    have h2 := Nat.mul_div_cancel' (Nat.minFac_dvd n₂)
    have hfst : n₁.minFac = n₂.minFac := congrArg Sigma.fst heq
    have hsnd : n₁ / n₁.minFac = n₂ / n₂.minFac := by
      simpa using congrArg Sigma.snd heq
    rw [← h1, ← h2, hsnd, hfst]
  calc ∑ n ∈ S, |f (d * n)|
      = ∑ n ∈ S, |f (d * n.minFac * (n / n.minFac))| := Finset.sum_congr rfl fun n _ => by
          rw [mul_assoc, Nat.mul_div_cancel' (Nat.minFac_dvd n)]
    _ = ∑ y ∈ S.image (fun n : ℕ => (⟨n.minFac, n / n.minFac⟩ : Σ _p : ℕ, ℕ)), |f (d * y.1 * y.2)| :=
          (Finset.sum_image (f := fun y : Σ _p : ℕ, ℕ => |f (d * y.1 * y.2)|) (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ y ∈ T, |f (d * y.1 * y.2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => abs_nonneg _)

/-- Small-integer weighted sum bound (`d < 10^(k - k/30000)`): exponentially small in `k`,
hence eventually `≤ ε * (9^k / k)` for any `ε > 0` and uniform weight bound `C_w ≥ 0`. -/
theorem harmanWeight_small_d_sum_le {a₀ : ℕ} (ha₀ : a₀ < 10) {ε C_w : ℝ} (hε : 0 < ε) (hCw : 0 ≤ C_w) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (S : Finset ℕ) (α : ℕ → ℝ),
        (∀ d ∈ S, d < 10 ^ (k - k / 30000) ∧ |α d| ≤ C_w) →
        |∑ d ∈ S, α d * decimalHarmanWeight a₀ k d| ≤ ε * ((9 : ℝ) ^ k / (k : ℝ)) := by
  obtain ⟨K_exp, hK_exp⟩ := eventually_poly_le_pow10_rpow
    (10 * (C_w + 1) / ε) 2 (show (0 : ℝ) < 1 / 40000 by norm_num)
  refine ⟨max K_exp 500000, le_max_right _ _, fun k hk S α hS => ?_⟩
  have hk_exp : K_exp ≤ k := le_trans (le_max_left _ _) hk
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) hk
  set s_sm : ℕ := k / 30000
  have hs_le_k : s_sm ≤ k := Nat.div_le_self k 30000
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk500R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
  let c : ℕ → ℝ := fun x => if x ∈ S then α x else 0
  have hsum_eq : ∑ d ∈ S, α d * decimalHarmanWeight a₀ k d =
      ∑ x ∈ Finset.range (10 ^ k), (if x < 10 ^ (k - s_sm) then c x else 0) * decimalHarmanWeight a₀ k x := by
    have hsub : S ⊆ Finset.range (10 ^ k) := fun d hd =>
      Finset.mem_range.mpr ((hS d hd).1.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k s_sm)))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hlt : d < 10 ^ (k - s_sm) := (hS d hd).1
      dsimp [c]; rw [if_pos hlt, if_pos hd]
    · intro x _ hxS
      dsimp [c]; split_ifs <;> simp [hxS]
  rw [hsum_eq]
  have h1 := harmanWeight_small_sum_le ha₀ hs_le_k hCw c (fun x _ => by
    dsimp [c]; split_ifs with hxS
    · exact (hS x hxS).2
    · rw [abs_zero]; exact hCw)
  refine h1.trans ?_
  have h9s : (9 : ℝ) ^ (k - s_sm) = (9 : ℝ) ^ k / (9 : ℝ) ^ s_sm := by
    rw [eq_div_iff (pow_ne_zero s_sm (by norm_num : (9 : ℝ) ≠ 0)), ← pow_add, Nat.sub_add_cancel hs_le_k]
  have h10s : ((9 : ℝ) / 10) ^ k * ((10 ^ (k - s_sm) : ℕ) : ℝ) = (9 : ℝ) ^ k / (10 : ℝ) ^ s_sm := by
    have h10k : (10 : ℝ) ^ k = (10 : ℝ) ^ (k - s_sm) * (10 : ℝ) ^ s_sm := by
      rw [← pow_add, Nat.sub_add_cancel hs_le_k]
    rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, h10k]
    field_simp [(pow_ne_zero (k - s_sm) (by norm_num : (10 : ℝ) ≠ 0)),
      (pow_ne_zero s_sm (by norm_num : (10 : ℝ) ≠ 0))]
  have h9_ge : (10 * (C_w + 1) / ε) * (k : ℝ) ^ 2 ≤ (9 : ℝ) ^ s_sm := by
    have hexp := hK_exp k hk_exp
    refine hexp.trans ?_
    have hs_ge : (k : ℝ) / 30000 - 1 ≤ (s_sm : ℝ) := by
      have hdiv : k < (s_sm + 1) * 30000 := by dsimp [s_sm]; omega
      have hdivR : (k : ℝ) < ((s_sm : ℝ) + 1) * 30000 := by exact_mod_cast hdiv
      linarith
    have hX10 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000) = ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h2 : (9 : ℝ) ^ ((k : ℝ) / 30000 - 1) ≤ (9 : ℝ) ^ (s_sm : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_ge
    have h3 : (9 : ℝ) ^ ((k : ℝ) / 30000 - 1) = (9 : ℝ) ^ ((k : ℝ) / 30000) / 9 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    have h4 : (9 : ℝ) ^ ((k : ℝ) / 30000) = ((9 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / 120000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h6 : 9 * ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) ≤ ((9 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / 120000) := by
      have hk4 : (2 : ℝ) ≤ (k : ℝ) / 120000 := by linarith
      have h9_le : (9 : ℝ) ≤ (6 : ℝ) ^ ((k : ℝ) / 120000) := by
        calc (9 : ℝ) ≤ (6 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (6 : ℝ) ^ ((k : ℝ) / 120000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk4
      calc 9 * ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000)
          ≤ (6 : ℝ) ^ ((k : ℝ) / 120000) * ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) :=
            mul_le_mul_of_nonneg_right h9_le (by positivity)
        _ = (6 * (10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) := (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ ≤ ((9 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / 120000) := Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
    rw [Real.rpow_natCast] at h2
    rw [hX10]; linarith
  have h10_ge_9 : (9 : ℝ) ^ s_sm ≤ (10 : ℝ) ^ s_sm := pow_le_pow_left₀ (by norm_num) (by norm_num) s_sm
  rw [h9s, mul_assoc (2 : ℝ), h10s]
  have hinv : (9 : ℝ) ^ k / (9 : ℝ) ^ s_sm + 2 * ((9 : ℝ) ^ k / (10 : ℝ) ^ s_sm) ≤
      3 * ((9 : ℝ) ^ k / ((10 * (C_w + 1) / ε) * (k : ℝ) ^ 2)) := by
    have h1' := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (9 : ℝ) ^ k by positivity) (by positivity) h9_ge
    have h2' := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (9 : ℝ) ^ k by positivity) (by positivity) (h9_ge.trans h10_ge_9)
    linarith
  calc C_w * ((9 : ℝ) ^ k / (9 : ℝ) ^ s_sm + 2 * ((9 : ℝ) ^ k / (10 : ℝ) ^ s_sm))
      ≤ (C_w + 1) * (3 * ((9 : ℝ) ^ k / ((10 * (C_w + 1) / ε) * (k : ℝ) ^ 2))) :=
        mul_le_mul (by linarith) hinv (by positivity) (by positivity)
    _ = (3 * ε / (10 * (k : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
        have hC1 : C_w + 1 ≠ 0 := by linarith
        field_simp [hC1, hε.ne', hkpos.ne']
    _ ≤ ε * ((9 : ℝ) ^ k / (k : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hk1 hε.le
        linarith

/-- Geometric bucket partition: every `1 ≤ n < X` lies in a unique bucket `[bucketEdge X M j, bucketEdge X M (j+1))`
for `j ∈ Finset.range M`. -/
lemma exists_unique_bucketEdge {X M n : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hn1 : 1 ≤ n) (hnX : n < X) :
    ∃ j < M, bucketEdge X M j ≤ n ∧ n < bucketEdge X M (j + 1) := by
  have haux : ∀ m : ℕ, m ≤ M → n < bucketEdge X M m →
      ∃ j < m, bucketEdge X M j ≤ n ∧ n < bucketEdge X M (j + 1) := by
    intro m; induction m with
    | zero => intro _ hlt; rw [bucketEdge_zero] at hlt; omega
    | succ r ih =>
      intro hr hlt
      by_cases hle : bucketEdge X M r ≤ n
      · exact ⟨r, Nat.lt_succ_self r, hle, hlt⟩
      · rcases ih (by omega) (by omega) with ⟨j, hj, h1, h2⟩
        exact ⟨j, by omega, h1, h2⟩
  exact haux M le_rfl (by rwa [bucketEdge_self hM])

/-- Bucket-index uniqueness: if `j₁, j₂ < M` both bracket `n`, then `j₁ = j₂`. -/
lemma bucketEdge_idx_unique {X M n j₁ j₂ : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M)
    (h1 : bucketEdge X M j₁ ≤ n ∧ n < bucketEdge X M (j₁ + 1))
    (h2 : bucketEdge X M j₂ ≤ n ∧ n < bucketEdge X M (j₂ + 1)) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := bucketEdge_mono hX hM (show j₁ + 1 ≤ j₂ by omega)
    omega
  · have hmono := bucketEdge_mono hX hM (show j₂ + 1 ≤ j₁ by omega)
    omega

/-- Geometric ratio bound for `bucketEdge (10^k) M`: when `A = bucketEdge (10^k) M j ≥ (10^k)^(1/2500)`
and `k ≥ K₀`, `bucketEdge (10^k) M (j + 1) ≤ A * (10^k)^(2 / M)`. -/
lemma bucketEdge_succ_le_rpow {k M j : ℕ} (hM : 1 ≤ M)
    (hA : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ))
    (hgap : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ))) :
    (bucketEdge (10 ^ k) M (j + 1) : ℝ) ≤
      (bucketEdge (10 ^ k) M j : ℝ) * ((10 ^ k : ℕ) : ℝ) ^ ((2 : ℝ) / (M : ℝ)) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hA1 : (1 : ℝ) ≤ (bucketEdge (10 ^ k) M j : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hA
  have hlo : X ^ ((j : ℝ) / (M : ℝ)) ≤ (bucketEdge (10 ^ k) M j : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hhi : (bucketEdge (10 ^ k) M (j + 1) : ℝ) ≤ X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) :=
    Nat.floor_le (by positivity)
  have hsplit : X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
  have hsplit2 : X ^ ((2 : ℝ) / (M : ℝ)) = X ^ ((1 : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [← Real.rpow_add hXpos]; congr 1; ring
  calc (bucketEdge (10 ^ k) M (j + 1) : ℝ)
      ≤ X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := hsplit ▸ hhi
    _ ≤ ((bucketEdge (10 ^ k) M j : ℝ) + 1) * X ^ ((1 : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hlo (by positivity)
    _ ≤ (2 * (bucketEdge (10 ^ k) M j : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (X ^ ((1 : ℝ) / (M : ℝ)) * (bucketEdge (10 ^ k) M j : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgap (by positivity)) (by positivity)
    _ = (bucketEdge (10 ^ k) M j : ℝ) * (X ^ ((1 : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ))) := by ring
    _ = (bucketEdge (10 ^ k) M j : ℝ) * X ^ ((2 : ℝ) / (M : ℝ)) := by rw [← hsplit2]

/-- **Fiber-Indexed Brun Diagonal Wrapper**: given ANY finite index set `I`, modulus map `d_of : ι → ℕ`
with `1 ≤ d_of i ≤ D_max ≤ (10^k)^(6445/10000)` and `isRough z (d_of i)` (`z ≥ (10^k)^(1/2500)`),
nonnegative weights `c_of : ι → ℝ` with fiber multiplicity sum `≤ C_d`, and reciprocal sum `≤ δ`,
bounds the weighted `|decimalHarmanWeight|` sum over `siftSet (10^k) (d_of i) z` uniformly! -/
theorem diag_indexed_brun_le {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (d_of : ι → ℕ) (c_of : ι → ℝ)
        (D_max z : ℕ) (C_d δ : ℝ),
        0 ≤ C_d →
        (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        (∀ i ∈ I, 0 ≤ c_of i ∧ 1 ≤ d_of i ∧ d_of i ≤ D_max ∧ isRough z (d_of i)) →
        (∀ d ∈ Finset.Icc 1 D_max, ∑ i ∈ I.filter (fun i => d_of i = d), c_of i ≤ C_d) →
        (∑ i ∈ I, c_of i / (d_of i : ℝ)) ≤ δ →
        ∑ i ∈ I, c_of i * ∑ n ∈ siftSet (10 ^ k) (d_of i) z, |decimalHarmanWeight a₀ k (d_of i * n)| ≤
          2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * δ + 2 * C_d * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  obtain ⟨K_br, hK500, hK_br⟩ := brun_diag_harmanWeight_le ha₀
  refine ⟨K_br, hK500, fun k hk {ι} _ I d_of c_of D_max z C_d δ hCd hD_max hz hI hfib hδ => ?_⟩
  let c_d : ℕ → ℝ := fun d => ∑ i ∈ I.filter (fun i => d_of i = d), c_of i
  have hmaps : ∀ i ∈ I, d_of i ∈ Finset.Icc 1 D_max := fun i hi =>
    Finset.mem_Icc.mpr ⟨(hI i hi).2.1, (hI i hi).2.2.1⟩
  have hsum_eq : ∑ i ∈ I, c_of i * ∑ n ∈ siftSet (10 ^ k) (d_of i) z, |decimalHarmanWeight a₀ k (d_of i * n)| =
      ∑ d ∈ Finset.Icc 1 D_max, c_d d * ∑ n ∈ siftSet (10 ^ k) d z, |decimalHarmanWeight a₀ k (d * n)| := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [c_d]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hinv_eq : ∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ) = ∑ i ∈ I, c_of i / (d_of i : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [c_d]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hc_bd : ∀ d ∈ Finset.Icc 1 D_max, 0 ≤ c_d d ∧ c_d d ≤ C_d := fun d hd =>
    ⟨Finset.sum_nonneg fun i hi => (hI i (Finset.mem_filter.mp hi).1).1, hfib d hd⟩
  have hc_rough : ∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z d := fun d _ hne => by
    by_contra hnr
    apply hne
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiI := (Finset.mem_filter.mp hi).1
    have heq := (Finset.mem_filter.mp hi).2
    exact absurd (heq ▸ (hI i hiI).2.2.2) hnr
  rw [hsum_eq]
  have hbr := hK_br k hk D_max z C_d c_d hCd hD_max hz hc_bd hc_rough
  rw [hinv_eq] at hbr
  refine hbr.trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hδ (by positivity)) le_rfl

end CutoffDecouplingAndBrun

end Maynard2019PrimesMissingDecimalDigit
