import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Base-10 L1, L2 Parseval, Lipschitz, and Farey Hybrid Bounds (Maynard 2019)

Builds on `DecimalDigitalFourier` to prove:
- Prefix monotonicity and Lipschitz regularity of `F10`.
- Exact 1-step and k-step Parseval identities for `digitFactor10` and `F10` (`= (10/9)^k`).
- Uniform 1-step L1 bound `<= 311/100 < sqrt 10` for every missing digit `a₀ < 10`,
  via Parseval + Cauchy-Schwarz + 6th-order cosine Taylor lower bound.
- Multi-step grid L1 bound `<= (311/100)^k`, well-spaced L1 bound, and dyadic Farey
  hybrid bound with exponent `2 * log(311/100) / log 10 < 1`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Complex Finset

section PrefixAndLipschitz

/-- Prefix monotonicity: truncating the base-10 digit product only increases `F10`. -/
lemma F10_le_prefix {a₀ : ℕ} (ha₀ : a₀ < 10) {k₁ k : ℕ} (hk : k₁ ≤ k) (θ : ℝ) :
    F10 a₀ k θ ≤ F10 a₀ k₁ θ := by
  have hsub : k = k₁ + (k - k₁) := (Nat.add_sub_of_le hk).symm
  rw [hsub, F10_add]
  have h1 : 0 ≤ F10 a₀ k₁ θ := F10_nonneg a₀ k₁ θ
  have h2 : F10 a₀ (k - k₁) ((10 : ℝ) ^ k₁ * θ) ≤ 1 := F10_le_one ha₀ (k - k₁) _
  nlinarith

/-- Evenness of `‖digitFactor10 a₀ θ‖`. -/
lemma norm_digitFactor10_neg (a₀ : ℕ) (θ : ℝ) :
    ‖digitFactor10 a₀ (-θ)‖ = ‖digitFactor10 a₀ θ‖ := by
  have hconj : digitFactor10 a₀ (-θ) = starRingEnd ℂ (digitFactor10 a₀ θ) := by
    unfold digitFactor10
    rw [map_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    unfold e
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hconj, Complex.norm_conj]

/-- `1/10`-periodicity of the 10-shift sum of `‖digitFactor10 a₀‖`. -/
lemma sum_norm_digitFactor10_shift10_add_tenth (a₀ : ℕ) (θ : ℝ) :
    ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + 1 / 10 + (h : ℝ) / 10)‖ =
      ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ := by
  have h1 : ∀ h : ℕ, h < 9 →
      ‖digitFactor10 a₀ (θ + 1 / 10 + (h : ℝ) / 10)‖ =
        ‖digitFactor10 a₀ (θ + ((h + 1 : ℕ) : ℝ) / 10)‖ := by
    intro h _
    congr 2
    push_cast
    ring
  have h9 : ‖digitFactor10 a₀ (θ + 1 / 10 + (9 : ℝ) / 10)‖ =
      ‖digitFactor10 a₀ (θ + (0 : ℝ) / 10)‖ := by
    have heq : θ + 1 / 10 + (9 : ℝ) / 10 = θ + (1 : ℤ) := by push_cast; ring
    rw [heq, digitFactor10_periodic a₀ θ 1]
    simp
  have hL := Finset.sum_range_succ (fun h => ‖digitFactor10 a₀ (θ + 1 / 10 + (h : ℝ) / 10)‖) 9
  have hR := Finset.sum_range_succ' (fun h => ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖) 9
  rw [hL, hR]
  have hcast : ((9 : ℕ) : ℝ) = (9 : ℝ) := by norm_num
  rw [hcast, h9]
  have hsum : ∑ h ∈ Finset.range 9, ‖digitFactor10 a₀ (θ + 1 / 10 + (h : ℝ) / 10)‖ =
      ∑ h ∈ Finset.range 9, ‖digitFactor10 a₀ (θ + ((h + 1 : ℕ) : ℝ) / 10)‖ :=
    Finset.sum_congr rfl (fun h hh => h1 h (Finset.mem_range.mp hh))
  rw [hsum]
  simp [add_comm]

/-- Integer shift invariance of the 10-shift sum by `m / 10`. -/
lemma sum_norm_digitFactor10_shift10_add_int_tenth (a₀ : ℕ) (θ : ℝ) (m : ℤ) :
    ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (m : ℝ) / 10 + (h : ℝ) / 10)‖ =
      ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have heq : ∀ h : ℕ, θ + ((n + 1 : ℤ) : ℝ) / 10 + (h : ℝ) / 10 =
        (θ + ((n : ℤ) : ℝ) / 10) + 1 / 10 + (h : ℝ) / 10 := by
      intro h; push_cast; ring
    simp_rw [heq]
    rw [sum_norm_digitFactor10_shift10_add_tenth, ih]
  | pred n ih =>
    have heq : ∀ h : ℕ, θ + ((-n : ℤ) : ℝ) / 10 + (h : ℝ) / 10 =
        (θ + ((-n - 1 : ℤ) : ℝ) / 10) + 1 / 10 + (h : ℝ) / 10 := by
      intro h; push_cast; ring
    rw [← ih]
    simp_rw [heq]
    exact (sum_norm_digitFactor10_shift10_add_tenth a₀ _).symm

/-- Evenness of the 10-shift sum of `‖digitFactor10 a₀‖`. -/
lemma sum_norm_digitFactor10_shift10_neg (a₀ : ℕ) (θ : ℝ) :
    ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (-θ + (h : ℝ) / 10)‖ =
      ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ := by
  have hL := Finset.sum_range_succ' (fun h => ‖digitFactor10 a₀ (-θ + (h : ℝ) / 10)‖) 9
  have hR := Finset.sum_range_succ' (fun h => ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖) 9
  rw [hL, hR]
  simp only [Nat.cast_zero, zero_div, add_zero, norm_digitFactor10_neg]
  have hbody : ∑ k ∈ Finset.range 9, ‖digitFactor10 a₀ (-θ + ((k + 1 : ℕ) : ℝ) / 10)‖ =
      ∑ k ∈ Finset.range 9, ‖digitFactor10 a₀ (θ + ((k + 1 : ℕ) : ℝ) / 10)‖ := by
    refine Finset.sum_nbij (fun h : ℕ => 8 - h) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_range] at hh ⊢
      omega
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hh₁ hh₂
      dsimp only at heq
      omega
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_range] at hh
      exact ⟨8 - h, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro h hh
      simp only [Finset.mem_range] at hh
      rw [← norm_digitFactor10_neg]
      have hper : -(-θ + ((h + 1 : ℕ) : ℝ) / 10) =
          θ + ((8 - h + 1 : ℕ) : ℝ) / 10 + (-1 : ℤ) := by
        have hsub : ((8 - h : ℕ) : ℝ) = 8 - (h : ℝ) := by
          rw [Nat.cast_sub (by omega : h ≤ 8)]
          norm_num
        push_cast
        rw [hsub]
        ring
      rw [hper, digitFactor10_periodic a₀ _ (-1)]
  rw [hbody]

/-- Lipschitz bound for `e(x) = exp(2πi x)`: `‖e x - e y‖ ≤ 2π |x - y|`. -/
lemma norm_e_sub_le (x y : ℝ) :
    ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfact : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add]
    congr 2
    ring
  rw [hfact, norm_mul, norm_e, one_mul]
  have hdiff : e (x - y) - 1 =
      e ((x - y) / 2) * (2 * Complex.I * Complex.sin (Real.pi * (x - y))) := by
    have h1 : e (x - y) = e ((x - y) / 2) * e ((x - y) / 2) := by
      rw [← e_add]; congr 1; ring
    have h2 : (1 : ℂ) = e ((x - y) / 2) * e (-((x - y) / 2)) := by
      rw [← e_add]; simp [e_zero]
    rw [h1, h2, ← mul_sub]
    congr 1
    unfold e
    rw [Complex.sin]
    have ha : (2 : ℂ) * Real.pi * Complex.I * (((x - y) / 2 : ℝ) : ℂ) =
        (Real.pi * (x - y) : ℂ) * Complex.I := by push_cast; ring
    have hb : (2 : ℂ) * Real.pi * Complex.I * ((-((x - y) / 2) : ℝ) : ℂ) =
        -((Real.pi * (x - y) : ℂ) * Complex.I) := by push_cast; ring
    rw [ha, hb]
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2i]
    simp [Complex.I_sq]
  rw [hdiff, norm_mul, norm_e, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
  have hsin : ‖Complex.sin ((Real.pi * (x - y) : ℝ) : ℂ)‖ = |Real.sin (Real.pi * (x - y))| := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have hcast : (Real.pi : ℂ) * ((x : ℂ) - (y : ℂ)) = ((Real.pi * (x - y) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, hsin]
  have habs : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at habs
  nlinarith

/-- Lipschitz bound for `‖digitFactor10 a₀ θ‖ / 9`. -/
lemma abs_norm_digitFactor10_div9_sub_le {a₀ : ℕ} (θ₁ θ₂ : ℝ) :
    |‖digitFactor10 a₀ θ₁‖ / 9 - ‖digitFactor10 a₀ θ₂‖ / 9| ≤ 32 * |θ₁ - θ₂| := by
  have h1 : |‖digitFactor10 a₀ θ₁‖ / 9 - ‖digitFactor10 a₀ θ₂‖ / 9| =
      |‖digitFactor10 a₀ θ₁‖ - ‖digitFactor10 a₀ θ₂‖| / 9 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
  rw [h1]
  have h2 : |‖digitFactor10 a₀ θ₁‖ - ‖digitFactor10 a₀ θ₂‖| ≤
      ‖digitFactor10 a₀ θ₁ - digitFactor10 a₀ θ₂‖ := abs_norm_sub_norm_le _ _
  have h3 : ‖digitFactor10 a₀ θ₁ - digitFactor10 a₀ θ₂‖ ≤
      ∑ d ∈ allowedDigits10 a₀, 2 * Real.pi * (d : ℝ) * |θ₁ - θ₂| := by
    unfold digitFactor10
    rw [← Finset.sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d _ => ?_)
    have hle := norm_e_sub_le ((d : ℝ) * θ₁) ((d : ℝ) * θ₂)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)] at hle
    linarith
  have h4 : ∑ d ∈ allowedDigits10 a₀, (d : ℝ) ≤ ∑ d ∈ Finset.range 10, (d : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => Nat.cast_nonneg d)
    exact Finset.erase_subset a₀ (Finset.range 10)
  have h5 : ∑ d ∈ Finset.range 10, (d : ℝ) = 45 := by
    norm_num [Finset.sum_range_succ]
  have h6 : ∑ d ∈ allowedDigits10 a₀, 2 * Real.pi * (d : ℝ) * |θ₁ - θ₂| ≤
      90 * Real.pi * |θ₁ - θ₂| := by
    have hfac : ∑ d ∈ allowedDigits10 a₀, 2 * Real.pi * (d : ℝ) * |θ₁ - θ₂| =
        2 * Real.pi * |θ₁ - θ₂| * ∑ d ∈ allowedDigits10 a₀, (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    rw [hfac]
    have hnn : 0 ≤ 2 * Real.pi * |θ₁ - θ₂| := by positivity
    nlinarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have habs_nn : 0 ≤ |θ₁ - θ₂| := abs_nonneg _
  nlinarith

/-- One-step peeling identity for `F10 a₀ (k + 1)`. -/
lemma F10_succ (a₀ k : ℕ) (θ : ℝ) :
    F10 a₀ (k + 1) θ = (‖digitFactor10 a₀ θ‖ / 9) * F10 a₀ k (10 * θ) := by
  rw [F10_eq_prod, F10_eq_prod, Finset.prod_range_succ', mul_comm]
  have h0 : (10 : ℝ) ^ 0 * θ = θ := by simp
  rw [h0]
  have hprod : ∏ x ∈ Finset.range k, (‖digitFactor10 a₀ ((10 : ℝ) ^ (x + 1) * θ)‖ / 9) =
      ∏ x ∈ Finset.range k, (‖digitFactor10 a₀ ((10 : ℝ) ^ x * (10 * θ))‖ / 9) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have harg : (10 : ℝ) ^ (j + 1) * θ = (10 : ℝ) ^ j * (10 * θ) := by rw [pow_succ']; ring
    rw [harg]
  rw [hprod]

/-- Product-telescoping Lipschitz bound for `F10 a₀ k` with geometric factor `10^k - 1`. -/
lemma F10_lipschitz_sub_one {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ₁ θ₂ : ℝ) :
    |F10 a₀ k θ₁ - F10 a₀ k θ₂| ≤ 4 * ((10 : ℝ) ^ k - 1) * |θ₁ - θ₂| := by
  induction k generalizing θ₁ θ₂ with
  | zero =>
    simp [F10, digitSum10_zero]
  | succ k ih =>
    rw [F10_succ, F10_succ]
    set g₁ := ‖digitFactor10 a₀ θ₁‖ / 9
    set g₂ := ‖digitFactor10 a₀ θ₂‖ / 9
    set f₁ := F10 a₀ k (10 * θ₁)
    set f₂ := F10 a₀ k (10 * θ₂)
    have hsplit : g₁ * f₁ - g₂ * f₂ = (g₁ - g₂) * f₁ + g₂ * (f₁ - f₂) := by ring
    rw [hsplit]
    have htri : |(g₁ - g₂) * f₁ + g₂ * (f₁ - f₂)| ≤
        |g₁ - g₂| * |f₁| + |g₂| * |f₁ - f₂| := by
      calc
        |(g₁ - g₂) * f₁ + g₂ * (f₁ - f₂)| ≤ |(g₁ - g₂) * f₁| + |g₂ * (f₁ - f₂)| :=
          abs_add_le _ _
        _ = |g₁ - g₂| * |f₁| + |g₂| * |f₁ - f₂| := by rw [abs_mul, abs_mul]
    have hf1_le : |f₁| ≤ 1 := by
      rw [abs_of_nonneg (F10_nonneg a₀ k _)]
      exact F10_le_one ha₀ k _
    have hg2_le : |g₂| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by norm_num : (0 : ℝ) < 9)).mpr (norm_digitFactor10_le ha₀ θ₂)
    have hdg : |g₁ - g₂| ≤ 32 * |θ₁ - θ₂| := abs_norm_digitFactor10_div9_sub_le θ₁ θ₂
    have hdf : |f₁ - f₂| ≤ 4 * ((10 : ℝ) ^ k - 1) * |10 * θ₁ - 10 * θ₂| := ih (10 * θ₁) (10 * θ₂)
    have h10abs : |10 * θ₁ - 10 * θ₂| = 10 * |θ₁ - θ₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    rw [h10abs] at hdf
    have habs_nn : 0 ≤ |θ₁ - θ₂| := abs_nonneg _
    have hterm1 : |g₁ - g₂| * |f₁| ≤ 32 * |θ₁ - θ₂| := by
      calc |g₁ - g₂| * |f₁| ≤ |g₁ - g₂| * 1 :=
            mul_le_mul_of_nonneg_left hf1_le (abs_nonneg _)
        _ = |g₁ - g₂| := mul_one _
        _ ≤ 32 * |θ₁ - θ₂| := hdg
    have hterm2 : |g₂| * |f₁ - f₂| ≤ 40 * ((10 : ℝ) ^ k - 1) * |θ₁ - θ₂| := by
      calc |g₂| * |f₁ - f₂| ≤ 1 * (4 * ((10 : ℝ) ^ k - 1) * (10 * |θ₁ - θ₂|)) :=
            mul_le_mul hg2_le hdf (abs_nonneg _) (by positivity)
        _ = 40 * ((10 : ℝ) ^ k - 1) * |θ₁ - θ₂| := by ring
    have hpow : (10 : ℝ) ^ (k + 1) = (10 : ℝ) ^ k * 10 := pow_succ 10 k
    nlinarith

/-- Clean Lipschitz bound for `F10 a₀ k`: `|F10 a₀ k θ₁ - F10 a₀ k θ₂| ≤ 4 * 10^k * |θ₁ - θ₂|`. -/
lemma F10_lipschitz {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ₁ θ₂ : ℝ) :
    |F10 a₀ k θ₁ - F10 a₀ k θ₂| ≤ 4 * (10 : ℝ) ^ k * |θ₁ - θ₂| := by
  have h := F10_lipschitz_sub_one ha₀ k θ₁ θ₂
  have habs_nn : 0 ≤ |θ₁ - θ₂| := abs_nonneg _
  nlinarith

/-- Periodic Lipschitz bound using `distInt (θ₁ - θ₂)`. -/
lemma F10_lipschitz_distInt {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ₁ θ₂ : ℝ) :
    |F10 a₀ k θ₁ - F10 a₀ k θ₂| ≤ 4 * (10 : ℝ) ^ k * distInt (θ₁ - θ₂) := by
  set m : ℤ := round (θ₁ - θ₂)
  have hper : F10 a₀ k θ₂ = F10 a₀ k (θ₂ + (m : ℝ)) := (F10_periodic a₀ k θ₂ m).symm
  rw [hper]
  have hlip := F10_lipschitz ha₀ k θ₁ (θ₂ + (m : ℝ))
  have hsub : θ₁ - (θ₂ + (m : ℝ)) = (θ₁ - θ₂) - (m : ℝ) := by ring
  rw [hsub] at hlip
  exact hlip

end PrefixAndLipschitz

section ParsevalAndL1Base10

/-- Exact 1-step Parseval identity for `digitFactor10 a₀`. -/
theorem sum_norm_sq_digitFactor10_shift10 {a₀ : ℕ} (ha₀ : a₀ < 10) (θ : ℝ) :
    ∑ h ∈ Finset.range 10, (‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ / 9) ^ 2 = 10 / 9 := by
  have hC : (∑ h ∈ Finset.range 10,
      ((‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ ^ 2 : ℝ) : ℂ)) = 90 := by
    have hterm : ∀ h : ℕ,
        ((‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ ^ 2 : ℝ) : ℂ) =
          digitFactor10 a₀ (θ + (h : ℝ) / 10) *
            starRingEnd ℂ (digitFactor10 a₀ (θ + (h : ℝ) / 10)) := by
      intro h
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    have hexpand : ∀ h : ℕ,
        digitFactor10 a₀ (θ + (h : ℝ) / 10) *
            starRingEnd ℂ (digitFactor10 a₀ (θ + (h : ℝ) / 10)) =
          ∑ d₁ ∈ allowedDigits10 a₀, ∑ d₂ ∈ allowedDigits10 a₀,
            e (((d₁ : ℝ) - (d₂ : ℝ)) * θ) *
              e ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * (h : ℝ) / 10) := by
      intro h
      unfold digitFactor10
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d₂ _ => ?_)
      have hconj : starRingEnd ℂ (e ((d₂ : ℝ) * (θ + (h : ℝ) / 10))) =
          e (-((d₂ : ℝ) * (θ + (h : ℝ) / 10))) := by
        unfold e
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : (∑ d₁ ∈ allowedDigits10 a₀, ∑ h ∈ Finset.range 10, ∑ d₂ ∈ allowedDigits10 a₀,
          e (((d₁ : ℝ) - (d₂ : ℝ)) * θ) *
            e ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * (h : ℝ) / 10)) =
        ∑ d₁ ∈ allowedDigits10 a₀, ∑ d₂ ∈ allowedDigits10 a₀,
          e (((d₁ : ℝ) - (d₂ : ℝ)) * θ) *
            ∑ h ∈ Finset.range 10,
              e ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * (h : ℝ) / 10) := by
      refine Finset.sum_congr rfl (fun d₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d₂ _ => ?_)
      rw [Finset.mul_sum]
    rw [hswap]
    have horth : ∀ d₁ ∈ allowedDigits10 a₀, ∀ d₂ ∈ allowedDigits10 a₀,
        ∑ h ∈ Finset.range 10,
            e ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * (h : ℝ) / 10) =
          if d₁ = d₂ then (10 : ℂ) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have h10 := sum_e_div_eq_ite (q := 10) (by norm_num) ((d₁ : ℤ) - (d₂ : ℤ))
      norm_num at h10
      push_cast
      rw [h10]
      have hlt₁ : d₁ < 10 := (mem_allowedDigits10_iff.mp hd₁).2
      have hlt₂ : d₂ < 10 := (mem_allowedDigits10_iff.mp hd₂).2
      have hiff : (10 : ℤ) ∣ ((d₁ : ℤ) - (d₂ : ℤ)) ↔ d₁ = d₂ := by
        constructor
        · rintro ⟨m, hm⟩
          omega
        · intro heq
          subst heq
          simp
      simp [hiff]
    have heval : (∑ d₁ ∈ allowedDigits10 a₀, ∑ d₂ ∈ allowedDigits10 a₀,
          e (((d₁ : ℝ) - (d₂ : ℝ)) * θ) *
            ∑ h ∈ Finset.range 10,
              e ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * (h : ℝ) / 10)) =
        ∑ d₁ ∈ allowedDigits10 a₀, (10 : ℂ) := by
      refine Finset.sum_congr rfl (fun d₁ hd₁ => ?_)
      have hinner : (∑ d₂ ∈ allowedDigits10 a₀,
            e (((d₁ : ℝ) - (d₂ : ℝ)) * θ) *
              ∑ h ∈ Finset.range 10,
                e ((((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * (h : ℝ) / 10)) =
          ∑ d₂ ∈ allowedDigits10 a₀, if d₂ = d₁ then (10 : ℂ) else 0 := by
        refine Finset.sum_congr rfl (fun d₂ hd₂ => ?_)
        rw [horth d₁ hd₁ d₂ hd₂]
        by_cases hdeq : d₂ = d₁
        · subst hdeq; simp [e_zero]
        · have hne : d₁ ≠ d₂ := Ne.symm hdeq
          simp [hne, hdeq]
      rw [hinner, Finset.sum_ite_eq' (allowedDigits10 a₀) d₁]
      simp [hd₁]
    rw [heval, Finset.sum_const, card_allowedDigits10 ha₀, nsmul_eq_mul]
    norm_num
  have hR : ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ ^ 2 = 90 := by
    have hcast : ((∑ h ∈ Finset.range 10,
        ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ ^ 2 : ℝ) : ℂ) = (90 : ℂ) := by
      rw [Complex.ofReal_sum]
      exact hC
    exact_mod_cast hcast
  have hdiv : ∑ h ∈ Finset.range 10, (‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ / 9) ^ 2 =
      (∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ ^ 2) / 81 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun h _ => by ring)
  rw [hdiv, hR]
  norm_num

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    ∑ h ∈ Finset.range (m * n), f h =
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range n, f (q * n + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Exact k-step Parseval identity for `F10 a₀ k` on a shifted `10^k`-grid. -/
theorem sum_F10_sq_grid {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ : ℝ) :
    ∑ h ∈ Finset.range (10 ^ k), (F10 a₀ k (θ + (h : ℝ) / (10 : ℝ) ^ k)) ^ 2 =
      (10 / 9 : ℝ) ^ k := by
  induction k generalizing θ with
  | zero =>
    simp [F10, digitSum10_zero]
  | succ k ih =>
    have hsplit : ∑ h ∈ Finset.range (10 ^ (k + 1)),
          (F10 a₀ (k + 1) (θ + (h : ℝ) / (10 : ℝ) ^ (k + 1))) ^ 2 =
        ∑ r ∈ Finset.range (10 ^ k), ∑ q ∈ Finset.range 10,
          (F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1))) ^ 2 := by
      rw [pow_succ', sum_range_mul_eq, Finset.sum_comm]
    rw [hsplit]
    have hinner : ∀ r ∈ Finset.range (10 ^ k),
        ∑ q ∈ Finset.range 10,
            (F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1))) ^ 2 =
          (10 / 9 : ℝ) * (F10 a₀ k (10 * θ + (r : ℝ) / (10 : ℝ) ^ k)) ^ 2 := by
      intro r _
      have hterm : ∀ q ∈ Finset.range 10,
          (F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1))) ^ 2 =
            (‖digitFactor10 a₀ ((θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)) + (q : ℝ) / 10)‖ / 9) ^ 2 *
              (F10 a₀ k (10 * θ + (r : ℝ) / (10 : ℝ) ^ k)) ^ 2 := by
        intro q _
        have harg : θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1) =
            (θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)) + (q : ℝ) / 10 := by
          have hpos : (10 : ℝ) ^ k ≠ 0 := by positivity
          push_cast
          rw [pow_succ']
          field_simp [hpos]
          ring
        rw [harg, F10_succ, mul_pow]
        have h10 : 10 * ((θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)) + (q : ℝ) / 10) =
            (10 * θ + (r : ℝ) / (10 : ℝ) ^ k) + (q : ℤ) := by
          have hpos : (10 : ℝ) ^ k ≠ 0 := by positivity
          push_cast
          rw [pow_succ']
          field_simp [hpos]
        rw [h10, F10_periodic]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
          sum_norm_sq_digitFactor10_shift10 ha₀]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih (10 * θ), pow_succ']

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact hderiv x (le_of_lt hx)
  intro x hx
  exact le_trans hf0 (hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx)

/-- 6th-order Taylor lower bound for `Real.cos t`. -/
lemma cos_ge_taylor6 (t : ℝ) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x →
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · have h := hnonneg (-t) (by linarith)
      rw [Real.cos_neg] at h
      linarith [show (-t) ^ 2 = t ^ 2 by ring,
                show (-t) ^ 4 = t ^ 4 by ring,
                show (-t) ^ 6 = t ^ 6 by ring]
  have h0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - Real.cos x := fun x _ => by linarith [Real.cos_le_one x]
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
      (by simp) h0
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x => ((Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
        (by ring))
      (by norm_num) h1
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x => ((Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
        (by ring))
      (by norm_num) h2
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x => ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv
        (by ring))
      (by norm_num) h3
  have h5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x => ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv
        (by ring))
      (by norm_num) h4
  have h6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x => ((Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))).congr_deriv
        (by ring))
      (by norm_num) h5
  intro x hx
  linarith [h6 x hx]

/-- The 6th-order cosine Taylor polynomial `1 - t^2/2 + t^4/24 - t^6/720`. -/
noncomputable def cosTaylor6 (t : ℝ) : ℝ :=
  1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720

/-- `cosTaylor6` is globally antitone on `[0, ∞)` because its derivative is
`-t * ((1 - t^2/12)^2 + t^4/720) ≤ 0`. -/
lemma cosTaylor6_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cosTaylor6 b ≤ cosTaylor6 a := by
  have hd : ∀ x : ℝ, HasDerivAt cosTaylor6 (-x * ((1 - x ^ 2 / 12) ^ 2 + x ^ 4 / 720)) x := by
    intro x
    unfold cosTaylor6
    exact ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).congr_deriv
      (by ring)
  have hanti : AntitoneOn cosTaylor6 (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      rw [(hd x).deriv]
      have hsq : 0 ≤ (1 - x ^ 2 / 12) ^ 2 + x ^ 4 / 720 := by positivity
      nlinarith
  exact hanti ha (le_trans ha hab) hab

/-- `cosTaylor6 t ≤ 1` for every real `t`. -/
lemma cosTaylor6_le_one (t : ℝ) : cosTaylor6 t ≤ 1 := by
  have h := cosTaylor6_antitone (le_refl 0) (abs_nonneg t)
  have heq : cosTaylor6 |t| = cosTaylor6 t := by
    unfold cosTaylor6
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have h4 : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [h2]
        _ = t ^ 4 := by ring
    have h6 : |t| ^ 6 = t ^ 6 := by
      calc |t| ^ 6 = (|t| ^ 2) ^ 3 := by ring
        _ = (t ^ 2) ^ 3 := by rw [h2]
        _ = t ^ 6 := by ring
    rw [h2, h4, h6]
  rw [heq] at h
  simpa [cosTaylor6] using h

/-- Uniform lower bound on `‖digitFactor10 a₀ φ‖ / 9` for `|φ| ≤ B`, independent of `a₀ < 10`. -/
lemma norm_digitFactor10_div9_ge_taylor6 {a₀ : ℕ} (ha₀ : a₀ < 10) {φ B : ℝ}
    (_hB : 0 ≤ B) (hφ : |φ| ≤ B) :
    ((∑ d ∈ Finset.range 10, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B)) - 1) / 9 ≤
      ‖digitFactor10 a₀ φ‖ / 9 := by
  have hrot : ‖digitFactor10 a₀ φ‖ = ‖e (-(9 / 2 : ℝ) * φ) * digitFactor10 a₀ φ‖ := by
    rw [norm_mul, norm_e, one_mul]
  rw [hrot]
  have hre_le : (e (-(9 / 2 : ℝ) * φ) * digitFactor10 a₀ φ).re ≤
      ‖e (-(9 / 2 : ℝ) * φ) * digitFactor10 a₀ φ‖ := Complex.re_le_norm _
  have hre_eq : (e (-(9 / 2 : ℝ) * φ) * digitFactor10 a₀ φ).re =
      ∑ d ∈ allowedDigits10 a₀, Real.cos (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) := by
    unfold digitFactor10
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← e_add]
    have harg : -(9 / 2 : ℝ) * φ + (d : ℝ) * φ = ((d : ℝ) - 9 / 2) * φ := by ring
    rw [harg]
    unfold e
    have hexp : (2 : ℂ) * Real.pi * Complex.I * ((((d : ℝ) - 9 / 2) * φ : ℝ) : ℂ) =
        ((2 * Real.pi * ((d : ℝ) - 9 / 2) * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have hpi_le : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hterm : ∀ d ∈ allowedDigits10 a₀,
      cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B) ≤
        Real.cos (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) := by
    intro d _
    have h1 := cos_ge_taylor6 (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ)
    have habs_eq : cosTaylor6 (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) =
        cosTaylor6 |2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| := by
      unfold cosTaylor6
      have hsq : |2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| ^ 2 =
          (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) ^ 2 := sq_abs _
      have h4 : |2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| ^ 4 =
          (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) ^ 4 := by
        calc _ = (|2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| ^ 2) ^ 2 := by ring
          _ = ((2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) ^ 2) ^ 2 := by rw [hsq]
          _ = _ := by ring
      have h6 : |2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| ^ 6 =
          (2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) ^ 6 := by
        calc _ = (|2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| ^ 2) ^ 3 := by ring
          _ = ((2 * Real.pi * ((d : ℝ) - 9 / 2) * φ) ^ 2) ^ 3 := by rw [hsq]
          _ = _ := by ring
      rw [hsq, h4, h6]
    have hle_arg : |2 * Real.pi * ((d : ℝ) - 9 / 2) * φ| ≤
        2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
      have h1_le : 2 * Real.pi * |(d : ℝ) - 9 / 2| ≤ 2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| := by
        have hnn : 0 ≤ |(d : ℝ) - 9 / 2| := abs_nonneg _
        nlinarith
      exact mul_le_mul h1_le hφ (abs_nonneg φ) (by positivity)
    have h2 := cosTaylor6_antitone (abs_nonneg _) hle_arg
    exact le_trans h2 (habs_eq ▸ h1)
  have hsum_ge :
      ∑ d ∈ allowedDigits10 a₀, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B) ≤
        (e (-(9 / 2 : ℝ) * φ) * digitFactor10 a₀ φ).re := by
    rw [hre_eq]
    exact Finset.sum_le_sum hterm
  have herase :
      (∑ d ∈ Finset.range 10, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B)) - 1 ≤
        ∑ d ∈ allowedDigits10 a₀, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B) := by
    have hmem : a₀ ∈ Finset.range 10 := Finset.mem_range.mpr ha₀
    have hsplit := Finset.add_sum_erase (Finset.range 10)
      (fun d => cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * B)) hmem
    change _ ≤ ∑ d ∈ (Finset.range 10).erase a₀, _
    have hle1 := cosTaylor6_le_one (2 * (31416 / 10000) * |(a₀ : ℝ) - 9 / 2| * B)
    linarith
  linarith

/-- Numeric specialization of `norm_digitFactor10_div9_ge_taylor6` at `B = 43 / 1000`. -/
lemma norm_digitFactor10_div9_ge_69_of_le_43 {a₀ : ℕ} (ha₀ : a₀ < 10) {φ : ℝ}
    (hφ : |φ| ≤ 43 / 1000) :
    69 / 100 ≤ ‖digitFactor10 a₀ φ‖ / 9 := by
  have h := norm_digitFactor10_div9_ge_taylor6 ha₀ (by norm_num : (0 : ℝ) ≤ 43 / 1000) hφ
  have hnum : (69 / 100 : ℝ) ≤
      ((∑ d ∈ Finset.range 10, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * (43 / 1000))) - 1) / 9 := by
    norm_num [Finset.sum_range_succ, cosTaylor6]
  exact le_trans hnum h

/-- Numeric specialization of `norm_digitFactor10_div9_ge_taylor6` at `B = 1 / 20`. -/
lemma norm_digitFactor10_div9_ge_599_of_le_50 {a₀ : ℕ} (ha₀ : a₀ < 10) {φ : ℝ}
    (hφ : |φ| ≤ 1 / 20) :
    599 / 1000 ≤ ‖digitFactor10 a₀ φ‖ / 9 := by
  have h := norm_digitFactor10_div9_ge_taylor6 ha₀ (by norm_num : (0 : ℝ) ≤ 1 / 20) hφ
  have hnum : (599 / 1000 : ℝ) ≤
      ((∑ d ∈ Finset.range 10, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * (1 / 20))) - 1) / 9 := by
    norm_num [Finset.sum_range_succ, cosTaylor6]
  exact le_trans hnum h

/-- Numeric specialization of `norm_digitFactor10_div9_ge_taylor6` at `B = 57 / 1000`. -/
lemma norm_digitFactor10_div9_ge_497_of_le_57 {a₀ : ℕ} (ha₀ : a₀ < 10) {φ : ℝ}
    (hφ : |φ| ≤ 57 / 1000) :
    497 / 1000 ≤ ‖digitFactor10 a₀ φ‖ / 9 := by
  have h := norm_digitFactor10_div9_ge_taylor6 ha₀ (by norm_num : (0 : ℝ) ≤ 57 / 1000) hφ
  have hnum : (497 / 1000 : ℝ) ≤
      ((∑ d ∈ Finset.range 10, cosTaylor6 (2 * (31416 / 10000) * |(d : ℝ) - 9 / 2| * (57 / 1000))) - 1) / 9 := by
    norm_num [Finset.sum_range_succ, cosTaylor6]
  exact le_trans hnum h

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul]
      have h3 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum _ _ _).symm
      rw [h3]
      ring
    rw [h2]
    ring
  linarith

/-- Uniform 1-step base-10 L1 bound: `∑_{h<10} ‖digitFactor10 a₀ (θ + h/10)‖ / 9 ≤ 311/100`.
Crucially `(311/100)^2 = 9.6721 < 10`, so the L1 exponent `σ₁ = log(311/100)/log 10 < 1/2`. -/
theorem sum_digitFactor10_shift10_le {a₀ : ℕ} (ha₀ : a₀ < 10) (θ : ℝ) :
    ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ / 9 ≤ 311 / 100 := by
  -- Reduce to θ ∈ [0, 1/20] by 1/10-periodicity and evenness.
  suffices hred : ∀ φ : ℝ, 0 ≤ φ → φ ≤ 1 / 20 →
      ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (φ + (h : ℝ) / 10)‖ / 9 ≤ 311 / 100 by
    set m : ℤ := round (10 * θ)
    set ψ : ℝ := θ - (m : ℝ) / 10
    have hψ_abs : |ψ| ≤ 1 / 20 := by
      have hr : |10 * θ - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (10 * θ)
      have h10 : 10 * ψ = 10 * θ - (m : ℝ) := by ring
      have habs10 : 10 * |ψ| = |10 * θ - (m : ℝ)| := by
        rw [← h10, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith
    have hmul : ∀ x : ℝ, ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (x + (h : ℝ) / 10)‖ / 9 =
        (∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (x + (h : ℝ) / 10)‖) * (9 : ℝ)⁻¹ := fun x => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun h _ => div_eq_mul_inv _ _)
    have hshift : ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (θ + (h : ℝ) / 10)‖ / 9 =
        ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (ψ + (h : ℝ) / 10)‖ / 9 := by
      rw [hmul θ, hmul ψ]
      have hθ : θ = ψ + (m : ℝ) / 10 := by simp [ψ]
      rw [hθ, sum_norm_digitFactor10_shift10_add_int_tenth a₀ ψ m]
    rw [hshift]
    rcases le_total 0 ψ with hψ0 | hψ0
    · exact hred ψ hψ0 (by rwa [abs_of_nonneg hψ0] at hψ_abs)
    · have hneg : ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (ψ + (h : ℝ) / 10)‖ / 9 =
          ∑ h ∈ Finset.range 10, ‖digitFactor10 a₀ (-ψ + (h : ℝ) / 10)‖ / 9 := by
        rw [hmul ψ, hmul (-ψ), sum_norm_digitFactor10_shift10_neg a₀ ψ]
      rw [hneg]
      exact hred (-ψ) (by linarith) (by rwa [abs_of_nonpos hψ0] at hψ_abs)
  intro φ hφ0 hφ50
  set f : ℕ → ℝ := fun h => ‖digitFactor10 a₀ (φ + (h : ℝ) / 10)‖ / 9
  have hf_nn : ∀ h, 0 ≤ f h := fun h => by positivity
  have hf_le1 : ∀ h, f h ≤ 1 := fun h =>
    (div_le_one (by norm_num : (0 : ℝ) < 9)).mpr (norm_digitFactor10_le ha₀ _)
  have hparseval : ∑ h ∈ Finset.range 10, (f h) ^ 2 = 10 / 9 :=
    sum_norm_sq_digitFactor10_shift10 ha₀ φ
  by_cases hsplit : φ ≤ 43 / 1000
  · -- Case 1: φ ∈ [0, 43/1000]. Separate h = 0 and apply Cauchy-Schwarz to the remaining 9 terms.
    have hx0_ge : 69 / 100 ≤ f 0 := by
      have h0 : f 0 = ‖digitFactor10 a₀ φ‖ / 9 := by simp [f]
      rw [h0]
      exact norm_digitFactor10_div9_ge_69_of_le_43 ha₀ (by rw [abs_of_nonneg hφ0]; exact hsplit)
    have hsplit_sum : ∑ h ∈ Finset.range 10, f h =
        f 0 + ∑ h ∈ (Finset.range 10).erase 0, f h := by
      exact (Finset.add_sum_erase (Finset.range 10) f (by simp)).symm
    have hsplit_sq : (f 0) ^ 2 + ∑ h ∈ (Finset.range 10).erase 0, (f h) ^ 2 = 10 / 9 := by
      rw [Finset.add_sum_erase (Finset.range 10) (fun h => (f h) ^ 2) (by simp)]
      exact hparseval
    have hcs : (∑ h ∈ (Finset.range 10).erase 0, f h) ^ 2 ≤
        9 * ∑ h ∈ (Finset.range 10).erase 0, (f h) ^ 2 := by
      have hcard : (((Finset.range 10).erase 0).card : ℝ) = 9 := by norm_num
      have h := sq_sum_le_card_mul_sum_sq_real ((Finset.range 10).erase 0) f
      rwa [hcard] at h
    set S := ∑ h ∈ (Finset.range 10).erase 0, f h
    have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun h _ => hf_nn h)
    have hS_sq : S ^ 2 ≤ 10 - 9 * (f 0) ^ 2 := by linarith
    have hx0_le1 : f 0 ≤ 1 := hf_le1 0
    have hrem_nn : 0 ≤ 311 / 100 - f 0 := by linarith
    have hquad : 10 - 9 * (f 0) ^ 2 ≤ (311 / 100 - f 0) ^ 2 := by nlinarith
    have hS_le : S ≤ 311 / 100 - f 0 := by nlinarith
    linarith [hsplit_sum]
  · -- Case 2: φ ∈ (43/1000, 1/20]. Separate h = 0 and h = 9, apply CS to the remaining 8 terms.
    have hx0_ge : 599 / 1000 ≤ f 0 := by
      have h0 : f 0 = ‖digitFactor10 a₀ φ‖ / 9 := by simp [f]
      rw [h0]
      exact norm_digitFactor10_div9_ge_599_of_le_50 ha₀ (by rw [abs_of_nonneg hφ0]; exact hφ50)
    have hx9_ge : 497 / 1000 ≤ f 9 := by
      have h9 : f 9 = ‖digitFactor10 a₀ (φ - 1 / 10)‖ / 9 := by
        simp only [f]
        have hper : φ + ((9 : ℕ) : ℝ) / 10 = (φ - 1 / 10) + (1 : ℤ) := by push_cast; ring
        rw [hper, digitFactor10_periodic]
      rw [h9]
      have habs9 : |φ - 1 / 10| ≤ 57 / 1000 := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact norm_digitFactor10_div9_ge_497_of_le_57 ha₀ habs9
    set E := ((Finset.range 10).erase 0).erase 9
    have hmem9 : (9 : ℕ) ∈ (Finset.range 10).erase 0 := by decide
    have hsplit_sum : ∑ h ∈ Finset.range 10, f h = f 0 + f 9 + ∑ h ∈ E, f h := by
      have h1 := Finset.add_sum_erase (Finset.range 10) f (by simp : 0 ∈ Finset.range 10)
      have h2 := Finset.add_sum_erase ((Finset.range 10).erase 0) f hmem9
      linarith
    have hsplit_sq : (f 0) ^ 2 + (f 9) ^ 2 + ∑ h ∈ E, (f h) ^ 2 = 10 / 9 := by
      have h1 := Finset.add_sum_erase (Finset.range 10) (fun h => (f h) ^ 2)
        (by simp : 0 ∈ Finset.range 10)
      have h2 := Finset.add_sum_erase ((Finset.range 10).erase 0) (fun h => (f h) ^ 2) hmem9
      linarith
    have hcs : (∑ h ∈ E, f h) ^ 2 ≤ 8 * ∑ h ∈ E, (f h) ^ 2 := by
      have hcard : (E.card : ℝ) = 8 := by
        have hc : E.card = 8 := by decide
        exact_mod_cast hc
      have h := sq_sum_le_card_mul_sum_sq_real E f
      rwa [hcard] at h
    set S := ∑ h ∈ E, f h
    have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun h _ => hf_nn h)
    have hS_sq : S ^ 2 ≤ 8 * (10 / 9 - (f 0) ^ 2 - (f 9) ^ 2) := by linarith
    have hx0_le1 : f 0 ≤ 1 := hf_le1 0
    have hx9_le1 : f 9 ≤ 1 := hf_le1 9
    have hrem_nn : 0 ≤ 311 / 100 - f 0 - f 9 := by linarith
    have hquad : 8 * (10 / 9 - (f 0) ^ 2 - (f 9) ^ 2) ≤ (311 / 100 - f 0 - f 9) ^ 2 := by
      set u := f 0 - 599 / 1000
      set v := f 9 - 497 / 1000
      have hu : 0 ≤ u := by dsimp only [u]; linarith
      have hv : 0 ≤ v := by dsimp only [v]; linarith
      have hident :
          (311 / 100 - f 0 - f 9) ^ 2 - 8 * (10 / 9 - (f 0) ^ 2 - (f 9) ^ 2) =
            9 * u ^ 2 + 2 * u * v + 9 * v ^ 2 + (5556 / 1000) * u + (3924 / 1000) * v +
              (124084 / 9000000) := by
        simp only [u, v]; ring
      nlinarith
    have hS_le : S ≤ 311 / 100 - f 0 - f 9 := by nlinarith
    linarith [hsplit_sum]

/-- Multi-step L1 grid bound for `F10 a₀ k`: `∑_{h < 10^k} F10 a₀ k (θ + h/10^k) ≤ (311/100)^k`. -/
theorem sum_F10_grid_le {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) (θ : ℝ) :
    ∑ h ∈ Finset.range (10 ^ k), F10 a₀ k (θ + (h : ℝ) / (10 : ℝ) ^ k) ≤
      (311 / 100 : ℝ) ^ k := by
  induction k generalizing θ with
  | zero =>
    simp [F10, digitSum10_zero]
  | succ k ih =>
    have hsplit : ∑ h ∈ Finset.range (10 ^ (k + 1)),
          F10 a₀ (k + 1) (θ + (h : ℝ) / (10 : ℝ) ^ (k + 1)) =
        ∑ r ∈ Finset.range (10 ^ k), ∑ q ∈ Finset.range 10,
          F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1)) := by
      rw [pow_succ', sum_range_mul_eq, Finset.sum_comm]
    rw [hsplit]
    have hinner : ∀ r ∈ Finset.range (10 ^ k),
        ∑ q ∈ Finset.range 10,
            F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1)) ≤
          (311 / 100 : ℝ) * F10 a₀ k (10 * θ + (r : ℝ) / (10 : ℝ) ^ k) := by
      intro r _
      have hterm : ∀ q ∈ Finset.range 10,
          F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1)) =
            (‖digitFactor10 a₀ ((θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)) + (q : ℝ) / 10)‖ / 9) *
              F10 a₀ k (10 * θ + (r : ℝ) / (10 : ℝ) ^ k) := by
        intro q _
        have harg : θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1) =
            (θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)) + (q : ℝ) / 10 := by
          have hpos : (10 : ℝ) ^ k ≠ 0 := by positivity
          push_cast
          rw [pow_succ']
          field_simp [hpos]
          ring
        rw [harg, F10_succ]
        have h10 : 10 * ((θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)) + (q : ℝ) / 10) =
            (10 * θ + (r : ℝ) / (10 : ℝ) ^ k) + (q : ℤ) := by
          have hpos : (10 : ℝ) ^ k ≠ 0 := by positivity
          push_cast
          rw [pow_succ']
          field_simp [hpos]
        rw [h10, F10_periodic]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_digitFactor10_shift10_le ha₀ (θ + (r : ℝ) / (10 : ℝ) ^ (k + 1)))
        (F10_nonneg a₀ k _)
    calc
      ∑ r ∈ Finset.range (10 ^ k), ∑ q ∈ Finset.range 10,
          F10 a₀ (k + 1) (θ + ((q * 10 ^ k + r : ℕ) : ℝ) / (10 : ℝ) ^ (k + 1))
          ≤ ∑ r ∈ Finset.range (10 ^ k),
              (311 / 100 : ℝ) * F10 a₀ k (10 * θ + (r : ℝ) / (10 : ℝ) ^ k) :=
        Finset.sum_le_sum hinner
      _ = (311 / 100 : ℝ) * ∑ r ∈ Finset.range (10 ^ k),
            F10 a₀ k (10 * θ + (r : ℝ) / (10 : ℝ) ^ k) := by rw [Finset.mul_sum]
      _ ≤ (311 / 100 : ℝ) * (311 / 100 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (ih (10 * θ)) (by norm_num)
      _ = (311 / 100 : ℝ) ^ (k + 1) := by rw [pow_succ']

end ParsevalAndL1Base10

section WellSpacedAndFareyBounds

/-- Exact discrete Fourier interpolation of `digitSum10 a₀ k` from the `10^k`-grid. -/
lemma digitSum10_interp (a₀ k : ℕ) (θ : ℝ) :
    digitSum10 a₀ k θ =
      (1 / ((10 ^ k : ℕ) : ℂ)) *
        ∑ h ∈ Finset.range (10 ^ k),
          (∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (θ - (h : ℝ) / (10 : ℝ) ^ k))) *
            digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
  set N : ℕ := 10 ^ k
  have hNpos : 0 < N := pow_pos (by norm_num) k
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNR : (N : ℝ) = (10 : ℝ) ^ k := by simp [N]
  have hrhs : ∑ h ∈ Finset.range N,
        (∑ m ∈ Finset.range N, e ((m : ℝ) * (θ - (h : ℝ) / (10 : ℝ) ^ k))) *
          digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) =
      ∑ n ∈ digitSet10 a₀ k, ∑ m ∈ Finset.range N,
        e ((m : ℝ) * θ) *
          ∑ h ∈ Finset.range N, e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (h : ℝ) / (N : ℝ)) := by
    unfold digitSum10
    have h1 : ∀ h ∈ Finset.range N,
        (∑ m ∈ Finset.range N, e ((m : ℝ) * (θ - (h : ℝ) / (10 : ℝ) ^ k))) *
            (∑ n ∈ digitSet10 a₀ k, e ((n : ℝ) * ((h : ℝ) / (10 : ℝ) ^ k))) =
          ∑ n ∈ digitSet10 a₀ k, ∑ m ∈ Finset.range N,
            e ((m : ℝ) * θ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (h : ℝ) / (N : ℝ)) := by
      intro h _
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
      rw [← e_add, ← e_add]
      congr 1
      rw [hNR]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
  rw [hrhs]
  have heval : (∑ n ∈ digitSet10 a₀ k, ∑ m ∈ Finset.range N,
        e ((m : ℝ) * θ) *
          ∑ h ∈ Finset.range N, e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (h : ℝ) / (N : ℝ))) =
      ∑ n ∈ digitSet10 a₀ k, (N : ℂ) * e ((n : ℝ) * θ) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_lt : n < N := (mem_digitSet10_iff.mp hn).1
    have hinner : (∑ m ∈ Finset.range N,
          e ((m : ℝ) * θ) *
            ∑ h ∈ Finset.range N, e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (h : ℝ) / (N : ℝ))) =
        ∑ m ∈ Finset.range N, if m = n then (N : ℂ) * e ((n : ℝ) * θ) else 0 := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm_lt : m < N := Finset.mem_range.mp hm
      rw [sum_e_div_eq_ite hNpos ((n : ℤ) - (m : ℤ))]
      have hiff : (N : ℤ) ∣ ((n : ℤ) - (m : ℤ)) ↔ m = n := by
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          subst hq0
          omega
        · intro heq; subst heq; simp
      by_cases hmn : m = n
      · subst hmn; simp [mul_comm]
      · simp [hiff, hmn]
    rw [hinner, Finset.sum_ite_eq' (Finset.range N) n]
    simp [Finset.mem_range.mpr hn_lt]
  rw [heval, ← Finset.mul_sum]
  unfold digitSum10
  field_simp [hNC]
  refine Finset.sum_congr rfl (fun n _ => by congr 1; ring)

/-- Elementary Jordan lower bound `2 * distInt α ≤ |Real.sin (Real.pi * α)|`. -/
lemma two_mul_distInt_le_abs_sin_pi (α : ℝ) :
    2 * distInt α ≤ |Real.sin (Real.pi * α)| := by
  set m : ℤ := round α
  set u : ℝ := α - (m : ℝ)
  have hu : |u| ≤ 1 / 2 := abs_sub_round α
  have hsin : |Real.sin (Real.pi * α)| = Real.sin (Real.pi * |u|) := by
    have hα : Real.pi * α = Real.pi * u + (m : ℝ) * Real.pi := by simp [u]; ring
    rw [hα, Real.sin_add_int_mul_pi]
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [abs_of_nonneg hu0 ▸ hu, Real.pi_pos])
    · rw [abs_of_nonpos hu0, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          mul_neg, Real.sin_neg]
      rw [abs_of_nonpos]
      have hpos : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [abs_of_nonpos hu0 ▸ hu, Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hpos
      linarith
  rw [hsin]
  have hdist : distInt α = |u| := rfl
  rw [hdist]
  have hpi_u : 0 ≤ Real.pi * |u| := by positivity
  have hpi_half : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin hpi_u hpi_half
  have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [hne]
  linarith

/-- Geometric sum bound for `e`: `‖∑_{m < N} e(m α)‖ ≤ min N (1 / (2 * distInt α))` when `distInt α > 0`. -/
lemma norm_geomSum_e_le_inv_distInt (N : ℕ) {α : ℝ} (hα : 0 < distInt α) :
    ‖∑ m ∈ Finset.range N, e ((m : ℝ) * α)‖ ≤ 1 / (2 * distInt α) := by
  have hpow : ∀ m : ℕ, e ((m : ℝ) * α) = (e α) ^ m := fun m => e_mul_nat m α
  simp_rw [hpow]
  have hene : e α ≠ 1 := by
    intro h1
    have hnorm := norm_e_sub_le α 0
    -- Use |e α - 1| = 2 |sin(π α)| >= 4 distInt α > 0
    have hdiff : e α - 1 = e (α / 2) * (2 * Complex.I * Complex.sin (Real.pi * α)) := by
      have ha : e α = e (α / 2) * e (α / 2) := by rw [← e_add]; congr 1; ring
      have hb : (1 : ℂ) = e (α / 2) * e (-(α / 2)) := by rw [← e_add]; simp [e_zero]
      rw [ha, hb, ← mul_sub]
      congr 1
      unfold e
      rw [Complex.sin]
      have h1' : (2 : ℂ) * Real.pi * Complex.I * ((α / 2 : ℝ) : ℂ) =
          (Real.pi * α : ℂ) * Complex.I := by push_cast; ring
      have h2' : (2 : ℂ) * Real.pi * Complex.I * ((-(α / 2) : ℝ) : ℂ) =
          -((Real.pi * α : ℂ) * Complex.I) := by push_cast; ring
      rw [h1', h2']
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [h2i]
      simp [Complex.I_sq]
    have hnz : ‖e α - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hdiff, norm_mul, norm_e, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one] at hnz
    have hsin : ‖Complex.sin ((Real.pi * α : ℝ) : ℂ)‖ = |Real.sin (Real.pi * α)| := by
      rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    have hcast : (Real.pi : ℂ) * (α : ℂ) = ((Real.pi * α : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hsin] at hnz
    have hlb := two_mul_distInt_le_abs_sin_pi α
    linarith
  have hgeom : (∑ m ∈ Finset.range N, (e α) ^ m) * (e α - 1) = (e α) ^ N - 1 :=
    geom_sum_mul (e α) N
  have hnorm_eq : ‖∑ m ∈ Finset.range N, (e α) ^ m‖ * ‖e α - 1‖ = ‖(e α) ^ N - 1‖ := by
    rw [← norm_mul, hgeom]
  have hnum : ‖(e α) ^ N - 1‖ ≤ 2 := by
    calc ‖(e α) ^ N - 1‖ ≤ ‖(e α) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e α‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hden : 4 * distInt α ≤ ‖e α - 1‖ := by
    have hdiff : e α - 1 = e (α / 2) * (2 * Complex.I * Complex.sin (Real.pi * α)) := by
      have ha : e α = e (α / 2) * e (α / 2) := by rw [← e_add]; congr 1; ring
      have hb : (1 : ℂ) = e (α / 2) * e (-(α / 2)) := by rw [← e_add]; simp [e_zero]
      rw [ha, hb, ← mul_sub]
      congr 1
      unfold e
      rw [Complex.sin]
      have h1' : (2 : ℂ) * Real.pi * Complex.I * ((α / 2 : ℝ) : ℂ) =
          (Real.pi * α : ℂ) * Complex.I := by push_cast; ring
      have h2' : (2 : ℂ) * Real.pi * Complex.I * ((-(α / 2) : ℝ) : ℂ) =
          -((Real.pi * α : ℂ) * Complex.I) := by push_cast; ring
      rw [h1', h2']
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [h2i]
      simp [Complex.I_sq]
    rw [hdiff, norm_mul, norm_e, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one]
    have hsin : ‖Complex.sin ((Real.pi * α : ℝ) : ℂ)‖ = |Real.sin (Real.pi * α)| := by
      rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    have hcast : (Real.pi : ℂ) * (α : ℂ) = ((Real.pi * α : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hsin]
    linarith [two_mul_distInt_le_abs_sin_pi α]
  have hden_pos : 0 < ‖e α - 1‖ := by linarith
  have h2d_pos : 0 < 2 * distInt α := by linarith
  rw [le_div_iff₀ h2d_pos]
  nlinarith

/-- Trivial bound `‖∑_{m < N} e(m α)‖ ≤ N`. -/
lemma norm_geomSum_e_le_nat (N : ℕ) (α : ℝ) :
    ‖∑ m ∈ Finset.range N, e ((m : ℝ) * α)‖ ≤ (N : ℝ) := by
  calc ‖∑ m ∈ Finset.range N, e ((m : ℝ) * α)‖
      ≤ ∑ m ∈ Finset.range N, ‖e ((m : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl (fun m _ => norm_e _)
    _ = (N : ℝ) := by simp

/-- Elementary harmonic sum bound `∑_{r=1}^{10^k} 1/r ≤ 1 + 3 * k`. -/
lemma sum_inv_Icc_pow10_le (k : ℕ) :
    ∑ r ∈ Finset.Icc (1 : ℕ) (10 ^ k), (1 : ℝ) / (r : ℝ) ≤ 1 + 3 * (k : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hpow_ge : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    have hpow_le : 10 ^ k ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    have hsplit : Finset.Icc 1 (10 ^ (k + 1)) =
        Finset.Icc 1 (10 ^ k) ∪ Finset.Ioc (10 ^ k) (10 ^ (k + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (10 ^ k)) (Finset.Ioc (10 ^ k) (10 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hr1 hr2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    -- Partition Ioc (10^k) (10^(k+1)) into 9 blocks (m * 10^k, (m+1) * 10^k] for m = 1..9.
    have htail : ∑ r ∈ Finset.Ioc (10 ^ k : ℕ) (10 ^ (k + 1)), (1 : ℝ) / (r : ℝ) ≤ 3 := by
      have hbi : Finset.Ioc (10 ^ k : ℕ) (10 ^ (k + 1)) =
          (Finset.Icc 1 9).biUnion (fun m => Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k)) := by
        ext r
        simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨(r - 1) / 10 ^ k, ⟨?_, ?_⟩, ?_, ?_⟩
          · exact Nat.le_div_iff_mul_le (pow_pos (by norm_num : 0 < 10) k) |>.mpr (by omega)
          · have hlt : (r - 1) / 10 ^ k < 10 :=
              Nat.div_lt_iff_lt_mul (pow_pos (by norm_num : 0 < 10) k) |>.mpr
                (by rw [pow_succ'] at h2; omega)
            omega
          · have hdm := Nat.div_mul_le_self (r - 1) (10 ^ k)
            omega
          · have hlt := Nat.lt_mul_div_succ (r - 1) (pow_pos (by norm_num : 0 < 10) k)
            rw [Nat.mul_comm] at hlt
            omega
        · rintro ⟨m, ⟨hm1, hm9⟩, hlo, hhi⟩
          constructor
          · have : 1 * 10 ^ k ≤ m * 10 ^ k := Nat.mul_le_mul_right _ hm1
            omega
          · have : (m + 1) * 10 ^ k ≤ 10 * 10 ^ k := Nat.mul_le_mul_right _ (by omega)
            rw [pow_succ']
            omega
      have hpw : Set.PairwiseDisjoint (Finset.Icc (1 : ℕ) 9 : Set ℕ)
          (fun m => Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k)) := by
        intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        simp only [Finset.mem_Ioc] at hr₁ hr₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ + 1) * 10 ^ k ≤ m₂ * 10 ^ k := Nat.mul_le_mul_right _ hlt
          omega
        · have : (m₂ + 1) * 10 ^ k ≤ m₁ * 10 ^ k := Nat.mul_le_mul_right _ hgt
          omega
      rw [hbi, Finset.sum_biUnion hpw]
      calc ∑ m ∈ Finset.Icc (1 : ℕ) 9, ∑ r ∈ Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k),
              (1 : ℝ) / (r : ℝ)
          ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 9, (1 : ℝ) / (m : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hmpos : (0 : ℝ) < (m : ℝ) := by
              have : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
              exact_mod_cast this
            have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
            have hterm : ∀ r ∈ Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k),
                (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / ((m : ℝ) * (10 : ℝ) ^ k) := by
              intro r hr
              have hge : (m : ℝ) * (10 : ℝ) ^ k ≤ (r : ℝ) := by
                have := (Finset.mem_Ioc.mp hr).1
                exact_mod_cast le_of_lt this
              exact one_div_le_one_div_of_le (by positivity) hge
            calc ∑ r ∈ Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k), (1 : ℝ) / (r : ℝ)
                ≤ ∑ _r ∈ Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k),
                    (1 : ℝ) / ((m : ℝ) * (10 : ℝ) ^ k) := Finset.sum_le_sum hterm
              _ = (((Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k)).card : ℕ) : ℝ) *
                    ((1 : ℝ) / ((m : ℝ) * (10 : ℝ) ^ k)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (1 : ℝ) / (m : ℝ) := by
                  have hcard : (Finset.Ioc (m * 10 ^ k) ((m + 1) * 10 ^ k)).card = 10 ^ k := by
                    rw [Nat.card_Ioc]
                    have : (m + 1) * 10 ^ k - m * 10 ^ k = 10 ^ k := by
                      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
                    exact this
                  rw [hcard]
                  push_cast
                  field_simp [hmpos.ne', hpow_pos.ne']
        _ ≤ 3 := by
            have h1 : Finset.Icc (1 : ℕ) 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
            rw [h1]
            norm_num
    push_cast
    linarith

/-- Well-spaced geometric sum bound: for `1 / 10^k`-separated points `x i`,
`(1 / 10^k) * ∑ i ∈ S, ‖∑_{m < 10^k} e(m (x i - y))‖ ≤ 4 + 3 * k`. -/
lemma sum_geomSum_e_well_spaced_le {ι : Type*} [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (x : ι → ℝ) (y : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ k ≤ distInt (x i - x j)) :
    ∑ i ∈ S, ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - y))‖ ≤
      (4 + 3 * (k : ℝ)) * (10 : ℝ) ^ k := by
  set N : ℕ := 10 ^ k
  have hNpos : 0 < N := pow_pos (by norm_num) k
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNcast : (N : ℝ) = (10 : ℝ) ^ k := by simp [N]
  -- Bucket each i ∈ S by b(i) = floor(N * fract(x i - y)) ∈ range N.
  set b : ι → ℕ := fun i => Int.toNat (⌊(N : ℝ) * Int.fract (x i - y)⌋)
  have hb_mem : ∀ i, b i ∈ Finset.range N := by
    intro i
    rw [Finset.mem_range]
    have hfl0 : 0 ≤ ⌊(N : ℝ) * Int.fract (x i - y)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg _))
    have hflN : ⌊(N : ℝ) * Int.fract (x i - y)⌋ < (N : ℤ) := by
      rw [Int.floor_lt]
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (x i - y)) hNR
    exact (Int.toNat_lt hfl0).mpr hflN
  have hb_inj : Set.InjOn b S := by
    intro i hi j hj heq
    by_contra hne
    have hsep_ij := hsep i hi j hj hne
    have hfl0_i : 0 ≤ ⌊(N : ℝ) * Int.fract (x i - y)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg _))
    have hfl0_j : 0 ≤ ⌊(N : ℝ) * Int.fract (x j - y)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg _))
    have hci : (b i : ℝ) = (⌊(N : ℝ) * Int.fract (x i - y)⌋ : ℝ) := by
      simp only [b]; exact_mod_cast Int.toNat_of_nonneg hfl0_i
    have hcj : (b j : ℝ) = (⌊(N : ℝ) * Int.fract (x j - y)⌋ : ℝ) := by
      simp only [b]; exact_mod_cast Int.toNat_of_nonneg hfl0_j
    have hi1 : (b i : ℝ) ≤ (N : ℝ) * Int.fract (x i - y) := by rw [hci]; exact Int.floor_le _
    have hi2 : (N : ℝ) * Int.fract (x i - y) < (b i : ℝ) + 1 := by
      rw [hci]; exact Int.lt_floor_add_one _
    have hj1 : (b i : ℝ) ≤ (N : ℝ) * Int.fract (x j - y) := by
      rw [heq, hcj]; exact Int.floor_le _
    have hj2 : (N : ℝ) * Int.fract (x j - y) < (b i : ℝ) + 1 := by
      rw [heq, hcj]; exact Int.lt_floor_add_one _
    have hdiff_lt : |Int.fract (x i - y) - Int.fract (x j - y)| < 1 / (N : ℝ) := by
      rw [abs_lt]
      constructor
      · have : (N : ℝ) * Int.fract (x j - y) < (N : ℝ) * Int.fract (x i - y) + 1 := by linarith
        rw [← mul_lt_mul_iff_left₀ hNR]
        field_simp [hNR.ne']
        linarith
      · have : (N : ℝ) * Int.fract (x i - y) < (N : ℝ) * Int.fract (x j - y) + 1 := by linarith
        rw [← mul_lt_mul_iff_left₀ hNR]
        field_simp [hNR.ne']
        linarith
    have hdist_lt : distInt (x i - x j) < 1 / (N : ℝ) := by
      have hper : x i - x j =
          (Int.fract (x i - y) - Int.fract (x j - y)) +
            ((⌊x i - y⌋ - ⌊x j - y⌋ : ℤ) : ℝ) := by
        simp only [Int.fract, Int.cast_sub]; ring
      rw [hper, distInt_add_int]
      calc distInt (Int.fract (x i - y) - Int.fract (x j - y))
          ≤ |(Int.fract (x i - y) - Int.fract (x j - y)) - ((0 : ℤ) : ℝ)| :=
            distInt_le_abs_sub_int _ 0
        _ = |Int.fract (x i - y) - Int.fract (x j - y)| := by simp
        _ < 1 / (N : ℝ) := hdiff_lt
    rw [hNcast] at hdist_lt
    linarith
  -- Bound each term by a function g(b i) depending only on the bucket index r = b i ∈ range N.
  set g : ℕ → ℝ := fun r =>
    if r = 0 ∨ r + 1 = N then (N : ℝ)
    else (N : ℝ) / (2 * ((min r (N - 1 - r) : ℕ) : ℝ))
  have hterm_le : ∀ i ∈ S,
      ‖∑ m ∈ Finset.range N, e ((m : ℝ) * (x i - y))‖ ≤ g (b i) := by
    intro i _
    by_cases hedge : b i = 0 ∨ b i + 1 = N
    · simp only [g, hedge, ite_true]
      exact norm_geomSum_e_le_nat N _
    · simp only [g, hedge, ite_false]
      push Not at hedge
      have hb_lt : b i < N := Finset.mem_range.mp (hb_mem i)
      have hb_pos : 1 ≤ b i := by omega
      have hsub_pos : 1 ≤ N - 1 - b i := by omega
      set m0 : ℕ := min (b i) (N - 1 - b i)
      have hm0_pos : 1 ≤ m0 := le_min hb_pos hsub_pos
      have hm0R : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0_pos
      have hfl0 : 0 ≤ ⌊(N : ℝ) * Int.fract (x i - y)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg _))
      have hci : (b i : ℝ) = (⌊(N : ℝ) * Int.fract (x i - y)⌋ : ℝ) := by
        simp only [b]; exact_mod_cast Int.toNat_of_nonneg hfl0
      have hi1 : (b i : ℝ) / (N : ℝ) ≤ Int.fract (x i - y) := by
        rw [div_le_iff₀ hNR, hci]; linarith [Int.floor_le ((N : ℝ) * Int.fract (x i - y))]
      have hi2 : Int.fract (x i - y) < ((b i : ℝ) + 1) / (N : ℝ) := by
        rw [lt_div_iff₀ hNR, hci]; linarith [Int.lt_floor_add_one ((N : ℝ) * Int.fract (x i - y))]
      have hdist_ge : (m0 : ℝ) / (N : ℝ) ≤ distInt (x i - y) := by
        have hper : x i - y = Int.fract (x i - y) + (⌊x i - y⌋ : ℤ) := by
          rw [Int.fract]; ring
        rw [hper, distInt_add_int]
        set f := Int.fract (x i - y)
        have hf0 : 0 ≤ f := Int.fract_nonneg _
        have hf1 : f < 1 := Int.fract_lt_one _
        -- distInt f = min f (1 - f) for f ∈ [0, 1).
        have hdist_f : min f (1 - f) ≤ distInt f := by
          unfold distInt
          set q : ℤ := round f
          have hq_cases : q ≤ 0 ∨ 1 ≤ q := by omega
          rcases hq_cases with hq0 | hq1
          · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq0
            have h1 : f ≤ |f - (q : ℝ)| := by
              rw [abs_of_nonneg (by linarith)]; linarith
            exact le_trans (min_le_left _ _) h1
          · have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have h1 : 1 - f ≤ |f - (q : ℝ)| := by
              rw [abs_of_nonpos (by linarith)]; linarith
            exact le_trans (min_le_right _ _) h1
        refine le_trans ?_ hdist_f
        refine le_min ?_ ?_
        · have hm0_le : (m0 : ℝ) ≤ (b i : ℝ) := by exact_mod_cast min_le_left (b i) (N - 1 - b i)
          exact le_trans (div_le_div_of_nonneg_right hm0_le hNR.le) hi1
        · have hm0_le : (m0 : ℝ) ≤ ((N - 1 - b i : ℕ) : ℝ) := by
            exact_mod_cast min_le_right (b i) (N - 1 - b i)
          have hsub_cast : ((N - 1 - b i : ℕ) : ℝ) = (N : ℝ) - 1 - (b i : ℝ) := by
            have hle : b i + 1 ≤ N := by omega
            have h1 : N - 1 - b i = N - (b i + 1) := by omega
            rw [h1, Nat.cast_sub hle]
            push_cast
            ring
          rw [hsub_cast] at hm0_le
          have hle1 : (m0 : ℝ) / (N : ℝ) ≤ ((N : ℝ) - ((b i : ℝ) + 1)) / (N : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hNR.le
            linarith
          have heq1 : ((N : ℝ) - ((b i : ℝ) + 1)) / (N : ℝ) = 1 - ((b i : ℝ) + 1) / (N : ℝ) := by
            field_simp [hNR.ne']
          linarith
      have hdist_pos : 0 < distInt (x i - y) := lt_of_lt_of_le (div_pos hm0R hNR) hdist_ge
      have hinv := norm_geomSum_e_le_inv_distInt N hdist_pos
      refine le_trans hinv ?_
      have h2m : 2 * ((m0 : ℝ) / (N : ℝ)) ≤ 2 * distInt (x i - y) := by linarith
      have hle_div := one_div_le_one_div_of_le (by positivity : 0 < 2 * ((m0 : ℝ) / (N : ℝ))) h2m
      have heq_div : 1 / (2 * ((m0 : ℝ) / (N : ℝ))) = (N : ℝ) / (2 * (m0 : ℝ)) := by
        field_simp [hNR.ne', hm0R.ne']
      linarith
  have hg_nn : ∀ r ∈ Finset.range N, 0 ≤ g r := by
    intro r _
    simp only [g]
    split_ifs <;> positivity
  calc ∑ i ∈ S, ‖∑ m ∈ Finset.range N, e ((m : ℝ) * (x i - y))‖
      ≤ ∑ i ∈ S, g (b i) := Finset.sum_le_sum hterm_le
    _ = ∑ r ∈ S.image b, g r := (Finset.sum_image (fun i hi j hj heq => hb_inj hi hj heq)).symm
    _ ≤ ∑ r ∈ Finset.range N, g r :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr (fun i _ => hb_mem i)) (fun r hr _ => hg_nn r hr)
    _ ≤ (4 + 3 * (k : ℝ)) * (N : ℝ) := by
        -- Split g r: at most 2 edge terms (r = 0 and r = N - 1) contribute ≤ 2 * N.
        -- The interior terms satisfy 1 / min(r, N-1-r) ≤ 1/r + 1/(N-1-r).
        have hpt : ∀ r ∈ Finset.range N,
            g r ≤ (if r = 0 then (N : ℝ) else 0) + (if r + 1 = N then (N : ℝ) else 0) +
              (if 1 ≤ r then (N : ℝ) / (2 * (r : ℝ)) else 0) +
              (if r + 1 < N then (N : ℝ) / (2 * ((N - 1 - r : ℕ) : ℝ)) else 0) := by
          intro r hr
          have hrN : r < N := Finset.mem_range.mp hr
          by_cases h0 : r = 0
          · subst h0
            simp only [g, true_or, ite_true]
            have ha : 0 ≤ (if 0 + 1 = N then (N : ℝ) else 0) := by split_ifs <;> positivity
            have hb : 0 ≤ (if 1 ≤ (0 : ℕ) then (N : ℝ) / (2 * ((0 : ℕ) : ℝ)) else 0) := by
              split_ifs <;> positivity
            have hc : 0 ≤ (if 0 + 1 < N then (N : ℝ) / (2 * ((N - 1 - 0 : ℕ) : ℝ)) else 0) := by
              split_ifs <;> positivity
            linarith
          · by_cases hlast : r + 1 = N
            · simp only [g, hlast, or_true, ite_true, h0, ite_false, zero_add, lt_self_iff_false]
              have hb : 0 ≤ (if 1 ≤ r then (N : ℝ) / (2 * (r : ℝ)) else 0) := by
                split_ifs <;> positivity
              linarith
            · simp only [g, h0, hlast, or_self, ite_false]
              have hr1 : 1 ≤ r := by omega
              have hr2 : r + 1 < N := by omega
              simp only [hr1, hr2, ite_true, zero_add]
              have hsub_pos : (0 : ℝ) < ((N - 1 - r : ℕ) : ℝ) := by
                have : 1 ≤ N - 1 - r := by omega
                exact_mod_cast this
              have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
              rcases le_total r (N - 1 - r) with hle | hle
              · rw [min_eq_left hle]
                have hnn : 0 ≤ (N : ℝ) / (2 * ((N - 1 - r : ℕ) : ℝ)) := by positivity
                linarith
              · rw [min_eq_right hle]
                have hnn : 0 ≤ (N : ℝ) / (2 * (r : ℝ)) := by positivity
                linarith
        have hsum_le := Finset.sum_le_sum hpt
        simp_rw [Finset.sum_add_distrib] at hsum_le
        have hs1 : ∑ r ∈ Finset.range N, (if r = 0 then (N : ℝ) else 0) ≤ (N : ℝ) := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> linarith
        have hs2 : ∑ r ∈ Finset.range N, (if r + 1 = N then (N : ℝ) else 0) ≤ (N : ℝ) := by
          have hsub : ∀ r ∈ Finset.range N,
              (if r + 1 = N then (N : ℝ) else 0) = (if r = N - 1 then (N : ℝ) else 0) := by
            intro r _
            have hiff : r + 1 = N ↔ r = N - 1 := by omega
            simp [hiff]
          rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
          split_ifs <;> linarith
        have hs3 : ∑ r ∈ Finset.range N, (if 1 ≤ r then (N : ℝ) / (2 * (r : ℝ)) else 0) ≤
            ((N : ℝ) / 2) * (1 + 3 * (k : ℝ)) := by
          have hfilt : (Finset.range N).filter (fun r => 1 ≤ r) ⊆ Finset.Icc 1 N := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr ⊢
            omega
          rw [← Finset.sum_filter]
          calc ∑ r ∈ (Finset.range N).filter (fun r => 1 ≤ r), (N : ℝ) / (2 * (r : ℝ))
              ≤ ∑ r ∈ Finset.Icc 1 N, (N : ℝ) / (2 * (r : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hfilt (fun r _ _ => by positivity)
            _ = ((N : ℝ) / 2) * ∑ r ∈ Finset.Icc (1 : ℕ) (10 ^ k), (1 : ℝ) / (r : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => by ring)
            _ ≤ ((N : ℝ) / 2) * (1 + 3 * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_Icc_pow10_le k) (by positivity)
        have hs4 : ∑ r ∈ Finset.range N,
              (if r + 1 < N then (N : ℝ) / (2 * ((N - 1 - r : ℕ) : ℝ)) else 0) ≤
            ((N : ℝ) / 2) * (1 + 3 * (k : ℝ)) := by
          rw [← Finset.sum_filter]
          have hinj : ∀ r₁ ∈ (Finset.range N).filter (fun r => r + 1 < N),
              ∀ r₂ ∈ (Finset.range N).filter (fun r => r + 1 < N),
              N - 1 - r₁ = N - 1 - r₂ → r₁ = r₂ := by
            intro r₁ hr₁ r₂ hr₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
            omega
          have himg : ((Finset.range N).filter (fun r => r + 1 < N)).image (fun r => N - 1 - r) ⊆
              Finset.Icc 1 N := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hr
            simp only [Finset.mem_Icc]
            omega
          calc ∑ r ∈ (Finset.range N).filter (fun r => r + 1 < N),
                  (N : ℝ) / (2 * ((N - 1 - r : ℕ) : ℝ))
              = ∑ u ∈ ((Finset.range N).filter (fun r => r + 1 < N)).image (fun r => N - 1 - r),
                  (N : ℝ) / (2 * (u : ℝ)) :=
                (Finset.sum_image (f := fun u : ℕ => (N : ℝ) / (2 * (u : ℝ)))
                  (g := fun r : ℕ => N - 1 - r)
                  (fun r₁ hr₁ r₂ hr₂ heq =>
                    hinj r₁ (Finset.mem_coe.mp hr₁) r₂ (Finset.mem_coe.mp hr₂) heq)).symm
            _ ≤ ∑ u ∈ Finset.Icc 1 N, (N : ℝ) / (2 * (u : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun u _ _ => by positivity)
            _ = ((N : ℝ) / 2) * ∑ u ∈ Finset.Icc (1 : ℕ) (10 ^ k), (1 : ℝ) / (u : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun u _ => by ring)
            _ ≤ ((N : ℝ) / 2) * (1 + 3 * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_Icc_pow10_le k) (by positivity)
        linarith
    _ = (4 + 3 * (k : ℝ)) * (10 : ℝ) ^ k := by rw [hNcast]

/-- Well-spaced L1 bound for `F10 a₀ k` on any set of points separated by at least `1 / 10^k` mod 1. -/
theorem sum_F10_well_spaced_le {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ k ≤ distInt (x i - x j)) :
    ∑ i ∈ S, F10 a₀ k (x i) ≤ (4 + 3 * (k : ℝ)) * (311 / 100 : ℝ) ^ k := by
  have hNpos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have hpt : ∀ i ∈ S,
      F10 a₀ k (x i) ≤
        (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
    intro i _
    unfold F10
    rw [digitSum10_interp a₀ k (x i), norm_mul, one_div, norm_inv, Complex.norm_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
    have hnorm_sum : ‖∑ h ∈ Finset.range (10 ^ k),
          (∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))) *
            digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖ ≤
        ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            ‖digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ => ?_)
      rw [norm_mul]
    have hdiv9 : ((10 : ℝ) ^ k)⁻¹ *
          (∑ h ∈ Finset.range (10 ^ k),
            ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
              ‖digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖) / (9 : ℝ) ^ k =
        (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            (‖digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖ / (9 : ℝ) ^ k) := by
      rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => by ring)
    rw [← hdiv9]
    refine div_le_div_of_nonneg_right ?_ h9pos.le
    exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
  calc ∑ i ∈ S, F10 a₀ k (x i)
      ≤ ∑ i ∈ S, (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := Finset.sum_le_sum hpt
    _ = (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          (∑ i ∈ S, ‖∑ m ∈ Finset.range (10 ^ k),
              e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖) *
            F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Finset.sum_mul]
    _ ≤ (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ((4 + 3 * (k : ℝ)) * (10 : ℝ) ^ k) * F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (sum_geomSum_e_well_spaced_le k S x ((h : ℝ) / (10 : ℝ) ^ k) hsep)
          (F10_nonneg a₀ k _)
    _ = (4 + 3 * (k : ℝ)) * ∑ h ∈ Finset.range (10 ^ k),
          F10 a₀ k (0 + (h : ℝ) / (10 : ℝ) ^ k) := by
        rw [← Finset.mul_sum]
        simp only [zero_add]
        field_simp [hNpos.ne']
    _ ≤ (4 + 3 * (k : ℝ)) * (311 / 100 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (sum_F10_grid_le ha₀ k 0) (by positivity)

/-- Two distinct reduced fractions `a₁/q₁ ≠ a₂/q₂` with `q₁, q₂ ≤ 2Q` are separated by at least
`1 / (4 Q^2)` modulo 1. -/
lemma distInt_farey_ge {Q q₁ q₂ a₁ a₂ : ℕ}
    (hq₁_pos : 0 < q₁) (hq₂_pos : 0 < q₂) (hq₁ : q₁ ≤ 2 * Q) (hq₂ : q₂ ≤ 2 * Q)
    (ha₁ : a₁ < q₁) (ha₂ : a₂ < q₂) (hc₁ : Nat.Coprime a₁ q₁) (hc₂ : Nat.Coprime a₂ q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) :
    1 / (4 * (Q : ℝ) ^ 2) ≤ distInt ((a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)) := by
  have hQpos : 0 < Q := by omega
  have hq1R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq2R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_pos
  set m : ℤ := round ((a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ))
  have hnum_ne : (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ) ≠ 0 := by
    intro hzero
    -- Since a₁/q₁ ∈ [0, 1) and a₂/q₂ ∈ [0, 1), their difference lies in (-1, 1), so m = 0!
    have hdiff_lt1 : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| < 1 := by
      have h1 : (0 : ℝ) ≤ (a₁ : ℝ) / (q₁ : ℝ) := by positivity
      have h2 : (a₁ : ℝ) / (q₁ : ℝ) < 1 := (div_lt_one hq1R).mpr (by exact_mod_cast ha₁)
      have h3 : (0 : ℝ) ≤ (a₂ : ℝ) / (q₂ : ℝ) := by positivity
      have h4 : (a₂ : ℝ) / (q₂ : ℝ) < 1 := (div_lt_one hq2R).mpr (by exact_mod_cast ha₂)
      rw [abs_lt]; constructor <;> linarith
    have hmulR : ((a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)) - (m : ℝ) = 0 := by
      have hZ : ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ) - (m : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) = 0 := by
        exact_mod_cast hzero
      field_simp [hq1R.ne', hq2R.ne']
      linarith
    have hm0 : m = 0 := by
      have hm_lt : |(m : ℝ)| < 1 := by
        have heq : (m : ℝ) = (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) := by linarith
        rw [heq]; exact hdiff_lt1
      have hm_int : |m| < 1 := by exact_mod_cast hm_lt
      exact Int.abs_lt_one_iff.mp hm_int
    rw [hm0] at hzero
    have hcross : a₁ * q₂ = a₂ * q₁ := by omega
    have hq1_dvd : q₁ ∣ q₂ := by
      have hd : q₁ ∣ a₁ * q₂ := ⟨a₂, by linarith⟩
      exact hc₁.symm.dvd_of_dvd_mul_left hd
    have hq2_dvd : q₂ ∣ q₁ := by
      have hd : q₂ ∣ a₂ * q₁ := ⟨a₁, by linarith⟩
      exact hc₂.symm.dvd_of_dvd_mul_left hd
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
    subst hqeq
    have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hq₁_pos hcross
    exact hne (by rw [haeq])
  have habs_ge1 : (1 : ℝ) ≤
      |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ) - (m : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)| := by
    have hZ : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ)| :=
      Int.one_le_abs hnum_ne
    exact_mod_cast hZ
  have hrew : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) =
      ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ) - (m : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) /
        ((q₁ : ℝ) * (q₂ : ℝ)) := by
    field_simp [hq1R.ne', hq2R.ne']
  unfold distInt
  change 1 / (4 * (Q : ℝ) ^ 2) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) - (m : ℝ)|
  rw [hrew, abs_div, abs_of_pos (mul_pos hq1R hq2R)]
  have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq₁
    have h2 : (q₂ : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq₂
    nlinarith
  calc 1 / (4 * (Q : ℝ) ^ 2)
      ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := one_div_le_one_div_of_le (mul_pos hq1R hq2R) hprod_le
    _ ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ) - (m : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)| /
          ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right habs_ge1 (mul_pos hq1R hq2R).le

/-- Dyadic Farey hybrid bound for `F10 a₀ k`: if `4 * Q^2 ≤ 10^k₁` and `k₁ ≤ k`, then
`∑_{Q < q ≤ 2Q} ∑_{(a,q)=1} F10 a₀ k (a/q) ≤ (4 + 3 * k₁) * (311 / 100)^k₁`. -/
theorem sum_F10_farey_dyadic_le {a₀ k k₁ Q : ℕ} (ha₀ : a₀ < 10)
    (hQ : 1 ≤ Q) (hQ_le : 4 * Q ^ 2 ≤ 10 ^ k₁) (hk₁ : k₁ ≤ k) :
    ∑ q ∈ Finset.Ioc Q (2 * Q),
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      (4 + 3 * (k₁ : ℝ)) * (311 / 100 : ℝ) ^ k₁ := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.Ioc Q (2 * Q)).biUnion
      (fun q => ((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))
  have hsum_eq : ∑ q ∈ Finset.Ioc Q (2 * Q),
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) =
      ∑ p ∈ S, F10 a₀ k ((p.2 : ℝ) / (p.1 : ℝ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq
      exact (Prod.mk.inj heq).2
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  have hprefix : ∑ p ∈ S, F10 a₀ k ((p.2 : ℝ) / (p.1 : ℝ)) ≤
      ∑ p ∈ S, F10 a₀ k₁ ((p.2 : ℝ) / (p.1 : ℝ)) :=
    Finset.sum_le_sum (fun p _ => F10_le_prefix ha₀ hk₁ _)
  refine le_trans hprefix ?_
  refine sum_F10_well_spaced_le ha₀ k₁ S (fun p => (p.2 : ℝ) / (p.1 : ℝ)) ?_
  intro p₁ hp₁ p₂ hp₂ hne
  rcases Finset.mem_biUnion.mp hp₁ with ⟨q₁, hq₁, hp₁'⟩
  rcases Finset.mem_image.mp hp₁' with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_biUnion.mp hp₂ with ⟨q₂, hq₂, hp₂'⟩
  rcases Finset.mem_image.mp hp₂' with ⟨a₂, ha₂, rfl⟩
  simp only [Finset.mem_Ioc] at hq₁ hq₂
  simp only [Finset.mem_filter, Finset.mem_Ioo] at ha₁ ha₂
  have hsep := distInt_farey_ge (Q := Q) (by omega) (by omega) hq₁.2 hq₂.2
    ha₁.1.2 ha₂.1.2 ha₁.2 ha₂.2 hne
  have hpow_ge : 4 * (Q : ℝ) ^ 2 ≤ (10 : ℝ) ^ k₁ := by exact_mod_cast hQ_le
  have hQpos : (0 : ℝ) < 4 * (Q : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    positivity
  exact le_trans (one_div_le_one_div_of_le hQpos hpow_ge) hsep

end WellSpacedAndFareyBounds

end Maynard2019PrimesMissingDecimalDigit
