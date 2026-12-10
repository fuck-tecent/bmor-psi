import Mathlib

/-!
# Hurwitz's Sharp Diophantine Approximation Theorem (1891)

We prove both halves of Hurwitz's theorem:
1. For every irrational `α : ℝ` and every `Q0 : ℕ`, there exist `p : ℤ` and `q : ℕ` with
   `Q0 ≤ q`, `1 ≤ q`, `Int.gcd p q = 1`, and `|α - p / q| < 1 / (√5 * q²)`.
2. For the golden ratio `φ = (1 + √5) / 2` and any `A > √5`, there exists `Q0 : ℕ` such that
   `|φ - p / q| ≥ 1 / (A * q²)` for all `p : ℤ` and `q ≥ max 1 Q0`.
-/

namespace Hurwitz1891

/-- `√5` is irrational (elementary proof via `5 ∣ a² → 5 ∣ a` or `Nat.Prime.irrational_sqrt`). -/
private lemma sqrt_five_irrational : Irrational (Real.sqrt 5) := by
  have hp : Nat.Prime 5 := by norm_num
  simpa using hp.irrational_sqrt

/-- The quadratic norm `p² - p q - q²` never vanishes for `p : ℤ` and `q ≥ 1`. -/
private lemma golden_norm_ne_zero (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
  intro h0
  have hsq : ((2 * p - (q : ℤ) : ℤ) : ℝ) ^ 2 = 5 * ((q : ℝ) ^ 2) := by
    have hz : (2 * p - (q : ℤ)) ^ 2 = 5 * (q : ℤ) ^ 2 := by
      nlinarith
    exact_mod_cast hz
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrat_sq : (((2 * p - (q : ℤ) : ℤ) : ℝ) / (q : ℝ)) ^ 2 = 5 := by
    rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hq_pos.ne')]
  have hsqrt : Real.sqrt 5 = |((2 * p - (q : ℤ) : ℤ) : ℝ) / (q : ℝ)| := by
    rw [← hrat_sq, Real.sqrt_sq_eq_abs]
  have hmem : Real.sqrt 5 ∈ Set.range ((↑) : ℚ → ℝ) := by
    rw [hsqrt]
    refine ⟨|((2 * p - (q : ℤ) : ℚ) / (q : ℚ))|, ?_⟩
    push_cast
    rfl
  exact sqrt_five_irrational hmem

/-- Continued fraction remainders `rem α n`: `rem α 0 = α`, `rem α (n + 1) = (rem α n - ⌊rem α n⌋)⁻¹`. -/
private noncomputable def rem (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (rem α n - (⌊rem α n⌋ : ℝ))⁻¹

private noncomputable def cfA (α : ℝ) (n : ℕ) : ℤ := ⌊rem α n⌋

private noncomputable def cfP (α : ℝ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => cfA α n * cfP α (n + 1) + cfP α n

private noncomputable def cfQ (α : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => cfA α n * cfQ α (n + 1) + cfQ α n

private lemma rem_irrational {α : ℝ} (hα : Irrational α) : ∀ n, Irrational (rem α n)
  | 0 => hα
  | n + 1 => by
    have ih := rem_irrational hα n
    have hsub : Irrational (rem α n - (⌊rem α n⌋ : ℝ)) := ih.sub_intCast ⌊rem α n⌋
    exact hsub.inv

private lemma rem_sub_floor_pos {α : ℝ} (hα : Irrational α) (n : ℕ) :
    0 < rem α n - (⌊rem α n⌋ : ℝ) := by
  have hne : rem α n - (⌊rem α n⌋ : ℝ) ≠ 0 :=
    ((rem_irrational hα n).sub_intCast ⌊rem α n⌋).ne_zero
  have hle : (⌊rem α n⌋ : ℝ) ≤ rem α n := Int.floor_le (rem α n)
  exact lt_of_le_of_ne (sub_nonneg.mpr hle) hne.symm

private lemma rem_sub_floor_lt_one (α : ℝ) (n : ℕ) :
    rem α n - (⌊rem α n⌋ : ℝ) < 1 := by
  have h := Int.lt_floor_add_one (rem α n)
  linarith

private lemma one_lt_rem_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 < rem α (n + 1) := by
  unfold rem
  exact one_lt_inv₀ (rem_sub_floor_pos hα n) |>.mpr (rem_sub_floor_lt_one α n)

private lemma one_le_cfA_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 ≤ cfA α (n + 1) := by
  unfold cfA
  exact Int.le_floor.mpr (by exact_mod_cast (one_lt_rem_succ hα n).le)

private lemma cfQ_nonneg {α : ℝ} (hα : Irrational α) : ∀ n, 0 ≤ cfQ α n
  | 0 => by simp [cfQ]
  | 1 => by simp [cfQ]
  | 2 => by simp [cfQ]
  | n + 3 => by
    have ha : 1 ≤ cfA α (n + 1) := one_le_cfA_succ hα n
    have h1 := cfQ_nonneg hα (n + 2)
    have h2 := cfQ_nonneg hα (n + 1)
    change 0 ≤ cfA α (n + 1) * cfQ α (n + 2) + cfQ α (n + 1)
    nlinarith

private lemma cfQ_pos_of_ge_two {α : ℝ} (hα : Irrational α) : ∀ n, 2 ≤ n → 1 ≤ cfQ α n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [cfQ]
  | n + 3, _ => by
    have ha : 1 ≤ cfA α (n + 1) := one_le_cfA_succ hα n
    have h1 : 1 ≤ cfQ α (n + 2) := cfQ_pos_of_ge_two hα (n + 2) (by omega)
    have h2 : 0 ≤ cfQ α (n + 1) := cfQ_nonneg hα (n + 1)
    change 1 ≤ cfA α (n + 1) * cfQ α (n + 2) + cfQ α (n + 1)
    nlinarith

private lemma cfQ_mono {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    cfQ α (n + 1) ≤ cfQ α (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ha : 1 ≤ cfA α (m + 1) := one_le_cfA_succ hα m
  have h1 : 1 ≤ cfQ α (m + 2) := cfQ_pos_of_ge_two hα (m + 2) (by omega)
  have h2 : 0 ≤ cfQ α (m + 1) := cfQ_nonneg hα (m + 1)
  change cfQ α (m + 2) ≤ cfA α (m + 1) * cfQ α (m + 2) + cfQ α (m + 1)
  nlinarith

private lemma cfQ_even_ge {α : ℝ} (hα : Irrational α) : ∀ m : ℕ, (m + 1 : ℤ) ≤ cfQ α (2 * m + 2)
  | 0 => by simp [cfQ]
  | m + 1 => by
    have ih := cfQ_even_ge hα m
    have ha : 1 ≤ cfA α (2 * m + 2) := one_le_cfA_succ hα (2 * m + 1)
    have hprev : 1 ≤ cfQ α (2 * m + 3) := cfQ_pos_of_ge_two hα (2 * m + 3) (by omega)
    have hstep : cfQ α (2 * (m + 1) + 2) =
        cfA α (2 * m + 2) * cfQ α (2 * m + 3) + cfQ α (2 * m + 2) := rfl
    rw [hstep]
    push_cast
    nlinarith

private lemma cf_det (α : ℝ) : ∀ n : ℕ,
    cfP α (n + 1) * cfQ α n - cfP α n * cfQ α (n + 1) = (-1 : ℤ) ^ n
  | 0 => by simp [cfP, cfQ]
  | n + 1 => by
    have ih := cf_det α n
    change (cfA α n * cfP α (n + 1) + cfP α n) * cfQ α (n + 1) -
        cfP α (n + 1) * (cfA α n * cfQ α (n + 1) + cfQ α n) = (-1 : ℤ) ^ (n + 1)
    rw [pow_succ]
    linarith

private lemma cf_gcd_one {α : ℝ} (hα : Irrational α) (n : ℕ) (hn : 2 ≤ n) :
    Int.gcd (cfP α n) (cfQ α n).toNat = 1 := by
  have hq : 1 ≤ cfQ α n := cfQ_pos_of_ge_two hα n hn
  have hq_cast : ((cfQ α n).toNat : ℤ) = cfQ α n := Int.toNat_of_nonneg (by omega)
  have hdet := cf_det α n
  have hdvd_p : (Int.gcd (cfP α n) (cfQ α n).toNat : ℤ) ∣ cfP α n :=
    Int.gcd_dvd_left (cfP α n) ((cfQ α n).toNat : ℤ)
  have hdvd_q : (Int.gcd (cfP α n) (cfQ α n).toNat : ℤ) ∣ cfQ α n := by
    rw [← hq_cast]
    exact Int.gcd_dvd_right (cfP α n) ((cfQ α n).toNat : ℤ)
  have hdvd_one : (Int.gcd (cfP α n) (cfQ α n).toNat : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd_q _) (dvd_mul_of_dvd_left hdvd_p _)
  have hdvd_abs : (Int.gcd (cfP α n) (cfQ α n).toNat : ℤ) ∣ 1 := by
    rcases Nat.even_or_odd n with hev | hodd
    · rw [hev.neg_one_pow] at hdvd_one; exact hdvd_one
    · rw [hodd.neg_one_pow] at hdvd_one; exact dvd_neg.mp hdvd_one
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd_abs)

private lemma cf_denom_pos {α : ℝ} (hα : Irrational α) :
    ∀ n : ℕ, 0 < rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ)
  | 0 => by simp [cfQ]
  | n + 1 => by
    have hr : 1 < rem α (n + 1) := one_lt_rem_succ hα n
    have hq1 : (1 : ℝ) ≤ (cfQ α (n + 2) : ℝ) := by exact_mod_cast cfQ_pos_of_ge_two hα (n + 2) (by omega)
    have hq0 : (0 : ℝ) ≤ (cfQ α (n + 1) : ℝ) := by exact_mod_cast cfQ_nonneg hα (n + 1)
    nlinarith

private lemma cf_alpha_eq {α : ℝ} (hα : Irrational α) :
    ∀ n : ℕ, α = (rem α n * (cfP α (n + 1) : ℝ) + (cfP α n : ℝ)) /
      (rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ))
  | 0 => by simp [rem, cfP, cfQ]
  | n + 1 => by
    have ih := cf_alpha_eq hα n
    have hr_pos : 0 < rem α (n + 1) := lt_trans zero_lt_one (one_lt_rem_succ hα n)
    have hr_rel : rem α n = (cfA α n : ℝ) + (rem α (n + 1))⁻¹ := by
      change rem α n = (⌊rem α n⌋ : ℝ) + ((rem α n - (⌊rem α n⌋ : ℝ))⁻¹)⁻¹
      rw [inv_inv]
      ring
    have hnum : rem α n * (cfP α (n + 1) : ℝ) + (cfP α n : ℝ) =
        (rem α (n + 1))⁻¹ * (rem α (n + 1) * (cfP α (n + 2) : ℝ) + (cfP α (n + 1) : ℝ)) := by
      have hP : (cfP α (n + 2) : ℝ) = (cfA α n : ℝ) * (cfP α (n + 1) : ℝ) + (cfP α n : ℝ) := by
        change ((cfA α n * cfP α (n + 1) + cfP α n : ℤ) : ℝ) = _
        push_cast; rfl
      rw [hr_rel, hP]
      field_simp [hr_pos.ne']
      ring
    have hden : rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ) =
        (rem α (n + 1))⁻¹ * (rem α (n + 1) * (cfQ α (n + 2) : ℝ) + (cfQ α (n + 1) : ℝ)) := by
      have hQ : (cfQ α (n + 2) : ℝ) = (cfA α n : ℝ) * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ) := by
        change ((cfA α n * cfQ α (n + 1) + cfQ α n : ℤ) : ℝ) = _
        push_cast; rfl
      rw [hr_rel, hQ]
      field_simp [hr_pos.ne']
      ring
    conv_lhs => rw [ih]
    rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hr_pos.ne')]

private lemma cf_error_eq {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    α - (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ) =
      (-1 : ℝ) ^ (n + 1) /
        ((cfQ α (n + 1) : ℝ) * (rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ))) := by
  have hq_pos : (0 : ℝ) < (cfQ α (n + 1) : ℝ) := by
    exact_mod_cast (show 0 < cfQ α (n + 1) by have := cfQ_pos_of_ge_two hα (n + 1) (by omega); omega)
  have hd_pos : 0 < rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ) := cf_denom_pos hα n
  have hdet_r : (cfP α (n + 1) : ℝ) * (cfQ α n : ℝ) - (cfP α n : ℝ) * (cfQ α (n + 1) : ℝ) =
      (-1 : ℝ) ^ n := by
    exact_mod_cast cf_det α n
  have hstep : α - (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ) =
      (rem α n * (cfP α (n + 1) : ℝ) + (cfP α n : ℝ)) /
        (rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ)) -
      (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ) :=
    congrArg (fun x => x - (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ)) (cf_alpha_eq hα n)
  rw [hstep]
  field_simp [hq_pos.ne', hd_pos.ne']
  rw [pow_succ]
  linarith [hdet_r]

private lemma cf_abs_error_sum {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    |α - (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ)| +
      |α - (cfP α (n + 2) : ℝ) / (cfQ α (n + 2) : ℝ)| =
      1 / ((cfQ α (n + 1) : ℝ) * (cfQ α (n + 2) : ℝ)) := by
  set e1 : ℝ := α - (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ)
  set e2 : ℝ := α - (cfP α (n + 2) : ℝ) / (cfQ α (n + 2) : ℝ)
  have hq1 : (0 : ℝ) < (cfQ α (n + 1) : ℝ) := by
    exact_mod_cast (show 0 < cfQ α (n + 1) by have := cfQ_pos_of_ge_two hα (n + 1) (by omega); omega)
  have hq2 : (0 : ℝ) < (cfQ α (n + 2) : ℝ) := by
    exact_mod_cast (show 0 < cfQ α (n + 2) by have := cfQ_pos_of_ge_two hα (n + 2) (by omega); omega)
  have hd1 : 0 < rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ) := cf_denom_pos hα n
  have hd2 : 0 < rem α (n + 1) * (cfQ α (n + 2) : ℝ) + (cfQ α (n + 1) : ℝ) := cf_denom_pos hα (n + 1)
  have he1 : e1 = (-1 : ℝ) ^ (n + 1) / ((cfQ α (n + 1) : ℝ) * (rem α n * (cfQ α (n + 1) : ℝ) + (cfQ α n : ℝ))) :=
    cf_error_eq hα hn
  have he2 : e2 = (-1 : ℝ) ^ (n + 2) / ((cfQ α (n + 2) : ℝ) * (rem α (n + 1) * (cfQ α (n + 2) : ℝ) + (cfQ α (n + 1) : ℝ))) :=
    cf_error_eq hα (by omega)
  have hdiff : e1 - e2 = (cfP α (n + 2) : ℝ) / (cfQ α (n + 2) : ℝ) -
      (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ) := by dsimp only [e1, e2]; ring
  have hdet_r : (cfP α (n + 2) : ℝ) * (cfQ α (n + 1) : ℝ) -
      (cfP α (n + 1) : ℝ) * (cfQ α (n + 2) : ℝ) = (-1 : ℝ) ^ (n + 1) := by
    exact_mod_cast cf_det α (n + 1)
  have hdiff_val : e1 - e2 = (-1 : ℝ) ^ (n + 1) / ((cfQ α (n + 1) : ℝ) * (cfQ α (n + 2) : ℝ)) := by
    rw [hdiff]
    field_simp [hq1.ne', hq2.ne']
    linarith [hdet_r]
  have habs_diff : |e1 - e2| = 1 / ((cfQ α (n + 1) : ℝ) * (cfQ α (n + 2) : ℝ)) := by
    rw [hdiff_val, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hq1 hq2)]
  -- Opposite signs: either `e1 > 0 ∧ e2 < 0` or `e1 < 0 ∧ e2 > 0`
  rcases Nat.even_or_odd (n + 1) with hev | hodd
  · have hp1 : (-1 : ℝ) ^ (n + 1) = 1 := hev.neg_one_pow
    have hp2 : (-1 : ℝ) ^ (n + 2) = -1 := by rw [pow_succ, hp1]; norm_num
    have hpos1 : 0 < e1 := by rw [he1, hp1]; positivity
    have hneg2 : e2 < 0 := by
      rw [he2, hp2]
      exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hq2 hd2)
    rw [abs_of_pos hpos1, abs_of_neg hneg2, ← sub_eq_add_neg, ← abs_of_pos (by linarith : 0 < e1 - e2)]
    exact habs_diff
  · have hp1 : (-1 : ℝ) ^ (n + 1) = -1 := hodd.neg_one_pow
    have hp2 : (-1 : ℝ) ^ (n + 2) = 1 := by rw [pow_succ, hp1]; norm_num
    have hneg1 : e1 < 0 := by
      rw [he1, hp1]
      exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hq1 hd1)
    have hpos2 : 0 < e2 := by rw [he2, hp2]; positivity
    rw [abs_of_neg hneg1, abs_of_pos hpos2, show -e1 + e2 = -(e1 - e2) by ring,
      ← abs_of_neg (by linarith : e1 - e2 < 0)]
    exact habs_diff

private lemma hurwitz_three_consecutive {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    |α - (cfP α (n + 1) : ℝ) / (cfQ α (n + 1) : ℝ)| < 1 / (Real.sqrt 5 * (cfQ α (n + 1) : ℝ) ^ 2) ∨
    |α - (cfP α (n + 2) : ℝ) / (cfQ α (n + 2) : ℝ)| < 1 / (Real.sqrt 5 * (cfQ α (n + 2) : ℝ) ^ 2) ∨
    |α - (cfP α (n + 3) : ℝ) / (cfQ α (n + 3) : ℝ)| < 1 / (Real.sqrt 5 * (cfQ α (n + 3) : ℝ) ^ 2) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2, h3⟩
  set q1 : ℝ := (cfQ α (n + 1) : ℝ)
  set q2 : ℝ := (cfQ α (n + 2) : ℝ)
  set q3 : ℝ := (cfQ α (n + 3) : ℝ)
  have hq1 : 0 < q1 := by
    dsimp only [q1]
    exact_mod_cast (show 0 < cfQ α (n + 1) by have := cfQ_pos_of_ge_two hα (n + 1) (by omega); omega)
  have hq2 : 0 < q2 := by
    dsimp only [q2]
    exact_mod_cast (show 0 < cfQ α (n + 2) by have := cfQ_pos_of_ge_two hα (n + 2) (by omega); omega)
  have hq3 : 0 < q3 := by
    dsimp only [q3]
    exact_mod_cast (show 0 < cfQ α (n + 3) by have := cfQ_pos_of_ge_two hα (n + 3) (by omega); omega)
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum12 := cf_abs_error_sum hα hn
  have hsum23 := cf_abs_error_sum hα (by omega : 1 ≤ n + 1)
  have hineq12 : 1 / (Real.sqrt 5 * q1 ^ 2) + 1 / (Real.sqrt 5 * q2 ^ 2) ≤ 1 / (q1 * q2) := by
    linarith
  have hineq23 : 1 / (Real.sqrt 5 * q2 ^ 2) + 1 / (Real.sqrt 5 * q3 ^ 2) ≤ 1 / (q2 * q3) := by
    linarith
  -- Helper: `1/(√5 x²) + 1/(√5 y²) ≤ 1/(x y)` implies `y / x ≤ (√5 + 1) / 2`
  have hratio_bound : ∀ {x y : ℝ}, 0 < x → 0 < y →
      1 / (Real.sqrt 5 * x ^ 2) + 1 / (Real.sqrt 5 * y ^ 2) ≤ 1 / (x * y) →
      y / x ≤ (Real.sqrt 5 + 1) / 2 := by
    intro x y hx hy hle
    have hmul : y ^ 2 + x ^ 2 ≤ Real.sqrt 5 * x * y := by
      have hpos : 0 < Real.sqrt 5 * x ^ 2 * y ^ 2 := by positivity
      have h1' := mul_le_mul_of_nonneg_right hle hpos.le
      have hl : (1 / (Real.sqrt 5 * x ^ 2) + 1 / (Real.sqrt 5 * y ^ 2)) *
          (Real.sqrt 5 * x ^ 2 * y ^ 2) = y ^ 2 + x ^ 2 := by
        field_simp [hx.ne', hy.ne', hs5_pos.ne']
      have hr : (1 / (x * y)) * (Real.sqrt 5 * x ^ 2 * y ^ 2) = Real.sqrt 5 * x * y := by
        field_simp [hx.ne', hy.ne']
      linarith
    have hquad : (2 * y - Real.sqrt 5 * x) ^ 2 ≤ x ^ 2 := by
      nlinarith [hs5_sq]
    have hlin : 2 * y - Real.sqrt 5 * x ≤ x := by
      nlinarith
    rw [div_le_iff₀ hx]
    linarith
  have hr12 : q2 / q1 ≤ (Real.sqrt 5 + 1) / 2 := hratio_bound hq1 hq2 hineq12
  have hr23 : q3 / q2 ≤ (Real.sqrt 5 + 1) / 2 := hratio_bound hq2 hq3 hineq23
  -- From `q3 = cfA α (n + 1) * q2 + q1 ≥ q2 + q1`
  have hq3_ge : q2 + q1 ≤ q3 := by
    have ha : (1 : ℝ) ≤ (cfA α (n + 1) : ℝ) := by exact_mod_cast one_le_cfA_succ hα n
    have hrec : q3 = (cfA α (n + 1) : ℝ) * q2 + q1 := by
      change ((cfA α (n + 1) * cfQ α (n + 2) + cfQ α (n + 1) : ℤ) : ℝ) = _
      push_cast; rfl
    nlinarith
  have h12_lt : q2 / q1 < (Real.sqrt 5 + 1) / 2 := by
    refine lt_of_le_of_ne hr12 ?_
    intro heq
    have hmem : Real.sqrt 5 ∈ Set.range ((↑) : ℚ → ℝ) := by
      refine ⟨2 * ((cfQ α (n + 2) : ℚ) / (cfQ α (n + 1) : ℚ)) - 1, ?_⟩
      push_cast
      have : (cfQ α (n + 2) : ℝ) / (cfQ α (n + 1) : ℝ) = (Real.sqrt 5 + 1) / 2 := heq
      linarith
    exact sqrt_five_irrational hmem
  have hinv_gt : (Real.sqrt 5 - 1) / 2 < q1 / q2 := by
    have hprod : ((Real.sqrt 5 + 1) / 2) * ((Real.sqrt 5 - 1) / 2) = 1 := by
      nlinarith [hs5_sq]
    have h1' : ((Real.sqrt 5 - 1) / 2) * (q2 / q1) < 1 := by
      have hpos : 0 < (Real.sqrt 5 - 1) / 2 := by nlinarith [hs5_sq, hs5_pos]
      have := mul_lt_mul_of_pos_left h12_lt hpos
      linarith
    have h2' : ((Real.sqrt 5 - 1) / 2) * q2 < q1 := by
      have := mul_lt_mul_of_pos_right h1' hq1
      have hl : ((Real.sqrt 5 - 1) / 2) * (q2 / q1) * q1 = ((Real.sqrt 5 - 1) / 2) * q2 := by
        field_simp [hq1.ne']
      linarith
    exact (lt_div_iff₀ hq2).mpr h2'
  have hr23_gt : (Real.sqrt 5 + 1) / 2 < q3 / q2 := by
    have hge : 1 + q1 / q2 ≤ q3 / q2 := by
      rw [le_div_iff₀ hq2]
      have : (1 + q1 / q2) * q2 = q2 + q1 := by field_simp [hq2.ne']
      linarith
    linarith
  linarith

private lemma hurwitz_part1 :
    ∀ α : ℝ, Irrational α →
      ∀ Q0 : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q0 ≤ q ∧ 1 ≤ q ∧ Int.gcd p q = 1 ∧
        |α - (p : ℝ) / (q : ℝ)| < 1 / (Real.sqrt 5 * ((q : ℝ) ^ 2)) := by
  intro α hα Q0
  let n : ℕ := 2 * Q0 + 1
  have hn : 1 ≤ n := by omega
  have hQ_ge : (Q0 + 1 : ℤ) ≤ cfQ α (n + 1) := by
    have := cfQ_even_ge hα Q0
    have heq : 2 * Q0 + 2 = n + 1 := by omega
    rwa [heq] at this
  have hQ_step1 : cfQ α (n + 1) ≤ cfQ α (n + 2) := cfQ_mono hα hn
  have hQ_step2 : cfQ α (n + 2) ≤ cfQ α (n + 3) := cfQ_mono hα (by omega)
  have hpack : ∀ k : ℕ, n ≤ k →
      |α - (cfP α (k + 1) : ℝ) / (cfQ α (k + 1) : ℝ)| <
        1 / (Real.sqrt 5 * (cfQ α (k + 1) : ℝ) ^ 2) →
      ∃ p : ℤ, ∃ q : ℕ, Q0 ≤ q ∧ 1 ≤ q ∧ Int.gcd p q = 1 ∧
        |α - (p : ℝ) / (q : ℝ)| < 1 / (Real.sqrt 5 * ((q : ℝ) ^ 2)) := by
    intro k hk hlt
    have hqk_ge : (Q0 + 1 : ℤ) ≤ cfQ α (k + 1) := by
      have hmono : ∀ m : ℕ, cfQ α (n + 1) ≤ cfQ α (n + 1 + m) := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ih =>
          have h1 : cfQ α (n + m + 1) ≤ cfQ α (n + m + 2) :=
            cfQ_mono hα (by omega : 1 ≤ n + m)
          have h1' : cfQ α (n + 1 + m) ≤ cfQ α (n + 1 + m + 1) := by
            rwa [show n + m + 1 = n + 1 + m by omega, show n + m + 2 = n + 1 + m + 1 by omega] at h1
          exact ih.trans h1'
      have hsub := hmono (k - n)
      have heq : n + 1 + (k - n) = k + 1 := by omega
      rw [heq] at hsub
      exact hQ_ge.trans hsub
    let q : ℕ := (cfQ α (k + 1)).toNat
    have hq_cast : (q : ℤ) = cfQ α (k + 1) := Int.toNat_of_nonneg (by omega)
    have hq_real : (q : ℝ) = (cfQ α (k + 1) : ℝ) := by exact_mod_cast hq_cast
    refine ⟨cfP α (k + 1), q, by omega, by omega, cf_gcd_one hα (k + 1) (by omega), ?_⟩
    rwa [hq_real]
  rcases hurwitz_three_consecutive hα hn with h1 | h2 | h3
  · exact hpack n le_rfl h1
  · exact hpack (n + 1) (by omega) h2
  · exact hpack (n + 2) (by omega) h3

private lemma hurwitz_part2 :
    ∀ A : ℝ, Real.sqrt 5 < A →
      ∃ Q0 : ℕ, ∀ p : ℤ, ∀ q : ℕ, Q0 ≤ q → 1 ≤ q →
        1 / (A * ((q : ℝ) ^ 2)) ≤ |((1 + Real.sqrt 5) / 2) - (p : ℝ) / (q : ℝ)| := by
  intro A hA
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hA_pos : 0 < A := lt_trans hs5_pos hA
  have hdiff_pos : 0 < A - Real.sqrt 5 := sub_pos.mpr hA
  let Q0 : ℕ := ⌈1 / (A * (A - Real.sqrt 5))⌉₊ + 1
  refine ⟨Q0, fun p q hq_ge hq1 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_gt : 1 / (A * (A - Real.sqrt 5)) < (q : ℝ) := by
    have h1 : 1 / (A * (A - Real.sqrt 5)) ≤ (⌈1 / (A * (A - Real.sqrt 5))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (A * (A - Real.sqrt 5))⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by
      exact_mod_cast hq_ge
    linarith
  have hq_sq_gt : 1 / (A * (A - Real.sqrt 5)) < (q : ℝ) ^ 2 := by
    nlinarith
  have hinv_lt : 1 / (A * (q : ℝ) ^ 2) < A - Real.sqrt 5 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < A * (A - Real.sqrt 5))).mp hq_sq_gt
    linarith
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set φ' : ℝ := (1 - Real.sqrt 5) / 2
  have hconj_lt : |φ' - (p : ℝ) / (q : ℝ)| < A := by
    have htri : |φ' - (p : ℝ) / (q : ℝ)| ≤ |φ - (p : ℝ) / (q : ℝ)| + |φ' - φ| := by
      have : φ' - (p : ℝ) / (q : ℝ) = (φ - (p : ℝ) / (q : ℝ)) + (φ' - φ) := by ring
      rw [this]
      exact abs_add_le _ _
    have hφdiff : |φ' - φ| = Real.sqrt 5 := by
      have : φ' - φ = -Real.sqrt 5 := by dsimp only [φ, φ']; ring
      rw [this, abs_neg, abs_of_pos hs5_pos]
    linarith
  have hprod_ge : 1 / ((q : ℝ) ^ 2) ≤ |φ - (p : ℝ) / (q : ℝ)| * |φ' - (p : ℝ) / (q : ℝ)| := by
    rw [← abs_mul]
    have hfact : (φ - (p : ℝ) / (q : ℝ)) * (φ' - (p : ℝ) / (q : ℝ)) =
        (((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)) / ((q : ℝ) ^ 2) := by
      dsimp only [φ, φ']
      push_cast
      field_simp [hq_pos.ne']
      nlinarith [hs5_sq]
    rw [hfact, abs_div, abs_of_pos (pow_pos hq_pos 2)]
    have hne : p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := golden_norm_ne_zero p q hq1
    have habs_ge1 : (1 : ℝ) ≤ |(((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ))| := by
      have : (1 : ℤ) ≤ |p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2| := Int.one_le_abs hne
      exact_mod_cast this
    exact div_le_div_of_nonneg_right habs_ge1 (sq_nonneg _)
  have hprod_lt : |φ - (p : ℝ) / (q : ℝ)| * |φ' - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ 2) := by
    have h1 : |φ - (p : ℝ) / (q : ℝ)| * |φ' - (p : ℝ) / (q : ℝ)| <
        (1 / (A * (q : ℝ) ^ 2)) * A := by
      refine mul_lt_mul'' hlt hconj_lt (abs_nonneg _) (abs_nonneg _)
    have h2 : (1 / (A * (q : ℝ) ^ 2)) * A = 1 / ((q : ℝ) ^ 2) := by
      field_simp [hA_pos.ne', hq_pos.ne']
    linarith
  linarith

end Hurwitz1891

theorem Conjectures.Goldbach.Hurwitz1891SharpDiophantineApproximationSqrtFive : (letI := Classical.propDecidable;
(∀ α : ℝ, Irrational α →
  ∀ Q0 : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q0 ≤ q ∧ 1 ≤ q ∧ Int.gcd p q = 1 ∧
    |α - (p : ℝ) / (q : ℝ)| < 1 / (Real.sqrt 5 * ((q : ℝ) ^ 2))) ∧
(∀ A : ℝ, Real.sqrt 5 < A →
  ∃ Q0 : ℕ, ∀ p : ℤ, ∀ q : ℕ, Q0 ≤ q → 1 ≤ q →
    1 / (A * ((q : ℝ) ^ 2)) ≤ |((1 + Real.sqrt 5) / 2) - (p : ℝ) / (q : ℝ)|)) := by
  exact ⟨Hurwitz1891.hurwitz_part1, Hurwitz1891.hurwitz_part2⟩
