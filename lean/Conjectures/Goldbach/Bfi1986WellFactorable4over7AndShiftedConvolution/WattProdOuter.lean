import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdCases

/-!
# Smooth-Product Watt Sieve: Range 2 Combined `R`-Sum, Range 2 Outer Sum, and Range 1 Outer Sum

This module provides the outer summation bounds connecting `WattProdBlock` / `WattProdCases` to
the final sieve theorem in `WattProdSieve.lean`:

1. `r2RSummand` and `range2_single_f1_R_sum`: combines `range2_case21_sum`..`range2_case25_sum`
   for a fixed `(T₀, α_R, F₂, M₂, c₀, A₀, σ)` with a uniform polynomial cap `X ≥ 1`.
2. `range2_outer_sum_bound`: sums the 5 terms of `range2_single_f1_R_sum` over
   `(c, b, g, d, a, h_f, δ_f, f₁'', σ)`, closing to `≪ C_c^2 * C_τ^4 * ... * Q' * F * M`.
3. `range1_nonstat_cond` and `range1_outer_sum_bound`: verifies the Range 1 non-stationary
   phase conditions (`1 ≤ T₀ / R`, `4 |Φ_rec| + 8 M |ξ₁| ≤ T₀ / R`, `Q_lev^(δ/2) ≤ T₀ / R`)
   and sums the Range 1 `l = 0` (Ramanujan) + `l ≠ 0` (`(T₀ / R)^(-K)`) bounds over all
   outer indices `(c, b, g, d, a, f₁, f₂, m₂, σ, R)`.
-/

noncomputable section

open scoped BigOperators Classical ComplexConjugate FourierTransform Topology
open Filter MeasureTheory Set Real
open Goldbach.Dyadic2k.HighModulus

namespace Bfi47Spec.Watt

/-! ### 1. Combined Range 2 `R`-Summation (`Cases 2.1–2.5`) -/

/-- Exact `R`-summand produced by `range2_t_poisson_eval` (multiplied by `(T₀ / R) * (1 + α_R * R)^(-5/2)`). -/
def r2RSummand (T₀ α_R F₂ M₂ : ℝ) (c₀ A₀ : ℕ) (σ : ℤ) (R : ℕ) : ℝ :=
  if R = 0 then 0 else
    (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) * (
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
        (Nat.gcd R (A₀ * f₂ * m₂) : ℝ)) +
      (∑' l : ℤ, if l = 0 then (0 : ℝ) else
        (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
            if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) +
      (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
        if h₁ * h₂ ∣ R then
          ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
              if ν ∣ R / (h₁ * h₂) then
                576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (
                  (∑' l : ℤ, if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
                    (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                      (if ((R / (h₁ * h₂) / ν : ℕ) : ℤ) ∣ (l / ((h₁ * h₂ / w : ℕ) : ℤ))
                       then 8 * ((R / (h₁ * h₂) : ℕ) : ℝ) / M₂ else 0)
                   else 0) +
                  (∑' l : ℤ, if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
                    (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                      (2 * (((l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
                   else 0) +
                  (∑ ν₁ ∈ ν.divisors,
                    ∑' l : ℤ, if l ≠ 0 ∧ ((h₁ * h₂ / w : ℕ) : ℤ) ∣ l then
                      (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                        ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                          ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                            let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
                              (l / ((h₁ * h₂ / w : ℕ) : ℤ)) * ((A₀ / h₁ : ℕ) : ℤ) * σ * (ν : ℤ)
                            if N_c ≠ 0 ∧ ((R / (h₁ * h₂) : ℕ) : ℤ) ∣ N_c then
                              (1 + (M₂ * ((ν / ν₁ : ℕ) : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                                (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / ((R / (h₁ * h₂) : ℕ) : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                            else 0
                    else 0))
              else 0
        else 0))

/-- Elementary bound `∑ d ∈ A.divisors, (1 : ℝ) / (d : ℝ)^2 ≤ 2`. -/
theorem sum_divisors_inv_sq_le (A : ℕ) :
    (∑ d ∈ A.divisors, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  · have hsub : A.divisors ⊆ Finset.Icc 1 A := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hA (Nat.mem_divisors.mp hd).1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le A)

/-- Elementary bound `∑ d ∈ A.divisors, (1 : ℝ) / (d : ℝ) ≤ (A.divisors.card : ℝ)`. -/
theorem sum_divisors_inv_le_card (A : ℕ) :
    (∑ d ∈ A.divisors, (1 : ℝ) / (d : ℝ)) ≤ (A.divisors.card : ℝ) := by
  calc (∑ d ∈ A.divisors, (1 : ℝ) / (d : ℝ))
      ≤ ∑ _d ∈ A.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd =>
        div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_mem_divisors hd) (Nat.cast_nonneg d)
    _ = (A.divisors.card : ℝ) := by simp

private theorem r2_consolidate_5 {T₀ α_R F₂ M₂ X η C_τ : ℝ} {A₀ : ℕ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hX : 1 ≤ X) (hA₀_X : (A₀ : ℝ) ≤ X) (hF₂_X : F₂ ≤ X) (hM₂_X : M₂ ≤ X)
    (hη : 0 < η) (hC_τ : 0 < C_τ) (hCτ1 : 1 ≤ C_τ)
    (hlog_maxα : 3 + Real.log (max 1 α_R⁻¹) ≤ 3 + 2 * Real.log (2 * X)) :
    4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) * T₀ * F₂ * M₂ +
      528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * F₂ * M₂ +
      (160579584 * C_τ ^ 2 * (2 * X ^ 3) ^ η * (1 + Real.log (2 * X)) * (F₂ / α_R) +
        80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * (F₂ * M₂ / α_R) +
        2720000000000 * C_τ ^ 3 * (1536 * X ^ 21) ^ η * (1 + Real.log (2 * X)) * (1 / α_R ^ 2)) ≤
      3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) *
        (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hX_pow_mono : ∀ a b : ℕ, a ≤ b → X ^ a ≤ X ^ b := fun _ _ hab => pow_le_pow_right₀ hX hab
  set M_unif : ℝ := 3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X))
  have hC13 : C_τ ≤ C_τ ^ 3 := by
    calc C_τ = C_τ ^ 1 := (pow_one C_τ).symm
      _ ≤ C_τ ^ 3 := pow_le_pow_right₀ hCτ1 (by omega)
  have hC23 : C_τ ^ 2 ≤ C_τ ^ 3 := pow_le_pow_right₀ hCτ1 (by omega)
  have hlog1 : 1 ≤ 3 + 2 * Real.log (2 * X) := by linarith
  have hlog2 : 1 + Real.log (2 * X) ≤ 3 + 2 * Real.log (2 * X) := by linarith
  have hX21 : (0 : ℝ) ≤ X ^ 21 := by positivity
  have h21_le : 4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) * T₀ * F₂ * M₂ ≤
      M_unif * (T₀ * F₂ * M₂) := by
    have hr : (4 * (A₀ : ℝ) * F₂ * M₂) ^ η ≤ (2000 * X ^ 21) ^ η := by
      refine Real.rpow_le_rpow (by positivity) ?_ hη.le
      calc 4 * (A₀ : ℝ) * F₂ * M₂
          ≤ 4 * X * X * X := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA₀_X (by norm_num)) hF₂_X hF₂.le (by positivity)) hM₂_X hM₂.le (by positivity)
        _ = 4 * X ^ 3 := by ring
        _ ≤ 2000 * X ^ 21 := mul_le_mul (by norm_num) (hX_pow_mono 3 21 (by omega)) (by positivity) (by norm_num)
    have hcoeff : 4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) ≤
        3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) :=
      mul_le_mul (mul_le_mul (mul_le_mul (by norm_num) hC13 hC_τ.le (by norm_num)) hr (by positivity) (by positivity))
        hlog_maxα (by linarith [Real.log_nonneg (le_max_left (1 : ℝ) α_R⁻¹)]) (by positivity)
    unfold M_unif
    calc 4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) * T₀ * F₂ * M₂
        = (4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹))) * (T₀ * F₂ * M₂) := by ring
      _ ≤ (3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X))) * (T₀ * F₂ * M₂) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h22_le : 528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * F₂ * M₂ ≤ M_unif * (F₂ * M₂) := by
    have hr : (2 * (A₀ : ℝ) * F₂) ^ (2 * η) ≤ (2000 * X ^ 21) ^ η := by
      rw [show (2 * η : ℝ) = ((2 : ℕ) : ℝ) * η by norm_num, Real.rpow_mul (by positivity), Real.rpow_natCast]
      refine Real.rpow_le_rpow (by positivity) ?_ hη.le
      have h1 : 2 * (A₀ : ℝ) * F₂ ≤ 2 * X * X :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA₀_X (by norm_num)) hF₂_X hF₂.le (by positivity)
      calc (2 * (A₀ : ℝ) * F₂) ^ 2 ≤ (2 * X * X) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * X ^ 4 := by ring
        _ ≤ 2000 * X ^ 21 := mul_le_mul (by norm_num) (hX_pow_mono 4 21 (by omega)) (by positivity) (by norm_num)
    have hcoeff : 528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * 1 ≤
        3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) :=
      mul_le_mul (mul_le_mul (mul_le_mul (by norm_num) hC23 (by positivity) (by norm_num)) hr (by positivity) (by positivity))
        hlog1 (by norm_num) (by positivity)
    unfold M_unif
    calc 528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * F₂ * M₂
        = (528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * 1) * (F₂ * M₂) := by ring
      _ ≤ (3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X))) * (F₂ * M₂) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h23_le : 160579584 * C_τ ^ 2 * (2 * X ^ 3) ^ η * (1 + Real.log (2 * X)) * (F₂ / α_R) ≤ M_unif * (F₂ / α_R) := by
    have hr : (2 * X ^ 3) ^ η ≤ (2000 * X ^ 21) ^ η :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul (by norm_num) (hX_pow_mono 3 21 (by omega)) (by positivity) (by norm_num)) hη.le
    have hcoeff : 160579584 * C_τ ^ 2 * (2 * X ^ 3) ^ η * (1 + Real.log (2 * X)) ≤
        3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) :=
      mul_le_mul (mul_le_mul (mul_le_mul (by norm_num) hC23 (by positivity) (by norm_num)) hr (by positivity) (by positivity))
        hlog2 (by linarith) (by positivity)
    unfold M_unif; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h24_le : 80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * (F₂ * M₂ / α_R) ≤ M_unif * (F₂ * M₂ / α_R) := by
    have hr : (16 * X ^ 10) ^ η ≤ (2000 * X ^ 21) ^ η :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul (by norm_num) (hX_pow_mono 10 21 (by omega)) (by positivity) (by norm_num)) hη.le
    have hcoeff : 80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * 1 ≤
        3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hr (by positivity) (by positivity))
        hlog1 (by norm_num) (by positivity)
    unfold M_unif
    calc 80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * (F₂ * M₂ / α_R)
        = (80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * 1) * (F₂ * M₂ / α_R) := by ring
      _ ≤ (3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X))) * (F₂ * M₂ / α_R) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h25_le : 2720000000000 * C_τ ^ 3 * (1536 * X ^ 21) ^ η * (1 + Real.log (2 * X)) * (1 / α_R ^ 2) ≤
      M_unif * (1 / α_R ^ 2) := by
    have hr : (1536 * X ^ 21) ^ η ≤ (2000 * X ^ 21) ^ η :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) hX21) hη.le
    have hcoeff : 2720000000000 * C_τ ^ 3 * (1536 * X ^ 21) ^ η * (1 + Real.log (2 * X)) ≤
        3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hr (by positivity) (by positivity))
        hlog2 (by linarith) (by positivity)
    unfold M_unif; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  calc _ ≤ M_unif * (T₀ * F₂ * M₂) + M_unif * (F₂ * M₂) + (M_unif * (F₂ / α_R) + M_unif * (F₂ * M₂ / α_R) + M_unif * (1 / α_R ^ 2)) :=
        by exact add_le_add (add_le_add h21_le h22_le) (add_le_add (add_le_add h23_le h24_le) h25_le)
    _ = M_unif * (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) := by ring

/-- Combined Range 2 `R`-summation (`Cases 2.1–2.5`) for a single tuple `(T₀, α_R, F₂, M₂, c₀, A₀, σ)`. -/
theorem range2_single_f1_R_sum {T₀ α_R F₂ M₂ X : ℝ} {c₀ A₀ : ℕ} {σ : ℤ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hc₀ : 1 ≤ c₀) (hA₀ : 1 ≤ A₀) (hσ : |σ| = 1)
    (hX : 1 ≤ X) (hA₀_X : (A₀ : ℝ) ≤ X) (hF₂_X : F₂ ≤ X) (hM₂_X : M₂ ≤ X)
    (hc₀_X : (c₀ : ℝ) ≤ X ^ 2) (hT₀_X : T₀⁻¹ ≤ X) (hα_X : α_R⁻¹ ≤ X ^ 2)
    (hF₂inv_X : F₂⁻¹ ≤ X) (hM₂inv_X : M₂⁻¹ ≤ X)
    {η C_τ : ℝ} (hη : 0 < η) (hη12 : 3 * η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    Summable (r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ) ∧
      (∑' R : ℕ, r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ R) ≤
        3000000000000 * C_τ ^ 3 * (2000 * X ^ 21) ^ η * (3 + 2 * Real.log (2 * X)) *
          (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hCτ1 : 1 ≤ C_τ := by
    have h1 := hτ 1 le_rfl
    simpa using h1
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog_maxα : 3 + Real.log (max 1 α_R⁻¹) ≤ 3 + 2 * Real.log (2 * X) := by
    have h1 : max 1 α_R⁻¹ ≤ (2 * X) ^ 2 := max_le (by nlinarith) (by nlinarith)
    have h2 : Real.log (max 1 α_R⁻¹) ≤ Real.log ((2 * X) ^ 2) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
    rw [Real.log_pow, Nat.cast_ofNat] at h2; linarith
  have hmaxT : max 1 T₀⁻¹ ≤ X := max_le hX hT₀_X
  have hmaxM : max 1 M₂⁻¹ ≤ X := max_le hX hM₂inv_X
  have hmaxF : max 1 F₂⁻¹ ≤ X := max_le hX hF₂inv_X
  have hmaxα : max 1 α_R⁻¹ ≤ X ^ 2 := max_le (by nlinarith) hα_X
  have hX_pow_mono (a b : ℕ) (hab : a ≤ b) : X ^ a ≤ X ^ b := pow_le_pow_right₀ hX hab
  obtain ⟨hs21, hb21⟩ := range2_case21_sum hT₀ hα hF₂ hM₂ hA₀ hη hC_τ hτ
  obtain ⟨hs22, hb22⟩ := range2_case22_sum hT₀ hα hF₂ hM₂ hA₀ hη hC_τ hτ
  let F23 (h₁ h₂ w ν R : ℕ) : ℝ :=
    if R ≠ 0 ∧ h₁ * h₂ ∣ R ∧ ν ∣ R / (h₁ * h₂) then
      let R' := R / (h₁ * h₂); let h_l := h₁ * h₂ / w
      (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
        (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
          ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (if ((R' / ν : ℕ) : ℤ) ∣ (l / (h_l : ℤ)) then 8 * (R' : ℝ) / M₂ else 0)
          else 0
    else 0
  let F24 (h₁ h₂ w ν R : ℕ) : ℝ :=
    if R ≠ 0 ∧ h₁ * h₂ ∣ R ∧ ν ∣ R / (h₁ * h₂) then
      let h_l := h₁ * h₂ / w; let B_f := A₀ / h₁
      (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
        (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
          ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (2 * (((l / (h_l : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
          else 0
    else 0
  let F25 (h₁ h₂ w ν ν₁ R : ℕ) : ℝ :=
    if R ≠ 0 ∧ h₁ * h₂ ∣ R ∧ ν ∣ R / (h₁ * h₂) then
      let R' := R / (h₁ * h₂); let h_l := h₁ * h₂ / w; let B_f := A₀ / h₁; let ν₂ := ν / ν₁
      (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
        (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
          ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                  let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                    (l / (h_l : ℤ)) * (B_f : ℤ) * σ * (ν : ℤ)
                  if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                    (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                      (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                  else 0
          else 0
    else 0
  have h23_per (h₁ : ℕ) (hh₁ : h₁ ∈ A₀.divisors) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊)
      (w : ℕ) (hw : w ∈ (h₁ * h₂).divisors) (ν : ℕ) (hν : ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊) :
      Summable (F23 h₁ h₂ w ν) ∧
        (∑' R : ℕ, F23 h₁ h₂ w ν R) ≤ 80289792 * F₂ / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ)) :=
    range2_case23_sum hT₀ hα hF₂ hM₂ (Nat.pos_of_mem_divisors hh₁) (Finset.mem_Icc.mp hh₂).1
      (Nat.mem_divisors.mp hw).1 (Finset.mem_Icc.mp hν).1
  have h24_per (h₁ : ℕ) (hh₁ : h₁ ∈ A₀.divisors) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊)
      (w : ℕ) (hw : w ∈ (h₁ * h₂).divisors) (ν : ℕ) (hν : ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊) :
      Summable (F24 h₁ h₂ w ν) ∧
        (∑' R : ℕ, F24 h₁ h₂ w ν R) ≤
          20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ) ^ 2) := by
    have hh₁_pos : 1 ≤ h₁ := Nat.pos_of_mem_divisors hh₁
    have hh₁_dvd : h₁ ∣ A₀ := (Nat.mem_divisors.mp hh₁).1
    have hBf_pos : 1 ≤ A₀ / h₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hh₁_dvd) hh₁_pos
    have hh₂_pos : 1 ≤ h₂ := (Finset.mem_Icc.mp hh₂).1
    have hν_pos : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
    obtain ⟨hs, hb⟩ := range2_case24_sum (B_f := A₀ / h₁) hT₀ hα hF₂ hM₂ hh₁_pos hh₂_pos
      (Nat.mem_divisors.mp hw).1 hν_pos hBf_pos hη (by linarith) hC_τ hτ
    refine ⟨hs, hb.trans ?_⟩
    have hh₂_le : (h₂ : ℝ) ≤ 2 * X :=
      ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₂).2).trans (by linarith)
    have hν_le : (ν : ℝ) ≤ 2 * X := by
      have h1 : (ν : ℝ) ≤ 2 * F₂ / (h₂ : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hν).2
      have hh₂1 : (1 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast hh₂_pos
      have h2 : 2 * F₂ / (h₂ : ℝ) ≤ 2 * F₂ := div_le_self (by positivity) hh₂1
      linarith
    have hBhν : (((A₀ / h₁ : ℕ) : ℝ) * ((h₁ * h₂ : ℕ) : ℝ) * (ν : ℝ) ^ 2) ≤ 8 * X ^ 4 := by
      have heq : ((A₀ / h₁ : ℕ) : ℝ) * ((h₁ * h₂ : ℕ) : ℝ) = (A₀ : ℝ) * (h₂ : ℝ) := by
        have hnat : (A₀ / h₁) * (h₁ * h₂) = A₀ * h₂ := by
          rw [← mul_assoc, mul_comm (A₀ / h₁) h₁, Nat.mul_div_cancel' hh₁_dvd]
        exact_mod_cast hnat
      rw [heq]
      calc (A₀ : ℝ) * (h₂ : ℝ) * (ν : ℝ) ^ 2 ≤ X * (2 * X) * (2 * X) ^ 2 := by gcongr
        _ = 8 * X ^ 4 := by ring
    have hprod_rpow : (((A₀ / h₁ : ℕ) : ℝ) * ((h₁ * h₂ : ℕ) : ℝ) * (ν : ℝ) ^ 2) ^ η *
        (max 1 T₀⁻¹) ^ η * (max 1 α_R⁻¹) ^ η ≤ (8 * X ^ 7) ^ η := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hη.le
      calc (((A₀ / h₁ : ℕ) : ℝ) * ((h₁ * h₂ : ℕ) : ℝ) * (ν : ℝ) ^ 2) * max 1 T₀⁻¹ * max 1 α_R⁻¹
          ≤ (8 * X ^ 4) * X * X ^ 2 := by gcongr
        _ = 8 * X ^ 7 := by ring
    have hdiv_eq : 20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ) ^ 2) =
        20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂) / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ) ^ 2) := by ring
    rw [hdiv_eq]
    have hmul : 20072448 * C_τ * (((A₀ / h₁ : ℕ) : ℝ) * ((h₁ * h₂ : ℕ) : ℝ) * (ν : ℝ) ^ 2) ^ η *
        (max 1 T₀⁻¹) ^ η * (max 1 α_R⁻¹) ^ η =
        20072448 * C_τ * ((((A₀ / h₁ : ℕ) : ℝ) * ((h₁ * h₂ : ℕ) : ℝ) * (ν : ℝ) ^ 2) ^ η *
          (max 1 T₀⁻¹) ^ η * (max 1 α_R⁻¹) ^ η) := by ring
    rw [hmul]; gcongr
  have h25_per (h₁ : ℕ) (hh₁ : h₁ ∈ A₀.divisors) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊)
      (w : ℕ) (hw : w ∈ (h₁ * h₂).divisors) (ν : ℕ) (hν : ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊)
      (ν₁ : ℕ) (hν₁ : ν₁ ∈ ν.divisors) :
      Summable (F25 h₁ h₂ w ν ν₁) ∧
        (∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R) ≤
          680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) / ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ)) := by
    have hh₁_pos : 1 ≤ h₁ := Nat.pos_of_mem_divisors hh₁
    have hh₁_dvd : h₁ ∣ A₀ := (Nat.mem_divisors.mp hh₁).1
    have hBf_pos : 1 ≤ A₀ / h₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hh₁_dvd) hh₁_pos
    have hh₂_pos : 1 ≤ h₂ := (Finset.mem_Icc.mp hh₂).1
    have hν_pos : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
    obtain ⟨hs, hb⟩ := range2_case25_sum (c₀ := c₀) (B_f := A₀ / h₁) (σ := σ) hT₀ hα hF₂ hM₂
      hh₁_pos hh₂_pos (Nat.mem_divisors.mp hw).1 hν_pos (Nat.mem_divisors.mp hν₁).1
      hc₀ hBf_pos hσ hη hη12 hC_τ hτ
    refine ⟨hs, hb.trans ?_⟩
    have hh₁_le : (h₁ : ℝ) ≤ X := (show (h₁ : ℝ) ≤ (A₀ : ℝ) by exact_mod_cast Nat.le_of_dvd (by omega) hh₁_dvd).trans hA₀_X
    have hBf_le : ((A₀ / h₁ : ℕ) : ℝ) ≤ X :=
      (show ((A₀ / h₁ : ℕ) : ℝ) ≤ (A₀ : ℝ) by exact_mod_cast Nat.div_le_self A₀ h₁).trans hA₀_X
    have hh₂_le : (h₂ : ℝ) ≤ 2 * X :=
      ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₂).2).trans (by linarith)
    have hν_le : (ν : ℝ) ≤ 2 * X := by
      have h1 : (ν : ℝ) ≤ 2 * F₂ / (h₂ : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hν).2
      have h2 : 2 * F₂ / (h₂ : ℝ) ≤ 2 * F₂ := div_le_self (by positivity) (by exact_mod_cast hh₂_pos)
      linarith
    have hw_le : (w : ℝ) ≤ 2 * X ^ 2 := by
      have h1 : (w : ℝ) ≤ ((h₁ * h₂ : ℕ) : ℝ) :=
        by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hh₁_pos hh₂_pos) (Nat.mem_divisors.mp hw).1
      rw [Nat.cast_mul] at h1
      calc (w : ℝ) ≤ (h₁ : ℝ) * (h₂ : ℝ) := h1
        _ ≤ X * (2 * X) := by gcongr
        _ = 2 * X ^ 2 := by ring
    have hf1 : (ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ)) ≤ 6 * X ^ 5 := by
      have h1 : (w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ) ≤ 2 * X ^ 2 * X ^ 2 + X := by gcongr
      have h2 : X ≤ X ^ 4 := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 4 := hX_pow_mono 1 4 (by omega)
      calc (ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ))
          ≤ (2 * X) * (3 * X ^ 4) := by gcongr; linarith
        _ = 6 * X ^ 5 := by ring
    have hf2 : 2 * (w : ℝ) * max 1 T₀⁻¹ ≤ 4 * X ^ 3 := by
      calc 2 * (w : ℝ) * max 1 T₀⁻¹ ≤ 2 * (2 * X ^ 2) * X := by gcongr
        _ = 4 * X ^ 3 := by ring
    have hf3 : 2 * max 1 M₂⁻¹ ≤ 2 * X := by linarith
    have hf4 : 2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹ ≤ 8 * X ^ 3 := by
      calc 2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹ ≤ 2 * (2 * X) * (2 * X) * X := by gcongr
        _ = 8 * X ^ 3 := by ring
    have hf5 : (max 1 α_R⁻¹) ^ (3 * η) ≤ (X ^ 6) ^ η := by
      have hpow : (max 1 α_R⁻¹) ^ 3 ≤ X ^ 6 := by
        calc (max 1 α_R⁻¹) ^ 3 ≤ (X ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hmaxα 3
          _ = X ^ 6 := by ring
      rw [show (3 * η : ℝ) = ((3 : ℕ) : ℝ) * η by norm_num, Real.rpow_mul (by positivity),
        Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hpow hη.le
    have hprod5 :
        ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ))) ^ η *
          (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * (2 * max 1 M₂⁻¹) ^ η *
          (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * (max 1 α_R⁻¹) ^ (3 * η) ≤ (384 * X ^ 18) ^ η := by
      have h4 := Real.rpow_le_rpow (by positivity) (show ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ))) *
        (2 * (w : ℝ) * max 1 T₀⁻¹) * (2 * max 1 M₂⁻¹) * (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ≤
        (6 * X ^ 5) * (4 * X ^ 3) * (2 * X) * (8 * X ^ 3) by gcongr) hη.le
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h4
      have h384 : (6 * X ^ 5) * (4 * X ^ 3) * (2 * X) * (8 * X ^ 3) = 384 * X ^ 12 := by ring
      rw [h384] at h4
      calc _ ≤ (384 * X ^ 12) ^ η * (X ^ 6) ^ η := mul_le_mul h4 hf5 (by positivity) (by positivity)
        _ = (384 * X ^ 18) ^ η := by rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    have hdiv_eq : 680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) / ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ)) =
        680000000000 * C_τ * (384 * X ^ 18) ^ η / (α_R ^ 2 * (h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ)) := by ring
    rw [hdiv_eq]
    have hmul : 680000000000 * C_τ *
          ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ))) ^ η *
          (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * (2 * max 1 M₂⁻¹) ^ η *
          (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * (max 1 α_R⁻¹) ^ (3 * η) =
        680000000000 * C_τ * (((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + ((A₀ / h₁ : ℕ) : ℝ))) ^ η *
          (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * (2 * max 1 M₂⁻¹) ^ η *
          (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * (max 1 α_R⁻¹) ^ (3 * η)) := by ring
    rw [hmul]; gcongr
  have hr2_eq (R : ℕ) :
      r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ R =
        (if R = 0 then (0 : ℝ) else (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊, (Nat.gcd R (A₀ * f₂ * m₂) : ℝ)) +
        (if R = 0 then (0 : ℝ) else (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          ∑' l : ℤ, if l = 0 then (0 : ℝ) else (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) +
        ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
          ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
            (F23 h₁ h₂ w ν R + F24 h₁ h₂ w ν R + ∑ ν₁ ∈ ν.divisors, F25 h₁ h₂ w ν ν₁ R) := by
    unfold r2RSummand F23 F24 F25
    by_cases hR : R = 0
    · simp [hR]
    · simp only [ite_eq_right hR, mul_add]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases hdvd : h₁ * h₂ ∣ R
      · rw [ite_eq_left hdvd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
        by_cases hνd : ν ∣ R / (h₁ * h₂)
        · rw [ite_eq_left hνd, ite_eq_left ⟨hR, hdvd, hνd⟩, ite_eq_left ⟨hR, hdvd, hνd⟩]
          have hcond : R ≠ 0 ∧ h₁ * h₂ ∣ R ∧ ν ∣ R / (h₁ * h₂) := ⟨hR, hdvd, hνd⟩
          simp_rw [ite_eq_left hcond]
          rw [← Finset.mul_sum]; ring
        · have hnot : ¬ (R ≠ 0 ∧ h₁ * h₂ ∣ R ∧ ν ∣ R / (h₁ * h₂)) := fun h => hνd h.2.2
          rw [ite_eq_right hνd, mul_zero, ite_eq_right hnot, ite_eq_right hnot, zero_add, zero_add]
          exact (Finset.sum_eq_zero fun ν₁ _ => ite_eq_right hnot).symm
      · rw [ite_eq_right hdvd, mul_zero]
        exact (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun ν _ => by
          have hnot : ¬ (R ≠ 0 ∧ h₁ * h₂ ∣ R ∧ ν ∣ R / (h₁ * h₂)) := fun h => hdvd h.2.1
          rw [ite_eq_right hnot, ite_eq_right hnot, zero_add, zero_add]
          exact Finset.sum_eq_zero fun ν₁ _ => ite_eq_right hnot).symm
  have hs_tail : Summable (fun R : ℕ => ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
      ∑ w ∈ (h₁ * h₂).divisors, ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
        (F23 h₁ h₂ w ν R + F24 h₁ h₂ w ν R + ∑ ν₁ ∈ ν.divisors, F25 h₁ h₂ w ν ν₁ R)) :=
    summable_sum fun h₁ hh₁ => summable_sum fun h₂ hh₂ => summable_sum fun w hw => summable_sum fun ν hν =>
      ((h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1.add (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1).add
        (summable_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1)
  have hs_all : Summable (r2RSummand T₀ α_R F₂ M₂ c₀ A₀ σ) :=
    ((hs21.add hs22).add hs_tail).congr fun R => (hr2_eq R).symm
  refine ⟨hs_all, ?_⟩
  rw [tsum_congr hr2_eq, Summable.tsum_add (hs21.add hs22) hs_tail, Summable.tsum_add hs21 hs22]
  have hτ_A0 : (A₀.divisors.card : ℝ) ≤ C_τ * X ^ η :=
    (hτ A₀ hA₀).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hA₀_X hη.le) hC_τ.le)
  have hτ_h (h₁ : ℕ) (hh₁ : h₁ ∈ A₀.divisors) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊) :
      ((h₁ * h₂).divisors.card : ℝ) ≤ C_τ * (2 * X ^ 2) ^ η := by
    have hh₁_pos : 1 ≤ h₁ := Nat.pos_of_mem_divisors hh₁
    have hh₂_pos : 1 ≤ h₂ := (Finset.mem_Icc.mp hh₂).1
    have h1 : (h₁ : ℝ) ≤ X := (show (h₁ : ℝ) ≤ (A₀ : ℝ) by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hh₁).1).trans hA₀_X
    have h2 : (h₂ : ℝ) ≤ 2 * X := ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₂).2).trans (by linarith)
    have hle : ((h₁ * h₂ : ℕ) : ℝ) ≤ 2 * X ^ 2 := by rw [Nat.cast_mul]; calc (h₁ : ℝ) * (h₂ : ℝ) ≤ X * (2 * X) := by gcongr
      _ = 2 * X ^ 2 := by ring
    exact (hτ _ (Nat.mul_pos hh₁_pos hh₂_pos)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hη.le) hC_τ.le)
  have hlog_nu (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊) :
      (∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, (1 : ℝ) / (ν : ℝ)) ≤ 1 + Real.log (2 * X) := by
    refine (sum_inv_Icc_le _).trans ?_
    have hh₂1 : (1 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh₂).1
    have hfl : ((⌊2 * F₂ / (h₂ : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 * X :=
      (Nat.floor_le (by positivity)).trans ((div_le_self (by positivity) hh₂1).trans (by linarith))
    have hm : max 1 ((⌊2 * F₂ / (h₂ : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 * X := max_le (by linarith) hfl
    have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hm
    linarith
  have htail_sum :
      (∑' R : ℕ, ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
          ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
            (F23 h₁ h₂ w ν R + F24 h₁ h₂ w ν R + ∑ ν₁ ∈ ν.divisors, F25 h₁ h₂ w ν ν₁ R)) ≤
        160579584 * C_τ ^ 2 * (2 * X ^ 3) ^ η * (1 + Real.log (2 * X)) * (F₂ / α_R) +
        80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * (F₂ * M₂ / α_R) +
        2720000000000 * C_τ ^ 3 * (1536 * X ^ 21) ^ η * (1 + Real.log (2 * X)) * (1 / α_R ^ 2) := by
    have hpush :
        (∑' R : ℕ, ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
              (F23 h₁ h₂ w ν R + F24 h₁ h₂ w ν R + ∑ ν₁ ∈ ν.divisors, F25 h₁ h₂ w ν ν₁ R)) =
          (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F23 h₁ h₂ w ν R) +
          (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F24 h₁ h₂ w ν R) +
          (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑ ν₁ ∈ ν.divisors, ∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R) := by
      rw [Summable.tsum_finsetSum fun h₁ hh₁ => summable_sum fun h₂ hh₂ => summable_sum fun w hw => summable_sum fun ν hν =>
        ((h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1.add (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1).add
          (summable_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1)]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      rw [Summable.tsum_finsetSum fun h₂ hh₂ => summable_sum fun w hw => summable_sum fun ν hν =>
        ((h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1.add (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1).add
          (summable_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1)]
      refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
      rw [Summable.tsum_finsetSum fun w hw => summable_sum fun ν hν =>
        ((h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1.add (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1).add
          (summable_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Summable.tsum_finsetSum fun ν hν =>
        ((h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1.add (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1).add
          (summable_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1)]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hs25 := summable_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1
      rw [Summable.tsum_add ((h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1.add (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1) hs25,
        Summable.tsum_add (h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).1 (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).1,
        Summable.tsum_finsetSum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).1]
    rw [hpush]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have h1 : (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
          ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F23 h₁ h₂ w ν R) ≤
          ∑ h₁ ∈ A₀.divisors, (1 / (h₁ : ℝ)) *
            (80289792 * (F₂ / α_R) * C_τ * (2 * X ^ 2) ^ η * (1 + Real.log (2 * X)) * 2) := by
        refine Finset.sum_le_sum fun h₁ hh₁ => ?_
        have hh₂_sum : (∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F23 h₁ h₂ w ν R) ≤
            ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (1 / (h₂ : ℝ) ^ 2) *
              ((1 / (h₁ : ℝ)) * (80289792 * (F₂ / α_R) * C_τ * (2 * X ^ 2) ^ η * (1 + Real.log (2 * X)))) := by
          refine Finset.sum_le_sum fun h₂ hh₂ => ?_
          have hw_sum : (∑ w ∈ (h₁ * h₂).divisors, ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F23 h₁ h₂ w ν R) ≤
              ∑ _w ∈ (h₁ * h₂).divisors, ((80289792 * (F₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2)) * (1 + Real.log (2 * X))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hν_le : (∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F23 h₁ h₂ w ν R) ≤
                (80289792 * (F₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2)) * ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, (1 : ℝ) / (ν : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun ν hν => (h23_per h₁ hh₁ h₂ hh₂ w hw ν hν).2.trans_eq (by ring)
            exact hν_le.trans (mul_le_mul_of_nonneg_left (hlog_nu h₂ hh₂) (by positivity))
          refine hw_sum.trans ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc ((h₁ * h₂).divisors.card : ℝ) * ((80289792 * (F₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2)) * (1 + Real.log (2 * X)))
              ≤ (C_τ * (2 * X ^ 2) ^ η) * ((80289792 * (F₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2)) * (1 + Real.log (2 * X))) := by
                gcongr; exact hτ_h h₁ hh₁ h₂ hh₂
            _ = _ := by ring
        refine hh₂_sum.trans ?_
        rw [← Finset.sum_mul]
        calc (∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (1 : ℝ) / (h₂ : ℝ) ^ 2) * _
            ≤ 2 * _ := mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le _) (by positivity)
          _ = _ := by ring
      refine h1.trans ?_
      rw [← Finset.sum_mul]
      calc (∑ h₁ ∈ A₀.divisors, (1 : ℝ) / (h₁ : ℝ)) * _
          ≤ (A₀.divisors.card : ℝ) * _ := mul_le_mul_of_nonneg_right (sum_divisors_inv_le_card A₀) (by positivity)
        _ ≤ (C_τ * X ^ η) * _ := mul_le_mul_of_nonneg_right hτ_A0 (by positivity)
        _ = 160579584 * C_τ ^ 2 * (X ^ η * (2 * X ^ 2) ^ η) * (1 + Real.log (2 * X)) * (F₂ / α_R) := by ring
        _ = 160579584 * C_τ ^ 2 * (2 * X ^ 3) ^ η * (1 + Real.log (2 * X)) * (F₂ / α_R) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 3; ring
    · have h1 : (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
          ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F24 h₁ h₂ w ν R) ≤
          ∑ h₁ ∈ A₀.divisors, (1 / (h₁ : ℝ)) *
            (20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂ / α_R) * C_τ * (2 * X ^ 2) ^ η * 2 * 2) := by
        refine Finset.sum_le_sum fun h₁ hh₁ => ?_
        have hh₂_sum : (∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F24 h₁ h₂ w ν R) ≤
            ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (1 / (h₂ : ℝ) ^ 2) *
              ((1 / (h₁ : ℝ)) * (20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂ / α_R) * C_τ * (2 * X ^ 2) ^ η * 2)) := by
          refine Finset.sum_le_sum fun h₂ hh₂ => ?_
          have hw_sum : (∑ w ∈ (h₁ * h₂).divisors, ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F24 h₁ h₂ w ν R) ≤
              ∑ _w ∈ (h₁ * h₂).divisors,
                ((20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2)) * 2) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hν_le : (∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑' R : ℕ, F24 h₁ h₂ w ν R) ≤
                (20072448 * C_τ * (8 * X ^ 7) ^ η * (F₂ * M₂ / α_R) / ((h₁ : ℝ) * (h₂ : ℝ) ^ 2)) *
                  ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, (1 : ℝ) / (ν : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun ν hν => (h24_per h₁ hh₁ h₂ hh₂ w hw ν hν).2.trans_eq (by ring)
            exact hν_le.trans (mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le _) (by positivity))
          refine hw_sum.trans ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc ((h₁ * h₂).divisors.card : ℝ) * _ ≤ (C_τ * (2 * X ^ 2) ^ η) * _ := by gcongr; exact hτ_h h₁ hh₁ h₂ hh₂
            _ = _ := by ring
        refine hh₂_sum.trans ?_
        rw [← Finset.sum_mul]
        calc (∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (1 : ℝ) / (h₂ : ℝ) ^ 2) * _
            ≤ 2 * _ := mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le _) (by positivity)
          _ = _ := by ring
      refine h1.trans ?_
      rw [← Finset.sum_mul]
      calc (∑ h₁ ∈ A₀.divisors, (1 : ℝ) / (h₁ : ℝ)) * _
          ≤ (A₀.divisors.card : ℝ) * _ := mul_le_mul_of_nonneg_right (sum_divisors_inv_le_card A₀) (by positivity)
        _ ≤ (C_τ * X ^ η) * _ := mul_le_mul_of_nonneg_right hτ_A0 (by positivity)
        _ = 80289792 * C_τ ^ 3 * (X ^ η * (8 * X ^ 7) ^ η * (2 * X ^ 2) ^ η) * (F₂ * M₂ / α_R) := by ring
        _ = 80289792 * C_τ ^ 3 * (16 * X ^ 10) ^ η * (F₂ * M₂ / α_R) := by
            rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
            congr 2; ring
    · have h1 : (∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
          ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑ ν₁ ∈ ν.divisors, ∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R) ≤
          ∑ h₁ ∈ A₀.divisors, (1 / (h₁ : ℝ) ^ 2) *
            (680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) * C_τ * (2 * X) ^ η *
              (1 + Real.log (2 * X)) * C_τ * (2 * X ^ 2) ^ η * 2) := by
        refine Finset.sum_le_sum fun h₁ hh₁ => ?_
        have hh₂_sum : (∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ w ∈ (h₁ * h₂).divisors,
            ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑ ν₁ ∈ ν.divisors, ∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R) ≤
            ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (1 / (h₂ : ℝ) ^ 2) *
              ((1 / (h₁ : ℝ) ^ 2) * (680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) *
                C_τ * (2 * X) ^ η * (1 + Real.log (2 * X)) * C_τ * (2 * X ^ 2) ^ η)) := by
          refine Finset.sum_le_sum fun h₂ hh₂ => ?_
          have hw_sum : (∑ w ∈ (h₁ * h₂).divisors, ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
              ∑ ν₁ ∈ ν.divisors, ∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R) ≤
              ∑ _w ∈ (h₁ * h₂).divisors,
                ((680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) * C_τ * (2 * X) ^ η /
                  ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2)) * (1 + Real.log (2 * X))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hν_le : (∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, ∑ ν₁ ∈ ν.divisors, ∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R) ≤
                (680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) * C_τ * (2 * X) ^ η /
                  ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2)) * ∑ ν ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊, (1 : ℝ) / (ν : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun ν hν => ?_
              have hν_pos : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
              have hh₂1 : (1 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh₂).1
              have hν_leX : (ν : ℝ) ≤ 2 * X :=
                ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hν).2).trans
                  ((div_le_self (by positivity) hh₂1).trans (by linarith))
              have hτ_ν : (ν.divisors.card : ℝ) ≤ C_τ * (2 * X) ^ η :=
                (hτ ν hν_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hν_leX hη.le) hC_τ.le)
              calc (∑ ν₁ ∈ ν.divisors, ∑' R : ℕ, F25 h₁ h₂ w ν ν₁ R)
                  ≤ ∑ _ν₁ ∈ ν.divisors, (680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) /
                      ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ))) :=
                    Finset.sum_le_sum fun ν₁ hν₁ => (h25_per h₁ hh₁ h₂ hh₂ w hw ν hν ν₁ hν₁).2
                _ = (ν.divisors.card : ℝ) * (680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) /
                      ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ))) := by simp
                _ ≤ (C_τ * (2 * X) ^ η) * (680000000000 * C_τ * (384 * X ^ 18) ^ η * (1 / α_R ^ 2) /
                      ((h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ))) := by gcongr
                _ = _ := by ring
            exact hν_le.trans (mul_le_mul_of_nonneg_left (hlog_nu h₂ hh₂) (by positivity))
          refine hw_sum.trans ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc ((h₁ * h₂).divisors.card : ℝ) * _ ≤ (C_τ * (2 * X ^ 2) ^ η) * _ := by gcongr; exact hτ_h h₁ hh₁ h₂ hh₂
            _ = _ := by ring
        refine hh₂_sum.trans ?_
        rw [← Finset.sum_mul]
        calc (∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (1 : ℝ) / (h₂ : ℝ) ^ 2) * _
            ≤ 2 * _ := mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le _) (by positivity)
          _ = _ := by ring
      refine h1.trans ?_
      rw [← Finset.sum_mul]
      calc (∑ h₁ ∈ A₀.divisors, (1 : ℝ) / (h₁ : ℝ) ^ 2) * _
          ≤ 2 * _ := mul_le_mul_of_nonneg_right (sum_divisors_inv_sq_le A₀) (by positivity)
        _ = 2720000000000 * C_τ ^ 3 * ((384 * X ^ 18) ^ η * (2 * X) ^ η * (2 * X ^ 2) ^ η) *
              (1 + Real.log (2 * X)) * (1 / α_R ^ 2) := by ring
        _ = 2720000000000 * C_τ ^ 3 * (1536 * X ^ 21) ^ η * (1 + Real.log (2 * X)) * (1 / α_R ^ 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
            congr 3; ring
  exact (add_le_add (add_le_add hb21 hb22) htail_sum).trans
    (r2_consolidate_5 hT₀ hα hF₂ hM₂ hX hA₀_X hF₂_X hM₂_X hη hC_τ hCτ1 hlog_maxα)

/-! ### 2. Range 2 Outer Summation Over `(c, b, g, d, a, h_f, δ_f, f₁'', σ)` -/

private theorem r2_outer_c_sum {C₀ : ℕ} {F M Q' Y₁ C_c : ℝ}
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hY₁ : 1 ≤ Y₁)
    (hFM : F * M ≤ Q') (hFY₁ : F * Y₁ ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hC₀ : (C₀ : ℝ) ≤ C_c * F * M * Y₁ / Q') :
    (∑ c ∈ Finset.Icc 1 C₀,
      (4 * F ^ 2 * M ^ 2 / (c : ℝ) + 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ)) +
        4 * F ^ 2 + 4 * F ^ 2 * M + 4 * (c : ℝ) * Q' * F / M)) ≤
      32 * C_c ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
  have hlogC1 : 1 ≤ 1 + Real.log (max 1 (C₀ : ℝ)) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (C₀ : ℝ))]
  have hCc12 : C_c ≤ C_c ^ 2 := by nlinarith
  have hCc_ge1 : 1 ≤ C_c ^ 2 := by nlinarith
  have hcard_C : (Finset.Icc 1 C₀).card = C₀ := by rw [Nat.card_Icc]; omega
  have hinv_c : (∑ c ∈ Finset.Icc 1 C₀, (1 : ℝ) / (c : ℝ)) ≤ 1 + Real.log (max 1 (C₀ : ℝ)) := sum_inv_Icc_le C₀
  have hsum_id_c : (∑ c ∈ Finset.Icc 1 C₀, (c : ℝ)) ≤ (C₀ : ℝ) ^ 2 := by
    calc (∑ c ∈ Finset.Icc 1 C₀, (c : ℝ))
        ≤ ∑ _c ∈ Finset.Icc 1 C₀, (C₀ : ℝ) := Finset.sum_le_sum fun c hc => by exact_mod_cast (Finset.mem_Icc.mp hc).2
      _ = (C₀ : ℝ) ^ 2 := by simp [hcard_C, sq]
  have hc1 : (∑ c ∈ Finset.Icc 1 C₀, 4 * F ^ 2 * M ^ 2 / (c : ℝ)) ≤
      4 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
    have hrew : (∑ c ∈ Finset.Icc 1 C₀, 4 * F ^ 2 * M ^ 2 / (c : ℝ)) =
        (4 * F ^ 2 * M ^ 2) * ∑ c ∈ Finset.Icc 1 C₀, (1 : ℝ) / (c : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrew]
    have hFM2 : F ^ 2 * M ^ 2 ≤ Q' * F * M := by
      calc F ^ 2 * M ^ 2 = (F * M) * (F * M) := by ring
        _ ≤ Q' * (F * M) := mul_le_mul_of_nonneg_right hFM (by positivity)
        _ = Q' * F * M := by ring
    calc (4 * F ^ 2 * M ^ 2) * ∑ c ∈ Finset.Icc 1 C₀, (1 : ℝ) / (c : ℝ)
        ≤ (4 * (Q' * F * M)) * (1 + Real.log (max 1 (C₀ : ℝ))) :=
          mul_le_mul (by linarith) hinv_c (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have hc2 : (∑ c ∈ Finset.Icc 1 C₀, 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ))) ≤
      4 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
    have hrew : (∑ c ∈ Finset.Icc 1 C₀, 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ))) =
        (4 * F ^ 2 * M ^ 2 / Q') * ∑ c ∈ Finset.Icc 1 C₀, (1 : ℝ) / (c : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrew]
    have hle : 4 * F ^ 2 * M ^ 2 / Q' ≤ 4 * (Q' * F * M) := by
      have h1 : F ^ 2 * M ^ 2 / Q' ≤ F ^ 2 * M ^ 2 := div_le_self (by positivity) hQ'
      have h2 : F ^ 2 * M ^ 2 ≤ Q' * F * M := by
        calc F ^ 2 * M ^ 2 = (F * M) * (F * M) := by ring
          _ ≤ Q' * (F * M) := mul_le_mul_of_nonneg_right hFM (by positivity)
          _ = Q' * F * M := by ring
      calc 4 * F ^ 2 * M ^ 2 / Q' = 4 * (F ^ 2 * M ^ 2 / Q') := by ring
        _ ≤ 4 * (Q' * F * M) := by linarith
    calc (4 * F ^ 2 * M ^ 2 / Q') * ∑ c ∈ Finset.Icc 1 C₀, (1 : ℝ) / (c : ℝ)
        ≤ (4 * (Q' * F * M)) * (1 + Real.log (max 1 (C₀ : ℝ))) :=
          mul_le_mul hle hinv_c (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have hc3 : (∑ _c ∈ Finset.Icc 1 C₀, 4 * F ^ 2) ≤ 4 * C_c * (Q' * F * M) := by
    simp only [Finset.sum_const, hcard_C, nsmul_eq_mul]
    have hFY_div : F * Y₁ / Q' ≤ 1 := (div_le_one (by linarith)).mpr hFY₁
    have hF_div : F / Q' ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (C₀ : ℝ) * (4 * F ^ 2) ≤ (C_c * F * M * Y₁ / Q') * (4 * F ^ 2) := by gcongr
      _ = 4 * C_c * (F * Y₁ / Q') * (F / Q') * (Q' * F * M) := by field_simp [(by linarith : Q' ≠ 0)]
      _ ≤ 4 * C_c * 1 * 1 * (Q' * F * M) := by gcongr
      _ = 4 * C_c * (Q' * F * M) := by ring
  have hc4 : (∑ _c ∈ Finset.Icc 1 C₀, 4 * F ^ 2 * M) ≤ 4 * C_c * (Q' * F * M) := by
    simp only [Finset.sum_const, hcard_C, nsmul_eq_mul]
    have hFY_div : F * Y₁ / Q' ≤ 1 := (div_le_one (by linarith)).mpr hFY₁
    have hFM_div : F * M / Q' ≤ 1 := (div_le_one (by linarith)).mpr hFM
    calc (C₀ : ℝ) * (4 * F ^ 2 * M) ≤ (C_c * F * M * Y₁ / Q') * (4 * F ^ 2 * M) := by gcongr
      _ = 4 * C_c * (F * Y₁ / Q') * (F * M / Q') * (Q' * F * M) := by field_simp [(by linarith : Q' ≠ 0)]
      _ ≤ 4 * C_c * 1 * 1 * (Q' * F * M) := by gcongr
      _ = 4 * C_c * (Q' * F * M) := by ring
  have hc5 : (∑ c ∈ Finset.Icc 1 C₀, 4 * (c : ℝ) * Q' * F / M) ≤ 4 * C_c ^ 2 * (Q' * F * M) := by
    have hrew : (∑ c ∈ Finset.Icc 1 C₀, 4 * (c : ℝ) * Q' * F / M) =
        (4 * Q' * F / M) * ∑ c ∈ Finset.Icc 1 C₀, (c : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrew]
    have hFY_div : (F * Y₁ / Q') ^ 2 ≤ 1 := by
      have h1 : F * Y₁ / Q' ≤ 1 := (div_le_one (by linarith)).mpr hFY₁
      nlinarith [div_nonneg (by positivity : 0 ≤ F * Y₁) (by linarith : 0 ≤ Q')]
    calc (4 * Q' * F / M) * ∑ c ∈ Finset.Icc 1 C₀, (c : ℝ)
        ≤ (4 * Q' * F / M) * (C₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum_id_c (by positivity)
      _ ≤ (4 * Q' * F / M) * (C_c * F * M * Y₁ / Q') ^ 2 := by gcongr
      _ = 4 * C_c ^ 2 * (F * Y₁ / Q') ^ 2 * (Q' * F * M) := by
          field_simp [(by linarith : Q' ≠ 0), (by linarith : M ≠ 0)]
      _ ≤ 4 * C_c ^ 2 * 1 * (Q' * F * M) := by gcongr
      _ = 4 * C_c ^ 2 * (Q' * F * M) := by ring
  simp only [Finset.sum_add_distrib]
  have hQFM_nn : 0 ≤ Q' * F * M := by positivity
  set L_C : ℝ := 1 + Real.log (max 1 (C₀ : ℝ))
  have h12 : 4 * L_C * (Q' * F * M) ≤ 4 * C_c ^ 2 * L_C * (Q' * F * M) := by
    have := mul_le_mul_of_nonneg_right hCc_ge1 (mul_nonneg (by positivity : 0 ≤ 4 * L_C) hQFM_nn)
    linarith
  have h34 : 4 * C_c * (Q' * F * M) ≤ 4 * C_c ^ 2 * L_C * (Q' * F * M) := by
    have hle' : C_c ≤ C_c ^ 2 * L_C := hCc12.trans (le_mul_of_one_le_right (by positivity) hlogC1)
    have := mul_le_mul_of_nonneg_right hle' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hQFM_nn)
    linarith
  have h5' : 4 * C_c ^ 2 * (Q' * F * M) ≤ 4 * C_c ^ 2 * L_C * (Q' * F * M) := by
    have := mul_le_mul_of_nonneg_right hlogC1 (mul_nonneg (by positivity : 0 ≤ 4 * C_c ^ 2) hQFM_nn)
    linarith
  have htot := add_le_add (add_le_add (add_le_add (add_le_add hc1 hc2) hc3) hc4) hc5
  have hpos : 0 ≤ C_c ^ 2 * L_C * (Q' * F * M) := by positivity
  linarith

/-- Exact outer summation of the 5 terms from `range2_single_f1_R_sum` over all Range 2 indices
`(c, b, g, d, a, h_f, δ_f, f₁'', σ)`. -/
theorem range2_outer_sum_bound {d_s C₀ : ℕ} {F M Q' Y₁ Q_lev C_c η C_τ : ℝ}
    (hd_s : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hY₁ : 1 ≤ Y₁)
    (hQlev : Q_lev = (d_s : ℝ) * Q') (hFM : F * M ≤ Q') (hFY₁ : F * Y₁ ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hC₀ : (C₀ : ℝ) ≤ C_c * F * M * Y₁ / Q')
    (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    (∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
      ∑ d ∈ g.divisors,
        let h_g := g / d
        let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
        ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
          let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
          let α_R := M * (h_g : ℝ) / ((c : ℝ) * Q')
          ∑ h_f ∈ h_g.divisors,
            let h_m := h_g / h_f
            ∑ δ_f ∈ h_m.divisors,
              let F₂ := F / ((h_f * δ_f : ℕ) : ℝ)
              let M₂ := M / (h_m : ℝ)
              ∑ _f₁'' ∈ Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊,
                ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
                    (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)) ≤
      32 * C_c ^ 2 * C_τ ^ 4 * (2 * Q_lev) ^ (4 * η) *
        (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
  have hQlev_ge : Q' ≤ Q_lev := by
    rw [hQlev]
    have hds1 : (1 : ℝ) ≤ (d_s : ℝ) := by exact_mod_cast hd_s
    nlinarith
  have hd_s_le : (d_s : ℝ) ≤ Q_lev := by rw [hQlev]; nlinarith
  have h2F_le : 2 * F ≤ 2 * Q_lev := by linarith
  have hτ_ds : (d_s.divisors.card : ℝ) ≤ C_τ * (2 * Q_lev) ^ η :=
    (hτ d_s hd_s).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hη.le) hC_τ.le)
  have hτ_le (n : ℕ) (hn1 : 1 ≤ n) (hnle : (n : ℝ) ≤ 2 * Q_lev) : (n.divisors.card : ℝ) ≤ C_τ * (2 * Q_lev) ^ η :=
    (hτ n hn1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnle hη.le) hC_τ.le)
  have hlog2F : 1 + Real.log (max 1 ((⌊2 * F⌋₊ : ℕ) : ℝ)) ≤ 1 + Real.log (max 1 (2 * Q_lev)) := by
    have h1 : max 1 ((⌊2 * F⌋₊ : ℕ) : ℝ) ≤ max 1 (2 * Q_lev) :=
      max_le_max_left 1 ((Nat.floor_le (by positivity)).trans h2F_le)
    linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1]
  have hlog2Fg (g : ℕ) (hg : 1 ≤ g) : 1 + Real.log (max 1 ((⌊2 * F / (g : ℝ)⌋₊ : ℕ) : ℝ)) ≤ 1 + Real.log (max 1 (2 * Q_lev)) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have h1 : max 1 ((⌊2 * F / (g : ℝ)⌋₊ : ℕ) : ℝ) ≤ max 1 (2 * Q_lev) :=
      max_le_max_left 1 ((Nat.floor_le (by positivity)).trans ((div_le_self (by positivity) hg1).trans h2F_le))
    linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1]
  have hcard_σ : ({(1 : ℤ), -1} : Finset ℤ).card = 2 := by decide
  have hterm_le (c b g d a h_f δ_f : ℕ)
      (hc : c ∈ Finset.Icc 1 C₀) (hb : b ∈ d_s.divisors) (hg : g ∈ Finset.Icc 1 ⌊2 * F⌋₊)
      (hd : d ∈ g.divisors) (ha : a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊)
      (hhf : h_f ∈ (g / d).divisors) (hδf : δ_f ∈ (g / d / h_f).divisors) :
      let h_g := g / d; let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
      let T₀ := Q' / ((L_c * a : ℕ) : ℝ); let α_R := M * (h_g : ℝ) / ((c : ℝ) * Q')
      let h_m := h_g / h_f; let F₂ := F / ((h_f * δ_f : ℕ) : ℝ); let M₂ := M / (h_m : ℝ)
      (∑ _f₁'' ∈ Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊, ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
          ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
            (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)) ≤
        (1 / ((g : ℝ) * (a : ℝ))) *
          (4 * F ^ 2 * M ^ 2 / (c : ℝ) + 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ)) +
            4 * F ^ 2 + 4 * F ^ 2 * M + 4 * (c : ℝ) * Q' * F / M) := by
    intro h_g L_c T₀ α_R h_m F₂ M₂
    have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
    have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp hd).1) hd_pos
    have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hhf_pos : 1 ≤ h_f := Nat.pos_of_mem_divisors hhf
    have hhm_pos : 1 ≤ h_m := Nat.div_pos (Nat.le_of_dvd hhg_pos (Nat.mem_divisors.mp hhf).1) hhf_pos
    have hδf_pos : 1 ≤ δ_f := Nat.pos_of_mem_divisors hδf
    have hLc_pos : 1 ≤ L_c := by
      have hbc : 0 < b / Nat.gcd b c := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b c)) (Nat.gcd_pos_of_pos_left c hb_pos)
      have hgc : 0 < g / Nat.gcd g c := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.gcd_dvd_left g c)) (Nat.gcd_pos_of_pos_left c hg_pos)
      exact Nat.lcm_pos hbc hgc
    have hhf_hm : (h_f : ℝ) * (h_m : ℝ) = (h_g : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hhf).1
    have hLc1 : (1 : ℝ) ≤ (L_c : ℝ) := by exact_mod_cast hLc_pos
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
    have hδ1 : (1 : ℝ) ≤ (δ_f : ℝ) := by exact_mod_cast hδf_pos
    have hhf1 : (1 : ℝ) ≤ (h_f : ℝ) := by exact_mod_cast hhf_pos
    have hhg1 : (1 : ℝ) ≤ (h_g : ℝ) := by exact_mod_cast hhg_pos
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hhgR : (0 : ℝ) < (h_g : ℝ) := by exact_mod_cast hhg_pos
    have hhfR : (0 : ℝ) < (h_f : ℝ) := by exact_mod_cast hhf_pos
    have hhmR : (0 : ℝ) < (h_m : ℝ) := by exact_mod_cast hhm_pos
    have hδR : (0 : ℝ) < (δ_f : ℝ) := by exact_mod_cast hδf_pos
    have hLcR : (0 : ℝ) < (L_c : ℝ) := by exact_mod_cast hLc_pos
    simp only [Finset.sum_const, Nat.card_Icc, hcard_σ, nsmul_eq_mul]
    rw [show ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ + 1 - 1 = ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ by omega]
    have hf1_le : ((⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 * F / ((g : ℝ) * (a : ℝ)) := by
      refine (Nat.floor_le (by positivity)).trans_eq ?_; push_cast; rfl
    have hconst_nn : 0 ≤ ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
        (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) := by
      unfold T₀ F₂ M₂ α_R; positivity
    have hstep1 : ((⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) * (2 * (((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
        (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2))) ≤
        (4 * F / ((g : ℝ) * (a : ℝ))) * (((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
          (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)) := by
      calc _ ≤ (2 * F / ((g : ℝ) * (a : ℝ))) * (2 * _) := by gcongr
        _ = _ := by ring
    refine hstep1.trans ?_
    have ht1 : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (T₀ * F₂ * M₂) ≤ F * M ^ 2 / (c : ℝ) := by
      have heq : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (T₀ * F₂ * M₂) =
          (F * M ^ 2 / (c : ℝ)) / ((b : ℝ) * (L_c : ℝ) * (a : ℝ) * (δ_f : ℝ)) := by
        unfold T₀ F₂ M₂; push_cast; rw [← hhf_hm]
        field_simp [hbR.ne', hcR.ne', (by linarith : Q' ≠ 0), hLcR.ne', haR.ne', hhfR.ne', hδR.ne', hhmR.ne']
      rw [heq]; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hLc1) ha1) hδ1)
    have ht2 : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ * M₂) ≤ F * M ^ 2 / (Q' * (c : ℝ)) := by
      have heq : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ * M₂) =
          (F * M ^ 2 / (Q' * (c : ℝ))) / ((b : ℝ) * (δ_f : ℝ)) := by
        unfold F₂ M₂; push_cast; rw [← hhf_hm]
        field_simp [hbR.ne', hcR.ne', (by linarith : Q' ≠ 0), hhfR.ne', hδR.ne', hhmR.ne']
      rw [heq]; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hb1 hδ1)
    have ht3 : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ / α_R) ≤ F := by
      have heq : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ / α_R) =
          F / ((b : ℝ) * (h_f : ℝ) * (δ_f : ℝ)) := by
        unfold F₂ α_R; push_cast
        field_simp [hbR.ne', hcR.ne', (by linarith : Q' ≠ 0), (by linarith : M ≠ 0), hhgR.ne', hhfR.ne', hδR.ne']
      rw [heq]; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hhf1) hδ1)
    have ht4 : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ * M₂ / α_R) ≤ F * M := by
      have heq : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ * M₂ / α_R) =
          (F * M) / ((b : ℝ) * (h_g : ℝ) * (δ_f : ℝ)) := by
        unfold F₂ M₂ α_R; push_cast; rw [← hhf_hm]
        field_simp [hbR.ne', hcR.ne', (by linarith : Q' ≠ 0), (by linarith : M ≠ 0), hhfR.ne', hδR.ne', hhmR.ne']
      rw [heq]; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hhg1) hδ1)
    have ht5 : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (1 / α_R ^ 2) ≤ (c : ℝ) * Q' / M := by
      have heq : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (1 / α_R ^ 2) =
          ((c : ℝ) * Q' / M) / ((b : ℝ) * (h_g : ℝ)) := by
        unfold α_R
        field_simp [hbR.ne', hcR.ne', (by linarith : Q' ≠ 0), (by linarith : M ≠ 0), hhgR.ne']
      rw [heq]; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hb1 hhg1)
    have hsum_t : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
        (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) ≤
        F * M ^ 2 / (c : ℝ) + F * M ^ 2 / (Q' * (c : ℝ)) + F + F * M + (c : ℝ) * Q' / M := by
      have hd : ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
          (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2) =
          ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (T₀ * F₂ * M₂) +
          ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ * M₂) +
          ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ / α_R) +
          ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (F₂ * M₂ / α_R) +
          ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) * (1 / α_R ^ 2) := by ring
      rw [hd]; linarith
    calc (4 * F / ((g : ℝ) * (a : ℝ))) * _
        ≤ (4 * F / ((g : ℝ) * (a : ℝ))) * (F * M ^ 2 / (c : ℝ) + F * M ^ 2 / (Q' * (c : ℝ)) + F + F * M + (c : ℝ) * Q' / M) :=
          mul_le_mul_of_nonneg_left hsum_t (by positivity)
      _ = _ := by ring
  have hinner_cb (c b : ℕ) (hc : c ∈ Finset.Icc 1 C₀) (hb : b ∈ d_s.divisors) :
      (∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ d ∈ g.divisors,
        let h_g := g / d; let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
        ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
          let T₀ := Q' / ((L_c * a : ℕ) : ℝ); let α_R := M * (h_g : ℝ) / ((c : ℝ) * Q')
          ∑ h_f ∈ h_g.divisors, let h_m := h_g / h_f
            ∑ δ_f ∈ h_m.divisors,
              let F₂ := F / ((h_f * δ_f : ℕ) : ℝ); let M₂ := M / (h_m : ℝ)
              ∑ _f₁'' ∈ Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊,
                ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ((h_g : ℝ) * M / ((b : ℝ) * (c : ℝ) * Q')) *
                    (T₀ * F₂ * M₂ + F₂ * M₂ + F₂ / α_R + F₂ * M₂ / α_R + 1 / α_R ^ 2)) ≤
        C_τ ^ 3 * (2 * Q_lev) ^ (3 * η) * (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 *
          (4 * F ^ 2 * M ^ 2 / (c : ℝ) + 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ)) +
            4 * F ^ 2 + 4 * F ^ 2 * M + 4 * (c : ℝ) * Q' * F / M) := by
    set S_c : ℝ := 4 * F ^ 2 * M ^ 2 / (c : ℝ) + 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ)) +
      4 * F ^ 2 + 4 * F ^ 2 * M + 4 * (c : ℝ) * Q' * F / M
    have hSc_nn : 0 ≤ S_c := by unfold S_c; positivity
    have h2Q_pos : 0 < 2 * Q_lev := by linarith
    have hlogQ_nn : 0 ≤ 1 + Real.log (max 1 (2 * Q_lev)) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (2 * Q_lev))]
    trans (∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
        (1 / (g : ℝ)) * (C_τ ^ 3 * (2 * Q_lev) ^ (3 * η) * (1 + Real.log (max 1 (2 * Q_lev))) * S_c))
    · refine Finset.sum_le_sum fun g hg => ?_
      have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
      have hg_le : (g : ℝ) ≤ 2 * Q_lev := ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hg).2).trans h2F_le
      have hτg := hτ_le g hg_pos hg_le
      trans (∑ _d ∈ g.divisors,
          (1 / (g : ℝ)) * (C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (2 * Q_lev))) * S_c))
      · refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hhg_pos : 1 ≤ g / d := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp hd).1) hd_pos
        have hhg_le : ((g / d : ℕ) : ℝ) ≤ 2 * Q_lev :=
          (show ((g / d : ℕ) : ℝ) ≤ (g : ℝ) by exact_mod_cast Nat.div_le_self g d).trans hg_le
        have hτhg := hτ_le (g / d) hhg_pos hhg_le
        trans (∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
            (1 / (a : ℝ)) * ((1 / (g : ℝ)) * (C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * S_c)))
        · refine Finset.sum_le_sum fun a ha => ?_
          trans (∑ _h_f ∈ (g / d).divisors,
              C_τ * (2 * Q_lev) ^ η * ((1 / ((g : ℝ) * (a : ℝ))) * S_c))
          · refine Finset.sum_le_sum fun h_f hhf => ?_
            have hhf_pos : 1 ≤ h_f := Nat.pos_of_mem_divisors hhf
            have hhm_pos : 1 ≤ g / d / h_f := Nat.div_pos (Nat.le_of_dvd hhg_pos (Nat.mem_divisors.mp hhf).1) hhf_pos
            have hhm_le : ((g / d / h_f : ℕ) : ℝ) ≤ 2 * Q_lev :=
              (show ((g / d / h_f : ℕ) : ℝ) ≤ ((g / d : ℕ) : ℝ) by exact_mod_cast Nat.div_le_self _ _).trans hhg_le
            refine (Finset.sum_le_sum fun δ_f hδf => hterm_le c b g d a h_f δ_f hc hb hg hd ha hhf hδf).trans ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hτ_le _ hhm_pos hhm_le) (by positivity)
          · simp only [Finset.sum_const, nsmul_eq_mul]
            calc ((g / d).divisors.card : ℝ) * (C_τ * (2 * Q_lev) ^ η * ((1 / ((g : ℝ) * (a : ℝ))) * S_c))
                ≤ (C_τ * (2 * Q_lev) ^ η) * (C_τ * (2 * Q_lev) ^ η * ((1 / ((g : ℝ) * (a : ℝ))) * S_c)) :=
                  mul_le_mul_of_nonneg_right hτhg (by positivity)
              _ = (1 / (a : ℝ)) * ((1 / (g : ℝ)) * (C_τ ^ 2 * ((2 * Q_lev) ^ η * (2 * Q_lev) ^ η) * S_c)) := by ring
              _ = (1 / (a : ℝ)) * ((1 / (g : ℝ)) * (C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * S_c)) := by
                  rw [← Real.rpow_add h2Q_pos, show η + η = 2 * η by ring]
        · rw [← Finset.sum_mul]
          exact (mul_le_mul_of_nonneg_right ((sum_inv_Icc_le _).trans (hlog2Fg g hg_pos)) (by positivity)).trans_eq (by ring)
      · simp only [Finset.sum_const, nsmul_eq_mul]
        calc (g.divisors.card : ℝ) * ((1 / (g : ℝ)) * (C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (2 * Q_lev))) * S_c))
            ≤ (C_τ * (2 * Q_lev) ^ η) * ((1 / (g : ℝ)) * (C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (2 * Q_lev))) * S_c)) :=
              mul_le_mul_of_nonneg_right hτg (by positivity)
          _ = (1 / (g : ℝ)) * (C_τ ^ 3 * ((2 * Q_lev) ^ η * (2 * Q_lev) ^ (2 * η)) * (1 + Real.log (max 1 (2 * Q_lev))) * S_c) := by ring
          _ = (1 / (g : ℝ)) * (C_τ ^ 3 * (2 * Q_lev) ^ (3 * η) * (1 + Real.log (max 1 (2 * Q_lev))) * S_c) := by
              rw [← Real.rpow_add h2Q_pos, show η + 2 * η = 3 * η by ring]
    · rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right ((sum_inv_Icc_le _).trans hlog2F) (by positivity)).trans_eq (by ring)
  have hsum_c := r2_outer_c_sum hF hM hQ' hY₁ hFM hFY₁ h4F hCc hC₀
  have h2Q_pos : 0 < 2 * Q_lev := by linarith
  have hlog2Q_nn : 0 ≤ 1 + Real.log (max 1 (2 * Q_lev)) := by
    linarith [Real.log_nonneg (le_max_left (1 : ℝ) (2 * Q_lev))]
  calc (∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, _)
      ≤ ∑ c ∈ Finset.Icc 1 C₀, ∑ _b ∈ d_s.divisors,
          (C_τ ^ 3 * (2 * Q_lev) ^ (3 * η) * (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 *
            (4 * F ^ 2 * M ^ 2 / (c : ℝ) + 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ)) +
              4 * F ^ 2 + 4 * F ^ 2 * M + 4 * (c : ℝ) * Q' * F / M)) :=
        Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun b hb => hinner_cb c b hc hb
    _ = (d_s.divisors.card : ℝ) * (C_τ ^ 3 * (2 * Q_lev) ^ (3 * η) * (1 + Real.log (max 1 (2 * Q_lev))) ^ 2) *
          ∑ c ∈ Finset.Icc 1 C₀,
            (4 * F ^ 2 * M ^ 2 / (c : ℝ) + 4 * F ^ 2 * M ^ 2 / (Q' * (c : ℝ)) +
              4 * F ^ 2 + 4 * F ^ 2 * M + 4 * (c : ℝ) * Q' * F / M) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ (C_τ * (2 * Q_lev) ^ η) * (C_τ ^ 3 * (2 * Q_lev) ^ (3 * η) * (1 + Real.log (max 1 (2 * Q_lev))) ^ 2) *
          (32 * C_c ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hτ_ds (by positivity)) hsum_c
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 32 * C_c ^ 2 * C_τ ^ 4 * ((2 * Q_lev) ^ η * (2 * Q_lev) ^ (3 * η)) *
          (1 + Real.log (max 1 (2 * Q_lev))) ^ 2 * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by ring
    _ = _ := by rw [← Real.rpow_add h2Q_pos, show η + 3 * η = 4 * η by ring]

/-! ### 3. Range 1 Non-Stationary Verification and Outer Summation -/

/-- Exact Range 1 non-stationary phase conditions: whenever `h_g * R * c * Q' ≤ 32 F² M`
and `Q_lev^δ ≥ 65536`, we have `Q_lev^(δ/2) ≤ T₀ / R`, `1 ≤ T₀ / R`, and
`4 |Φ_rec| + 8 M |ξ₁| ≤ T₀ / R`. -/
theorem range1_nonstat_cond {d_s c b g d a f₁ f₂ m₂ R : ℕ} {σ : ℤ} {F M Q' Q_lev δ : ℝ}
    (hd_s : 1 ≤ d_s) (hc : 1 ≤ c) (hb : b ∣ d_s) (hg : 1 ≤ g) (hd : d ∣ g)
    (ha : 1 ≤ a) (hga_le : ((g * a : ℕ) : ℝ) ≤ 2 * F) (hf₁ : (f₁ : ℝ) ≤ 2 * F)
    (hf₂ : (f₂ : ℝ) ≤ 2 * F) (hm₂ : (m₂ : ℝ) ≤ 2 * M) (hR : 1 ≤ R) (hσ : |σ| = 1)
    (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q') (hQlev : Q_lev = (d_s : ℝ) * Q')
    (hFM : F * M ≤ Q') (_hδ : 0 < δ) (hcube : ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ))
    (hQbig : 65536 ≤ Q_lev ^ δ)
    (hR1 : ((g / d : ℕ) : ℝ) * (R : ℝ) * (c : ℝ) * Q' ≤ 32 * F ^ 2 * M) :
    let h_g := g / d
    let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
    let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
    let Φ_rec := -(σ : ℝ) * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q')
    let ξ₁ := (σ : ℝ) * (h_g : ℝ) * (R : ℝ) / ((c : ℝ) * Q')
    Q_lev ^ (δ / 2) ≤ T₀ / (R : ℝ) ∧ 1 ≤ T₀ / (R : ℝ) ∧ 4 * |Φ_rec| + 8 * M * |ξ₁| ≤ T₀ / (R : ℝ) := by
  intro h_g L_c T₀ Φ_rec ξ₁
  have hQlev_pos : 0 < Q_lev := by
    rw [hQlev]
    have hds0 : (0 : ℝ) < (d_s : ℝ) := by exact_mod_cast hd_s
    positivity
  have hQlev1 : 1 ≤ Q_lev := by
    rw [hQlev]
    have hds1 : (1 : ℝ) ≤ (d_s : ℝ) := by exact_mod_cast hd_s
    nlinarith
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hg
  have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg hd) hd_pos
  have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hb hd_s
  have hLc_pos : 1 ≤ L_c := by
    have hbc : 0 < b / Nat.gcd b c := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b c)) (Nat.gcd_pos_of_pos_left c hb_pos)
    have hgc : 0 < g / Nat.gcd g c := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g c)) (Nat.gcd_pos_of_pos_left c hg)
    exact Nat.lcm_pos hbc hgc
  have hLc_le : L_c ≤ b * g := by
    have hbc : 0 < b / Nat.gcd b c := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b c)) (Nat.gcd_pos_of_pos_left c hb_pos)
    have hgc : 0 < g / Nat.gcd g c := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g c)) (Nat.gcd_pos_of_pos_left c hg)
    exact (Nat.le_of_dvd (Nat.mul_pos hbc hgc) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans
      (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  have hLca_le : ((L_c * a : ℕ) : ℝ) ≤ 2 * (d_s : ℝ) * F := by
    have h1 : (L_c : ℝ) * (a : ℝ) ≤ (b : ℝ) * ((g * a : ℕ) : ℝ) := by
      have hnat : L_c * a ≤ b * (g * a) := by
        calc L_c * a ≤ (b * g) * a := Nat.mul_le_mul_right a hLc_le
          _ = b * (g * a) := by ring
      exact_mod_cast hnat
    have hb_ds : (b : ℝ) ≤ (d_s : ℝ) := by exact_mod_cast Nat.le_of_dvd hd_s hb
    have hga' : (g : ℝ) * (a : ℝ) ≤ 2 * F := by simpa [Nat.cast_mul] using hga_le
    push_cast at h1 ⊢
    calc (L_c : ℝ) * (a : ℝ) ≤ (b : ℝ) * ((g : ℝ) * (a : ℝ)) := h1
      _ ≤ (d_s : ℝ) * (2 * F) := by gcongr
      _ = 2 * (d_s : ℝ) * F := by ring
  have hQ'_pos : 0 < Q' := by linarith
  have hds_pos : (0 : ℝ) < (d_s : ℝ) := Nat.cast_pos.mpr hd_s
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hLca_pos : (0 : ℝ) < ((L_c * a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hLc_pos ha)
  have hcube_div : (d_s : ℝ) * F ^ 3 * M / Q' ^ 2 ≤ Q_lev ^ (-δ) := by
    have h1 : (d_s : ℝ) * F ^ 3 * M / Q' ^ 2 = ((d_s : ℝ) * F) ^ 3 * M / Q_lev ^ 2 := by
      rw [hQlev, mul_pow, mul_pow,
        show (d_s : ℝ) ^ 3 * F ^ 3 * M = ((d_s : ℝ) * F ^ 3 * M) * (d_s : ℝ) ^ 2 by ring,
        mul_comm ((d_s : ℝ) ^ 2), mul_div_mul_right _ _ (pow_pos hds_pos 2).ne']
    rw [h1, div_le_iff₀ (pow_pos hQlev_pos 2)]
    refine hcube.trans_eq ?_
    rw [← Real.rpow_two, ← Real.rpow_add hQlev_pos, show -δ + 2 = 2 - δ by ring]
  have hR_le : (R : ℝ) ≤ 32 * F ^ 2 * M / ((c : ℝ) * Q') := by
    have hhg1 : (1 : ℝ) ≤ (h_g : ℝ) := Nat.one_le_cast.mpr hhg_pos
    rw [le_div_iff₀ (mul_pos hc_pos hQ'_pos)]
    have h1 : (R : ℝ) * ((c : ℝ) * Q') ≤ (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q' := by
      rw [show (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q' = (h_g : ℝ) * ((R : ℝ) * ((c : ℝ) * Q')) by ring]
      exact le_mul_of_one_le_left (mul_nonneg hR_pos.le (mul_pos hc_pos hQ'_pos).le) hhg1
    linarith
  have hTR_ge : (c : ℝ) * Q_lev ^ δ / 64 ≤ T₀ / (R : ℝ) := by
    unfold T₀
    rw [div_div, le_div_iff₀ (mul_pos hLca_pos hR_pos)]
    have h1 : ((L_c * a : ℕ) : ℝ) * (R : ℝ) ≤ 64 * (d_s : ℝ) * F ^ 3 * M / ((c : ℝ) * Q') := by
      calc ((L_c * a : ℕ) : ℝ) * (R : ℝ)
          ≤ (2 * (d_s : ℝ) * F) * (32 * F ^ 2 * M / ((c : ℝ) * Q')) :=
            mul_le_mul hLca_le hR_le hR_pos.le (by positivity)
        _ = 64 * (d_s : ℝ) * F ^ 3 * M / ((c : ℝ) * Q') := by ring
    have hQpos : 0 < Q_lev ^ δ := Real.rpow_pos_of_pos hQlev_pos δ
    have h2 : (c : ℝ) * Q_lev ^ δ / 64 * (((L_c * a : ℕ) : ℝ) * (R : ℝ)) ≤
        Q_lev ^ δ * ((d_s : ℝ) * F ^ 3 * M / Q' ^ 2) * Q' := by
      calc (c : ℝ) * Q_lev ^ δ / 64 * (((L_c * a : ℕ) : ℝ) * (R : ℝ))
          ≤ (c : ℝ) * Q_lev ^ δ / 64 * (64 * (d_s : ℝ) * F ^ 3 * M / ((c : ℝ) * Q')) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Q_lev ^ δ * ((d_s : ℝ) * F ^ 3 * M / Q' ^ 2) * Q' := by
            rw [show (c : ℝ) * Q_lev ^ δ / 64 * (64 * (d_s : ℝ) * F ^ 3 * M / ((c : ℝ) * Q')) =
                (Q_lev ^ δ * ((d_s : ℝ) * F ^ 3 * M / Q')) * ((c : ℝ) / (c : ℝ)) by ring,
              div_self hc_pos.ne', mul_one, sq Q', ← div_div, mul_assoc (Q_lev ^ δ), div_mul_cancel₀ _ hQ'_pos.ne']
    refine h2.trans ?_
    calc Q_lev ^ δ * ((d_s : ℝ) * F ^ 3 * M / Q' ^ 2) * Q'
        ≤ Q_lev ^ δ * Q_lev ^ (-δ) * Q' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube_div hQpos.le) hQ'_pos.le
      _ = Q' := by rw [← Real.rpow_add hQlev_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have h64_le : 64 ≤ Q_lev ^ (δ / 2) := by
    have hsq : (64 : ℝ) ^ 2 ≤ (Q_lev ^ (δ / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (Q_lev ^ (δ / 2)), ← Real.rpow_mul hQlev_pos.le,
        show δ / 2 * ((2 : ℕ) : ℝ) = δ by push_cast; ring]
      linarith
    nlinarith [Real.rpow_pos_of_pos hQlev_pos (δ / 2)]
  have hQhalf_le : Q_lev ^ (δ / 2) ≤ T₀ / (R : ℝ) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
    have hsplit : Q_lev ^ δ = Q_lev ^ (δ / 2) * Q_lev ^ (δ / 2) := by
      rw [← Real.rpow_add hQlev_pos, show δ / 2 + δ / 2 = δ by ring]
    have h1 : Q_lev ^ (δ / 2) ≤ Q_lev ^ δ / 64 := by
      rw [le_div_iff₀ (by norm_num), hsplit]
      exact mul_le_mul_of_nonneg_left h64_le (Real.rpow_pos_of_pos hQlev_pos _).le
    have h2 : Q_lev ^ δ / 64 ≤ (c : ℝ) * Q_lev ^ δ / 64 := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg (Real.rpow_pos_of_pos hQlev_pos δ).le (by norm_num)) hc1
    exact h1.trans (h2.trans hTR_ge)
  have hTR1 : 1 ≤ T₀ / (R : ℝ) := (by norm_num : (1 : ℝ) ≤ 64).trans (h64_le.trans hQhalf_le)
  have hσ1 : |(σ : ℝ)| = 1 := by rw [← Int.cast_abs, hσ, Int.cast_one]
  have hPhi_le : 4 * |Φ_rec| ≤ (64 * Q_lev ^ (-δ)) * (T₀ / (R : ℝ)) := by
    have habs : 4 * |Φ_rec| ≤ 32 * F ^ 2 * M / ((R : ℝ) * (c : ℝ) * Q') := by
      unfold Φ_rec
      have hhgR : (0 : ℝ) < (h_g : ℝ) := Nat.cast_pos.mpr hhg_pos
      rw [abs_div, abs_mul, abs_neg, hσ1, one_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)),
        abs_of_pos (mul_pos (mul_pos (mul_pos hhgR hR_pos) hc_pos) hQ'_pos)]
      have hnum : 4 * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) ≤ 32 * F ^ 2 * M := by
        have h1 : (f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ) ≤ (2 * F) * (2 * F) * (2 * M) :=
          mul_le_mul (mul_le_mul hf₁ hf₂ (Nat.cast_nonneg _) (by linarith)) hm₂ (Nat.cast_nonneg _) (by positivity)
        linarith
      have hden : (R : ℝ) * (c : ℝ) * Q' ≤ (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q' := by
        rw [show (h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q' = (h_g : ℝ) * ((R : ℝ) * (c : ℝ) * Q') by ring]
        exact le_mul_of_one_le_left (mul_pos (mul_pos hR_pos hc_pos) hQ'_pos).le (Nat.one_le_cast.mpr hhg_pos)
      calc 4 * (((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ)) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q'))
          = (4 * ((f₁ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ))) / ((h_g : ℝ) * (R : ℝ) * (c : ℝ) * Q') := by ring
        _ ≤ (32 * F ^ 2 * M) / ((R : ℝ) * (c : ℝ) * Q') :=
          div_le_div₀ (by positivity) hnum (mul_pos (mul_pos hR_pos hc_pos) hQ'_pos) hden
    refine habs.trans ?_
    unfold T₀
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
    rw [div_div, mul_div_assoc', le_div_iff₀ (mul_pos hLca_pos hR_pos)]
    calc 32 * F ^ 2 * M / ((R : ℝ) * (c : ℝ) * Q') * (((L_c * a : ℕ) : ℝ) * (R : ℝ))
        = (32 * F ^ 2 * M / ((c : ℝ) * Q')) * ((L_c * a : ℕ) : ℝ) := by
            rw [show (R : ℝ) * (c : ℝ) * Q' = ((c : ℝ) * Q') * (R : ℝ) by ring, ← div_div,
              mul_comm ((L_c * a : ℕ) : ℝ), ← mul_assoc, div_mul_cancel₀ _ hR_pos.ne']
      _ ≤ (32 * F ^ 2 * M / Q') * (2 * (d_s : ℝ) * F) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) hQ'_pos (le_mul_of_one_le_left hQ'_pos.le hc1))
            hLca_le hLca_pos.le (by positivity)
      _ = 64 * ((d_s : ℝ) * F ^ 3 * M / Q' ^ 2) * Q' := by
            rw [sq Q', ← div_div, mul_assoc 64, div_mul_cancel₀ _ hQ'_pos.ne']; ring
      _ ≤ 64 * Q_lev ^ (-δ) * Q' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube_div (by norm_num)) hQ'_pos.le
  have hXi_le : 8 * M * |ξ₁| ≤ (16384 * Q_lev ^ (-δ)) * (T₀ / (R : ℝ)) := by
    have habs : 8 * M * |ξ₁| = 8 * M * ((h_g : ℝ) * (R : ℝ)) / ((c : ℝ) * Q') := by
      unfold ξ₁
      rw [abs_div, abs_mul, abs_mul, hσ1, one_mul,
        abs_of_pos (Nat.cast_pos.mpr hhg_pos),
        abs_of_pos hR_pos, abs_of_pos (mul_pos hc_pos hQ'_pos)]; ring
    rw [habs]
    unfold T₀
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
    have hFM_div : (F * M / Q') ^ 2 ≤ 1 := by
      have h1 : F * M / Q' ≤ 1 := (div_le_one hQ'_pos).mpr hFM
      have h0 : 0 ≤ F * M / Q' := div_nonneg (by positivity) hQ'_pos.le
      calc (F * M / Q') ^ 2 = (F * M / Q') * (F * M / Q') := sq _
        _ ≤ 1 * 1 := mul_le_mul h1 h1 h0 zero_le_one
        _ = 1 := one_mul 1
    have hhgR_le : (h_g : ℝ) * (R : ℝ) ≤ 32 * F ^ 2 * M / ((c : ℝ) * Q') :=
      (le_div_iff₀ (mul_pos hc_pos hQ'_pos)).mpr (by linarith)
    rw [div_div, mul_div_assoc', le_div_iff₀ (mul_pos hLca_pos hR_pos)]
    calc 8 * M * ((h_g : ℝ) * (R : ℝ)) / ((c : ℝ) * Q') * (((L_c * a : ℕ) : ℝ) * (R : ℝ))
        ≤ 8 * M * (32 * F ^ 2 * M / ((c : ℝ) * Q')) / ((c : ℝ) * Q') *
            ((2 * (d_s : ℝ) * F) * (32 * F ^ 2 * M / ((c : ℝ) * Q'))) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhgR_le (by positivity)) (mul_pos hc_pos hQ'_pos).le)
            (mul_le_mul hLca_le hR_le hR_pos.le (by positivity)) (mul_pos hLca_pos hR_pos).le (by positivity)
      _ = (16384 / (c : ℝ) ^ 3) * ((d_s : ℝ) * F ^ 3 * M / Q' ^ 2) * (F * M / Q') ^ 2 * Q' := by
          have h1 : (16384 / (c : ℝ) ^ 3) * ((d_s : ℝ) * F ^ 3 * M / Q' ^ 2) * (F * M / Q') ^ 2 * Q' =
              16384 * (d_s : ℝ) * F ^ 5 * M ^ 3 / ((c : ℝ) ^ 3 * Q' ^ 3) := by
            calc _ = (16384 * (d_s : ℝ) * F ^ 5 * M ^ 3 / ((c : ℝ) ^ 3 * Q' ^ 3)) / Q' * Q' := by ring
              _ = _ := div_mul_cancel₀ _ hQ'_pos.ne'
          rw [h1]; ring
      _ ≤ 16384 * Q_lev ^ (-δ) * 1 * Q' := by
          have hc3 : 16384 / (c : ℝ) ^ 3 ≤ 16384 := div_le_self (by norm_num) (one_le_pow₀ hc1)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hc3 hcube_div (by positivity) (by norm_num)) hFM_div (sq_nonneg _) (by positivity))
            hQ'_pos.le
      _ = 16384 * Q_lev ^ (-δ) * Q' := by ring
  have hsum_ns : 4 * |Φ_rec| + 8 * M * |ξ₁| ≤ T₀ / (R : ℝ) := by
    have hsmall : (64 + 16384) * Q_lev ^ (-δ) ≤ 1 := by
      rw [Real.rpow_neg hQlev_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hQlev_pos δ), one_mul]
      linarith
    calc 4 * |Φ_rec| + 8 * M * |ξ₁|
        ≤ (64 * Q_lev ^ (-δ)) * (T₀ / (R : ℝ)) + (16384 * Q_lev ^ (-δ)) * (T₀ / (R : ℝ)) := add_le_add hPhi_le hXi_le
      _ = ((64 + 16384) * Q_lev ^ (-δ)) * (T₀ / (R : ℝ)) := by ring
      _ ≤ 1 * (T₀ / (R : ℝ)) := mul_le_mul_of_nonneg_right hsmall (by linarith)
      _ = T₀ / (R : ℝ) := one_mul _
  exact ⟨hQhalf_le, hTR1, hsum_ns⟩

private noncomputable def r1PartASum (d_s C₀ : ℕ) (F M Q' : ℝ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
    ∑ d ∈ g.divisors,
      let h_g := g / d; let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
      ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
        ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            if h_g ∣ f₂ * m₂ then
              2 * (((h_g : ℝ) * 10 * M * T₀ / ((b : ℝ) * (c : ℝ) * Q')) *
                ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
                  (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) / (R : ℝ))
            else 0

private noncomputable def r1PartBSum (d_s C₀ K : ℕ) (F M Q' Q_lev C_K δ : ℝ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
    ∑ d ∈ g.divisors,
      let h_g := g / d; let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
      ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
        ∑ _f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            if h_g ∣ f₂ * m₂ then
              2 * (⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊ : ℝ) *
                (((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) * (4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))))
            else 0

private theorem range1_outer_partA {d_s C₀ : ℕ} {F M Q' Q_lev η C_τ : ℝ}
    (hd_s : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q')
    (hQlev : Q_lev = (d_s : ℝ) * Q') (hFM : F * M ≤ Q') (h4F : 4 * F ≤ Q')
    (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    r1PartASum d_s C₀ F M Q' ≤
      2560 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) *
        (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
  unfold r1PartASum
  have hQlev_ge : Q' ≤ Q_lev := by
    rw [hQlev]
    have hds1 : (1 : ℝ) ≤ (d_s : ℝ) := by exact_mod_cast hd_s
    nlinarith
  have hd_s_le : (d_s : ℝ) ≤ Q_lev := by rw [hQlev]; nlinarith
  have hQlev1 : 1 ≤ Q_lev := hQ'.trans hQlev_ge
  have hQlev_pos : 0 < Q_lev := by linarith
  have hF_le : F ≤ Q_lev := by linarith
  have hM_le : M ≤ Q_lev := by nlinarith
  have hcount_f2m2 (h_g : ℕ) (hhg : 1 ≤ h_g) :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g ∣ f₂ * m₂ then (1 : ℝ) else 0) ≤
        (h_g.divisors.card : ℝ) * (4 * F * M / (h_g : ℝ)) := by
    have hpt (f₂ m₂ : ℕ) (_hf₂ : f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊) :
        (if h_g ∣ f₂ * m₂ then (1 : ℝ) else 0) ≤
          ∑ h_f ∈ h_g.divisors, if h_f ∣ f₂ ∧ (h_g / h_f) ∣ m₂ then (1 : ℝ) else 0 := by
      by_cases hdvd : h_g ∣ f₂ * m₂
      · rw [ite_eq_left hdvd]
        have hmem : Nat.gcd h_g f₂ ∈ h_g.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h_g f₂, by omega⟩
        have hm_dvd : (h_g / Nat.gcd h_g f₂) ∣ m₂ := by
          have hgcd_pos : 0 < Nat.gcd h_g f₂ := Nat.gcd_pos_of_pos_left f₂ hhg
          have hcop : Nat.Coprime (h_g / Nat.gcd h_g f₂) (f₂ / Nat.gcd h_g f₂) :=
            Nat.coprime_div_gcd_div_gcd hgcd_pos
          have hd' : (h_g / Nat.gcd h_g f₂) ∣ (f₂ / Nat.gcd h_g f₂) * m₂ := by
            have h1 : h_g = Nat.gcd h_g f₂ * (h_g / Nat.gcd h_g f₂) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left h_g f₂)).symm
            have h2 : f₂ = Nat.gcd h_g f₂ * (f₂ / Nat.gcd h_g f₂) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right h_g f₂)).symm
            have h3 : Nat.gcd h_g f₂ * (h_g / Nat.gcd h_g f₂) ∣
                Nat.gcd h_g f₂ * ((f₂ / Nat.gcd h_g f₂) * m₂) := by
              rw [← mul_assoc, ← h2, ← h1]; exact hdvd
            exact (Nat.mul_dvd_mul_iff_left hgcd_pos).mp h3
          exact hcop.dvd_of_dvd_mul_left hd'
        have h1 := Finset.single_le_sum (f := fun h_f => if h_f ∣ f₂ ∧ (h_g / h_f) ∣ m₂ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> positivity) hmem
        rwa [ite_eq_left ⟨Nat.gcd_dvd_right h_g f₂, hm_dvd⟩] at h1
      · rw [ite_eq_right hdvd]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h1 : (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g ∣ f₂ * m₂ then (1 : ℝ) else 0) ≤
        ∑ h_f ∈ h_g.divisors,
          (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, if h_f ∣ f₂ then (1 : ℝ) else 0) *
          (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if (h_g / h_f) ∣ m₂ then (1 : ℝ) else 0) := by
      calc _ ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ h_f ∈ h_g.divisors, if h_f ∣ f₂ ∧ (h_g / h_f) ∣ m₂ then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun f₂ hf₂ => Finset.sum_le_sum fun m₂ _ => hpt f₂ m₂ hf₂
        _ = ∑ h_f ∈ h_g.divisors, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              if h_f ∣ f₂ ∧ (h_g / h_f) ∣ m₂ then (1 : ℝ) else 0 := by
            simp_rw [Finset.sum_comm (s := Finset.Icc 1 ⌊2 * M⌋₊)]
            rw [Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl fun h_f _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f₂ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ => ?_
            by_cases h1 : h_f ∣ f₂ <;> by_cases h2 : h_g / h_f ∣ m₂ <;> simp [h1, h2]
    have hdiv_cnt (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : 1 ≤ k) :
        (∑ n ∈ Finset.Icc 1 ⌊L⌋₊, if k ∣ n then (1 : ℝ) else 0) ≤ L / (k : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Icc 1 ⌊L⌋₊).filter (fun n => k ∣ n)).card ≤ ⌊L / (k : ℝ)⌋₊ := by
        have hinj : Set.InjOn (fun n => n / k) (((Finset.Icc 1 ⌊L⌋₊).filter (fun n => k ∣ n)) : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
          rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
        have hsub : ((Finset.Icc 1 ⌊L⌋₊).filter (fun n => k ∣ n)).image (fun n => n / k) ⊆ Finset.Icc 1 ⌊L / (k : ℝ)⌋₊ := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
          have hnm := Finset.mem_filter.mp hn
          have hn1 := (Finset.mem_Icc.mp hnm.1).1; have hn2 := (Finset.mem_Icc.mp hnm.1).2
          refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hnm.2) hk, Nat.le_floor ?_⟩
          rw [le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ))]
          have heq : ((n / k : ℕ) : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hnm.2)
          rw [heq]; exact (Nat.le_floor_iff hL).mp hn2
        calc ((Finset.Icc 1 ⌊L⌋₊).filter (fun n => k ∣ n)).card
            = (((Finset.Icc 1 ⌊L⌋₊).filter (fun n => k ∣ n)).image (fun n => n / k)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 ⌊L / (k : ℝ)⌋₊).card := Finset.card_le_card hsub
          _ = ⌊L / (k : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    refine h1.trans ?_
    calc (∑ h_f ∈ h_g.divisors, _)
        ≤ ∑ _h_f ∈ h_g.divisors, (4 * F * M / (h_g : ℝ)) := by
          refine Finset.sum_le_sum fun h_f hhf => ?_
          have hhf_pos : 1 ≤ h_f := Nat.pos_of_mem_divisors hhf
          have hhm_pos : 1 ≤ h_g / h_f := Nat.div_pos (Nat.le_of_dvd hhg (Nat.mem_divisors.mp hhf).1) hhf_pos
          have hmul_eq : (h_f : ℝ) * ((h_g / h_f : ℕ) : ℝ) = (h_g : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hhf).1
          calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, if h_f ∣ f₂ then (1 : ℝ) else 0) *
                (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g / h_f ∣ m₂ then (1 : ℝ) else 0)
              ≤ (2 * F / (h_f : ℝ)) * (2 * M / ((h_g / h_f : ℕ) : ℝ)) :=
                mul_le_mul (hdiv_cnt (2 * F) (by positivity) h_f hhf_pos)
                  (hdiv_cnt (2 * M) (by positivity) (h_g / h_f) hhm_pos)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
            _ = 4 * F * M / (h_g : ℝ) := by rw [← hmul_eq]; ring
      _ = (h_g.divisors.card : ℝ) * (4 * F * M / (h_g : ℝ)) := by simp
  have hcount_f1 (g a : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) :
      (((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card : ℝ) ≤ 2 * F / ((g : ℝ) * (a : ℝ)) := by
    have hga_pos : 1 ≤ g * a := Nat.mul_pos hg ha
    have h1 : (((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card : ℝ) =
        ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, if g * a ∣ f₁ then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have hcard : ((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card ≤ ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ := by
      have hinj : Set.InjOn (fun n => n / (g * a)) (((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun n => g * a ∣ n)) : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
      have hsub : ((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun n => g * a ∣ n)).image (fun n => n / (g * a)) ⊆
          Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
        have hnm := Finset.mem_filter.mp hn
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnm.1).1 hnm.2) hga_pos, Nat.le_floor ?_⟩
        rw [le_div_iff₀ (by exact_mod_cast hga_pos : (0 : ℝ) < ((g * a : ℕ) : ℝ))]
        have heq : ((n / (g * a) : ℕ) : ℝ) * ((g * a : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hnm.2)
        rw [heq]; exact (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hnm.1).2
      calc ((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun n => g * a ∣ n)).card
          = (((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun n => g * a ∣ n)).image (fun n => n / (g * a))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊).card := Finset.card_le_card hsub
        _ = ⌊2 * F / ((g * a : ℕ) : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
    rw [← h1]
    refine (Nat.cast_le.mpr hcard).trans ((Nat.floor_le (by positivity)).trans_eq ?_); push_cast; rfl
  have hper_cbgda (c b g d a : ℕ) (hc : c ∈ Finset.Icc 1 C₀) (hb : b ∈ d_s.divisors)
      (hg : g ∈ Finset.Icc 1 ⌊2 * F⌋₊) (hd : d ∈ g.divisors) (ha : a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊) :
      let h_g := g / d; let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
      let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
      (∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
        ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if h_g ∣ f₂ * m₂ then
            2 * (((h_g : ℝ) * 10 * M * T₀ / ((b : ℝ) * (c : ℝ) * Q')) *
              ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
                (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) / (R : ℝ))
          else 0) ≤
        160 * C_τ ^ 2 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ η * (1 + Real.log (max 1 (32 * Q_lev))) *
          (F ^ 2 * M ^ 2) * ((Nat.gcd g c : ℝ) / (c : ℝ)) / ((g : ℝ) ^ 2 * (a : ℝ) ^ 2 * (b : ℝ)) := by
    intro h_g L_c T₀
    have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
    have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdg : d ∣ g := (Nat.mem_divisors.mp hd).1
    have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg_pos hdg) hd_pos
    have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hlcm := lcm_div_gcd_spec (f₁ := g) hb_pos hg_pos hc_pos dvd_rfl hdg
    have hineq := hlcm.2.2.2.2.2.2.2.2 a ha_pos
    have hpref_eq : (h_g : ℝ) * 10 * M * T₀ / ((b : ℝ) * (c : ℝ) * Q') =
        10 * M * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ))) := by
      unfold T₀; push_cast
      have hLcR : (0 : ℝ) < (L_c : ℝ) := by exact_mod_cast hlcm.1
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
      have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      field_simp [hbR.ne', hcR.ne', (by linarith : Q' ≠ 0), hLcR.ne', haR.ne']
    have hlogM_nn : 0 ≤ 1 + Real.log (max 1 (32 * Q_lev)) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (32 * Q_lev))]
    have hR_bd (f₁ : ℕ) (hf₁ : f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁))
        (f₂ : ℕ) (hf₂ : f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊) (m₂ : ℕ) (hm₂ : m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊)
        (hdvd : h_g ∣ f₂ * m₂) :
        (∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
          (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) / (R : ℝ)) ≤
        C_τ * (8 * Q_lev ^ 3) ^ η * (1 + Real.log (max 1 (32 * Q_lev))) := by
      set R₁ := ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊
      rcases Nat.eq_zero_or_pos R₁ with hR₁0 | hR₁pos
      · rw [hR₁0]; simp; positivity
      · have hA_pos : 1 ≤ ((f₂ * m₂) / h_g) * (f₁ / (g * a)) := by
          have hf₁m := Finset.mem_filter.mp hf₁
          have h1 : 1 ≤ (f₂ * m₂) / h_g :=
            Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Finset.mem_Icc.mp hf₂).1 (Finset.mem_Icc.mp hm₂).1) hdvd) hhg_pos
          have h2 : 1 ≤ f₁ / (g * a) :=
            Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hf₁m.1).1 hf₁m.2) (Nat.mul_pos hg_pos ha_pos)
          exact Nat.mul_pos h1 h2
        have hA_le : ((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℝ) ≤ 8 * Q_lev ^ 3 := by
          have h1 : ((f₂ * m₂) / h_g) * (f₁ / (g * a)) ≤ (f₂ * m₂) * f₁ :=
            Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)
          have h1R : ((((f₂ * m₂) / h_g) * (f₁ / (g * a)) : ℕ) : ℝ) ≤ (f₂ : ℝ) * (m₂ : ℝ) * (f₁ : ℝ) := by
            exact_mod_cast h1
          have hf₂l : (f₂ : ℝ) ≤ 2 * Q_lev := ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf₂).2).trans (by linarith)
          have hm₂l : (m₂ : ℝ) ≤ 2 * Q_lev := ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm₂).2).trans (by linarith)
          have hf₁l : (f₁ : ℝ) ≤ 2 * Q_lev :=
            ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hf₁).1).2).trans (by linarith)
          calc _ ≤ (2 * Q_lev) * (2 * Q_lev) * (2 * Q_lev) :=
              h1R.trans (mul_le_mul (mul_le_mul hf₂l hm₂l (by positivity) (by positivity)) hf₁l (by positivity) (by positivity))
            _ = 8 * Q_lev ^ 3 := by ring
        have hR₁_le : (R₁ : ℝ) ≤ 32 * Q_lev := by
          refine (Nat.floor_le (by positivity)).trans ?_
          have hhc : (1 : ℝ) ≤ (h_g : ℝ) * (c : ℝ) :=
            one_le_mul_of_one_le_of_one_le (by exact_mod_cast hhg_pos) (by exact_mod_cast hc_pos)
          calc 32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')
              ≤ 32 * F ^ 2 * M / Q' := div_le_div_of_nonneg_left (by positivity) (by linarith)
                (le_mul_of_one_le_left (by linarith) hhc)
            _ = 32 * F * (F * M / Q') := by ring
            _ ≤ (32 * Q_lev) * 1 := mul_le_mul (by linarith) ((div_le_one (by linarith)).mpr hFM) (by positivity) (by positivity)
            _ = 32 * Q_lev := by ring
        have hlogR : 1 + Real.log (R₁ : ℝ) ≤ 1 + Real.log (max 1 (32 * Q_lev)) := by
          have h1 := Real.log_le_log (by exact_mod_cast hR₁pos) (hR₁_le.trans (le_max_right 1 _))
          linarith
        have hdivA : ((((f₂ * m₂) / h_g) * (f₁ / (g * a))).divisors.card : ℝ) ≤ C_τ * (8 * Q_lev ^ 3) ^ η :=
          (hτ _ hA_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hA_le hη.le) hC_τ.le)
        refine (sum_gcd_div_Icc_le hR₁pos hA_pos).trans ?_
        have hlog_nn : 0 ≤ 1 + Real.log (R₁ : ℝ) := by
          have : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁pos
          linarith [Real.log_nonneg this]
        exact mul_le_mul hdivA hlogR hlog_nn (by positivity)
    set K_R : ℝ := C_τ * (8 * Q_lev ^ 3) ^ η * (1 + Real.log (max 1 (32 * Q_lev)))
    have hKR_nn : 0 ≤ K_R := by unfold K_R; positivity
    have hτhg : (h_g.divisors.card : ℝ) ≤ C_τ * (2 * Q_lev) ^ η := by
      have hle : (h_g : ℝ) ≤ 2 * Q_lev :=
        (show (h_g : ℝ) ≤ (g : ℝ) by exact_mod_cast Nat.div_le_self g d).trans
          (((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hg).2).trans (by linarith))
      exact (hτ h_g hhg_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hη.le) hC_τ.le)
    have hdg_eq : (d : ℝ) * (h_g : ℝ) = (g : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdg
    have hstep1 :
        (∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            if h_g ∣ f₂ * m₂ then
              2 * (((h_g : ℝ) * 10 * M * T₀ / ((b : ℝ) * (c : ℝ) * Q')) *
                ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
                  (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) / (R : ℝ))
            else 0) ≤
        (2 * (10 * M * ((Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ)))) * K_R) *
          ((((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card : ℝ) *
            (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g ∣ f₂ * m₂ then (1 : ℝ) else 0)) := by
      have hfac_eq :
          (2 * (10 * M * ((Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ)))) * K_R) *
            ((((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card : ℝ) *
              ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, if h_g ∣ f₂ * m₂ then (1 : ℝ) else 0) =
          ∑ _f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              if h_g ∣ f₂ * m₂ then
                2 * (10 * M * ((Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ)))) * K_R
              else 0 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, Finset.mul_sum]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun f₂ _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ => by split_ifs <;> ring
      rw [hfac_eq]
      refine Finset.sum_le_sum fun f₁ hf₁ => Finset.sum_le_sum fun f₂ hf₂ => Finset.sum_le_sum fun m₂ hm₂ => ?_
      by_cases hdvd : h_g ∣ f₂ * m₂
      · rw [ite_eq_left hdvd, ite_eq_left hdvd, hpref_eq]
        have h1 := hR_bd f₁ hf₁ f₂ hf₂ m₂ hm₂ hdvd
        have h2 : 10 * M * ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ))) ≤
            10 * M * ((Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ))) :=
          mul_le_mul_of_nonneg_left hineq (by positivity)
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul h2 h1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by norm_num)).trans_eq (by ring)
      · rw [ite_eq_right hdvd, ite_eq_right hdvd]
    refine hstep1.trans ?_
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hhgR : (0 : ℝ) < (h_g : ℝ) := by exact_mod_cast hhg_pos
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    calc _ ≤ (2 * (10 * M * ((Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ)))) * K_R) *
            ((2 * F / ((g : ℝ) * (a : ℝ))) * ((C_τ * (2 * Q_lev) ^ η) * (4 * F * M / (h_g : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hcount_f1 g a hg_pos ha_pos)
            ((hcount_f2m2 h_g hhg_pos).trans (mul_le_mul_of_nonneg_right hτhg (by positivity)))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity))
            (by positivity)
      _ = 160 * C_τ * (2 * Q_lev) ^ η * K_R * (F ^ 2 * M ^ 2) *
            ((Nat.gcd g c : ℝ) / (c : ℝ)) / ((g : ℝ) ^ 2 * (a : ℝ) ^ 2 * (b : ℝ)) := by
          have hg_eq : (g : ℝ) = (d : ℝ) * (h_g : ℝ) := hdg_eq.symm
          field_simp [hbR.ne', hdR.ne', haR.ne', hcR.ne', hgR.ne', hhgR.ne']
          rw [hg_eq]; ring
      _ = _ := by unfold K_R; ring
  have hsum_A :
      (∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
        ∑ d ∈ g.divisors, ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
          (160 * C_τ ^ 2 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ η * (1 + Real.log (max 1 (32 * Q_lev))) *
            (F ^ 2 * M ^ 2) * ((Nat.gcd g c : ℝ) / (c : ℝ)) / ((g : ℝ) ^ 2 * (a : ℝ) ^ 2 * (b : ℝ)))) ≤
        2560 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) *
          (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
    have hlog32_nn : 0 ≤ 1 + Real.log (max 1 (32 * Q_lev)) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (32 * Q_lev))]
    set K_A : ℝ := 160 * C_τ ^ 2 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ η *
        (1 + Real.log (max 1 (32 * Q_lev))) * (F ^ 2 * M ^ 2)
    have hKA_nn : 0 ≤ K_A := by unfold K_A; positivity
    have hswap_c :
        (∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          ∑ d ∈ g.divisors, ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
            K_A * ((Nat.gcd g c : ℝ) / (c : ℝ)) / ((g : ℝ) ^ 2 * (a : ℝ) ^ 2 * (b : ℝ))) =
        K_A * (∑ b ∈ d_s.divisors, (1 : ℝ) / (b : ℝ)) *
          ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
            ((g.divisors.card : ℝ) / (g : ℝ) ^ 2) *
              (∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, (1 : ℝ) / (a : ℝ) ^ 2) *
              (∑ c ∈ Finset.Icc 1 C₀, (Nat.gcd c g : ℝ) / (c : ℝ)) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum (s := d_s.divisors), Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hconst_d : (∑ c ∈ Finset.Icc 1 C₀, ∑ _d ∈ g.divisors, ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
          K_A * ((Nat.gcd g c : ℝ) / (c : ℝ)) / ((g : ℝ) ^ 2 * (a : ℝ) ^ 2 * (b : ℝ))) =
          ∑ c ∈ Finset.Icc 1 C₀, (g.divisors.card : ℝ) * ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
            K_A * ((Nat.gcd c g : ℝ) / (c : ℝ)) / ((g : ℝ) ^ 2 * (a : ℝ) ^ 2 * (b : ℝ)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.gcd_comm g c]
      rw [hconst_d, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hswap_c]
    have hb_le : (∑ b ∈ d_s.divisors, (1 : ℝ) / (b : ℝ)) ≤ C_τ * (2 * Q_lev) ^ η :=
      (sum_divisors_inv_le_card d_s).trans ((hτ d_s hd_s).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hη.le) hC_τ.le))
    have hg_sum :
        (∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
            ((g.divisors.card : ℝ) / (g : ℝ) ^ 2) *
              (∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, (1 : ℝ) / (a : ℝ) ^ 2) *
              (∑ c ∈ Finset.Icc 1 C₀, (Nat.gcd c g : ℝ) / (c : ℝ))) ≤
          4 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ))) := by
      have hper_g (g : ℕ) (hg : g ∈ Finset.Icc 1 ⌊2 * F⌋₊) :
          ((g.divisors.card : ℝ) / (g : ℝ) ^ 2) *
            (∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, (1 : ℝ) / (a : ℝ) ^ 2) *
            (∑ c ∈ Finset.Icc 1 C₀, (Nat.gcd c g : ℝ) / (c : ℝ)) ≤
          (1 / (g : ℝ) ^ 2) * (2 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ)))) := by
        have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
        have hg_le : (g : ℝ) ≤ 2 * Q_lev := ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hg).2).trans (by linarith)
        have hτg : (g.divisors.card : ℝ) ≤ C_τ * (2 * Q_lev) ^ η :=
          (hτ g hg_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hg_le hη.le) hC_τ.le)
        have hc_sum : (∑ c ∈ Finset.Icc 1 C₀, (Nat.gcd c g : ℝ) / (c : ℝ)) ≤
            (g.divisors.card : ℝ) * (1 + Real.log (max 1 (C₀ : ℝ))) := by
          rcases Nat.eq_zero_or_pos C₀ with hC0 | hCpos
          · rw [hC0]; simp
          · refine (sum_gcd_div_Icc_le hCpos hg_pos).trans ?_
            have hC1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hCpos
            rw [max_eq_right hC1]
        have hlog_nn : 0 ≤ 1 + Real.log (max 1 (C₀ : ℝ)) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (C₀ : ℝ))]
        calc ((g.divisors.card : ℝ) / (g : ℝ) ^ 2) *
              (∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, (1 : ℝ) / (a : ℝ) ^ 2) *
              (∑ c ∈ Finset.Icc 1 C₀, (Nat.gcd c g : ℝ) / (c : ℝ))
            ≤ ((C_τ * (2 * Q_lev) ^ η) / (g : ℝ) ^ 2) * 2 * ((C_τ * (2 * Q_lev) ^ η) * (1 + Real.log (max 1 (C₀ : ℝ)))) := by
              gcongr
              · exact sum_inv_sq_Icc_le _
              · exact hc_sum.trans (mul_le_mul_of_nonneg_right hτg hlog_nn)
          _ = (1 / (g : ℝ) ^ 2) * (2 * C_τ ^ 2 * ((2 * Q_lev) ^ η * (2 * Q_lev) ^ η) * (1 + Real.log (max 1 (C₀ : ℝ)))) := by ring
          _ = (1 / (g : ℝ) ^ 2) * (2 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ)))) := by
              rw [← Real.rpow_add (by positivity), show η + η = 2 * η by ring]
      have hlogC_nn : 0 ≤ 1 + Real.log (max 1 (C₀ : ℝ)) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (C₀ : ℝ))]
      calc (∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, _)
          ≤ ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
              (1 / (g : ℝ) ^ 2) * (2 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ)))) :=
            Finset.sum_le_sum hper_g
        _ = (∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, (1 : ℝ) / (g : ℝ) ^ 2) *
              (2 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ)))) := by rw [← Finset.sum_mul]
        _ ≤ 2 * (2 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le _) (by positivity)
        _ = 4 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ))) := by ring
    have hFM2 : F ^ 2 * M ^ 2 ≤ Q' * F * M := by
      calc F ^ 2 * M ^ 2 = (F * M) * (F * M) := by ring
        _ ≤ Q' * (F * M) := by gcongr
        _ = Q' * F * M := by ring
    calc K_A * (∑ b ∈ d_s.divisors, (1 : ℝ) / (b : ℝ)) * _
        ≤ K_A * (C_τ * (2 * Q_lev) ^ η) * (4 * C_τ ^ 2 * (2 * Q_lev) ^ (2 * η) * (1 + Real.log (max 1 (C₀ : ℝ)))) := by gcongr
      _ = 640 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * ((2 * Q_lev) ^ η * (2 * Q_lev) ^ η * (2 * Q_lev) ^ (2 * η)) *
            (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) * (F ^ 2 * M ^ 2) := by
          unfold K_A; ring
      _ = 640 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) *
            (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) * (F ^ 2 * M ^ 2) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), show η + η + 2 * η = 4 * η by ring]
      _ ≤ 2560 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) *
            (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) * (Q' * F * M) := by
          have h640 : (640 : ℝ) ≤ 2560 := by norm_num
          have hlog1_nn : 0 ≤ 1 + Real.log (max 1 (32 * Q_lev)) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (32 * Q_lev))]
          have hlog2_nn : 0 ≤ 1 + Real.log (max 1 (C₀ : ℝ)) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (C₀ : ℝ))]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h640 (by positivity)) (by positivity))
            (by positivity)) hlog1_nn) hlog2_nn) hFM2 (by positivity) (by positivity)
  refine (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun g hg =>
    Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun a ha => hper_cbgda c b g d a hc hb hg hd ha).trans hsum_A

private theorem range1_outer_partB {d_s C₀ K : ℕ} {F M Q' Q_lev C_c C_K δ : ℝ}
    (hd_s : 1 ≤ d_s) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q')
    (hQlev : Q_lev = (d_s : ℝ) * Q') (hFM : F * M ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hCK : 0 < C_K) (hC₀ : (C₀ : ℝ) ≤ C_c * Q_lev)
    (hKδ : 14 ≤ (K : ℝ) * (δ / 2)) :
    r1PartBSum d_s C₀ K F M Q' Q_lev C_K δ ≤ 2000000 * C_K * C_c * (Q' * F * M) := by
  unfold r1PartBSum
  have hQlev_ge : Q' ≤ Q_lev := by
    rw [hQlev]
    have hds1 : (1 : ℝ) ≤ (d_s : ℝ) := by exact_mod_cast hd_s
    nlinarith
  have hd_s_le : (d_s : ℝ) ≤ Q_lev := by rw [hQlev]; nlinarith
  have hQlev1 : 1 ≤ Q_lev := hQ'.trans hQlev_ge
  have hQlev_pos : 0 < Q_lev := by linarith
  have hF_le : F ≤ Q_lev := by linarith
  have hM_le : M ≤ Q_lev := by nlinarith
  have hpow_crush : (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)) ≤ Q_lev ^ (-14 : ℝ) := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hQlev_pos.le, ← Real.rpow_neg hQlev_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hQlev1 ?_
    linarith
  have hterm_B (c b g d a f₁ f₂ m₂ : ℕ) (hc : c ∈ Finset.Icc 1 C₀) (hb : b ∈ d_s.divisors)
      (hg : g ∈ Finset.Icc 1 ⌊2 * F⌋₊) (hd : d ∈ g.divisors) (ha : a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊) :
      let h_g := g / d; let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
      let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
      (if h_g ∣ f₂ * m₂ then
        2 * (⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊ : ℝ) *
          (((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) * (4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))))
       else 0) ≤ 512 * C_K * Q_lev ^ (3 : ℝ) * Q_lev ^ (-14 : ℝ) := by
    intro h_g L_c T₀
    by_cases hdvd : h_g ∣ f₂ * m₂
    · rw [ite_eq_left hdvd]
      have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
      have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hhg_pos : 1 ≤ h_g := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp hd).1) hd_pos
      have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hLc_pos : 1 ≤ L_c := by
        have hbc : 0 < b / Nat.gcd b c := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b c)) (Nat.gcd_pos_of_pos_left c hb_pos)
        have hgc : 0 < g / Nat.gcd g c := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.gcd_dvd_left g c)) (Nat.gcd_pos_of_pos_left c hg_pos)
        exact Nat.lcm_pos hbc hgc
      have hR1_le : (⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊ : ℝ) ≤ 32 * Q_lev := by
        refine (Nat.floor_le (by positivity)).trans ?_
        have hhc1 : (1 : ℝ) ≤ (h_g : ℝ) * (c : ℝ) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast hhg_pos) (by exact_mod_cast hc_pos)
        calc 32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')
            ≤ 32 * F ^ 2 * M / Q' := div_le_div_of_nonneg_left (by positivity) (by linarith)
              (le_mul_of_one_le_left (by linarith) hhc1)
          _ = 32 * F * (F * M / Q') := by ring
          _ ≤ (32 * Q_lev) * 1 := mul_le_mul (by linarith) ((div_le_one (by linarith)).mpr hFM) (by positivity) (by positivity)
          _ = 32 * Q_lev := by ring
      have hhg_le : (h_g : ℝ) ≤ 2 * Q_lev :=
        (show (h_g : ℝ) ≤ (g : ℝ) by exact_mod_cast Nat.div_le_self g d).trans
          (((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hg).2).trans (by linarith))
      have hprod_le : ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) * T₀ ≤ 2 * Q_lev := by
        unfold T₀; push_cast
        have hden1 : (1 : ℝ) ≤ (b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb_pos) (by exact_mod_cast hc_pos))
              (by exact_mod_cast hLc_pos))
            (by exact_mod_cast ha_pos)
        have heq : ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) * (Q' / ((L_c : ℝ) * (a : ℝ))) =
            (h_g : ℝ) / ((b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ)) := by
          field_simp [(by linarith : Q' ≠ 0), (by exact_mod_cast hb_pos : (0 : ℝ) < (b : ℝ)).ne',
            (by exact_mod_cast hc_pos : (0 : ℝ) < (c : ℝ)).ne', (by exact_mod_cast hLc_pos : (0 : ℝ) < (L_c : ℝ)).ne',
            (by exact_mod_cast ha_pos : (0 : ℝ) < (a : ℝ)).ne']
        rw [heq]; exact (div_le_self (by positivity) hden1).trans hhg_le
      calc 2 * (⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊ : ℝ) *
            (((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) * (4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ))))
          = 8 * C_K * (⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊ : ℝ) *
              (((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) * T₀) * M * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)) := by ring
        _ ≤ 8 * C_K * (32 * Q_lev) * (2 * Q_lev) * Q_lev * Q_lev ^ (-14 : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR1_le (by positivity))
              hprod_le (by positivity) (by positivity)) hM_le (by positivity) (by positivity))
              hpow_crush (by positivity) (by positivity)
        _ = 512 * C_K * Q_lev ^ (3 : ℝ) * Q_lev ^ (-14 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    · rw [ite_eq_right hdvd]; positivity
  set B_pt : ℝ := 512 * C_K * Q_lev ^ (3 : ℝ) * Q_lev ^ (-14 : ℝ)
  have hBpt_nn : 0 ≤ B_pt := by unfold B_pt; positivity
  have hcard_Icc (N : ℕ) : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show N + 1 - 1 = N by omega)
  have hcard_ds : (d_s.divisors.card : ℝ) ≤ Q_lev :=
    (show (d_s.divisors.card : ℝ) ≤ (d_s : ℝ) by
      have hsub : d_s.divisors ⊆ Finset.Icc 1 d_s := fun b hb =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb, Nat.le_of_dvd hd_s (Nat.mem_divisors.mp hb).1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)).trans hd_s_le
  have hcard_2F : (⌊2 * F⌋₊ : ℝ) ≤ 2 * Q_lev := (Nat.floor_le (by positivity)).trans (by linarith)
  have hcard_2M : (⌊2 * M⌋₊ : ℝ) ≤ 2 * Q_lev := (Nat.floor_le (by positivity)).trans (by linarith)
  have hinner_g (g : ℕ) (hg : g ∈ Finset.Icc 1 ⌊2 * F⌋₊) :
      (∑ d ∈ g.divisors, ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
        ∑ _f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
          ∑ _f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ _m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, B_pt) ≤
        32 * Q_lev ^ 5 * B_pt := by
    have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hg_le : (g : ℝ) ≤ 2 * Q_lev := ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hg).2).trans (by linarith)
    have hcard_g : (g.divisors.card : ℝ) ≤ 2 * Q_lev :=
      (show (g.divisors.card : ℝ) ≤ (g : ℝ) by
        have hsub : g.divisors ⊆ Finset.Icc 1 g := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp hd).1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)).trans hg_le
    have hcard_a : (⌊2 * F / (g : ℝ)⌋₊ : ℝ) ≤ 2 * Q_lev :=
      (Nat.floor_le (by positivity)).trans ((div_le_self (by positivity) (by exact_mod_cast hg_pos)).trans (by linarith))
    simp only [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
    have hfilt_le : ∀ a : ℕ, (((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card : ℝ) ≤ 2 * Q_lev := fun a =>
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (by rw [hcard_Icc]; exact hcard_2F)
    have hper_a (a : ℕ) : (((Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁)).card : ℝ) *
        ((⌊2 * F⌋₊ : ℝ) * ((⌊2 * M⌋₊ : ℝ) * B_pt)) ≤ (2 * Q_lev) * ((2 * Q_lev) * ((2 * Q_lev) * B_pt)) := by
      have := hfilt_le a; gcongr
    calc (g.divisors.card : ℝ) * ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, _
        ≤ (2 * Q_lev) * ∑ _a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊, ((2 * Q_lev) * ((2 * Q_lev) * ((2 * Q_lev) * B_pt))) :=
          mul_le_mul hcard_g (Finset.sum_le_sum fun a _ => hper_a a)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2 * Q_lev) * ((⌊2 * F / (g : ℝ)⌋₊ : ℝ) * ((2 * Q_lev) * ((2 * Q_lev) * ((2 * Q_lev) * B_pt)))) := by
          simp only [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
      _ ≤ (2 * Q_lev) * ((2 * Q_lev) * ((2 * Q_lev) * ((2 * Q_lev) * ((2 * Q_lev) * B_pt)))) := by gcongr
      _ = 32 * Q_lev ^ 5 * B_pt := by ring
  have hQFM1 : 1 ≤ Q' * F * M := by nlinarith [mul_le_mul hF hM (by positivity) (by positivity)]
  have hQpow_le1 : Q_lev ^ (11 : ℝ) * Q_lev ^ (-14 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hQlev_pos, show (11 : ℝ) + -14 = -3 by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQlev1 (by norm_num)
  calc (∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊, _)
      ≤ ∑ _c ∈ Finset.Icc 1 C₀, ∑ _b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
          ∑ d ∈ g.divisors, ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
            ∑ _f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
              ∑ _f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ _m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, B_pt :=
        Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun g hg =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun f₁ _ =>
            Finset.sum_le_sum fun f₂ _ => Finset.sum_le_sum fun m₂ _ => hterm_B c b g d a f₁ f₂ m₂ hc hb hg hd ha
    _ ≤ ∑ _c ∈ Finset.Icc 1 C₀, ∑ _b ∈ d_s.divisors, ∑ _g ∈ Finset.Icc 1 ⌊2 * F⌋₊, (32 * Q_lev ^ 5 * B_pt) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun g hg => hinner_g g hg
    _ = (C₀ : ℝ) * ((d_s.divisors.card : ℝ) * ((⌊2 * F⌋₊ : ℝ) * (32 * Q_lev ^ 5 * B_pt))) := by
        simp only [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
    _ ≤ (C_c * Q_lev) * (Q_lev * ((2 * Q_lev) * (32 * Q_lev ^ 5 * B_pt))) := by gcongr
    _ = 32768 * C_K * C_c * (Q_lev ^ (11 : ℝ) * Q_lev ^ (-14 : ℝ)) := by
        unfold B_pt
        have h8 : Q_lev ^ 8 = Q_lev ^ (8 : ℝ) := (Real.rpow_natCast Q_lev 8).symm
        have h11 : Q_lev ^ (8 : ℝ) * Q_lev ^ (3 : ℝ) = Q_lev ^ (11 : ℝ) := by
          rw [← Real.rpow_add hQlev_pos]; norm_num
        calc (C_c * Q_lev) * (Q_lev * ((2 * Q_lev) * (32 * Q_lev ^ 5 * (512 * C_K * Q_lev ^ (3 : ℝ) * Q_lev ^ (-14 : ℝ)))))
            = 32768 * C_K * C_c * ((Q_lev ^ 8 * Q_lev ^ (3 : ℝ)) * Q_lev ^ (-14 : ℝ)) := by ring
          _ = 32768 * C_K * C_c * (Q_lev ^ (11 : ℝ) * Q_lev ^ (-14 : ℝ)) := by rw [h8, h11]
    _ ≤ 2000000 * C_K * C_c * (Q' * F * M) := by
        calc 32768 * C_K * C_c * (Q_lev ^ (11 : ℝ) * Q_lev ^ (-14 : ℝ))
            ≤ 32768 * C_K * C_c * 1 := mul_le_mul_of_nonneg_left hQpow_le1 (by positivity)
          _ ≤ 2000000 * C_K * C_c * (Q' * F * M) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hCK.le) (by linarith))
                hQFM1 zero_le_one (by positivity)

/-- Exact Range 1 outer summation over `(c, b, g, d, a, f₁, f₂, m₂, σ, R)` (`h_g * R * c * Q' ≤ 32 F² M`),
bounding both the `l = 0` Ramanujan gcd sum and the `l ≠ 0` non-stationary `(T₀ / R)^(-K)` sum! -/
theorem range1_outer_sum_bound {d_s C₀ K : ℕ} {F M Q' Q_lev C_c C_K δ η C_τ : ℝ}
    (hd_s : 1 ≤ d_s) (_hK : 2 ≤ K) (hF : 1 ≤ F) (hM : 1 ≤ M) (hQ' : 1 ≤ Q')
    (hQlev : Q_lev = (d_s : ℝ) * Q') (hFM : F * M ≤ Q') (h4F : 4 * F ≤ Q')
    (hCc : 1 ≤ C_c) (hCK : 0 < C_K) (hC₀ : (C₀ : ℝ) ≤ C_c * Q_lev)
    (_hδ : 0 < δ) (hKδ : 14 ≤ (K : ℝ) * (δ / 2)) (_hQbig : 65536 ≤ Q_lev ^ δ)
    (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    (∑ c ∈ Finset.Icc 1 C₀, ∑ b ∈ d_s.divisors, ∑ g ∈ Finset.Icc 1 ⌊2 * F⌋₊,
      ∑ d ∈ g.divisors,
        let h_g := g / d
        let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
        ∑ a ∈ Finset.Icc 1 ⌊2 * F / (g : ℝ)⌋₊,
          let T₀ := Q' / ((L_c * a : ℕ) : ℝ)
          ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f₁ => g * a ∣ f₁),
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              if h_g ∣ f₂ * m₂ then
                ∑ _σ ∈ ({(1 : ℤ), -1} : Finset ℤ),
                  ∑ R ∈ Finset.Icc 1 ⌊32 * F ^ 2 * M / ((h_g : ℝ) * (c : ℝ) * Q')⌋₊,
                    ((h_g : ℝ) / ((b : ℝ) * (c : ℝ) * Q')) *
                      (10 * M * (T₀ / (R : ℝ)) * (Nat.gcd R (((f₂ * m₂) / h_g) * (f₁ / (g * a))) : ℝ) +
                       4 * C_K * M * T₀ * (Q_lev ^ (δ / 2)) ^ (-(K : ℤ)))
              else 0) ≤
      (2560 * C_τ ^ 5 * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) *
        (1 + Real.log (max 1 (32 * Q_lev))) * (1 + Real.log (max 1 (C₀ : ℝ))) +
        2000000 * C_K * C_c) * (Q' * F * M) := by
  have hcard_σ : ({(1 : ℤ), -1} : Finset ℤ).card = 2 := by decide
  refine le_of_eq_of_le (b := r1PartASum d_s C₀ F M Q' + r1PartBSum d_s C₀ K F M Q' Q_lev C_K δ) ?_ ?_
  · unfold r1PartASum r1PartBSum
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f₁ _ =>
        Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    by_cases hdvd : g / d ∣ f₂ * m₂
    · simp only [ite_eq_left hdvd, mul_add, Finset.sum_add_distrib, Finset.sum_const, hcard_σ, Nat.card_Icc, nsmul_eq_mul]
      rw [show ⌊32 * F ^ 2 * M / (((g / d : ℕ) : ℝ) * (c : ℝ) * Q')⌋₊ + 1 - 1 =
        ⌊32 * F ^ 2 * M / (((g / d : ℕ) : ℝ) * (c : ℝ) * Q')⌋₊ by omega]
      refine congrArg₂ (· + ·) ?_ (by ring)
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ => by ring
    · simp [hdvd]
  · rw [add_mul]
    exact add_le_add (range1_outer_partA hd_s hF hM hQ' hQlev hFM h4F hη hC_τ hτ)
      (range1_outer_partB hd_s hF hM hQ' hQlev hFM h4F hCc hCK hC₀ hKδ)

end Bfi47Spec.Watt
end
