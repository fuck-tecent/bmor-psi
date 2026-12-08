import Mathlib.NumberTheory.Bertrand
import Conjectures.Erdos.P374.StepanovSieve
import Conjectures.Erdos.P374.DensitySmooth
import Conjectures.Erdos.P374.Analytic

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (MAIN ASSEMBLY PARAMETERIZED OVER RH AND GRH).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real Filter
open scoped BigOperators

section AsymptoticHelpers

lemma eventually_const_le_rpow (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, c ≤ (X : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

lemma eventually_const_lt_rpow (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, c < (X : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop c

lemma eventually_const_le_log (c : ℝ) :
    ∀ᶠ X : ℕ in atTop, c ≤ Real.log (X : ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

lemma eventually_mul_log_pow_le_rpow (c : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, c * (Real.log (X : ℝ)) ^ k ≤ (X : ℝ) ^ δ := by
  let δ' : ℝ := δ / (2 * ((k : ℝ) + 1))
  have hδ' : 0 < δ' := by positivity
  let K : ℝ := max c 0 * (1 / δ') ^ k
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_const_le_rpow K (show 0 < δ / 2 by positivity)] with X hX2 hXK
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hlog_le : Real.log (X : ℝ) ≤ (1 / δ') * (X : ℝ) ^ δ' := by
    have := log_le_rpow_div hXpos hδ'
    rw [one_div_mul_eq_div]; exact this
  have hpow_le : (Real.log (X : ℝ)) ^ k ≤ (1 / δ') ^ k * (X : ℝ) ^ (δ / 2) := by
    calc (Real.log (X : ℝ)) ^ k
        ≤ ((1 / δ') * (X : ℝ) ^ δ') ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
      _ = (1 / δ') ^ k * ((X : ℝ) ^ δ') ^ k := mul_pow _ _ _
      _ = (1 / δ') ^ k * (X : ℝ) ^ (δ' * (k : ℝ)) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      _ ≤ (1 / δ') ^ k * (X : ℝ) ^ (δ / 2) := by
            gcongr
            dsimp only [δ']
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
            nlinarith
  have hsplit : (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) = (X : ℝ) ^ δ := by
    rw [← Real.rpow_add hXpos]; ring_nf
  calc c * (Real.log (X : ℝ)) ^ k
      ≤ max c 0 * (Real.log (X : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) (pow_nonneg hlog_nn k)
    _ ≤ max c 0 * ((1 / δ') ^ k * (X : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left hpow_le (le_max_right c 0)
    _ = K * (X : ℝ) ^ (δ / 2) := by dsimp only [K]; ring
    _ ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hXK (Real.rpow_nonneg hXpos.le _)
    _ = (X : ℝ) ^ δ := hsplit

lemma exists_small_alpha {κ C₀ : ℝ} (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 200 ∧
      C₀ * Real.exp (-1 / (10 * α)) ≤ κ * α / 100 := by
  let t : ℝ := max 20 (2000 * C₀ / κ)
  have ht20 : 20 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have ht_C : 2000 * C₀ / κ ≤ t := le_max_right _ _
  refine ⟨1 / (10 * t), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have harg : -1 / (10 * (1 / (10 * t))) = -t := by field_simp [ht_pos.ne']
    rw [harg, Real.exp_neg]
    have hexp_ge : 1000 * C₀ * t / κ ≤ Real.exp t := by
      have hq := Real.quadratic_le_exp_of_nonneg ht_pos.le
      have h1 : 1000 * C₀ / κ ≤ t / 2 := by linarith [show 1000 * C₀ / κ = (2000 * C₀ / κ) / 2 by ring]
      have h2 : (1000 * C₀ / κ) * t ≤ (t / 2) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
      have h3 : (t / 2) * t = t ^ 2 / 2 := by ring
      have h4 : (1000 * C₀ / κ) * t = 1000 * C₀ * t / κ := by ring
      linarith
    rw [mul_inv_le_iff₀ (Real.exp_pos t)]
    have hmul : C₀ ≤ (κ * (1 / (10 * t)) / 100) * (1000 * C₀ * t / κ) := by
      field_simp [hκ.ne', ht_pos.ne']; norm_num
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))

end AsymptoticHelpers

section PrimeFreeAndExclusion

/-- If `n.descFactorial ℓ₁ * R` is a square with `R` not divisible by any prime `> n - ℓ₁`
and `1 <= ℓ₁ < n` (`n >= 2`), then `(n - ℓ₁, n]` is completely prime-free (via Bertrand). -/
theorem top_block_prime_free {n ℓ₁ R : ℕ} (_hn2 : 2 ≤ n) (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁n : ℓ₁ < n)
    (hR_pos : 0 < R)
    (hR_ndvd : ∀ q : ℕ, q.Prime → n - ℓ₁ < q → ¬ q ∣ R)
    (hsq : IsSquare (n.descFactorial ℓ₁ * R)) :
    ∀ q : ℕ, q.Prime → n - ℓ₁ < q → q ≤ n → False := by
  have hno_upper : ∀ q : ℕ, q.Prime → n / 2 < q → n - ℓ₁ < q → q ≤ n → False := by
    intro q hq hhalf hlo hhi
    have hv1 := factorization_descFactorial_eq_one_of_half_lt hq hℓ₁n.le hhalf hlo hhi
    have hv2 : R.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hR_ndvd q hq hlo)
    have hv : (n.descFactorial ℓ₁ * R).factorization q = 1 := by
      rw [Nat.factorization_mul (descFactorial_pos hℓ₁n.le).ne' hR_pos.ne',
        Finsupp.add_apply, hv1, hv2, add_zero]
    rcases hsq with ⟨w, hw⟩
    have hw_ne : w ≠ 0 := fun h => by
      rw [h, mul_zero] at hw
      exact mul_ne_zero (descFactorial_pos hℓ₁n.le).ne' hR_pos.ne' hw
    have hev : Even ((n.descFactorial ℓ₁ * R).factorization q) := by
      rw [hw, Nat.factorization_mul hw_ne hw_ne, Finsupp.add_apply]
      exact ⟨w.factorization q, rfl⟩
    rw [hv] at hev
    exact Nat.not_even_one hev
  have hhalf_lt : n / 2 < n - ℓ₁ := by
    by_contra hle
    obtain ⟨q, hqp, hqlo, hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    exact hno_upper q hqp hqlo (by omega) (by omega)
  intro q hq hlo hhi
  exact hno_upper q hq (by omega) hlo hhi

/-- Bound on `c` from `theta(c) - theta(c/2) <= B * log X`. -/
lemma bound_c_of_theta_dyadic {c X_dy : ℕ} {X B : ℝ}
    (hdy : ∀ y : ℝ, (X_dy : ℝ) ≤ y → y / 4 ≤ Chebyshev.theta y - Chebyshev.theta (y / 2))
    (hth : Chebyshev.theta (c : ℝ) - Chebyshev.theta ((c : ℝ) / 2) ≤ B * Real.log X) :
    (c : ℝ) ≤ max (X_dy : ℝ) (4 * B * Real.log X) := by
  by_cases hc : (c : ℝ) ≤ (X_dy : ℝ)
  · exact hc.trans (le_max_left _ _)
  · have h1 := hdy (c : ℝ) (le_of_not_ge hc)
    exact (show (c : ℝ) ≤ 4 * B * Real.log X by linarith).trans (le_max_right _ _)

/-- Exclude a prime `p` with `v_p(n) = 1` when `ℓ₁ < p` and `p` does not divide `R`. -/
lemma contra_of_top_prime {n ℓ₁ R p : ℕ} (hp : p.Prime)
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁n : ℓ₁ < n) (hℓ₁p : ℓ₁ ≤ p) (hvp : n.factorization p = 1)
    (hR_pos : 0 < R) (hR_ndvd : ¬ p ∣ R)
    (hsq : IsSquare (n.descFactorial ℓ₁ * R)) : False := by
  have hv1 := factorization_descFactorial_at_top_prime hp hℓ₁ hℓ₁n.le hℓ₁p hvp
  have hv2 : R.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hR_ndvd
  have hv : (n.descFactorial ℓ₁ * R).factorization p = 1 := by
    rw [Nat.factorization_mul (descFactorial_pos hℓ₁n.le).ne' hR_pos.ne',
      Finsupp.add_apply, hv1, hv2, add_zero]
  rcases hsq with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := fun h => by
    rw [h, mul_zero] at hw
    exact mul_ne_zero (descFactorial_pos hℓ₁n.le).ne' hR_pos.ne' hw
  have hev : Even ((n.descFactorial ℓ₁ * R).factorization p) := by
    rw [hw, Nat.factorization_mul hw_ne hw_ne, Finsupp.add_apply]
    exact ⟨w.factorization p, rfl⟩
  rw [hv] at hev
  exact Nat.not_even_one hev

/-- Every prime in `(c/2, c]` divides `D` whenever `IsSquare (D * c!)`. -/
lemma primes_half_c_dvd_of_isSquare {D c : ℕ} (hD : 0 < D)
    (hsq : IsSquare (D * c.factorial)) :
    ∀ q : ℕ, q.Prime → c / 2 < q → q ≤ c → q ∣ D := by
  intro q hq hlo hhi
  by_contra hndvd
  have hv1 : D.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have hv2 : c.factorial.factorization q = 1 :=
    factorization_factorial_eq_one_of_half_lt hq hlo hhi
  have hv : (D * c.factorial).factorization q = 1 := by
    rw [Nat.factorization_mul hD.ne' (Nat.factorial_ne_zero c), Finsupp.add_apply,
      hv1, hv2, zero_add]
  rcases hsq with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := fun h => by
    rw [h, mul_zero] at hw
    exact mul_ne_zero hD.ne' (Nat.factorial_ne_zero c) hw
  have hev : Even ((D * c.factorial).factorization q) := by
    rw [hw, Nat.factorization_mul hw_ne hw_ne, Finsupp.add_apply]
    exact ⟨w.factorization q, rfl⟩
  rw [hv] at hev
  exact Nat.not_even_one hev

end PrimeFreeAndExclusion

end Conjectures.Erdos.P374Aux
