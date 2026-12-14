import Mathlib
import Main
import Conjectures.Goldbach.RhShortIntervalLarge

namespace PigeonholeBridge

open Filter

/-- `123 log² x` is eventually below any positive power of `x`. -/
theorem log_sq_le_rpow (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, 123 * Real.log x ^ 2 ≤ x ^ r := by
  have h := (isLittleO_log_rpow_atTop (by linarith : (0:ℝ) < r / 2)).bound
    (by norm_num : (0:ℝ) < 1 / 12)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  have hl0 := Real.log_nonneg hx1
  have hsq : (x ^ (r / 2)) ^ 2 = x ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hr0 : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
  calc 123 * Real.log x ^ 2 ≤ 123 * (1 / 12 * x ^ (r / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hx 2) (by norm_num)
    _ = 123 / 144 * x ^ r := by rw [mul_pow, hsq]; ring
    _ ≤ x ^ r := by linarith

end PigeonholeBridge

theorem Conjectures.Goldbach.ExplorePigeonholeShortIntervalGoldbachBridge : (letI := Classical.propDecidable;
∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → θ₁ < 1 → 0 < θ₂ → θ₂ < 1 →
  (∃ (c₁ : ℝ) (X₁ : ℕ), 0 < c₁ ∧ 16 ≤ X₁ ∧
    ∀ (X : ℕ), X₁ ≤ X →
      let Y : ℕ := Nat.floor ((X : ℝ) ^ θ₁);
      c₁ * (Y : ℝ) / Real.log (X : ℝ) ≤
        (((Finset.Ioc (X - 2 * Y) (X - Y)).filter
          (fun p : ℕ => Nat.Prime p ∧ 3 ≤ p)).card : ℝ)) →
  (∀ (η : ℝ), 0 < η →
    ∃ (C₂ : ℝ) (Y₁ : ℕ), 0 < C₂ ∧ 16 ≤ Y₁ ∧
      ∀ (Y : ℕ), Y₁ ≤ Y →
        let H : ℕ := Nat.ceil ((Y : ℝ) ^ (θ₂ + η));
        (((Finset.Ico Y (2 * Y)).filter (fun m : ℕ =>
            ∀ p₂ : ℕ, Nat.Prime p₂ → 3 ≤ p₂ →
              ¬ (m < p₂ ∧ p₂ ≤ m + H))).card : ℝ) ≤
          C₂ * (Y : ℝ) / ((Real.log (Y : ℝ)) ^ 2)) →
  ∀ (ε : ℝ), 0 < ε →
    ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ X →
        ∃ (p₁ p₂ : ℕ),
          Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ 2 ∣ (p₁ + p₂) ∧
          X < p₁ + p₂ ∧
          ((p₁ + p₂ : ℕ) : ℝ) ≤ (X : ℝ) + ((X : ℝ) ^ (θ₁ * θ₂ + ε))) := by
  intro θ₁ θ₂ h1 _ h2 _ _ _ ε hε
  have hr : 0 < θ₁ * θ₂ + ε := by have := mul_pos h1 h2; linarith
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (PigeonholeBridge.log_sq_le_rpow _ hr)
  refine ⟨max 1100000000000000000 ⌈x₁⌉₊, le_max_of_le_left (by norm_num), fun X hX => ?_⟩
  have hXbig : (1100000000000000000 : ℝ) ≤ X := by
    have : 1100000000000000000 ≤ X := le_trans (le_max_left _ _) hX
    exact_mod_cast this
  have hXr : x₁ ≤ (X : ℝ) := by
    have : ⌈x₁⌉₊ ≤ X := le_trans (le_max_right _ _) hX
    exact (Nat.le_ceil x₁).trans (by exact_mod_cast this)
  obtain ⟨p, q, hp, hq, hpo, hqo, hlt, hle⟩ :=
    Conjectures.Goldbach.RhShortIntervalLarge riemannHypothesis (X : ℝ) hXbig
  refine ⟨p, q, hp, hq, (hpo.add_odd hqo).two_dvd, by exact_mod_cast hlt, ?_⟩
  linarith [hx₁ X hXr]
