import Mathlib

import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2

theorem Conjectures.Goldbach.KcDeviationWindowPowerExistence : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ (β : ℝ), 5/8 < β → β < 1 → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∃ (r p q p' q' : ℕ), Nat.Prime r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime p' ∧ Nat.Prime q' ∧ (r : ℝ) ≤ (M : ℝ) ^ (β / (d : ℝ)) ∧ p + q + 2 * r ^ d = M ∧ |(p : ℝ) - q| ≤ 2 * (M : ℝ) ^ β ∧ p' + q' = M + 2 * r ^ d ∧ |(p' : ℝ) - q'| ≤ 2 * (M : ℝ) ^ β) := by
  classical
  dsimp only
  intro d hd β hβ _
  obtain ⟨C, hC, hrep⟩ := Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2 d hd
  refine ⟨C, hC, ?_⟩
  intro M hM hMC
  obtain ⟨r, p, q, p', q', hr, hp, hq, hp', hq', hrpow, hminus, hdiff, hplus, hdiff'⟩ :=
    hrep M hM hMC
  have hm : (1 : ℝ) ≤ M := hC.trans hMC
  have hscale : (M : ℝ) ^ ((4 : ℝ) / 7) ≤ (M : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hroot : ((M : ℝ) ^ (β / (d : ℝ))) ^ d = (M : ℝ) ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M), div_mul_cancel₀ _ hd0]
  have hrbound : (r : ℝ) ≤ (M : ℝ) ^ (β / (d : ℝ)) := by
    apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
    rw [hroot]
    exact hrpow.trans hscale
  have htwo : (M : ℝ) ^ β ≤ 2 * (M : ℝ) ^ β := by
    linarith [Real.rpow_nonneg (Nat.cast_nonneg M) β]
  exact ⟨r, p, q, p', q', hr, hp, hq, hp', hq', hrbound, hminus,
    hdiff.trans (hscale.trans htwo), hplus, hdiff'.trans (hscale.trans htwo)⟩
