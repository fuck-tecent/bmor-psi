import Mathlib

namespace Conjectures.Goldbach.SynthShortIntervalExceptionalSavingToHalfSurvivalAux

theorem half (I : Finset ℕ) (R : ℕ → ℝ) (m₀ C δ : ℝ)
    (i1 : DecidablePred (fun n : ℕ => R n ≤ m₀ / 2))
    (i2 : DecidablePred (fun n : ℕ => m₀ / 2 < R n))
    (h16 : 16 ≤ I.card) (h2C : 2 * C ≤ ((I.card : ℝ) ^ δ))
    (hbad : ((@Finset.filter ℕ (fun n : ℕ => R n ≤ m₀ / 2) i1 I).card : ℝ) ≤
      C * ((I.card : ℝ) ^ (1 - δ))) :
    ((I.card : ℝ) / 2) ≤ ((@Finset.filter ℕ (fun n : ℕ => m₀ / 2 < R n) i2 I).card : ℝ) := by
  have hcov : I ⊆ @Finset.filter ℕ (fun n : ℕ => R n ≤ m₀ / 2) i1 I ∪
      @Finset.filter ℕ (fun n : ℕ => m₀ / 2 < R n) i2 I := by
    intro n hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : R n ≤ m₀ / 2
    · exact Or.inl ⟨hn, h⟩
    · exact Or.inr ⟨hn, not_le.mp h⟩
  have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hc' : (I.card : ℝ) ≤
      ((@Finset.filter ℕ (fun n : ℕ => R n ≤ m₀ / 2) i1 I).card : ℝ) +
      ((@Finset.filter ℕ (fun n : ℕ => m₀ / 2 < R n) i2 I).card : ℝ) := by
    exact_mod_cast hc
  have hn0 : (0 : ℝ) < (I.card : ℝ) := by
    have h : (16 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast h16
    linarith
  have e : (I.card : ℝ) ^ δ * (I.card : ℝ) ^ (1 - δ) = (I.card : ℝ) := by
    rw [← Real.rpow_add hn0]
    have h : δ + (1 - δ) = 1 := by ring
    rw [h, Real.rpow_one]
  have hp : 0 ≤ (I.card : ℝ) ^ (1 - δ) := (Real.rpow_pos_of_pos hn0 _).le
  have h4 := mul_le_mul_of_nonneg_right h2C hp
  rw [e] at h4
  linarith

end Conjectures.Goldbach.SynthShortIntervalExceptionalSavingToHalfSurvivalAux

theorem Conjectures.Goldbach.SynthShortIntervalExceptionalSavingToHalfSurvival : (letI := Classical.propDecidable;
∀ (I : Finset ℕ) (R : ℕ → ℝ) (m₀ C δ : ℝ),
  16 ≤ I.card → 0 < m₀ → 0 ≤ C → 0 < δ →
  2 * C ≤ ((I.card : ℝ) ^ δ) →
  ((I.filter (fun n : ℕ => R n ≤ m₀ / 2)).card : ℝ) ≤ C * ((I.card : ℝ) ^ (1 - δ)) →
  ((I.card : ℝ) / 2) ≤ ((I.filter (fun n : ℕ => m₀ / 2 < R n)).card : ℝ)) := by
  intro I R m₀ C δ h16 _ _ _ h2C hbad
  exact Conjectures.Goldbach.SynthShortIntervalExceptionalSavingToHalfSurvivalAux.half I R m₀ C δ _ _ h16 h2C hbad
