import Mathlib

theorem Conjectures.Goldbach.ExploreDyadic2kWeylBadCosetPowerSavingTransfer : (letI := Classical.propDecidable;
∀ (k : ℕ) (C_b ε : ℝ) (B : Set ℝ) (S_bad : ℝ → ℂ),
  1 ≤ k → 0 ≤ C_b → 0 < ε →
  MeasurableSet B → B ⊆ Set.Icc (0 : ℝ) 1 →
  let μ := MeasureTheory.Measure.restrict MeasureTheory.volume B;
  MeasureTheory.AEStronglyMeasurable S_bad μ →
  (∀ α ∈ B, ‖S_bad α‖ ≤ C_b * (((2 ^ k : ℕ) : ℝ) ^ (((7 : ℝ) / 8) + ε))) →
  MeasureTheory.integral μ (fun α : ℝ => ‖S_bad α‖ ^ 4) ≤
    (C_b ^ 4) * (((2 ^ k : ℕ) : ℝ) ^ (((7 : ℝ) / 2) + 4 * ε)) *
      MeasureTheory.volume.real B) := by
  intro k C_b ε B S_bad _ hCb _ hB hBsub μ _ hbound
  have hH : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfin : MeasureTheory.volume B < ⊤ :=
    (MeasureTheory.measure_mono hBsub).trans_lt measure_Icc_lt_top
  have hpow : (C_b * (((2 ^ k : ℕ) : ℝ) ^ (((7 : ℝ) / 8) + ε))) ^ 4 =
      C_b ^ 4 * (((2 ^ k : ℕ) : ℝ) ^ (((7 : ℝ) / 2) + 4 * ε)) := by
    rw [mul_pow, ← Real.rpow_natCast (((2 ^ k : ℕ) : ℝ) ^ (((7 : ℝ) / 8) + ε)) 4,
      ← Real.rpow_mul hH]
    congr 2
    push_cast; ring
  have hC : ∀ α ∈ B, ‖‖S_bad α‖ ^ 4‖ ≤ C_b ^ 4 * (((2 ^ k : ℕ) : ℝ) ^ (((7 : ℝ) / 2) + 4 * ε)) := by
    intro α hα
    rw [norm_pow, norm_norm, ← hpow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound α hα) 4
  have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hC
  exact (Real.le_norm_self _).trans h
