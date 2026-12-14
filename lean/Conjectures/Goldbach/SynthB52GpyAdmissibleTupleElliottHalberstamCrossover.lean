import Mathlib

theorem Conjectures.Goldbach.SynthB52GpyAdmissibleTupleElliottHalberstamCrossover :
    (letI := Classical.propDecidable
     ∀ (M1 M2 : ℝ), 4 < M1 → M1 < M2 →
      (2 / M1 < 1 / 2) ∧
      ((1 : ℝ) / 2 - 2 / M1 = (M1 - 4) / (2 * M1)) ∧
      (0 < (M1 - 4) / (2 * M1)) ∧
      ((M1 - 4) / (2 * M1) < (M2 - 4) / (2 * M2)) ∧
      ((M2 - 4) / (2 * M2) < 1 / 2)) := by
  classical
  intro M1 M2 h1 h2
  have hM1 : (0 : ℝ) < M1 := by linarith
  have hM2 : (0 : ℝ) < M2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hM1]
    nlinarith
  · field_simp
    ring
  · exact div_pos (by linarith) (by positivity)
  · have hpos : (0 : ℝ) < (M2 - 4) / (2 * M2) - (M1 - 4) / (2 * M1) := by
      field_simp
      nlinarith
    linarith
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M2)]
    nlinarith
