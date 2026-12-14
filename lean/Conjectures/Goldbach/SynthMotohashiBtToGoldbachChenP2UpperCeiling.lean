import Mathlib


theorem Conjectures.Goldbach.SynthMotohashiBtToGoldbachChenP2UpperCeiling : (letI := Classical.propDecidable;
∀ (θ M S : ℝ), 0 < θ → θ < 1 → 0 < M → let U_mv := (2 / (1 - θ)) * M; let U_mot := (16 / (8 - 3 * θ)) * M; (S - (1 / 2) * U_mot) - (S - (1 / 2) * U_mv) = 5 * θ * M / ((1 - θ) * (8 - 3 * θ)) ∧ S - (1 / 2) * U_mv < S - (1 / 2) * U_mot) := by
  intro θ M S h0 h1 hM U_mv U_mot
  have ha : (1 - θ) ≠ 0 := (sub_pos.mpr h1).ne'
  have hb8 : (0 : ℝ) < 8 - 3 * θ := by linarith
  have hb : (8 - 3 * θ) ≠ 0 := hb8.ne'
  have e : (S - (1 / 2) * U_mot) - (S - (1 / 2) * U_mv) =
      5 * θ * M / ((1 - θ) * (8 - 3 * θ)) := by
    simp only [U_mv, U_mot]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have pos : 0 < 5 * θ * M / ((1 - θ) * (8 - 3 * θ)) :=
    div_pos (mul_pos (mul_pos (by norm_num) h0) hM) (mul_pos (sub_pos.mpr h1) hb8)
  refine ⟨e, ?_⟩
  linarith
