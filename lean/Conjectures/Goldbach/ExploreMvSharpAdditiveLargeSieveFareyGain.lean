import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreMvSharpAdditiveLargeSieveFareyGain : (letI := Classical.propDecidable;
∀ (N Q δ : ℝ), 1 ≤ N → 1 ≤ Q → δ = 1 / (Q ^ 2) →
  (N - 1 + δ⁻¹ = N - 1 + Q ^ 2) ∧
  (0 < N - 1 + δ⁻¹) ∧
  (N - 1 + δ⁻¹ < N + Q ^ 2)) := by
  intro N Q δ hN hQ hδ
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hsq : 0 < Q ^ 2 := pow_pos hQpos 2
  have hinv : δ⁻¹ = Q ^ 2 := by
    rw [hδ, one_div, inv_inv]
  rw [hinv]
  constructor
  · rfl
  constructor <;> linarith
