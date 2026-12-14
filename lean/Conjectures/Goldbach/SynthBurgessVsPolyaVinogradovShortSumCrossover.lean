import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthBurgessVsPolyaVinogradovShortSumCrossover : (letI := Classical.propDecidable;
∀ (r : ℕ) (α : ℝ), 2 ≤ r → let B := α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2); (B < α ↔ 1 / 4 + 1 / (4 * (r : ℝ)) < α) ∧ (B < 1 / 2 ↔ α < 1 / 2 + 1 / (4 * (r : ℝ))) ∧ (1 / 2 + 1 / (4 * (r : ℝ))) - (1 / 4 + 1 / (4 * (r : ℝ))) = 1 / 4) := by
  intro r α hr B
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < (r : ℝ) := by linarith
  have hm : 0 < (r : ℝ) - 1 := by linarith
  have e₁ : (r : ℝ) * (α - B) = α - (1 / 4 + 1 / (4 * (r : ℝ))) := by
    dsimp only [B]
    field_simp [ne_of_gt hpos] <;> ring
  have e₂ : (r : ℝ) * (1 / 2 - B) =
      ((r : ℝ) - 1) * ((1 / 2 + 1 / (4 * (r : ℝ))) - α) := by
    dsimp only [B]
    field_simp [ne_of_gt hpos] <;> ring
  refine ⟨?_, ?_, by ring⟩
  · calc
      B < α ↔ 0 < α - B := sub_pos.symm
      _ ↔ 0 < (r : ℝ) * (α - B) := (mul_pos_iff_of_pos_left hpos).symm
      _ ↔ 0 < α - (1 / 4 + 1 / (4 * (r : ℝ))) := by rw [e₁]
      _ ↔ _ := sub_pos
  · calc
      B < 1 / 2 ↔ 0 < 1 / 2 - B := sub_pos.symm
      _ ↔ 0 < (r : ℝ) * (1 / 2 - B) := (mul_pos_iff_of_pos_left hpos).symm
      _ ↔ 0 < ((r : ℝ) - 1) * ((1 / 2 + 1 / (4 * (r : ℝ))) - α) := by rw [e₂]
      _ ↔ 0 < (1 / 2 + 1 / (4 * (r : ℝ))) - α := mul_pos_iff_of_pos_left hm
      _ ↔ _ := sub_pos
