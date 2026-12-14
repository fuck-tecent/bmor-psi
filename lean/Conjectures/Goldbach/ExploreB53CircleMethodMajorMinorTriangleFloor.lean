import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreB53CircleMethodMajorMinorTriangleFloor : (letI := Classical.propDecidable;
∀ (M E_maj E_min alpha beta : ℝ),
  0 < M → 0 ≤ alpha → 0 ≤ beta → alpha + beta < 1 →
  |E_maj| ≤ alpha * M → |E_min| ≤ beta * M →
  let R : ℝ := M + E_maj + E_min
  (1 - alpha - beta) * M ≤ R ∧ R ≤ (1 + alpha + beta) * M ∧ 0 < R) := by
  intro M E_maj E_min alpha beta hM _ha _hb hab hmaj hmin
  obtain ⟨hmajL,hmajU⟩ := abs_le.mp hmaj
  obtain ⟨hminL,hminU⟩ := abs_le.mp hmin
  have hpos : 0 < (1-alpha-beta)*M := mul_pos (by linarith only [hab]) hM
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [hmajL,hmajU,hminL,hminU,hpos]
