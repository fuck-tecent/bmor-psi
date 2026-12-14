import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthVaughanMinorArcSavingExponentOptimization : (letI := Classical.propDecidable;
∀ (u v : ℝ),
  ((4 : ℝ) / 5 ≤ max (max (1 - u / 2) (1 - v / 2)) (u + v)) ∧
  (max (max (1 - u / 2) (1 - v / 2)) (u + v) = (4 : ℝ) / 5 ↔
    u = (2 : ℝ) / 5 ∧ v = (2 : ℝ) / 5)) := by
  intro u v
  have hu : 1 - u / 2 ≤ max (max (1 - u / 2) (1 - v / 2)) (u + v) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hv : 1 - v / 2 ≤ max (max (1 - u / 2) (1 - v / 2)) (u + v) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have huv : u + v ≤ max (max (1 - u / 2) (1 - v / 2)) (u + v) :=
    le_max_right _ _
  constructor
  · linarith
  · constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      have h₁ : 1 - (2 : ℝ) / 5 / 2 = (4 : ℝ) / 5 := by linarith
      have h₂ : (2 : ℝ) / 5 + (2 : ℝ) / 5 = (4 : ℝ) / 5 := by linarith
      rw [h₁, h₂, max_self, max_self]
