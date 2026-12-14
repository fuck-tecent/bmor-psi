import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthB53Chen1plus2SievePositiveMarginVsParity : (letI := Classical.propDecidable;
∀ (f_low F_up eta_sw : ℝ),
  0 ≤ f_low → 0 ≤ F_up → 0 ≤ eta_sw →
  let M_Chen : ℝ := f_low - (1 / 2 : ℝ) * F_up - eta_sw
  (0 < M_Chen ↔ (1 / 2 : ℝ) * F_up + eta_sw < f_low) ∧
  ((11 : ℝ) / 10 ≤ f_low → F_up ≤ 19 / 10 → eta_sw ≤ 1 / 10 → (1 : ℝ) / 20 ≤ M_Chen) ∧
  (f_low = 0 → M_Chen ≤ 0)) := by
  intro f F eta hf hF he
  dsimp only
  constructor
  · constructor <;> intro h <;> linarith only [h]
  constructor
  · intro hfLower hFUpper heUpper
    linarith only [hfLower, hFUpper, heUpper]
  · intro hfZero
    linarith only [hfZero, hF, he]
