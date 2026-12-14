import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.LogRank.SzCorners : (by
  classical
  exact
    ∀ s h l w : ℝ, s^2 = 1 → (s-2*h)^2 = 1 → (s-2*l)^2 = 1 →
    (s-2*h-2*l+4*w)^2 = 1 → h*l+s*w+2*w^2 = 2*h*w+2*l*w) := by
  intro s h l w hs hh hl hw
  linarith only [hs, hh, hl, hw]
