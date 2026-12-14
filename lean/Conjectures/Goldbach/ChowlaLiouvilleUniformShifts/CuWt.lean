import Mathlib

noncomputable section
namespace CU.MA

def w (R t : ℝ) := (1 + |t| / (2 * Real.pi * R)) ^ (-(2:ℝ))

def on (F : ℝ → ℝ) (T : ℝ) := ∫ t in Set.Icc (-T) T, F t

end CU.MA
