import Mathlib

theorem Conjectures.Goldbach.AcantDensityF04 :
    (by
      classical
      exact ((Finset.Icc 1 36).filter (fun k : ℕ => k % 6 ≠ 3)).card = 30) := by
  decide
