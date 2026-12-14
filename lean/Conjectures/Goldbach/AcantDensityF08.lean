import Mathlib

theorem Conjectures.Goldbach.AcantDensityF08 :
    (by
      classical
      exact ((Finset.Icc 1 31).filter (fun k : ℕ => k % 4 ≠ 3)).card = 23) := by
  decide
