import Mathlib

theorem Conjectures.Goldbach.AcantDensityF10 :
    (by
      classical
      exact ((Finset.Icc 1 41).filter (fun k : ℕ => k % 6 ≠ 1)).card = 34) := by
  decide
