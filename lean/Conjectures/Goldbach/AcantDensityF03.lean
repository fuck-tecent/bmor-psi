import Mathlib

theorem Conjectures.Goldbach.AcantDensityF03 :
    (by
      classical
      exact ((Finset.Icc 1 30).filter (fun k : ℕ => k % 5 ≠ 2)).card = 24) := by
  decide
