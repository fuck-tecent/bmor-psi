import Mathlib

theorem Conjectures.Goldbach.AcantDensityF06 :
    (by
      classical
      exact ((Finset.Icc 1 48).filter (fun k : ℕ => k % 8 ≠ 5)).card = 42) := by
  decide
