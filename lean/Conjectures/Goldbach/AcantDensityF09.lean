import Mathlib

theorem Conjectures.Goldbach.AcantDensityF09 :
    (by
      classical
      exact ((Finset.Icc 1 37).filter (fun k : ℕ => k % 5 ≠ 0)).card = 30) := by
  decide
