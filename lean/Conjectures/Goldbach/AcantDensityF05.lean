import Mathlib

theorem Conjectures.Goldbach.AcantDensityF05 :
    (by
      classical
      exact ((Finset.Icc 1 42).filter (fun k : ℕ => k % 7 ≠ 4)).card = 36) := by
  decide
