import Mathlib

theorem Conjectures.Goldbach.AcantDensityF02 : (by
  classical
  exact ((Finset.Icc 1 24).filter (fun k : ℕ => k % 4 ≠ 1)).card = 18) := by
  decide
