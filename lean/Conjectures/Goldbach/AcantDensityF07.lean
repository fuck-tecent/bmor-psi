import Mathlib

theorem Conjectures.Goldbach.AcantDensityF07 : (by
  classical
  exact ((Finset.Icc 1 54).filter (fun k : ℕ => k % 9 ≠ 6)).card = 48) := by
  decide
