import Mathlib

theorem Conjectures.Goldbach.AcantDensityF01 : (by
  classical
  exact ((Finset.Icc 1 20).filter (fun k : ℕ => k % 3 ≠ 0)).card = 14) := by
  decide
