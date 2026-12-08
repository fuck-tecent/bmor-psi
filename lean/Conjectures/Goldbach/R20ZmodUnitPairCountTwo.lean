import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitPairCountTwo : (by
    classical
    exact ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
      (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card = 1 ∧
    ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
      (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 1)).card = 0) := by
  classical
  decide
