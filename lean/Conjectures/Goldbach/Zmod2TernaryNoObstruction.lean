import Mathlib

theorem Conjectures.Goldbach.Zmod2TernaryNoObstruction : (by
    classical
    exact (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × ZMod 2 =>
      IsUnit t.1 ∧ IsUnit t.2.1 ∧ IsUnit t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 1)).card = 1) := by
  classical
  decide
