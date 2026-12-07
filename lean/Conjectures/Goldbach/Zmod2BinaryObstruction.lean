import Mathlib

theorem Conjectures.Goldbach.Zmod2BinaryObstruction : (by
    classical
    exact (Finset.univ.filter (fun pq : ZMod 2 × ZMod 2 =>
      IsUnit pq.1 ∧ IsUnit pq.2 ∧ pq.1 + pq.2 = 1)).card = 0) := by
  classical
  decide

