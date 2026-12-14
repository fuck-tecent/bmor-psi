import Mathlib

theorem Conjectures.Goldbach.OaiStepStrictBound : (by
  classical
  exact
    ∀ c K R t : ℝ, 0 < R → c ≤ K * R^t → c < (K+1)*R^t) := by
  intro c K R t hR hc
  have hpos : 0 < R ^ t := Real.rpow_pos_of_pos hR t
  nlinarith
