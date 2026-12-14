import Mathlib
theorem Conjectures.Goldbach.ZwsMargin : (by
  classical
  exact
    ∀ net corr : ℝ, 0.001627 < net → net ≤ (3/50)*corr → 1/37 < corr) := by
  intro net corr hnet hcorr
  nlinarith
