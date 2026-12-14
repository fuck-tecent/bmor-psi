import Mathlib

theorem Conjectures.Goldbach.OaiStepQualityPower : (by
  classical
  exact
    ∀ c R ε : ℝ, 0 < c → 1 < R → 1+ε < Real.log c / Real.log R → R^(1+ε) < c) := by
  intro c R ε hc hR h
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have h2 : (1 + ε) * Real.log R < Real.log c := (lt_div_iff₀ hlogR).mp h
  have h3 : Real.log (R ^ (1 + ε)) < Real.log c := by
    rw [Real.log_rpow (by linarith)]
    exact h2
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by linarith) _) hc).mp h3
