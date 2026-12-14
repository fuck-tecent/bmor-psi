import Mathlib

theorem Conjectures.TwinPrimes.Edge168Cut : (by
  classical
  exact
    ∀ r : ℝ, 0.52990 ≤ r → r ≤ 0.53792 → 0.30006+4*(r-0.5)-0.000003 > max 0.41960 (0.300115+4*(r-0.00004-0.5))) := by
  intro r h1 h2
  exact max_lt_iff.mpr ⟨by linarith, by linarith⟩
