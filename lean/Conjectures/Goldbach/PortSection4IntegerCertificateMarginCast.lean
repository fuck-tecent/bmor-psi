import Mathlib

theorem Conjectures.Goldbach.PortSection4IntegerCertificateMarginCast : (by
  classical
  exact
    ∀ (ordinary principal character endpoint : ℤ) (scale : ℕ),
      0 < scale → 0 < ordinary - principal - character - endpoint →
      0 < (ordinary : ℝ) / scale - (principal : ℝ) / scale -
        (character : ℝ) / scale - (endpoint : ℝ) / scale) := by
  intro ordinary principal character endpoint scale hscale hmargin
  have hs : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hm : (0 : ℝ) < ((ordinary - principal - character - endpoint : ℤ) : ℝ) := by
    exact_mod_cast hmargin
  have heq : (ordinary : ℝ) / scale - (principal : ℝ) / scale -
        (character : ℝ) / scale - (endpoint : ℝ) / scale
      = ((ordinary - principal - character - endpoint : ℤ) : ℝ) / scale := by
    push_cast
    ring
  rw [heq]
  exact div_pos hm hs
