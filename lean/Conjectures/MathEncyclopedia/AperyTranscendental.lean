import Mathlib
import Conjectures.Goldbach.OaiDec12A19TranscendentalOdd

-- Specialize the odd zeta theorem ported by aeterrno-amora from OpenAI/math
-- (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
theorem Conjectures.MathEncyclopedia.AperyTranscendental : (by
  classical
  exact
    Transcendental ℚ (riemannZeta 3)) := by
  have h := Conjectures.Goldbach.OaiDec12A19TranscendentalOdd 0
  norm_num at h
  exact h
