import Mathlib
import Conjectures.Goldbach.OaiDec12A20IrrationalOdd

-- Specialize the odd zeta theorem ported by aeterrno-amora from OpenAI/math
-- (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
theorem Conjectures.MathEncyclopedia.ZetaIrrational9 : (by
  classical
  exact
    ∃ x : ℝ, Irrational x ∧ riemannZeta 9 = x) := by
  have h := Conjectures.Goldbach.OaiDec12A20IrrationalOdd 4 (by decide)
  norm_num at h
  exact h
