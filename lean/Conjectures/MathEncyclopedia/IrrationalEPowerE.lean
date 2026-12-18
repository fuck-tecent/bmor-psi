import Mathlib
import Conjectures.Goldbach.OaiDec12A16ExpExpTranscendental

-- Uses the project's verified A16 theorem, adapted from OpenAI/math
-- (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-- Write e^e as exp (exp 1) before applying transcendence.
private theorem irrational_of_iterated_exp
    (h : Transcendental ℚ (Real.exp (Real.exp 1))) :
    Irrational (Real.exp 1 ^ Real.exp 1) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  exact h.irrational

theorem Conjectures.MathEncyclopedia.IrrationalEPowerE : (by
  classical
  exact
    Irrational (Real.exp 1 ^ Real.exp 1)) := by
  exact irrational_of_iterated_exp Conjectures.Goldbach.OaiDec12A16ExpExpTranscendental
