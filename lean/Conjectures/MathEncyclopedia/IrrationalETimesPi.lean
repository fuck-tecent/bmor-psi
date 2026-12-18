import Mathlib
import Conjectures.Goldbach.OaiDec12A15AlgebraicindependentEAddPiEMulPi

-- The verified result below comes from the project port of OpenAI/math
-- (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
private theorem from_IrrationalETimesPi (h : (by
  classical
  exact
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)])) : (by
  classical
  exact
    Irrational (Real.exp 1 * Real.pi)) := by
  rintro ⟨q, hq⟩
  have ht : Transcendental (algebraicClosure ℚ ℂ) (↑(Real.exp 1 * Real.pi) : ℂ) :=
    h.transcendental (1 : Fin 2)
  rw [← hq, Complex.ofReal_ratCast] at ht
  exact ht (isAlgebraic_ratCast (algebraicClosure ℚ ℂ) q)

theorem Conjectures.MathEncyclopedia.IrrationalETimesPi : (by
  classical
  exact
    Irrational (Real.exp 1 * Real.pi)) := by
  exact from_IrrationalETimesPi Conjectures.Goldbach.OaiDec12A15AlgebraicindependentEAddPiEMulPi
