import Mathlib
import Conjectures.Goldbach.OaiDec12A15AlgebraicindependentEAddPiEMulPi

theorem Conjectures.MathEncyclopedia.TransProduct : (by
  classical
  exact
    Transcendental ℚ (Real.exp 1 * Real.pi)) := by
  intro ha
  have ht : Transcendental (algebraicClosure ℚ ℂ) (↑(Real.exp 1 * Real.pi) : ℂ) :=
    Conjectures.Goldbach.OaiDec12A15AlgebraicindependentEAddPiEMulPi.transcendental (1 : Fin 2)
  have hc : IsAlgebraic ℚ (↑(Real.exp 1 * Real.pi) : ℂ) := IsAlgebraic.algebraMap (R := ℚ) (S := ℝ) (A := ℂ) ha
  exact ht (hc.tower_top (algebraicClosure ℚ ℂ))
