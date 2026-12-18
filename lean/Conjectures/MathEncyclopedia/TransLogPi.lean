import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

theorem Conjectures.MathEncyclopedia.TransLogPi : (by
  classical
  exact
    Transcendental ℚ (Real.log Real.pi)) := by
  intro ha
  have hc : IsAlgebraic ℚ (↑(Real.log Real.pi) : ℂ) := IsAlgebraic.algebraMap (R := ℚ) (S := ℝ) (A := ℂ) ha
  have hn : (↑(Real.log Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (lt_trans (by norm_num) Real.pi_gt_three)).ne'
  have hi := Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi _ (mem_algebraicClosure_iff.mpr hc) hn
  rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos] at hi
  exact (show (0 : Fin 2) ≠ 1 by decide) (hi.injective (show (![ (Real.pi : ℂ), (Real.pi : ℂ)] : Fin 2 → ℂ) 0 = (![ (Real.pi : ℂ), (Real.pi : ℂ)] : Fin 2 → ℂ) 1 from rfl))
