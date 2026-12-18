import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

-- The verified result below comes from the project port of OpenAI/math
-- (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
private theorem from_IrrationalLogPi (h : (by
  classical
  exact
    ∀ (β : ℂ) (hβ : β ∈ (algebraicClosure ℚ ℂ)) (hne : β ≠ 0), AlgebraicIndependent (algebraicClosure ℚ ℂ) (![Complex.exp β, (Real.pi : ℂ)] : Fin 2 → ℂ))) : (by
  classical
  exact
    Irrational (Real.log Real.pi)) := by
  rintro ⟨q, hq⟩
  have hm : (↑(Real.log Real.pi) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    rw [← hq, Complex.ofReal_ratCast]
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ q)
  have hn : (↑(Real.log Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [Real.pi_gt_three])).ne'
  have hi := h _ hm hn
  have he : Complex.exp (↑(Real.log Real.pi) : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  rw [he] at hi
  exact (show (0 : Fin 2) ≠ 1 by decide) (hi.injective (show (![ (Real.pi : ℂ), (Real.pi : ℂ)] : Fin 2 → ℂ) 0 = (![ (Real.pi : ℂ), (Real.pi : ℂ)] : Fin 2 → ℂ) 1 from rfl))

theorem Conjectures.MathEncyclopedia.IrrationalLogPi : (by
  classical
  exact
    Irrational (Real.log Real.pi)) := by
  exact from_IrrationalLogPi Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi
