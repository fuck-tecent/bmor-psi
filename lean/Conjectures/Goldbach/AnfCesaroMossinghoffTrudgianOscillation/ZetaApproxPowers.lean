import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxDefs

/-! Critical-line powers in terms of real square roots and oscillatory phases. -/

namespace CesOsc.ZetaApprox

theorem cpow_rho (j : ℕ) (u : ℝ) :
    ((j : ℂ) + 1) ^ (-rho u) =
      (((Real.sqrt ((j : ℝ) + 1))⁻¹ : ℝ) : ℂ) * ph (-u) (Real.log ((j : ℝ) + 1)) := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hj' : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast hj.ne'
  unfold rho ph
  rw [Complex.cpow_def_of_ne_zero hj', Real.sqrt_eq_rpow, Real.rpow_def_of_pos hj,
    ← Real.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_log hj.le]
  rw [Complex.ofReal_mul, Complex.ofReal_log hj.le]
  push_cast
  ring

end CesOsc.ZetaApprox
