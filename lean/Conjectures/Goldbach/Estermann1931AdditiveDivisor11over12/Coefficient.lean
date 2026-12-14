import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp

namespace Estermann

theorem moebius_at_two :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 6 / (Real.pi : ℂ)^2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two] at h
  apply (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).2
  change (Real.pi : ℂ)^2 / 6 * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 1 at h
  linear_combination (6 : ℂ) * h

end Estermann
