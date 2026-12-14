import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev035

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SubstError -/
section
open Finset

namespace Matveev

lemma norm_exp_sub_one_le_mul_exp (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1

lemma norm_exp_sub_one_le_of_small {w : ℂ} (hw : ‖w‖ ≤ 0.09) :
    ‖Complex.exp w - 1‖ ≤ 1.1 * ‖w‖ := by
  have h1 : Real.exp ‖w‖ ≤ 1.1 := by
    have h := Real.exp_bound_div_one_sub_of_interval (norm_nonneg w) (by linarith)
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := norm_exp_sub_one_le_mul_exp w
    _ ≤ ‖w‖ * 1.1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
    _ = 1.1 * ‖w‖ := mul_comm _ _

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

noncomputable def substW (t : ι → ℝ) (x : ℂ) : ℂ := -(x * ((t A.j₀ : ℂ) * A.Lam / A.b A.j₀))

lemma exp_beta_eq (t : ι → ℝ) (x : ℂ) :
    Complex.exp (x * A.beta t) = Complex.exp (x * A.dot t) * Complex.exp (A.substW t x) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [beta, beta.j₀, substW]
  ring

theorem norm_exp_beta_sub_le (t : ι → ℝ) (x : ℂ) :
    ‖Complex.exp (x * A.beta t) - Complex.exp (x * A.dot t)‖ ≤
      ‖Complex.exp (x * A.dot t)‖ * (‖A.substW t x‖ * Real.exp ‖A.substW t x‖) := by
  rw [A.exp_beta_eq, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le_mul_exp _) (norm_nonneg _)

theorem norm_exp_beta_sub_le_of_small (t : ι → ℝ) (x : ℂ) (hw : ‖A.substW t x‖ ≤ 0.09) :
    ‖Complex.exp (x * A.beta t) - Complex.exp (x * A.dot t)‖ ≤
      1.1 * ‖Complex.exp (x * A.dot t)‖ * ‖A.substW t x‖ := by
  rw [A.exp_beta_eq, ← mul_sub_one, norm_mul, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le_of_small hw) (norm_nonneg _)

lemma norm_substW (t : ι → ℝ) (x : ℂ) :
    ‖A.substW t x‖ = ‖x‖ * |t A.j₀| * ‖A.Lam‖ / |(A.b A.j₀ : ℝ)| := by
  simp only [substW, norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_intCast]
  ring

end AuxSetup

end Matveev
end
