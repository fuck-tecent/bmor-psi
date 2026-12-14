import Conjectures.EmberEdisonNumberTheory.OaiPattersonDirichletPolynomialMeanSquare.Estimates_DispersionAlgebra
import Conjectures.EmberEdisonNumberTheory.OaiPattersonDirichletPolynomialMeanSquare.Estimates_WeightedPrimeInput

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 







noncomputable section

namespace CubicFirstMoment

def mellinPhase (u x : ℝ) : ℂ := Complex.exp ((u * Real.log x : ℝ) * Complex.I)

@[simp] theorem mellinPhase_norm (u x : ℝ) : ‖mellinPhase u x‖ = 1 := by
  simp [mellinPhase, Complex.norm_exp]

theorem normTwist_eq_mellinPhase (u : ℝ) (a : Eisenstein) :
    normTwist u a = mellinPhase u (norm a) := rfl

theorem hasDerivAt_mellinPhase (u : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (mellinPhase u)
      (mellinPhase u x * ((u / x : ℝ) : ℂ) * Complex.I) x := by
  have h := (((Real.hasDerivAt_log hx).const_mul u).ofReal_comp.mul_const Complex.I).cexp
  unfold mellinPhase
  convert h using 1
  push_cast
  ring

theorem norm_deriv_mellinPhase (u : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖deriv (mellinPhase u) x‖ = |u| / x := by
  rw [(hasDerivAt_mellinPhase u hx.ne').deriv]
  simp only [norm_mul, mellinPhase_norm, Complex.norm_I, mul_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx]

theorem hasDerivAt_weighted_mellinPhase {w : ℝ → ℂ} {w' : ℂ} {x : ℝ}
    (hw : HasDerivAt w w' x) (u : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => w t * mellinPhase u t)
      (w' * mellinPhase u x + w x * (mellinPhase u x * ((u / x : ℝ) : ℂ) * Complex.I)) x :=
  hw.mul (hasDerivAt_mellinPhase u hx)

 

theorem norm_deriv_weighted_mellinPhase {w : ℝ → ℂ} {w' : ℂ} {x : ℝ}
    (hw : HasDerivAt w w' x) (u : ℝ) (hx : 0 < x) :
    ‖deriv (fun t => w t * mellinPhase u t) x‖ ≤
      ‖w'‖ + ‖w x‖ * (|u| / x) := by
  rw [(hasDerivAt_weighted_mellinPhase hw u hx.ne').deriv]
  calc
    _ ≤ ‖w' * mellinPhase u x‖ +
        ‖w x * (mellinPhase u x * ((u / x : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = _ := by
      simp only [norm_mul, mellinPhase_norm, Complex.norm_I, mul_one, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx]

end CubicFirstMoment

end

end OAI
