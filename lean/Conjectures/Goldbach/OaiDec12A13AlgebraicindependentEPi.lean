import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include applying independence of
exponentials and π at one and making the scalar maps explicit.
-/

theorem Conjectures.Goldbach.OaiDec12A13AlgebraicindependentEPi : (by
  classical
  exact
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) := by
  have h : AlgebraicIndependent (algebraicClosure ℚ ℂ) ![(Real.exp 1 : ℂ), (Real.pi : ℂ)] := by
    rw [Complex.ofReal_exp, Complex.ofReal_one]
    exact Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi 1 (algebraicClosure ℚ ℂ).one_mem one_ne_zero
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  convert h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective using 1
  ext i
  fin_cases i <;> rfl
