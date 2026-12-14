import Mathlib
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part116PolynomialApproximation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

open Filter Polynomial Real OAI.NumberTheory.Transcendence.CurvePeriods

theorem Conjectures.Goldbach.OaiDec12B06PolynomialApproximation : (by
  classical
  exact
    ∀ (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε), ∀ᶠ H : ℝ in Filter.atTop,
          (∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
            H ^ (-(d : ℝ) - ε) ≤ |Polynomial.aeval Real.pi P|) ∧
          ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
            |Polynomial.aeval Real.pi P| ≤ H ^ (-(d : ℝ) + ε)) := by
  classical
  intro d hd ε hε
  have he (P : ℤ[X]) : ‖aeval (π : ℂ) P‖ = |aeval π P| := by
    have h : aeval (π : ℂ) P = (aeval π P : ℝ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) π P
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have h := (Approx.pi_polynomial_approximation.poly d hd).minResult
  filter_upwards [h.asymptotic ε hε] with H hH
  obtain ⟨lo, P, ⟨hp, hdeg⟩, hn, hi⟩ := hH
  constructor
  · intro Q hQ hQd hQn
    rw [← he]
    exact lo Q ⟨hQ, hQd⟩ hQn
  · exact ⟨P, hp, hdeg, hn, (he P).symm.le.trans hi⟩
