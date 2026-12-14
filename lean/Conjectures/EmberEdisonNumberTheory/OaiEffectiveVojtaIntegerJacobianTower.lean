import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree.Geometry_Jacobian_IntegerCriterion
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaIntegerJacobianTower.Jacobian_IntegerEstimate

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaIntegerJacobianTower :
    (let Estimate := fun (t : ℕ) =>
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Nonempty A]
    (n c H : ℝ), 10 ≤ n → 1 ≤ c → Real.exp^[t] (n+c) ≤ H →
    Fintype.card I ≤ n → Fintype.card A ≤ n →
  ∀ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z.totalDegree ≤ n → (∀ a i, (N a i).totalDegree ≤ n) →
    (∀ m, |((Z.coeff m : ℤ) : ℝ)| ≤ Real.exp (H / Real.exp^[t] (n+c))) →
    (∀ a i m, |(((N a i).coeff m : ℤ) : ℝ)| ≤ Real.exp (H / Real.exp^[t] (n+c))) →
  ∀ (x : I → ℤ) (y : A → I → ℤ),
    (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
    (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) →
    (∀ a i, y a i ≠ 0) →
    MvPolynomial.eval x Z ≠ 0 →
    (∀ a, MvPolynomial.eval x (OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian Z (N a)) ≠ 0) →
    (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
    (∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ Real.exp^[t] n →
      (∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ Real.exp (H/c)) → MvPolynomial.eval x p ≠ 0) →
  ∀ chart : OAI.NumberTheory.Transcendence.Arith.Place ℚ → A,
    OAI.NumberTheory.Transcendence.Arith.Gauge.mean (fun v : OAI.NumberTheory.Transcendence.Arith.Place ℚ =>
      Real.log (v.abv (MvPolynomial.eval x (OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian Z (N (chart v))))) -
      OAI.NumberTheory.Transcendence.Arith.Gauge.arch v (Finset.univ.sum (fun i => Real.log |(y (chart v) i : ℝ)|))) ≤ H/n
  ∀ t t' : ℕ, t ≤ t' → Estimate t → Estimate t') := by
  dsimp only
  intro t t' ht est
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.integerJacobianEstimate_of_le ht est
