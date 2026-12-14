import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree.Geometry_Jacobian_IntegerCriterion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.EffectiveVojta_Jacobian_ChartComplexity

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators :
    (∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (n : ℕ) (b : ℝ)
      (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
      Fintype.card I ≤ n → Fintype.card A ≤ n →
      Z.totalDegree ≤ n → (∀ a i, (N a i).totalDegree ≤ n) →
      Z ≠ 0 → (∀ a, (Matrix.of fun i j : I =>
        Z * MvPolynomial.pderiv j (N a i) - N a i * MvPolynomial.pderiv j Z).det ≠ 0) →
      1 ≤ b →
      Filter.Eventually (fun p : ℕ =>
        ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
          (u : AlgHom (ZMod p) (MvPolynomial I (ZMod p)) R), Function.Injective u →
          ∃ G : Finset R, G.card ≤ 4 * (n + 1) ^ 3 ∧
            (∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧
              ∀ a ∈ (Submodule.span (ZMod p) (insert 1 (G : Set R))) ^ Nat.floor t, ∃ P,
                u P = q * a ∧ (P.totalDegree : ℝ) ≤
                  ((4 * (n + 1) ^ 3 * (3 ^ ((n + 1) ^ 2) * (4 * n + 1)) : ℕ) : ℝ) * t))
        Filter.atTop) := by
  intro I A _ _ _ n b Z N hi ha hZ hN hnonzero hJ hb
  filter_upwards [OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.exists_common_chart_generators hi ha hZ hN hnonzero hJ hb]
    with p hp
  intro _ R _ _ u hu
  obtain ⟨G, hG, hclear, _⟩ := hp R u hu
  refine ⟨G, hG, ?_⟩
  intro t ht
  simpa only [OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_eq_pow ht,
    OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.generatorBound,
    OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.fractionDegreeBound] using hclear t ht
