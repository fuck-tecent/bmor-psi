import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_LongJets
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.Vojta_Geometry_WittTransition_JacobianPolynomial
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalChartCertificates.Geometry_WittTransition_RationalChart
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalChartCertificates.Geometry_WittTransition_ImplicitCoordinates

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalChartCertificates :
    (∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
      (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
      Z ≠ 0 → (∀ a, OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian Z (N a) ≠ 0) →
      ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m ≥ M, ∃ T₀ : ℕ, 0 < T₀ ∧
        ∀ T : ℕ, T₀ ∣ T → 0 < T →
        Filter.Eventually (fun p : ℕ => ∀ _ : Fact p.Prime,
          ∃ F : OAI.NumberTheory.ABC.Witt.WP I (m + 1) (ZMod p), F ≠ 0 ∧
            OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (((Fintype.card I : ℝ) + 1) * (T * p ^ m : ℕ)) F ∧
            ∀ a, OAI.NumberTheory.Vojta.Geometry.Jacobian.ChartRep Z (N a) δ (T * p ^ m) F) Filter.atTop) := by
  exact OAI.NumberTheory.Vojta.Geometry.Jacobian.rationalCertificate OAI.NumberTheory.Vojta.Geometry.Jacobian.implicitWittTransition OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.long_jets
