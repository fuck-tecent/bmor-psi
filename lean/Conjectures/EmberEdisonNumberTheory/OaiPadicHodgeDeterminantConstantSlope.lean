import Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeValuationNorm.Valuation
import Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeDeterminantConstantSlope.Newton

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeDeterminantConstantSlope :
    (∀ (q : ℕ) [Fact q.Prime]
      (L : IntermediateField ℚ_[q] (AlgebraicClosure ℚ_[q])) [FiniteDimensional ℚ_[q] L]
      (V : Type) [AddCommGroup V] [Module L V] [FiniteDimensional L V]
      [Module ℚ_[q] V] [IsScalarTower ℚ_[q] L V] (φ : V ≃ₗ[L] V) (r : ℚ),
      (∀ x, Module.End.HasEigenvalue (φ.toLinearMap.baseChange (AlgebraicClosure ℚ_[q])) x →
        OAI.NumberTheory.PadicHodge.Valuation.CM.ExtremeSlopesAdapter.canonicalAddValuation q x = (r : WithTop ℚ)) →
      (Padic.valuation (p := q) (LinearMap.det (φ.restrictScalars ℚ_[q]).toLinearMap) : ℚ) =
        (Module.finrank ℚ_[q] L : ℚ) * (Module.finrank L V : ℚ) * r) := by
  intro q _ L _ V _ _ _ _ _ φ r h
  exact OAI.NumberTheory.PadicHodge.Newton.CM.ExtremeSlopesAdapter.rational_newton_of_constant_slope q L φ r h
