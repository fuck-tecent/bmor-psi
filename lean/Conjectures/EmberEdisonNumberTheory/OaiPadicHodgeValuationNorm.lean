import Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeValuationNorm.Valuation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPadicHodgeValuationNorm :
    (∀ (q : ℕ) [Fact q.Prime] (L : Type) [Field L] [Algebra ℚ_[q] L]
      [FiniteDimensional ℚ_[q] L]
      (j : L →ₐ[ℚ_[q]] AlgebraicClosure ℚ_[q]) (x : L), x ≠ 0 →
      (Padic.valuation (Algebra.norm ℚ_[q] x) : ℚ) =
        (Module.finrank ℚ_[q] L : ℚ) *
          ((Padic.valuation ((minpoly ℚ_[q] (j x)).coeff 0) : ℚ) /
            (minpoly ℚ_[q] (j x)).natDegree)) := by
  intro q _ L _ _ _ j x hx
  have h := OAI.NumberTheory.PadicHodge.Valuation.CM.ExtremeSlopesAdapter.valuation_norm q j x hx
  simpa only [OAI.NumberTheory.PadicHodge.Valuation.CM.ExtremeSlopesAdapter.algebraicValuation] using h
