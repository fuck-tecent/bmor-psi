import Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantArithmeticLowerBound.Approximation_Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantArithmeticLowerBound :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (A : Matrix ι ι ℂ) (B : Matrix ι ι GaussianInt) (r c : ι → ℝ),
      (∀ i, 0 < r i) → (∀ i, 0 < c i) → Matrix.det A ≠ 0 →
      B.map GaussianInt.toComplex = (fun i j => (r i : ℂ) * ((c j : ℂ) * A i j)) →
      -(Finset.univ.sum fun i => Real.log (r i)) -
        (Finset.univ.sum fun j => Real.log (c j)) ≤ Real.log ‖Matrix.det A‖) := by
  intro ι _ _ A B r c hr hc hA hB
  exact OAI.PiExponent.Arithmetic.cleared_det_log_bound A B r c hr hc hA hB
