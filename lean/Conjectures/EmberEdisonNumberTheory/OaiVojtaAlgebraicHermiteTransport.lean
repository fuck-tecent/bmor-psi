import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.EmberEdisonNumberTheory.OaiVojtaAlgebraicHermiteTransport.Unbounded_LinearForms_AlgebraicTransport_HermiteBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaAlgebraicHermiteTransport :
    (∀ (K : Type) [Field K] [CharZero K] (m ν : ℕ)
      (x y : NumberField.RingOfIntegers K), y ≠ 0 → ∀ H : ℝ, 0 ≤ H →
      (∀ v : NumberField.InfinitePlace K,
        v (x : K) ≤ Real.exp H ∧ v (y : K) ≤ Real.exp H) →
      ∃ M : Matrix (Fin m × Fin ν) (Fin m × Fin ν) (NumberField.RingOfIntegers K),
        M.det ≠ 0 ∧
        (∀ (v : NumberField.InfinitePlace K) (i : Fin m × Fin ν),
          Finset.univ.sum (fun j => v (M i j : K)) ≤
            Real.exp (10 * m * ν * (Real.log (2 + m) + H))) ∧
        ∀ (R : Type) [CommRing R] (f : NumberField.RingOfIntegers K →+* R) (t : R),
          f y * t = f x → M.map f = (f y ^ (m * ν)) • OAI.NumberTheory.ABC.Transport.Hermite.matrix t) := by
  intro K _ _ m ν x y hy H hH hxy
  refine ⟨OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite.cleared x y, ?_, ?_, ?_⟩
  · exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite.det_cleared_ne x y hy
  · exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite.row_cleared x y hH hxy
  · intro R _ f t ht
    rw [OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite.map_cleared, OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite.cleared_eq ht]
