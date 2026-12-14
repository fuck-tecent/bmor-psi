import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Transport
import Conjectures.EmberEdisonNumberTheory.OaiVojtaAlgebraicHermiteTransport.Unbounded_LinearForms_AlgebraicTransport_Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.EmberEdisonNumberTheory.OaiVojtaCentralAlgebraicTransport.Unbounded_LinearForms_Central_Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaCentralAlgebraicTransport :
    (∀ (s r : ℕ) [NeZero s], 10 ^ 6 ≤ s → 0 < r →
      ∃ d ≥ s, ∃ S : OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Shape d s, ∀ [NeZero d],
        ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R ^ 8 ≤ L →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : NumberField.RingOfIntegers K} {J budget : ℝ}, 0 ≤ J → 1 ≤ budget →
          (∃ D : ℕ, s ≤ D ∧ ∃ H : ℝ, 1 + (D : ℝ) ≤ H ∧ (D : ℝ) * H ≤ budget ∧
            ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧
              MvPolynomial.l1 (SeminormedRing.toRingSeminorm ℤ) 1 f ≤ Real.exp (J + budget) ∧
              ∃ xs : Fin r → K,
                (∀ i, ∃ b c : NumberField.RingOfIntegers K, c ≠ 0 ∧ xs i * (c : K) = (b : K) ∧
                  ∀ v : NumberField.InfinitePlace K,
                    v (b : K) ≤ Real.exp H ∧ v (c : K) ≤ Real.exp H) ∧
                ∀ α : Fin r →₀ ℕ, α.degree < s →
                  MvPolynomial.eval₂Hom (Int.castRingHom K) xs (MvPolynomial.hasse α f) =
                    if α = 0 then (y : K) else 0) →
          ∃ e : ℕ, Filter.Eventually (fun q : ℕ => ∀ P : OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Families d s, P.Strong S a q →
            ∃ D : ℕ, D ≤ q ^ e ∧
              OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Shuttle K P (fun x : OAI.NumberTheory.ABC.Transport.Box d L => OAI.LinearAlgebra.Unitriangular.map
                (Int.castRingHom (NumberField.RingOfIntegers K)) x.val)
                (fun x => (fun x : OAI.NumberTheory.ABC.Transport.Box d L => OAI.LinearAlgebra.Unitriangular.map
                (Int.castRingHom (NumberField.RingOfIntegers K)) x.val) x * OAI.NumberTheory.ABC.Decoder.central d y)
                ((q : ℝ) * C * (J + budget)) (8 * Real.exp (-L / (64 * (d : ℝ)))) D) Filter.atTop) := by
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.shiftBound
