import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.EmberEdisonNumberTheory.OaiVojtaConstantJetEncoding.Vojta_Unbounded_LinearForms_Encoding_Existence

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaConstantJetEncoding :
    (∀ s : ℕ, 2 ≤ s → ∀ u : ℝ, 0 < u →
      ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
        ∀ (L : Type) [Field L] [NumberField L] (y : NumberField.RingOfIntegers L) (J : ℝ),
          0 ≤ J → (∀ v : NumberField.InfinitePlace L, v (y : L) ≤ Real.exp J) →
          ∃ D : ℕ, s ≤ D ∧ ∃ H : ℝ,
            1 + (D : ℝ) ≤ H ∧ (D : ℝ) * H ≤ C * OAI.NumberTheory.Vojta.Unbounded.cost u L ∧
            ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧
              MvPolynomial.l1 (SeminormedRing.toRingSeminorm ℤ) 1 f ≤
                Real.exp (J + C * OAI.NumberTheory.Vojta.Unbounded.cost u L) ∧
                ∃ a : Fin r → L,
                  (∀ i, ∃ b c : NumberField.RingOfIntegers L, c ≠ 0 ∧ a i * (c : L) = (b : L) ∧
                    ∀ v : NumberField.InfinitePlace L,
                      v (b : L) ≤ Real.exp H ∧ v (c : L) ≤ Real.exp H) ∧
                  ∀ α : Fin r →₀ ℕ, α.degree < s →
                    MvPolynomial.eval₂Hom (Int.castRingHom L) a (MvPolynomial.hasse α f) =
                      if α = 0 then (y : L) else 0) := by
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.constantJetBound
