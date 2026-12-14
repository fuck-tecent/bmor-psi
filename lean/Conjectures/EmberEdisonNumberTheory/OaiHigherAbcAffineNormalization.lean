import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRamificationChargeNonnegative.Unbounded_FieldTerms
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcProjectiveAvoidance.Unbounded_HigherAbc_ProjectiveInvariance
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Unbounded_HigherAbc_Normalization

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization :
    ((∀ (m : ℕ) (ε : ℝ) (_ : 0 < ε) (b : ℕ),
    ∃ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 ∧
    ∀ u : ℝ, 0 < u →
      ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
        Module.finrank F E ≤ b →
        ∀ a : Fin (m + 2) → E,
          Finset.univ.sum a = 0 →
          (∀ i, a i ≠ 0) →
          a 0 = 1 →
          MvPolynomial.aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0 →
            OAI.NumberTheory.Vojta.Unbounded.tupleHeight a ≤ (1 + ε) * (OAI.NumberTheory.Vojta.Unbounded.radical a + OAI.NumberTheory.Vojta.Unbounded.charge F E) + C * OAI.NumberTheory.Vojta.Unbounded.cost u F) →
(∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          Finset.univ.sum a = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (OAI.NumberTheory.Vojta.Unbounded.ratioField F a) ≤ b →
            OAI.NumberTheory.Vojta.Unbounded.tupleHeight a ≤ (1 + ε) * (OAI.NumberTheory.Vojta.Unbounded.radical a + OAI.NumberTheory.Vojta.Unbounded.charge F E) + C * OAI.NumberTheory.Vojta.Unbounded.cost u F)) := by
  exact OAI.NumberTheory.Vojta.Unbounded.HigherAbc.reduction
