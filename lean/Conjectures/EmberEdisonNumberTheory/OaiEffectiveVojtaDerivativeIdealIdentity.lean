import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaDerivativeIdealIdentity.Jacobian_DerivativeIdealIdentity

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaDerivativeIdealIdentity :
    (∀ (a : ℝ), 10 ≤ a → ∀ (σ : Type) [Fintype σ], (Fintype.card σ : ℝ) ≤ a →
      ∀ (s : ℕ) [NeZero s], (s : ℝ) ≤ a → ∀ (p : ℕ) [Fact p.Prime],
      Real.exp (Real.exp (Real.exp a)) < (p : ℝ) →
      ∀ (K : Type) [Field K] [CharP K p] [PerfectRing K p] (f : OAI.NumberTheory.ABC.Witt.WP σ s K),
      f ≠ 0 → OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (a * (p : ℝ) ^ (s - 1)) f →
      ∃ g : MvPolynomial σ K, g ≠ 0 ∧ (g.totalDegree : ℝ) ≤ Real.exp (Real.exp (Real.exp a)) ∧
        ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → OAI.NumberTheory.ABC.Witt.WP σ s K),
          (∀ i ∈ I, Finsupp.weight (OAI.NumberTheory.ABC.Witt.wt p) i ≤ (p : ℝ) ^ (s - 1) / 4 ∧
            OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) (Real.exp (Real.exp (Real.exp a)) * (p : ℝ) ^ (s - 1)) (R i)) ∧
          MvPolynomial.aeval (fun i => MvPolynomial.X (i, (0 : Fin s)) ^ p ^ (s - 1)) g =
            I.sum (fun i => R i * OAI.NumberTheory.ABC.Witt.invDeriv p i f)) := by
  intro a ha σ _ hσ s _ hs p _ hp K _ _ _ f hf hd
  have h := OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination.identity a ha σ hσ s hs p hp (K := K) f hf hd
  exact h
