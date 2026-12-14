import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos782SquareHilbertCube.Erdos782

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/erdos782/Erdos782.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos782SquareHilbertCube : (by
  exact
    let sq := fun n : ℤ => ∃ m : ℤ, n = m * m
    ∀ B : ℕ,
      (∀ a₁ a₂ : ℤ, 0 < a₁ → a₁ < a₂ → ∀ T : Finset ℤ,
        (∀ x ∈ T, 0 ≤ x ∧ sq ((x ^ 2 + a₁) * (x ^ 2 + a₂) * (x ^ 2 + a₁ + a₂))) →
        T.card ≤ B) →
      (∀ a r : ℤ, 0 < r → sq a → sq (a + r) → sq (a + 2 * r) → sq (a + 3 * r) → False) →
      ∀ (d : ℕ) (a₀ : ℤ) (b : Fin d → ℤ), (∀ i, 0 < b i) →
        (∀ I : Finset (Fin d), sq (a₀ + ∑ i ∈ I, b i)) → d ≤ max (B + 1) 2) := by
  dsimp only
  intro B hB hAP d a₀ b hb hcube
  exact Erdos782.cube_dim_le B hB hAP a₀ b hb hcube
