import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisRationalPolynomialPairing.PolyMaps

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/polynomial_maps/PolyMaps.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisRationalPolynomialPairing : (by
  exact
    ((∀ f : MvPolynomial (Fin 2) ℚ,
      ¬ Function.Bijective (fun p : ℚ × ℚ => MvPolynomial.eval ![p.1, p.2] f)) →
      ¬ ∃ f : MvPolynomial (Fin 2) ℚ, Function.Bijective (fun x : Fin 2 → ℚ => f.eval x)) ∧
    ((∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n →
      Function.Injective (fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n)) →
      ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective (fun x : Fin 2 → ℚ => f.eval x))) := by
  exact ⟨PolynomialMapsFromAlpoge.not_mathoverflow_21003_of_noRatPairing,
    PolynomialMapsFromAlpoge.friedman_of_alpoge⟩
