import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaDescentAlgebra.LambdaDescent

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaDescentAlgebra : (∀ {K : Type} [Field K], ∀ (ω : K), (3 : K) ≠ 0 → IsPrimitiveRoot ω 3 →
  (∀ x y : K, (x + y) * (x + ω * y) * (x + ω ^ 2 * y) = x ^ 3 + y ^ 3) ∧
  (∀ x y m β u : K, x ^ 3 + y ^ 3 = m → m ≠ 0 → x + y = β * u ^ 3 →
    (x + ω * y) * (x + ω ^ 2 * y) = (m / β) * (u⁻¹) ^ 3)) := by
  intro K hK ω h3 hω
  let data : OEIS.A060748.CubeRootData K := ⟨ω, h3, hω⟩
  refine ⟨data.cube_sum_factorization, ?_⟩
  intro x y m β u hm hm0 hclass
  exact data.descent_other_factors_eq hm hm0 hclass
