import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Walks.BlockTestNormalization

-/

namespace OAI

namespace TwoPointCorrelations

lemma block_test_normalization (L K T G R S M l δ : ℝ)
    (hL : L ≠ 0) (hM : M ≠ 0) :
    l * ((3 * R) * (l * (2 * M * S)) + (M * (2 * K * T) * G) * δ) /
        (2 * L * M) =
      3 * l ^ 2 * S * R / L + l * (K / L * G * T) * δ := by
  field_simp

end TwoPointCorrelations

end OAI
