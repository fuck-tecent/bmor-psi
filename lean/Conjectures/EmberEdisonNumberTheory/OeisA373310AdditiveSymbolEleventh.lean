import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA373310AdditiveSymbolEleventh.Symbol

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A273958_A376230_A373310_A027876.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA373310AdditiveSymbolEleventh : (∀ a : PowerSeries (ZMod 2), PowerSeries.constantCoeff a = 1 →
  (a * (1 + PowerSeries.X)) ^ 2 + a * (1 + PowerSeries.X) =
    PowerSeries.X + PowerSeries.X ^ 3 → PowerSeries.coeff 11 a = 1) := by
  exact OEIS.A373310.Symbol.coeff_eleven_of_mul
