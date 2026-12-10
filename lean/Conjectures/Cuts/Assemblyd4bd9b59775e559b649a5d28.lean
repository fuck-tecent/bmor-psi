import Mathlib
import Conjectures.Cuts.Cut2647e433b90307f5c4163b19
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d
import Conjectures.Cuts.Task08dc0ebd61425ffb63ee7960

-- Auto-assembled from Conjectures.Cuts.Cut2647e433b90307f5c4163b19 and 2 verified premises
theorem Conjectures.Cuts.Assemblyd4bd9b59775e559b649a5d28 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :=
  Conjectures.Cuts.Cut2647e433b90307f5c4163b19 Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d Conjectures.Cuts.Task08dc0ebd61425ffb63ee7960
