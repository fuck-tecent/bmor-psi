import Mathlib
import Conjectures.Cuts.Cut450ccb0ec0320542fe5124c2
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b
import Conjectures.Cuts.Task26b6cafdb6d41fa76cbd3c17
import Conjectures.Cuts.Task7f711c3212f9c97c8f16ab2b

-- Auto-assembled from Conjectures.Cuts.Cut450ccb0ec0320542fe5124c2 and 3 verified premises
theorem Conjectures.Cuts.Assembly4ac23b54d9d098475bd3364c : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) :=
  Conjectures.Cuts.Cut450ccb0ec0320542fe5124c2 Conjectures.Cuts.Task337d615f8aa953b0dd273b3b Conjectures.Cuts.Task26b6cafdb6d41fa76cbd3c17 Conjectures.Cuts.Task7f711c3212f9c97c8f16ab2b
