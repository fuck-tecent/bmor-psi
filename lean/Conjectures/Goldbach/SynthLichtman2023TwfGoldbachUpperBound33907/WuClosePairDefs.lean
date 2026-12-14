import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSigned

/-!
SPDX-License-Identifier: Apache-2.0
Close pairs are ordered distinct prime divisors in a common fixed mesh cell.
Original definition by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen
open Finset WangSieve Dyadic2k.RI

def closePairs (n N : ℕ) : ℝ :=
  ∑ m ∈ Ico 1 N with Odd m,
    ArithmeticFunction.vonMangoldt m * sieveSetIndicator (primeSet h N) (N-m) *
      (∑ i ∈ Mesh.cells n h a,
        hits (band (Mesh.bot n i) (Mesh.top n i) N) (N-m) *
        (hits (band (Mesh.bot n i) (Mesh.top n i) N) (N-m)-1))

end WuChen
end
