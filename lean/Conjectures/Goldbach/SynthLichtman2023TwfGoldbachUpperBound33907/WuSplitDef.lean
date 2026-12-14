import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefix
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangSetup

/-!
SPDX-License-Identifier: Apache-2.0

Uniform separation of the mark and the two possible Rosser signs.
Each fixed mesh and fixed path can use its own finite degree.
-/

namespace WuChen
open Filter WangSieve WangS7 Dyadic2k.RI

def Separates (sh : Shape) (n : ℕ) (xs : List ℕ) (d z : ℝ) (t : Bool) : Prop :=
  ∀ η : ℝ, 0 < η → η < min z (1/100000) →
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, Seed η N seed →
      FlexSplit (FourChoice sh) J k
        (↑(Mesh.mark n N xs *
          (seed * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ t)) : ℕ → ℝ)

end WuChen
