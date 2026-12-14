import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixLeaf

/-!
SPDX-License-Identifier: Apache-2.0

The distribution estimates at a single marked leaf. A seed has no
main-term requirement here. Its support and boundedness are enough for
the distribution argument. The density estimates are used separately.
-/

noncomputable section
namespace WuChen.Leaf
open Finset Filter WangSieve Dyadic2k.RI Mesh

def DistUpper (n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η < min z (1/100000) →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ aU, Seed η N aU →
      let w := leafUpper n N xs η z d aU
      FIGold.upperSum N w ≤ (N:ℝ) * oddTotientMass (leafLevel n N xs d) w + ε * base N

def DistLower (n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η < min z (1/100000) →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ aL aU, Seed η N aL → Seed η N aU →
      let w := leafLower n N xs η z d aL aU
      (N:ℝ) * oddTotientMass (leafLevel n N xs d) w - ε * base N ≤ FIGold.upperSum N w

def target (n N : ℕ) (xs : List ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Ico 1 N with Odd k, ArithmeticFunction.vonMangoldt k *
    ((xs.map fun i => hits (cellPrimes n N i) (N-k)).prod *
      sieveSetIndicator (primeSet z N) (N-k))

end WuChen.Leaf
end
