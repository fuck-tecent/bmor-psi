import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangWeights

/-!
SPDX-License-Identifier: Apache-2.0

Packing condition for a fixed marked path and its remaining Rosser
sieve. Only the profiles containing an admissible tuple are required.
-/

noncomputable section
namespace WuChen.Mesh
open Filter Dyadic2k.RI WangS2.Bins
open WangS1.Split (tagWeight)
open WangSieve (band)
open scoped Classical

def AllowsRanks (n : ℕ) (xs : List ℕ) (d z : ℝ) (t : Bool) : Prop :=
  ∀ η : ℝ, 0 < η → η < min z (1/100000) →
    ∀ R : ℕ, ⌈2/η⌉₊ ≤ R →
      ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
        ∀ r : ℕ, r ≤ R → ∀ j ∈ boxProfiles (band η z N) (2^k) r ⌊(N:ℝ)^d⌋₊ t,
          ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
            Allowed wideGate (Sum.elim (top n) (fun i => tagWeight k (j i)))
              (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) ν

end WuChen.Mesh
end
