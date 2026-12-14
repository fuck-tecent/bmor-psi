import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFamily
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes

/-!
SPDX-License-Identifier: Apache-2.0

We use the finite sieve set of the public Wang input, omitting
primes dividing N.  The complement m is always positive in the sum.
-/

noncomputable section
namespace WuChen
open Finset WangSieve Dyadic2k.RI
open scoped Classical

def hits (S : Finset ℕ) (m : ℕ) : ℝ := ((S.filter (fun p => p ∣ m)).card : ℝ)

def signed (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, ArithmeticFunction.vonMangoldt n *
    (sieveSetIndicator (primeSet b N) (N-n) * (1 - hits (band b a N) (N-n) / 2))

def switchedCost (N : ℕ) : ℝ :=
  (((switched 1 N).card:ℝ) + ((switched 2 N).card:ℝ)/2 + ((switched 3 N).card:ℝ)/6) / 2

end WuChen
end
