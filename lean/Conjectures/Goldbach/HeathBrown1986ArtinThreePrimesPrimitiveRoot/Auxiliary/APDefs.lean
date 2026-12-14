import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.HighDefs
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APDefs.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Weighted estimates at the two ends of the dispersion argument

The larger range in the definition of APSplit is used only to index a
sum. Both factors vanish outside their prescribed ranges, whose product
is bounded by H to the power 11/20.

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure,
Parts 005, 006 and 009 (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta

def APFactor (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (55 / 100 - x : ℝ)⌋₊ < n → β n = 0))

def APSplit (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 55 / 100 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊((2 ^ k : ℕ) : ℝ) ^ (55 / 100 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

def apKernel (_H r n : ℕ) : ℝ :=
  if n % 120 = 53 ∧ Nat.Coprime 30 r then hbKernel 1 r n else 0

def apCentered (H r : ℕ) (F : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ico 1 H).filter Odd, F n * apKernel H r n

def apSum (H : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 H).filter Odd, f n * apKernel H r n

def APSaving (F : ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ c : ℕ → ℝ,
      ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APSplit J k c) →
      |weightedError (highModuliAbove (49999/100000) k) c (F (2 ^ k))| ≤ ε * scale k

def APReduced (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ f : ℕ → ℝ, r3Valid (2^k) (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, APSplit J k c →
        |weightedError (highModuliAbove (49999/100000) k) c (apSum (2^k) f)| ≤ ε * scale k

def apPair (H r : ℕ) : ℝ :=
  apCentered H r (log * truncatedMoebius (Nat.sqrt H))

def apQuad (H r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  apCentered H r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M))

end HBFixedSieve
