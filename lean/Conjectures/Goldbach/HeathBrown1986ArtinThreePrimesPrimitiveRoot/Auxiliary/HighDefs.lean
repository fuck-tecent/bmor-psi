import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/HighDefs.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The arithmetic progression estimate required by the lower sieve

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part005 (Apache-2.0).
Here the target residue is one, the fixed progression has modulus 120,
and the dispersion level is 11/20.
-/

noncomputable section
namespace HBFixedSieve
open Finset Goldbach.Dyadic2k.HighModulus

def artinOdd (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ ⌊(H : ℝ) ^ (55 / 100 : ℝ)⌋₊

def artinHigh (k : ℕ) := (artinOdd k).filter (fun r : ℕ => Nat.Coprime 30 r)

def ArtinSplittings (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 55 / 100 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊((2 ^ k : ℕ) : ℝ) ^ (55 / 100 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r ∈ artinOdd k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

def HighStatement : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      (∀ r ∈ artinOdd k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        ArtinSplittings J k c →
      |weightedError (artinHigh k) c (artinError (2 ^ k))| ≤ ε * scale k

end HBFixedSieve
