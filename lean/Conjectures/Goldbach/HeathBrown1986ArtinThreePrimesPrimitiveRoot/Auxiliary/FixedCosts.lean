import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedCosts.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Dispersive sums with a fixed residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011–012
(Apache-2.0). The two outer factors are required to be coprime to 30.
The innermost factor has already been sifted by small primes.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus

def artinBand (Q : ℕ) := (r4Band Q).filter (fun q => Nat.Coprime 30 q)

def artinDs (H D : ℕ) := (r4Ds H D).filter (fun d => Nat.Coprime 30 d)

def r5Sum (H N Q D : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ q ∈ artinBand Q, ∑ d ∈ artinDs H D,
    ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), f q d e

def r5GoodCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBFixedSieve.r5Sum H N Q D (fun q d e => (r5Pairs H N R q d e A ell (r5GoodJJ 1 M (q*d))).re)

def FixedBound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(55/100-r4X H N) →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    f H M N Q D R A ell ≤ r4V0 H M N Q D a

end HBFixedSieve
