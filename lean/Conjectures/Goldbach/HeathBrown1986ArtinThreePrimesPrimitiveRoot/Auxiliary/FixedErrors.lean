import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedCosts
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedErrors.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
The three error terms with fixed residue 1.
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part012,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus

def artinPPcost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBFixedSieve.r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun _ _ => (r5PPerr M (q*d):ℂ))).re)

def artinBadCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBFixedSieve.r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (r5BadJJ 1 M (q*d))).re)

def artinMixedCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBFixedSieve.r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun x _ => r5Mixed 1 M (q*d) x)).re)

end HBFixedSieve
