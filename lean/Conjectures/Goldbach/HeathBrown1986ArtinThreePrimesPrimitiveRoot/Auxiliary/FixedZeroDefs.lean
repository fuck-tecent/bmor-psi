import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedCosts

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedZeroDefs.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The zero term on one residue class

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part012
at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Finset Goldbach.Dyadic2k.HighModulus

def onClass (j : ℕ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 120 = j then A n else 0

def artinZeroSum (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  HBFixedSieve.r5Sum H N Q D fun q d e =>
    hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d)

end HBFixedSieve
