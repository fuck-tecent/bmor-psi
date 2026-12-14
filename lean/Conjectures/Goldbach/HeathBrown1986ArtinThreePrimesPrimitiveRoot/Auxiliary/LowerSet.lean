import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Setup

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerSet.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-! The primes counted by the lower linear sieve. -/

noncomputable section
namespace HBFixedSieve

open scoped Classical in
def lowerSet (H : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun p => p.Prime ∧ p % 120 = 53 ∧
    ∀ q : ℕ, q.Prime → q ∣ ((p - 1) / 4) → (H : ℝ) ^ ((2501 : ℝ) / 10000) ≤ q)

end HBFixedSieve
