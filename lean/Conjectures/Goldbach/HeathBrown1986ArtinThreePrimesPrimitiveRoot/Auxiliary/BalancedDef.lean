import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Setup

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/BalancedDef.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-! # Balanced semiprime exceptions in the sieve -/

noncomputable section
namespace HBFixedSieve

open scoped Classical in
def balanced (H : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 2 H).filter (fun p => p.Prime ∧ ∃ q r : ℕ,
    q.Prime ∧ r.Prime ∧ q ≤ r ∧ (r : ℝ) < (H : ℝ) ^ ((1 : ℝ)/2 + δ) ∧ p = 4*q*r+1)

end HBFixedSieve
