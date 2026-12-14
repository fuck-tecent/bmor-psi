import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Setup

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchCount.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-! The three-prime contribution removed from the lower sieve. -/

noncomputable section
namespace HBFixedSieve

open scoped Classical in
def switchSet (H : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun p => p.Prime ∧ p % 120 = 53 ∧
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ a ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ b ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ c ∧ (p - 1) / 4 = a * b * c)

end HBFixedSieve
