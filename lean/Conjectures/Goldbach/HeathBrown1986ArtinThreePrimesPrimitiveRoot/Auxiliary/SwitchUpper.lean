import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchBounds
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.TripleBound

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchUpper.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# Upper bound for the three-prime contribution

The bound for the continuous volume has already been converted to
a count of triples with distinguished positions. The factor of six
is removed by the count of distinct permutations.
-/

noncomputable section
namespace HBFixedSieve
open Filter

theorem switch_upper (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    ∀ᶠ H : ℕ in atTop,
      ((switchSet H).card : ℝ) ≤ (597/1000 : ℝ) * (30/8) * Cstar / 32 * mass H := by
  filter_upwards [switch_of_triple_bound hg (c := 597/1000) (by norm_num), triple_bound]
    with H hs ht
  exact hs ht

end HBFixedSieve
