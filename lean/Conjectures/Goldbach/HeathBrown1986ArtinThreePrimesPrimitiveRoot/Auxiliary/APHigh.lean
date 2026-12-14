import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APClosure
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APType
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APSparse
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APCommon
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APRect
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedFinish
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedDispersion

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APHigh.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Dispersion at level 11/20 for primes in a fixed progression

The prime sum is supported on the class 53 modulo 120.
The well-factorable discrepancy is evaluated at the class 1 modulo r,
for r coprime to 30.
-/

namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus

theorem high_estimate : HighStatement := by
  have h := ap_common_of_fixed (fixed_of_good r6_good)
  obtain ⟨hp,hq⟩ := ap_reduced_of_common h
  exact high_of_tuples
    (ap_pair_long (ap_of_reduced (A := r3Pair) r3_pair_near hp))
    (ap_quad_long (ap_of_reduced (A := r3Quad) r3_quad_near hq))

end HBFixedSieve
