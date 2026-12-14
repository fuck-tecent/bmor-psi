import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.APClosure
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.APType
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.APSparse
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.APCommon
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.APRect
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.FixedFinish
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.FixedDispersion

/-!
# Dispersion at level 11/20 for primes in a fixed progression

The prime sum is supported on the class 53 modulo 120.
The well-factorable discrepancy is evaluated at the class 1 modulo r,
for r coprime to 30.
-/

namespace FixedArtin
open Goldbach.Dyadic2k.HighModulus

theorem high_estimate : HighStatement := by
  have h := ap_common_of_fixed (fixed_of_good r6_good)
  obtain ⟨hp,hq⟩ := ap_reduced_of_common h
  exact high_of_tuples
    (ap_pair_long (ap_of_reduced (A := r3Pair) r3_pair_near hp))
    (ap_quad_long (ap_of_reduced (A := r3Quad) r3_quad_near hq))

end FixedArtin
