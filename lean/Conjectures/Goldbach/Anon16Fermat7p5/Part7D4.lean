import Conjectures.Goldbach.Anon16Fermat7p5.Part7Residue
import Conjectures.Goldbach.Anon16Fermat7p5.Part7Data

/- The norm of a reduced representative is a square and its valuations
are even, including at the unique prime over 5. Five independent unit
translations distinguish 32 disjoint copies of the image at 2. The
global count then gives at most twice the size of the class group
2-torsion. The representative X - 1 is separated from 1 at 29.

For the class group calculation use γ = β * (1 + 2*T), so that
γ^5 = -2*(T+2). For every prime ideal of norm q up to 1145500 the
certificate supplies an element with absolute norm in [1,q²). Its
complementary ideal has norm below q, giving induction on the norm.

Part7Data contains batches of the arithmetic witnesses found using PARI.
Part7Numeric decodes the coefficients in the basis T^i * γ^j, i < 3 and
j < 5, in increasing order of i + 3*j. Both the norm test and the
residue test are proved sound in the Cert namespace. The finite checks
use decide +kernel and include the skipped composite candidates. -/

namespace Fermat75
open Polynomial

/-- The two classes are the identity and the point with abscissa one. -/
theorem DescentD4.generator_classes (u : K[X]) (hu : Represents d4 u) :
    Same d4 u 1 ∨ Same d4 u (X - 1) :=
  DescentD4.Dyadic.generated
    (DescentD4.class_of_short (DescentD4.short_of_joined DescentD4.Cert.allJoined)) u hu

/-- Dahmen–Siksek Table 5, restricted to reduced representatives. -/
theorem boundD4 : TwoClasses d4 :=
  DescentD4.twoClasses_of_generator DescentD4.generator_classes

end Fermat75
