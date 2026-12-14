import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
Real expressions for the gain near an odd multiple of π.
These formulas use only rational operations and absolute values at rational arguments.
-/

noncomputable section
namespace CesOsc

def cosLower (r : ℝ) : ℝ :=
  1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 -
    r ^ 10 / 3628800 + r ^ 12 / 479001600 - r ^ 14 / 87178291200

def sinUpper (r : ℝ) : ℝ :=
  r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 -
    r ^ 11 / 39916800 + r ^ 13 / 6227020800 + |r| ^ 15 / 1307674368000

def gainPoly (x r e : ℝ) : ℝ :=
  1 / (x ^ 2 + 1 / 4) +
    ((x ^ 2 - 3 / 4) * (cosLower r - e) - 2 * x * (sinUpper r + e)) /
      ((x ^ 2 + 1 / 4) * (x ^ 2 + 9 / 4))

end CesOsc
