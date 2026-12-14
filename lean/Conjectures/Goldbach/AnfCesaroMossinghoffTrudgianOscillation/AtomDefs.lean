import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpDefs
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedMul

/-! Natural-number evaluator for a single power used in the eta approximation. -/

namespace CesOsc.Fixed

/-- Approximate `n ^ (−1/2 − i u)`. The inputs `h`, `u`, `l`, `y` encode π/2,
the ordinate, log n and 1/√n respectively, all unbiased and scaled by `S k`.
The result uses bias `S k` on both coordinates. -/
def atom (k h u l y : ℕ) : Pair :=
  smul k (S k) y (phNeg k h (Nat.shiftRight (Nat.mul u l) k))

end CesOsc.Fixed
