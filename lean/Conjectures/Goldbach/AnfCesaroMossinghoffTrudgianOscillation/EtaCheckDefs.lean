import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.WeightedDefs

/-!
Natural-number checks for the weighted Borwein approximation. The upper
criterion uses the sum of coordinate magnitudes, the lower criterion the
larger coordinate magnitude. Both include the truncation budget.
-/

namespace CesOsc.EtaCheck
def upperTest (d k b : ℕ) (q : Weighted.Quad) : Bool :=
  decide (2 ^ b * Fixed.S k ≤ 2 ^ 296 * d ∧
    Nat.dist q.rp q.rn + Nat.dist q.ip q.ineg ≤ 2 ^ 319 * d)
def lowerTest (d k b : ℕ) (q : Weighted.Quad) : Bool :=
  decide (2 ^ b * Fixed.S k ≤ 2 ^ 296 * d ∧
    d * Fixed.S k ≤ 2 ^ 64 * max (Nat.dist q.rp q.rn) (Nat.dist q.ip q.ineg))
def upper (n k b : ℕ) (F : ℕ → Fixed.Pair) : Bool :=
  upperTest (ZetaApprox.denom n) k b (Weighted.total n k F)
def lower (n k b : ℕ) (F : ℕ → Fixed.Pair) : Bool :=
  lowerTest (ZetaApprox.denom n) k b (Weighted.total n k F)
end CesOsc.EtaCheck
