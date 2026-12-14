import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairTeichAux
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.ExactKl

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairTeich.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Teichmüller sum for the specific cubic connection. -/
noncomputable section

namespace Dwork.Birch

theorem pair_eval_teich (p : ℕ) [Fact p.Prime] (hp : 64 < p) {r : ℕ} (hr : 1 ≤ r)
    (a b : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ) :
    let α := teichLift p (zmodUnitInFq p 1 r a : FqSubfield p 1 r).1
    let β := teichLift p (zmodUnitInFq p 1 r b : FqSubfield p 1 r).1
    (∑ j : (FqSubfield p 1 r)ˣ, Matrix.trace
      (Iter.evalH (Pair.m (AH.theta p hp) (KMat p hp) α β)
         (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _) r
         (teichLift p (j : FqSubfield p 1 r).1))) =
      BAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p :=
  pair_eval_teich_of_trace p hp hr (KMat p hp) (KMat_trace p hp hr) a b s

end Dwork.Birch
