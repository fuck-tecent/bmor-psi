import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.AHSpace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Origin
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Trace

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ExactKl.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Rank-three Kloosterman system in companion form

We use the common analytic gauge from the Artin–Hasse construction. The new
Frobenius matrix has the exact connection G3, has diagonal (1,p,p²) at zero
and realizes the hyper-Kloosterman sums on every nonzero Teichmüller orbit.
-/

noncomputable section
namespace Dwork.Birch

variable (p : ℕ) [Fact p.Prime] (hp : 64 < p)

def KMat : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p)) :=
  Kl3.mat (AH.h p hp)

private lemma exactGauge : Kl3.Gauge (AH.h p hp) :=
  AH.twistedOp_h_mul p hp

theorem KMat_ode (i j : Fin 3) :
    TateDisk.D (KMat p hp i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G3 p i k) * KMat p hp k j =
      ∑ k, KMat p hp i k *
        TateDisk.restrict (PosReal.le_pow (rk_gt p).le (Fact.out : p.Prime).one_le) (G3 p k j) :=
  Kl3.mat_ode (exactGauge p hp) (AH.norm_h_sub_one p hp) i j

theorem KMat_evalZero_eq_zero_of_lt {i j : Fin 3} (hij : i < j) :
    TateDisk.evalZero (KMat p hp i j) = 0 :=
  (Kl3.mat_origin (exactGauge p hp) (AH.norm_h_sub_one p hp)).1 hij

theorem KMat_evalZero_diag (i : Fin 3) :
    TateDisk.evalZero (KMat p hp i i) = (p : ℂ_[p]) ^ i.val :=
  (Kl3.mat_origin (exactGauge p hp) (AH.norm_h_sub_one p hp)).2 i

theorem KMat_trace {r : ℕ} (hr : 1 ≤ r) (a : (FqSubfield p 1 r)ˣ) :
    Matrix.trace (frobMatIter (rk_gt p) p (KMat p hp) r
      (teichLift p (a : FqSubfield p 1 r).1) (norm_teichLift_le_one _)) =
      AddChar.hyperKloostermanSum (canonicalAddChar p 1 r (dworkTheta p 1) dworkTheta_one_pow_p) 3 a :=
  Kl3.mat_trace (AH.h p hp) (AH.norm_h_sub_one p hp) hr a

end Dwork.Birch
