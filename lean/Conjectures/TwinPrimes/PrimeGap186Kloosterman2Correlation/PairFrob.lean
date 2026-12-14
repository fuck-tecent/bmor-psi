import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairProject
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.ExactKl
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.AHTheta

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairFrob.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Frobenius on the nine-dimensional quotient
This is the projection of the twisted product after retaining the powers
divisible by p in the integration variable.
-/

noncomputable section
namespace Dwork.Birch
open Filter Topology
open scoped Matrix.Norms.Elementwise Kronecker

variable (p : ℕ) [Fact p.Prime] (hp : 64 < p)

def pairCoeff (a b : ℂ_[p]) (n : ℕ) : Matrix I9 I9 (TateDisk p (rc p)) :=
  Pair.m (AH.theta p hp) (KMat p hp) a b n

def pairZero := ((KMat p hp).map TateDisk.evalZero) ⊗ₖ ((KMat p hp).map TateDisk.evalZero)

theorem pairCoeff_zero (a b : ℂ_[p]) :
    pairCoeff p hp a b 0 = (pairZero p hp).map (algebraMap ℂ_[p] (TateDisk p (rc p))) :=
  Pair.m_zero (AH.theta p hp) (KMat p hp) a b (AH.theta_coeff_zero p hp)

theorem pairCoeff_evalZero (a b : ℂ_[p]) (n : ℕ) :
    (pairCoeff p hp a b n).map TateDisk.evalZero = (AH.theta p hp).coeff n • pairZero p hp :=
  Pair.m_evalZero (AH.theta p hp) (KMat p hp) a b n

theorem pairCoeff_bound {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (fun n => ‖pairCoeff p hp a b n‖ * (rd p).1 ^ n) atTop (𝓝 0) :=
  Pair.bound (AH.theta p hp) (KMat p hp) ha hb

theorem pairCoeff_step {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b) :
    Iter.Step (pairCoeff p hp a b) a b :=
  Pair.step ha hb (AH.D_theta p hp) (KMat_ode p hp)

def A9Term (a b : ℂ_[p]) (k : ℕ) :=
  (JDisk.C9 a b k).map (TateDisk.frob p (Fact.out : p.Prime).pos) * pairCoeff p hp a b (p*k)

def A9 (a b : ℂ_[p]) : Matrix I9 I9 (TateDisk p (rc p)) :=
  Matrix.of fun i j => ∑' k, A9Term p hp a b k i j

theorem summable_A9Term {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (i j : I9) :
    Summable fun k => A9Term p hp a b k i j :=
  Pair.summable_term hp ha hb (pairCoeff_bound p hp ha hb) i j

theorem hasSum_A9Term {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    HasSum (A9Term p hp a b) (A9 p hp a b) :=
  Pair.hasSum_term hp ha hb (pairCoeff_bound p hp ha hb)

end Dwork.Birch
