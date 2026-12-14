import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.FixedCosts

/-!
# The zero term on one residue class

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part012
at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/

noncomputable section
namespace HBArtin
open Finset Goldbach.Dyadic2k.HighModulus

def onClass (j : ℕ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 120 = j then A n else 0

def artinZeroSum (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  HBArtin.r5Sum H N Q D fun q d e =>
    hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d)

end HBArtin
