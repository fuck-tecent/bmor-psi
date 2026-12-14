import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.FixedCosts
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/-!
The three error terms with fixed residue 1.
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part012,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace HBArtin
open Goldbach.Dyadic2k.HighModulus

def artinPPcost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBArtin.r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun _ _ => (r5PPerr M (q*d):ℂ))).re)

def artinBadCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBArtin.r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (r5BadJJ 1 M (q*d))).re)

def artinMixedCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBArtin.r5Sum H N Q D (fun q d e =>
    (r5Pairs H N R q d e A ell (fun x _ => r5Mixed 1 M (q*d) x)).re)

end HBArtin
