import Conjectures.Goldbach.Ogp12FiWeighted.Endpoint

/- Based on Theorem B of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
   commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e, and the formal proof
   of Ogp12FiWeighted, adapted for two independent cutoffs. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwRetained (X : ℝ) (q c : ℕ) := (pairs X q c).filter fun z =>
  z.1.Prime ∧ X ^ (7 / 16 : ℝ) < (z.1 : ℝ)

def fwTrimmed (X : ℝ) (q c : ℕ) := ∑ z ∈ fwRetained X q c, weight z

def fwSmallCut (X β : ℝ) := ⌊X ^ β⌋₊

def fwLargeCut (X α : ℝ) := ⌊X ^ α⌋₊

def fwPrimitivePairs (X : ℝ) (q c : ℕ) := (fwRetained X q c).filter fun z =>
  z.1.Coprime z.2.natAbs ∧ Odd (normSq z)

def fwFirstSum (X α β : ℝ) (q c : ℕ) := ∑ z ∈ fwPrimitivePairs X q c,
  Real.log z.1 * typeI (fwSmallCut X β) (fwLargeCut X α) (normSq z)

def fwSecondSum (X α β : ℝ) (q c : ℕ) := ∑ z ∈ fwPrimitivePairs X q c,
  Real.log z.1 * typeII (fwSmallCut X β) (fwLargeCut X α) (normSq z)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
