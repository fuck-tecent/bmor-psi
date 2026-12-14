import Conjectures.Goldbach.Ogp05Divisor.AdBase

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

def b (h : ℕ) := (h + 1).factorization 2
def o (h : ℕ) := (h + 1) / 2 ^ b h
def B2 (z : G) := ∑ p ∈ gPrimeFactors z, b (gVal z p)
def oddPart (z : G) := ∏ p ∈ gPrimeFactors z, o (gVal z p)
def tau (z : G) := Set.ncard {a : G | a ∣ z}
def good (z : G) : ℝ := if oddPart z = oddPart (z+1) then 1 else 0
def density (X : ℕ) : ℝ := (∑ w ∈ As05.S X, good (As05.Z w)) / ((As05.S X).card : ℝ)
def chi (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, (good (As05.Z w) : ℂ) *
    phase (t * ((B2 (As05.Z w + 1) : ℝ) - (B2 (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)

def primes (k : ℕ) := gPrimaryPrimes k
def modulus (k : ℕ) : G := ∏ p ∈ primes k, p ^ k
def approxOdd (k : ℕ) (z : G) : ℕ :=
  ∏ p ∈ primes k, o (if p^k ∣ z then k else gVal z p)
def mask (k : ℕ) (z : G) : ℝ := if approxOdd k z = approxOdd k (z+1) then 1 else 0

end Dv05
