import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack020
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNormShape

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base Dyadic2k.RI ChenCore Finset Real
open TwinSwitch.Sieve (smallThreshold seedLevel)

def allPrimes (X : ℕ) : Finset ℕ := siftPrimes 2 1 ((X:ℝ)^z)

def small (X : ℕ) (u : ℝ) : Finset ℕ :=
  oddCoprimePrimesUpTo 2 (smallThreshold X u)

def signal (X : ℕ) : ℝ :=
  ∑ p ∈ range (X+1), Prime.logPrimeWeight p *
    (sieveSetIndicator (siftPrimes 2 1 ((X:ℝ)^z)) (p+2) *
      (1 - (((marks X).filter (fun r => r ∣ p+2)).card:ℝ)/2))

def bins (X : ℕ) := (marks X).image (Nat.log 2)

def lowerErr (u : ℝ) (X U : ℕ) (seed : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ oddModuli (U * lowerLevel X), (seed * baseWeight X u) d * Prime.logError X d

def markedErr (u : ℝ) (X U : ℕ) (seed : ArithmeticFunction ℝ) (j : ℕ) : ℝ :=
  let R := markBin X j
  let D := oddModuli (U * markLevel X j)
  ∑ q ∈ Prime.productModuli R D,
    Prime.markCoefficient R D (seed * markedWeight X j u : ArithmeticFunction ℝ) q * Prime.logError X q

def AP (u : ℝ) (X U : ℕ) (seed : ArithmeticFunction ℝ) : Prop :=
  |lowerErr u X U seed| ≤ (X:ℝ) / (log X)^4 ∧
    ∀ j ∈ bins X, |markedErr u X U seed j| ≤ (X:ℝ) / (log X)^4

structure Seed (u : ℝ) (X U : ℕ) (seed : ArithmeticFunction ℝ) : Prop where
  range : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0
  bounded : ∀ n, |seed n| ≤ 1
  support : HasPrimeSupport (small X u) seed

end Chen1715.Normal
end
