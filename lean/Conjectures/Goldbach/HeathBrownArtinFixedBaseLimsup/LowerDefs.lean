import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.LowerSet
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.SieveDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels

open Dyadic2k.P3star.FixedBase
open Dyadic2k.RI.FixedBase

/-!
Lower sieve parameters and small-prime hypotheses. The sieve weights use
logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI (Apache-2.0).
-/

noncomputable section
namespace FixedArtin
open Dyadic2k.RI

def lowerA (k : ℕ) : ℕ := dyadicFloorPower (1 / 100000) k

def lowerD (k : ℕ) : ℕ := dyadicFloorPower (5499 / 10000) k

def lowerP (η : ℝ) (k : ℕ) : Finset ℕ :=
  largeRosserPrimes 5 (dyadicFloorPower η k + 1)

def lowerQ (η : ℝ) (k : ℕ) : Finset ℕ :=
  largeRosserPrimes (dyadicFloorPower η k) ⌈((2 ^ k : ℕ) : ℝ) ^ (2501 / 10000 : ℝ)⌉₊

def lowerV (η : ℝ) (k : ℕ) : ℝ :=
  ∏ p ∈ lowerP η k, (1 - 1 / ((p : ℝ) - 1))

def lowerW (η : ℝ) (k : ℕ) (sL sU : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  presievedLower sL sU (rosserArithmeticWeight (lowerQ η k) (lowerD k) false)
    (rosserArithmeticWeight (lowerQ η k) (lowerD k) true)

structure LowerBrun (η : ℝ) (k : ℕ) (sL sU : ArithmeticFunction ℝ) : Prop where
  support : ∀ n, ¬ (Odd n ∧ n ≤ lowerA k) → sL n = 0 ∧ sU n = 0
  bounded : ∀ n, |sL n| ≤ 1 ∧ |sU n| ≤ 1
  primeL : HasPrimeSupport (lowerP η k) sL
  primeU : HasPrimeSupport (lowerP η k) sU
  pointwise : ∀ m, m ≠ 0 → divisorSum sL m ≤ sieveSetIndicator (lowerP η k) m ∧
    sieveSetIndicator (lowerP η k) m ≤ divisorSum sU m
  massL : lowerV η k * (1 - (1 / 100000) * Real.exp (1 / 100000)) ≤
    oddTotientMass (lowerA k) sL
  massU : oddTotientMass (lowerA k) sU ≤ lowerV η k * Real.exp (1 / 100000)
  le_massU : lowerV η k ≤ oddTotientMass (lowerA k) sU
  mono : oddTotientMass (lowerA k) sL ≤ oddTotientMass (lowerA k) sU

end FixedArtin
