import Conjectures.Goldbach.OaildGoldRough.FI.HighDefs
import Conjectures.Goldbach.OaildGoldRough.FI.SieveDensity

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/UpperDefs.lean, Apache-2.0. -/

/-!
Parameters of the upper linear sieve. The two disjoint sets of odd
primes omit divisors of the target even integer. The weights use
logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Dyadic2k.RI

def upperA (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (1 / 100000 : ℝ)⌋₊

def upperD (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (5299 / 10000 : ℝ)⌋₊

def upperZ (H : ℕ) : ℕ := ⌈(H : ℝ) ^ (2649 / 10000 : ℝ)⌉₊

def upperP (η : ℝ) (H : ℕ) : Finset ℕ :=
  (oddPrimesUpTo ⌊(H : ℝ) ^ η⌋₊).filter (fun p => ¬p ∣ H)

def upperQ (η : ℝ) (H : ℕ) : Finset ℕ :=
  (largeRosserPrimes ⌊(H : ℝ) ^ η⌋₊ (upperZ H + 1)).filter (fun p => ¬p ∣ H)

def upperV (η : ℝ) (H : ℕ) : ℝ :=
  ∏ p ∈ upperP η H, (1 - 1 / ((p : ℝ) - 1))

def upperW (η : ℝ) (H : ℕ) (s : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  presievedUpper s (rosserArithmeticWeight (upperQ η H) (upperD H) true)

structure UpperBrun (η : ℝ) (H : ℕ) (s : ArithmeticFunction ℝ) : Prop where
  support : ∀ n, ¬ (Odd n ∧ n ≤ upperA H) → s n = 0
  bounded : ∀ n, |s n| ≤ 1
  prime : HasPrimeSupport (upperP η H) s
  pointwise : ∀ m, m ≠ 0 → sieveSetIndicator (upperP η H) m ≤ divisorSum s m
  mass : oddTotientMass (upperA H) s ≤ upperV η H * Real.exp (1 / 100000)
  le_mass : upperV η H ≤ oddTotientMass (upperA H) s

end FIGold
