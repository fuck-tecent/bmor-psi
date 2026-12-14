import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure

-- Adapted from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667, Apache 2.0.
-- AllScalesEPSElliott.Defs with relocated dependencies and adjusted expressions for the proof bundle.

namespace AllScalesEPSElliott

def omega (n : ℕ) : ℕ := n.primeFactors.card

def bigOmega (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n

def tau (n : ℕ) : ℕ := n.divisors.card

def smoothPart (w n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ w), p ^ n.factorization p

def roughPart (w n : ℕ) : ℕ := n / smoothPart w n

def bigOmegaAbove (w n : ℕ) : ℕ := bigOmega (roughPart w n)

noncomputable def additiveChar (α : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * α * n : ℝ) * Complex.I)

noncomputable def squaredDistance (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (f p * star (g p)).re) / p

noncomputable def countDiff (f : ℕ → ℕ) (x : ℝ) (m : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => (f (n+1) : ℤ) - f n = m)).card

noncomputable def countDiffOmega := countDiff omega
noncomputable def countDiffBigOmega := countDiff bigOmega
noncomputable def countEqOmega (x : ℝ) := countDiffOmega x 0
noncomputable def countEqBigOmega (x : ℝ) := countDiffBigOmega x 0
noncomputable def countEqTau (x : ℝ) := countDiff tau x 0

noncomputable def valuationQuantile (p : ℕ) (u : ℝ) : ℕ :=
  ⌊-Real.log u / Real.log p⌋₊

def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

noncomputable def oddDivisorProduct (w : ℕ) (u : ℕ → ↑unitInterval) (reflected : Bool) : ℕ :=
  ∏ p ∈ Nat.primesLE w,
    oddPart (valuationQuantile p (if reflected then 1 - (u p : ℝ) else (u p : ℝ)) + 1)

noncomputable def cTau : ℝ :=
  ((MeasureTheory.Measure.infinitePi (fun _ : ℕ => (MeasureTheory.volume :
      MeasureTheory.Measure ↑unitInterval))) {u | ∃ w₀ : ℕ, ∀ w ≥ w₀,
        oddDivisorProduct w u false = oddDivisorProduct w u true}).toReal

end AllScalesEPSElliott
