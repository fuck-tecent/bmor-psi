import Mathlib
import Main
import Conjectures.Goldbach.FrontierDeepMangoldtSwap
import Conjectures.Goldbach.FrontierGrhGoldbachTransfer

open Finset ArithmeticFunction
open scoped BigOperators

namespace B1B1Port.LambdaWeighted

noncomputable section

/-- Prime-only logarithmic weight. -/
def primeLogWeight (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- The unit-circle phase. -/
def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Exponential sum on `0 ≤ k ≤ n`. -/
def expSum (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (u k : ℂ) * phase ((k : ℝ) * t)

def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2
def Q1 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def H (n : ℕ) : ℕ := 256 * Q1 n * Q n

def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q1 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- Deep-minor integral with prime-only logarithmic weight. -/
def primeDeepMinor (n : ℕ) : ℂ :=
  intervalIntegral
    ((wideArcs n)ᶜ.indicator
      (fun x => (expSum n primeLogWeight x) ^ 2 * phase (-(n : ℝ) * x)))
    (0 : ℝ) 1 MeasureTheory.volume

/-- One-sided deep-minor estimate for the prime-only logarithmic weight. -/
def PrimeDeepMinorO : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤ (primeDeepMinor n).re

theorem goldbach_of_primeDeepMinor (hO : PrimeDeepMinorO) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  have hGRH : DirichletLZerosOnLine := LFunction_eq_zero_re
  have hDeep : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (primeDeepMinor n).re := hO
  have h := Conjectures.Goldbach.FrontierGrhGoldbachTransfer hGRH hDeep
  exact h

end

end B1B1Port.LambdaWeighted

#print axioms B1B1Port.LambdaWeighted.goldbach_of_primeDeepMinor
