import Mathlib

/- Derived from FixedDiameterClusterPowerExceptions.Poly in the same project. -/

/-!
We encode a term of a Ramanujan expansion by a squarefree denominator
and a choice of an integral root at each prime divisor.
-/

namespace FixedCluster

open Finset

noncomputable section

def rp (p : ℕ) (u : ℤ) : ℝ :=
  (1 - (if (p : ℤ) ∣ u then (p : ℝ) else 0)) / ((p : ℝ) - 1)

def mon (d : ℕ) (h : ℕ → ℤ) (n : ℤ) : ℝ :=
  ∏ p ∈ d.primeFactors, rp p (n - h p)

def ds (D Z : ℕ) : Finset ℕ :=
  (Icc 2 Z).filter fun d => Squarefree d ∧ d.Coprime (primorial D)

def Atomic (d : ℕ) (A : Finset ℤ) (B : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℝ) (h : ι → ℕ → ℤ),
    (∀ i ∈ s, ∀ p ∈ d.primeFactors, h i p ∈ A) ∧
    (∑ i ∈ s, |c i|) ≤ B ∧
    ∀ n : ℤ, F n = ∑ i ∈ s, c i * mon d (h i) n

def Poly (D Z : ℕ) (A : Finset ℤ) (C ε : ℝ) (f : ℤ → ℝ) : Prop :=
  ∃ (f₀ : ℝ) (F : ℕ → ℤ → ℝ), |f₀ - 1| ≤ ε ∧
    (∀ d ∈ ds D Z, Atomic d A (C ^ d.primeFactors.card) (F d)) ∧
    ∀ n : ℤ, f n = f₀ + ∑ d ∈ ds D Z, F d n

def corrEuler (D Z V : ℕ) (C : ℝ) : ℝ :=
  ∏ p ∈ (Nat.primesLE Z).filter (D < ·),
    (1 + C / ((p : ℝ) - 1)^2 + (if p ∣ V then C / ((p : ℝ) - 1) else 0))

end
end FixedCluster
