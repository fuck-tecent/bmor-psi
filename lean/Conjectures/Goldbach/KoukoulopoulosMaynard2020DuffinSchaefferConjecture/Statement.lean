import Mathlib

/- Adapted from hongjin-he/erdos-lean, ErdosLean/DuffinSchaeffer/Statement.lean
Revision efede9693a3192e324bc092e5510f16a2aff1804, Apache License 2.0.
This version uses the Goldbach module layout and the pinned Mathlib. -/

open MeasureTheory

namespace DuffinSchaeffer

def solutions (ψ : ℕ → ℝ) (α : ℝ) : Set (ℤ × ℕ) :=
  {s | 0 < s.2 ∧ Int.gcd s.1 s.2 = 1 ∧ |α - s.1 / s.2| < ψ s.2 / s.2}

def solutionsLe (ψ : ℕ → ℝ) (α : ℝ) : Set (ℤ × ℕ) :=
  {s | 0 < s.2 ∧ Int.gcd s.1 s.2 = 1 ∧ |α - s.1 / s.2| ≤ ψ s.2 / s.2}

def DSSeriesDiverges (ψ : ℕ → ℝ) : Prop :=
  ¬ Summable (fun q : ℕ => (Nat.totient q : ℝ) * ψ q / q)

def DuffinSchaefferStatement : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q) →
    ((∀ᵐ α : ℝ, (solutions ψ α).Infinite) ↔ DSSeriesDiverges ψ) ∧
    ((∀ᵐ α : ℝ, (solutionsLe ψ α).Infinite) ↔ DSSeriesDiverges ψ) ∧
    ((∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), (solutions ψ α).Infinite) ↔
      DSSeriesDiverges ψ) ∧
    (¬ DSSeriesDiverges ψ → ∀ᵐ α : ℝ, (solutionsLe ψ α).Finite)

def Erdos999Statement : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ᵐ α : ℝ, (solutions (fun q => (f q : ℝ)) α).Infinite) ↔
      DSSeriesDiverges (fun q => (f q : ℝ))

end DuffinSchaeffer
