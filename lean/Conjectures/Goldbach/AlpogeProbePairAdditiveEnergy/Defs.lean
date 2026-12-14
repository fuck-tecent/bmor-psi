import Mathlib

noncomputable section
open Finset Real Filter
namespace ProbeSieve

def cut (N : ℕ) : ℝ := Real.exp (Real.log (N:ℝ) ^ (99/100:ℝ))
def depth (N : ℕ) : ℕ := 2 * ⌈1000 * Real.log (Real.log (N:ℝ))⌉₊
def ps (N D : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊cut N⌋₊).filter fun p => (Real.log (N:ℝ))^2 < (p:ℝ) ∧ ¬p ∣ D
def hit (R : ℕ → Finset ℕ) (p x : ℕ) : Prop := x % p ∈ R p
def sift (B : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) : Finset ℕ := by
  classical
  exact (range B).filter fun x => ∀ p ∈ P, ¬hit R p x
def Valid (P : Finset ℕ) (R : ℕ → Finset ℕ) (k : ℕ) : Prop :=
  ∀ p ∈ P, R p ⊆ range p ∧ (R p).card = k

def Upper : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (B D k : ℕ) (R : ℕ → Finset ℕ) (S : Finset ℕ),
    N ≤ B^2 → B ≤ N → 0 < D → D ≤ N^100 → 1 ≤ k → k ≤ 6 →
    Valid (ps N D) R k → (S.card:ℝ) ≤ (sift B (ps N D) R).card + 12 * cut N →
    (S.card:ℝ) * Real.log (N:ℝ) ^ k ≤ (B:ℝ) * Real.log (N:ℝ) ^ (1/4:ℝ)

def pairs (N : ℕ) := (Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
def ways (N t : ℕ) := (pairs N).filter fun x => x ≤ t ∧ t-x ∈ pairs N

end ProbeSieve
