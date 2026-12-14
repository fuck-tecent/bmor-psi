import Mathlib

/-! Quantities used throughout the single-mark Chen inequality. -/
noncomputable section
namespace ChenMass
open Finset Filter
open scoped Classical

def Rough (N m : ℕ) (z : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → (N : ℝ)^z < (p : ℝ)

def interval (N m : ℕ) (x y : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun p => (N : ℝ)^x ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ)^y

def markCount (N : ℕ) (z x y : ℝ) : ℝ :=
  ∑ p ∈ (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Rough N (N-p) z),
    ((interval N (N-p) x y).card : ℝ)

/-- The actual sieve level is d, slightly larger than z times the
dimensionless upper sieve parameter t. The mark costs at most y. -/
structure Cell (z x y d t : ℝ) : Prop where
  pos : 89/1000 ≤ z
  cap : z ≤ 1/10
  low : z < x
  order : x ≤ y
  high : y ≤ 1/3
  mode : y ≤ 3328/10000 ∨ y+d ≤ 4989/10000
  cost : y + d ≤ 56495/100000
  min_s : 3/2 ≤ t
  max_s : t ≤ 5
  gap : z * t < d
  room : z ≤ 9/100 ∨ (y + 2*z ≤ 4345/10000 ∧ d ≤ 4499/10000)

def ordinary (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun p => p.Prime ∧
    ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r*q)

end ChenMass
end
