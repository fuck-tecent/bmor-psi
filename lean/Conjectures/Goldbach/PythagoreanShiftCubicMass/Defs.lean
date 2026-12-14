import Mathlib

noncomputable section
open Finset
namespace ShiftCube

def shifts : ℕ → Finset ℕ := fun N =>
      (Finset.Icc 1 ⌊(Real.log (N : ℝ)) ^ (5 / 2 : ℝ)⌋₊).filter (fun k => 30 ∣ k)
def mid : ℕ → ℕ → Finset ℕ := fun N k =>
      (Finset.range N).filter (fun a : ℕ =>
        N ≤ 3 * a ∧ 3 * a ≤ 2 * N ∧
        32 * k ^ 2 + 2 ≤ a ∧ a + 18 * k ^ 2 + 2 ≤ N ∧
        (a - 32 * k ^ 2).Prime ∧ (N - a - 18 * k ^ 2).Prime)
def left : ℕ → ℕ → Finset ℕ := fun N k => (mid N k).filter Nat.Prime
def right : ℕ → ℕ → Finset ℕ := fun N k =>
      (mid N k).filter (fun a : ℕ => (N - a).Prime)
def B (N : ℕ) : ℝ := (N : ℝ) / (Real.log (N : ℝ)) ^ 3

def badValue (N k : ℕ) : ℕ := k*(N-18*k^2)*(N-32*k^2)*(N-50*k^2)

def bad (N k : ℕ) := (badValue N k).primeFactors.filter (fun p => 5 < p)

end ShiftCube
