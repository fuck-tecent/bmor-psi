import Mathlib

noncomputable section
namespace LC3
open Finset
open scoped Classical

def primes (N : ℕ) (Y : ℝ) :=
  (Finset.range (N+1)).filter fun p => Nat.Prime p ∧ Y < p

def rough (N : ℕ) (Y : ℝ) :=
  (Finset.Icc (N/2) N).filter fun n => Y < (n.minFac:ℝ)

def tn {N : ℕ} {Y : ℝ} {k : ℕ} (t : Fin k → ↥(primes N Y)) : ℕ := ∏ i, (t i : ℕ)

def agg (N : ℕ) (Y : ℝ) (c : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 43, (∑ t : Fin k → ↥(primes N Y), c (tn t))/(k.factorial:ℂ)

end LC3
end
