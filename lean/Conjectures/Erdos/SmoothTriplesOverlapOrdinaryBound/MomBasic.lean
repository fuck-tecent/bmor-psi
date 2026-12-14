import Mathlib

noncomputable section
namespace OrdinaryPairInput
open Finset Filter Topology
open scoped Classical

def u (X : ℝ) (p : ℕ) : ℝ := Real.log (p:ℝ) / Real.log X

def Z (X : ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (u X p)^2) - 1/2

def wt (X : ℝ) (p : ℕ) : ℝ :=
  if Real.sqrt (Real.log X) < Real.log (p : ℝ) then (u X p)^2 else 0

def S (X : ℝ) (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, wt X p

def F (X t : ℝ) (n : ℕ) : ℝ := Real.exp (-t * S X n)

def G (X t : ℝ) (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, (Real.exp (-t * wt X p) - 1) else 0

def avg (X : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊X⌋₊, f n) / X

def center (X t : ℝ) : ℝ := avg X (F X t)

def seqC (X t : ℝ) (n : ℕ) : ℂ := ((F X t n - center X t : ℝ) : ℂ)

def primes (X : ℝ) := (Icc 2 ⌊X⌋₊).filter Nat.Prime

end OrdinaryPairInput
