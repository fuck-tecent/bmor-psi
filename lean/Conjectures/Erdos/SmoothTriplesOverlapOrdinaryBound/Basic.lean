import Mathlib

noncomputable section
namespace Ordinary
open Finset

def N (X : ℝ) := ⌊X⌋₊ - 1
def u (X : ℝ) (p : ℕ) : ℝ := Real.log (p:ℝ) / Real.log X
def Z (X : ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (u X p)^2) - 1/2
def gap (X : ℝ) (n : ℕ) : ℝ :=
  1 - Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log X
def pair (X : ℝ) (n : ℕ) : ℝ :=
  (Z X n * Z X (n+1))^2 + (Z X (n-1) + Z X (n+2))^2/49
def pen (X : ℝ) (n : ℕ) : ℝ :=
  (max 0 (3/28 - gap X n - gap X (n+1)))^2
def triple (X : ℝ) (n : ℕ) : ℝ := Z X (n-1) * Z X n * Z X (n+1)
def P (X : ℝ) := (∑ n ∈ Icc 2 (N X - 1), pair X n) / X
def Q (X : ℝ) := (∑ n ∈ Icc 2 (N X - 1), pen X n) / X
def R (X : ℝ) := (∑ n ∈ Icc 2 (N X), triple X n) / X

end Ordinary
