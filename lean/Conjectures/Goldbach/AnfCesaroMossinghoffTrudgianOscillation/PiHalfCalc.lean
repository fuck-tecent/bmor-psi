import Mathlib

/-!
A natural-number implementation of John Machin's formula for π / 2.

Each summand below is one positive term of the arctangent series
followed by the next negative term. Both fractions are rounded down
separately. Evaluating a closed expression uses only natural arithmetic.
The proof of the error bound is in PiHalf.
-/
namespace CesOsc

namespace PiHalf

def denom (r i : ℕ) : ℕ := r ^ (2 * i + 1) * (2 * i + 1)

/-- The first n pairs in the series for s times arctan of 1 / r. -/
def arc (r s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => arc r s n +
      (Nat.div s (denom r (2 * n)) - Nat.div s (denom r (2 * n + 1)))

/-- The stride is a lower bound for the bits supplied by each pair. -/
def count (k stride : ℕ) : ℕ := Nat.div (k + 6) stride + 1

def guard (k : ℕ) : ℕ := 32 * (k + 2)

def scale (k : ℕ) : ℕ := 2 ^ k * (2 * guard k)

def raw (k : ℕ) : ℕ :=
  8 * arc 5 (scale k) (count k 9) - 2 * arc 239 (scale k) (count k 31)

end PiHalf

/-- A binary approximation to π / 2 with k fractional bits. -/
def pihalf (k : ℕ) : ℕ :=
  Nat.div (PiHalf.raw k + PiHalf.guard k) (2 * PiHalf.guard k)

end CesOsc
