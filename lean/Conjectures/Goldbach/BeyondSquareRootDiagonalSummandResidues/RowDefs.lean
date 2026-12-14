import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag

noncomputable section
open Finset

def indH (N : ℕ) (x : ℤ) : ℝ := if x ∈ seg N then 1 else 0

def rowDelta (W r b c N : ℕ) (u v : ℤ → ℝ) (t : ℤ) : ℝ :=
  (r : ℝ) * (∑ x ∈ seg N, if ((W : ℤ) * x + b) ≡ ((W : ℤ) * (t - x) + c) [ZMOD r]
    then u x * v (t - x) else 0) - ∑ x ∈ seg N, u x * v (t - x)

end

end GBDiag
