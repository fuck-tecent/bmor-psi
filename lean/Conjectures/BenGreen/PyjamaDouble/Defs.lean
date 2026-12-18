import Mathlib

namespace Green41
open Complex Set Pointwise
def pyjamaSet (ε : ℝ) : Set ℂ := {z | ∃ k : ℤ, |z.re - (k : ℝ)| ≤ ε}
def coveringCopies (ε : ℝ) : Set ℕ :=
  {n | ∃ Θ : Finset ℝ, Θ.card = n ∧
    (⋃ θ ∈ Θ, exp (θ * I) • pyjamaSet ε) = univ}
noncomputable def minCopies (ε : ℝ) : ℕ := sInf (coveringCopies ε)
end Green41
