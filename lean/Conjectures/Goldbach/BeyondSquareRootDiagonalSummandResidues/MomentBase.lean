import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentDefs

namespace GBDiag.MF
open Finset
open scoped BigOperators

/- The three displacement variables each come from two independent shifts. -/
noncomputable def zAv (N₁ N₂ H c : ℕ) (F : ℤ → ℤ → ℤ → ℤ → ℝ) : ℝ :=
  𝔼 i ∈ seg N₁, 𝔼 i' ∈ seg N₁, 𝔼 j ∈ seg N₂, 𝔼 j' ∈ seg N₂,
    𝔼 k ∈ seg N₂, 𝔼 k' ∈ seg N₂, 𝔼 x ∈ seg H,
      F ((c : ℤ) * (i' - i)) (j' - j) (k' - k) x

end GBDiag.MF
