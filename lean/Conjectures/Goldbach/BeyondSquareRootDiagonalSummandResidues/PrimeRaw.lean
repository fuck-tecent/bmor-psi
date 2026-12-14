import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag
open Finset
open scoped BigOperators

abbrev nondeg (h g : ℤ) : Prop := h * g * (h+g) * (h-g) ≠ 0

noncomputable def raw (D Y W₀ Z T H : ℕ) (f : ℤ → ℝ) : ℝ :=
  𝔼 d ∈ band D, 𝔼 a ∈ unitsOf W₀, 𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y,
    if nondeg ((d:ℤ)*h₀) g then
      (𝔼 x ∈ seg H, 𝔼 t ∈ boxT T,
        quad f x (((W₀:ℤ)*t+a)*((d:ℤ)*h₀)) (((W₀:ℤ)*t+a)*g) * nu W₀ Z ((W₀:ℤ)*t+a))
    else 0

end GBDiag
