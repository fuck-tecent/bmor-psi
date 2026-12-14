import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeRaw

/- Products occurring after the three weighted Cauchy inequalities. -/
namespace GBDiag
noncomputable section
open Finset
open scoped BigOperators

def majorX (W Z b : ℕ) (x : ℤ) : ℝ := 1 + nu W Z ((W : ℤ) * x + b)

def majorT (W₀ Z a : ℕ) (t : ℤ) : ℝ := nu W₀ Z ((W₀ : ℤ) * t + a)

def momA₂ (μ : ℤ → ℝ) (W₀ : ℕ) (h g z₁ x : ℤ) : ℝ :=
  μ x * μ (x + (g - h) * W₀ * z₁)

def momA₃ (μ : ℤ → ℝ) (W₀ : ℕ) (h g z₁ z₂ x : ℤ) : ℝ :=
  quad μ x (g * W₀ * z₁) (h * W₀ * z₂)

def momU (μ : ℤ → ℝ) (W₀ : ℕ) (h g z₁ z₂ z₃ x : ℤ) : ℝ :=
  quad μ x (-h * W₀ * z₁) (-g * W₀ * z₂) *
    quad μ (x + -(h + g) * W₀ * z₃) (-h * W₀ * z₁) (-g * W₀ * z₂)

def momG (μ ρ : ℤ → ℝ) (W₀ a : ℕ) (h g z₁ z₂ z₃ x t : ℤ) : ℝ :=
  let r := (W₀ : ℤ) * t + a
  quad μ (x + h * r) ((h - g) * W₀ * z₂) (-g * W₀ * z₃) *
    quad μ (x + g * r) ((g - h) * W₀ * z₁) (-h * W₀ * z₃) *
    quad μ (x + (h + g) * r) (g * W₀ * z₁) (h * W₀ * z₂) *
    (quad ρ t z₁ z₂ * quad ρ (t + z₃) z₁ z₂)

def momAv (Y D A d N₁ N₂ : ℕ) (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℝ) : ℝ :=
  𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y,
    𝔼 i ∈ seg N₁, 𝔼 i' ∈ seg N₁,
      𝔼 j ∈ seg N₂, 𝔼 j' ∈ seg N₂,
        𝔼 k ∈ seg N₂, 𝔼 k' ∈ seg N₂,
          F ((d : ℤ) * h₀) g (((A / d : ℕ) : ℤ) * (i' - i)) (j' - j) (k' - k)

def cubeAv (D Y W₀ A N₁ N₂ H : ℕ) (f : ℤ → ℝ) : ℝ :=
  𝔼 d ∈ band D, momAv Y D A d N₁ N₂ fun h g z₁ z₂ z₃ =>
    if nondeg h g then cube H f (-h * W₀ * z₁) (-g * W₀ * z₂) (-(h + g) * W₀ * z₃)
    else 0

def stripL (T N₂ : ℕ) : Finset ℤ := Icc (T : ℤ) (T + 3 * (N₂ : ℤ) - 1)
def stripR (T N₂ : ℕ) : Finset ℤ := Icc (3 * (T : ℤ) - 3 * (N₂ : ℤ) + 1) (3 * (T : ℤ))

structure MomentBounds (Y D A d N₁ N₂ H T W₀ a : ℕ) (μ ρ : ℤ → ℝ) (ε : ℝ) : Prop where
  first : (momAv Y D A d N₁ N₂ fun h g _ _ _ =>
    if nondeg h g then 𝔼 x ∈ seg H, μ x else 0) ≤ 2 ^ 9
  second : (momAv Y D A d N₁ N₂ fun h g z₁ _ _ =>
    if nondeg h g then 𝔼 x ∈ seg H, momA₂ μ W₀ h g z₁ x else 0) ≤ 2 ^ 9
  third : (momAv Y D A d N₁ N₂ fun h g z₁ z₂ _ =>
    if nondeg h g then 𝔼 x ∈ seg H, momA₃ μ W₀ h g z₁ z₂ x else 0) ≤ 2 ^ 9
  mass : (momAv Y D A d N₁ N₂ fun h g z₁ z₂ z₃ =>
    if nondeg h g then 𝔼 x ∈ seg H, momU μ W₀ h g z₁ z₂ z₃ x else 0) ≤ 2 ^ 9
  edge : ∀ S : Finset ℤ, S = stripL T N₂ ∨ S = stripR T N₂ →
    (momAv Y D A d N₁ N₂ fun h g z₁ z₂ z₃ =>
    if nondeg h g then 𝔼 x ∈ seg H,
      momU μ W₀ h g z₁ z₂ z₃ x * (𝔼 t ∈ S, momG μ ρ W₀ a h g z₁ z₂ z₃ x t)
    else 0) ≤ 2 ^ 21
  variance : (momAv Y D A d N₁ N₂ fun h g z₁ z₂ z₃ =>
    if nondeg h g then 𝔼 x ∈ seg H,
      momU μ W₀ h g z₁ z₂ z₃ x * ((𝔼 t ∈ boxT T, momG μ ρ W₀ a h g z₁ z₂ z₃ x t) - 2 ^ 12) ^ 2
    else 0) ≤ ε ^ 2

end
end GBDiag
