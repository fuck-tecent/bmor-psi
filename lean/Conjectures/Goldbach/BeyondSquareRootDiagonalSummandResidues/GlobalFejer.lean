import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FejerScale
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.GlobalCube

/- The final global error for any three fixed lengths and proportions. -/
namespace GBDiag
open Finset GreenTao Filter
open scoped BigOperators

theorem global_fejer {L₁ L₂ L₃ : ℕ} {ρ₁ ρ₂ ρ₃ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (r₁ : 0 < ρ₁) (r₂ : 0 < ρ₂) (r₃ : 0 < ρ₃)
    (b₁ : ρ₁ ≤ 1) (b₂ : ρ₂ ≤ 1) (b₃ : ρ₃ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ b ∈ unitsOf (gtW w),
    Fejer L₁ ⌊ρ₁ * (H w m : ℝ) / L₁⌋₊ (fun u =>
      Fejer L₂ ⌊ρ₂ * (H w m : ℝ) / L₂⌋₊ (fun v =>
        Fejer L₃ ⌊ρ₃ * (H w m : ℝ) / L₃⌋₊ (cube (H w m) (bal w b m) u v))) ≤ ε :=
  global_fejer_of_u3 global_u3 h₁ h₂ h₃ r₁ r₂ r₃ b₁ b₂ b₃ ε hε

end GBDiag
