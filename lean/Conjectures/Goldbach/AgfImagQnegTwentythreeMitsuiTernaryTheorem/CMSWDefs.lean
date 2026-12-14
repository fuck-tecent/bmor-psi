import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHeckeDefs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMQCharBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

def RayBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (M : ℕ) : Prop :=
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, χ ≠ 1 → χ ^ 2 = 1 →
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ,
      (∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) →
      DirBound ξ δ (C * (nrm d : ℝ) ^ M)

def ModeSquare {K : Type} [Field K] [NumberField K]
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  (∃ ξ₂ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
  (∃ d : 𝓞 K, d ≠ 0 ∧ (nrm d : ℝ) ≤ D ∧
    ∃ χ : QChar d, χ ≠ 1 ∧ χ ^ 2 = 1 ∧
      ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)

def SWEstimate (K : Type) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ D : ℝ, 1 ≤ D → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ,
        (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D → ModeSquare ξ δ D →
          ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * D * X / (Real.log X) ^ B

def SWPrincipalEstimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ d : 𝓞 K, d ≠ 0 → ∀ ξ : Ideal (𝓞 K) → ℂ,
        (∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) →
          ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ)‖ ≤
            C * nrm d * X / (Real.log X) ^ B

end CMGold
end
