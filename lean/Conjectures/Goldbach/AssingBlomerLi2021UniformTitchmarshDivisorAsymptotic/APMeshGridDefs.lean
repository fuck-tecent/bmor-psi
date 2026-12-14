import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshDefs

/-! Statements of the unrestricted box estimate and the bilinear estimate. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

def AllBoxes : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ {D : ℕ} {K : ℕ → ℝ}, EdgePay x K → RectPay x D K →
    ∀ {ι : Type} [Fintype ι] (u : ι → ℕ) (w : ι → Option Bool),
    Fintype.card ι ≤ 8 → (∀ i, 1 ≤ u i) → (∀ i, u i ≤ x) →
    (∀ i, w i = none → (u i : ℝ) ≤ (x:ℝ) ^ (0.251:ℝ)) →
    ∀ y : ℕ, y ≤ x →
      |∑ p ∈ rect D (fun _ => 0) u,
        prodWt w p * (if (∏ i, p i) ∈ Ioc y x then K (∏ i, p i) else 0)| ≤
          (x:ℝ) / L x ^ 270

def BiPay (x D : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ {M N : ℕ}, Box x M N → ∀ {A I : Finset ℕ} {β α : ℕ → ℝ},
    (∀ n ∈ A, N ≤ 10*n ∧ n ≤ N ∧ n.Coprime D) →
    (∀ n ∈ A, |β n| ≤ L x^100) → I ⊆ Ioc (M/2) M → (∀ l ∈ I, |α l| ≤ L x^100) →
    |∑ l ∈ I, α l * ∑ n ∈ A, β n * K (l*n)| ≤ (x:ℝ) / L x ^ 3900

def SmoothTriple (x D : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ F l₁ u₁ l₂ u₂ l₃ u₃ : ℕ, 1 ≤ F → (F:ℝ) ≤ (x:ℝ) ^ (0.008:ℝ) →
    F * u₁ * u₂ * u₃ ≤ x → ∀ b₁ b₂ b₃ : Bool,
    |∑ i ∈ piece D l₁ u₁, ∑ j ∈ piece D l₂ u₂, ∑ k ∈ piece D l₃ u₃,
      wt (some b₁) i * wt (some b₂) j * wt (some b₃) k * K (F * i * j * k)| ≤
        (x:ℝ) / F / L x ^ 5000

end TDAP.Mesh
end
