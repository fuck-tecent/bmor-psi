import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshCore
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshGridDefs

/-! Rectangular discrepancies. The ambient scale depends only on the original fixed product F. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

structure TriRange (x F v : ℕ) (a : ℤ) : Prop where
  hx : 2 ≤ x
  hf : 1 ≤ F
  small : (F:ℝ) ≤ (x:ℝ) ^ (0.008:ℝ)
  hv : 1 ≤ v
  cap : (v:ℝ) ≤ 2 * (Real.sqrt x * L x ^ 500)
  unit : v.Coprime a.natAbs

def TriRaw : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ {F v : ℕ} {a : ℤ}, TriRange x F v a →
    ∀ G l₁ u₁ l₂ u₂ l₃ u₃ : ℕ, F * u₁ * u₂ * u₃ ≤ x →
    |∑ i ∈ Ioc l₁ u₁, ∑ j ∈ Ioc l₂ u₂, ∑ k ∈ Ioc l₃ u₃,
      err a v (G * i * j * k)| ≤ (x:ℝ) / F / v / L x ^ 20000

def TriLog : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ {F v : ℕ} {a : ℤ}, TriRange x F v a →
    ∀ G l₁ u₁ l₂ u₂ l₃ u₃ : ℕ, F * u₁ * u₂ * u₃ ≤ x →
    ∀ t₁ t₂ t₃ : ℕ, t₁ * u₁ ≤ x → t₂ * u₂ ≤ x → t₃ * u₃ ≤ x →
    ∀ b₁ b₂ b₃ : Bool,
    |∑ i ∈ Ioc l₁ u₁, ∑ j ∈ Ioc l₂ u₂, ∑ k ∈ Ioc l₃ u₃,
      wt (some b₁) (t₁*i) * wt (some b₂) (t₂*j) * wt (some b₃) (t₃*k) *
        err a v (G * i * j * k)| ≤ (x:ℝ) / F / v / L x ^ 15000

def TriPiece : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ {F v : ℕ} {a : ℤ}, TriRange x F v a →
    ∀ D : ℕ, 1 ≤ D → D ≤ x^10 →
    ∀ l₁ u₁ l₂ u₂ l₃ u₃ : ℕ, F * u₁ * u₂ * u₃ ≤ x →
    ∀ b₁ b₂ b₃ : Bool,
    |∑ i ∈ piece D l₁ u₁, ∑ j ∈ piece D l₂ u₂, ∑ k ∈ piece D l₃ u₃,
      wt (some b₁) i * wt (some b₂) j * wt (some b₃) k *
        err a v (F * i * j * k)| ≤ (x:ℝ) / F / v / L x ^ 12000

def TriKer : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ {F q : ℕ} {a : ℤ}, TriRange x F q a →
    ∀ D : ℕ, 1 ≤ D → D*q ≤ x^10 →
    ∀ l₁ u₁ l₂ u₂ l₃ u₃ : ℕ, F * u₁ * u₂ * u₃ ≤ x →
    ∀ b₁ b₂ b₃ : Bool,
    |∑ i ∈ piece D l₁ u₁, ∑ j ∈ piece D l₂ u₂, ∑ k ∈ piece D l₃ u₃,
      wt (some b₁) i * wt (some b₂) j * wt (some b₃) k *
        ker (Z x) a q (F * i * j * k)| ≤ (x:ℝ) / F / q / L x ^ 10000


end TDAP.Mesh
end
