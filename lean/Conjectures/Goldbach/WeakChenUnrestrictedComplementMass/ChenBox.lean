import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007

/-!
Ordered prime boxes for the switched Chen sieve.
The odd target-shift kernel and prime intervals are those of
Goldbach-Proofs, Dyadic2kLitHighModulusGhClosure, Parts 005 and 007
(Apache-2.0).  The cutoffs and the moving box data are specific to this proof.
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open scoped Classical

/-- The target is L and the ambient dyadic scale is 2^k. -/
structure Box (k L : ℕ) where
  D₁ : ℕ
  X₁ : ℕ
  D₂ : ℕ
  X₂ : ℕ
  D₃ : ℕ
  X₃ : ℕ
  even : Even L
  lower : 2^k ≤ 2*L
  upper : L ≤ 2^k
  lo₁ : 2 ≤ D₁
  lo₂ : 2 ≤ D₂
  lo₃ : 2 ≤ D₃
  ord₁ : D₁ ≤ X₁
  ord₂ : D₂ ≤ X₂
  ord₃ : D₃ ≤ X₃
  hi₁ : X₁ ≤ 2^k
  hi₂ : X₂ ≤ 2^k
  hi₃ : X₃ ≤ 2^k
  span₁ : 4*X₁ ≤ 5*D₁
  span₂ : 4*X₂ ≤ 5*D₂
  span₃ : 4*X₃ ≤ 5*D₃
  size₁ : ((2^k : ℕ):ℝ)^(9/100:ℝ) ≤ (D₁ : ℝ)
  size₂ : ((2^k : ℕ):ℝ)^(333/1000:ℝ) ≤ (D₂ : ℝ)
  size₃ : ((2^k : ℕ):ℝ)^(333/1000:ℝ) ≤ (D₃ : ℝ)
  inside : X₁ * X₂ * X₃ < L
  gap : (L : ℝ)^(19/100:ℝ) < ((L - X₁ * X₂ * X₃ : ℕ) : ℝ)
  thick : ((2^k:ℕ):ℝ) ≤ 4*(D₁:ℝ)*D₂*D₃*(Real.log ((2^k:ℕ):ℝ))^6

namespace Box
variable {k L : ℕ} (B : Box k L)

def Q₁ := primeInterval B.D₁ B.X₁
def Q₂ := primeInterval B.D₂ B.X₂
def Q₃ := primeInterval B.D₃ B.X₃

def pool : Finset (ℕ × ℕ × ℕ) := B.Q₁ ×ˢ B.Q₂ ×ˢ B.Q₃

def hits := B.pool.filter (fun t => (L - t.1*t.2.1*t.2.2).Prime)

def ν : ℝ := Real.log (min (B.D₁*B.D₂) B.D₃) / Real.log ((2^k:ℕ):ℝ)

def belt : Prop := 4348/10000 ≤ B.ν ∧ B.ν < 448/1000

def rate : ℝ := if B.belt then 749/100 else 709/100

def err (r : ℕ) : ℝ := ∑ p ∈ B.Q₁, ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, hbKernel L r (p*q*s)

end Box

def Upper (σ : ℕ → ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L,
    (B.hits.card : ℝ) ≤ B.rate * σ L * (B.pool.card : ℝ) / Real.log L +
      ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^20

end ChenBox
end
