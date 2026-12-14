import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007

/-!
SPDX-License-Identifier: Apache-2.0

Modified from the Goldbach-Proofs two-prime DuetBox and the ordered
three-prime WeakChenUnrestrictedComplementMass/ChenBox estimates.
Each side is now a product of up to four separate prime intervals.
The dyadic kernel and prime intervals come from logtrusoul,
Dyadic2kLitHighModulusGhClosure, Parts 005 and 007.
-/
noncomputable section
namespace WuChen.Switch
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open scoped Classical

def mulSet (E Q : Finset ℕ) := (E ×ˢ Q).image (fun t => t.1*t.2)

/-- Adjoining one prime interval never repeats a prime already used by
the previous factors. This makes the multiplication map injective. -/
inductive Grid (k : ℕ) : ℕ → Finset ℕ → ℕ → ℕ → Prop
  | nil : Grid k 0 {1} 1 1
  | cons {n : ℕ} {E : Finset ℕ} {D X d x : ℕ}
      (prev : Grid k n E D X)
      (lo : 2 ≤ d) (ord : d ≤ x) (hi : x ≤ 2^k)
      (size : ((2^k : ℕ):ℝ)^(15/100:ℝ) ≤ (d : ℝ))
      (sep : ∀ e ∈ E, ∀ p ∈ primeInterval d x, ¬ p ∣ e) :
      Grid k (n+1) (mulSet E (primeInterval d x)) (D*d) (X*x)

def Shape (k : ℕ) (Q : Finset ℕ) (D X : ℕ) : Prop :=
  ∃ n, 1 ≤ n ∧ n ≤ 4 ∧ Grid k n Q D X

/-- The target is L and the ambient dyadic scale is 2^k. -/
structure Box (k L : ℕ) where
  D₂ : ℕ
  X₂ : ℕ
  D₃ : ℕ
  X₃ : ℕ
  Q₂ : Finset ℕ
  Q₃ : Finset ℕ
  shape₂ : Shape k Q₂ D₂ X₂
  shape₃ : Shape k Q₃ D₃ X₃
  even : Even L
  lower : 2^k ≤ 2*L
  upper : L ≤ 2^k
  lo₂ : 2 ≤ D₂
  lo₃ : 2 ≤ D₃
  ord₂ : D₂ ≤ X₂
  ord₃ : D₃ ≤ X₃
  hi₂ : X₂ ≤ 2^k
  hi₃ : X₃ ≤ 2^k
  span₂ : X₂ ≤ 2*D₂
  span₃ : X₃ ≤ 2*D₃
  size₂ : ((2^k : ℕ):ℝ)^(333/1000:ℝ) ≤ (D₂ : ℝ)
  size₃ : ((2^k : ℕ):ℝ)^(333/1000:ℝ) ≤ (D₃ : ℝ)
  inside : X₂ * X₃ < L
  gap : (L : ℝ)^(19/100:ℝ) < ((L - X₂ * X₃ : ℕ) : ℝ)
  thick : ((2^k:ℕ):ℝ) ≤ 4*(D₂:ℝ)*D₃*(Real.log ((2^k:ℕ):ℝ))^6

namespace Box
variable {k L : ℕ} (B : Box k L)

def pool : Finset (ℕ × ℕ) := B.Q₂ ×ˢ B.Q₃

def hits := B.pool.filter (fun t => (L - t.1*t.2).Prime)

def ν : ℝ := Real.log (min B.D₂ B.D₃) / Real.log ((2^k:ℕ):ℝ)

def belt : Prop := 4348/10000 ≤ B.ν ∧ B.ν < 448/1000

def rate : ℝ := if B.belt then 749/100 else 709/100

def err (r : ℕ) : ℝ := ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, hbKernel L r (q*s)

def residue (r : ℕ) : ℝ :=
  ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, if (q*s) % r = L % r then 1 else 0

def loss (r : ℕ) : ℝ :=
  B.residue r - ((B.pool.card:ℝ) / (r.totient:ℝ) + B.err r)

end Box

def Upper (σ : ℕ → ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L,
    (B.hits.card : ℝ) ≤ B.rate * σ L * (B.pool.card : ℝ) / Real.log L +
      ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^40

end WuChen.Switch
end
