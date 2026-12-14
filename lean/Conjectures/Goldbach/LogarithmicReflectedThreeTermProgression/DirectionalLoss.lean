import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionDefs

/-! Loss incurred by short shifts for the two directional squares. -/
noncomputable section
namespace ShortAP.Directional
open Finset
open scoped BigOperators

variable {m a b : ℕ}

def lossCost (L : ℝ) (t : ℕ) := if t = 0 then 0 else L^t

def lossOne (q : ℕ) (L : ℝ) (A : Vec m → Fin a → ℤ) (B : Vec m → Fin b → ℤ)
    (r s : ℤ) : ℝ :=
  𝔼 h₁ ∈ segment q, 𝔼 h₂ ∈ segment q, 𝔼 l ∈ box m q,
    lossCost L (loss (formsS1 A B r s l) (h₂-h₁))

def lossTwo (q : ℕ) (L : ℝ) (A : Vec m → Fin a → ℤ) (B : Vec m → Fin b → ℤ)
    (r s : ℤ) : ℝ :=
  𝔼 h₁ ∈ segment q, 𝔼 h₂ ∈ segment q, 𝔼 k₁ ∈ segment q, 𝔼 k₂ ∈ segment q,
    𝔼 l ∈ box m q,
      if h₁ = h₂ then 0 else lossCost L (loss (formsS2 A B r s l (h₂-h₁)) (k₂-k₁))

end ShortAP.Directional
