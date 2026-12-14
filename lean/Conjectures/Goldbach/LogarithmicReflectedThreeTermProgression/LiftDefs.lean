import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionDefs
namespace ShortAP
open Finset Filter
open scoped BigOperators
def LiftP (q : ℕ) (A B : (Fin 2 → ℤ) → Fin 2 → ℤ) (r s : ℤ) : Prop :=
  (r = 1 ∨ r = -1) ∧ s = -r ∧
  (∀ l i, (A l i : ZMod q) = r * (l i : ZMod q)) ∧
  (∀ l i, (B l i : ZMod q) = s * (l i : ZMod q))

def LiftT (q : ℕ) (A : (Fin 4 → ℤ) → Fin 2 → ℤ) (B : (Fin 4 → ℤ) → Fin 4 → ℤ)
    (r s : ℤ) : Prop :=
  (s = 1 ∨ s = -1) ∧ r = 2*s ∧
  (∀ l, (A l 0 : ZMod q) = s * ((l 0 : ZMod q) + l 1)) ∧
  (∀ l, (A l 1 : ZMod q) = s * ((l 2 : ZMod q) + l 3)) ∧
  (∀ l i, (B l i : ZMod q) = s * (l i : ZMod q))

def LiftEstimate {d a b : ℕ} (q : ℕ) (A : (Fin d → ℤ) → Fin a → ℤ)
    (B : (Fin d → ℤ) → Fin b → ℤ) (r s : ℤ) (C : ℝ) : Prop :=
  let H := Finset.Ico (0:ℤ) (q:ℤ)
  let S := Fintype.piFinset (fun _ : Fin d => H)
  ∀ m : ℕ, 0 < m →
   (𝔼 l ∈ S, 𝔼 h₁ ∈ H, 𝔼 h₂ ∈ H,
      if m ≤ loss (formsS1 A B r s l) (h₁-h₂) then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1) ∧
   (𝔼 l ∈ S, 𝔼 h₁ ∈ H, 𝔼 h₂ ∈ H, 𝔼 k₁ ∈ H, 𝔼 k₂ ∈ H,
      if h₁ ≠ h₂ ∧ m ≤ loss (formsS2 A B r s l (h₁-h₂)) (k₁-k₂)
        then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/6+1)

end ShortAP
