import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionDefs

/-! Mixed moments of a fixed pattern of linear forms, with centering on a subset. -/
noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

def Flat {ι γ β : Type} [Fintype γ] [Fintype β] [DecidableEq β] {q : ℕ} [NeZero q]
    (Ω : Finset ι) (w : ι → ZMod q → ℝ) (g : γ → β → ZMod q) (ε : ℝ) : Prop :=
  ∀ s t : Finset β, Disjoint s t →
    |(𝔼 i ∈ Ω, 𝔼 x, (∏ j ∈ s, Δ (w i) (g x j)) * (∏ j ∈ t, w i (g x j))) -
      (if s = ∅ then 1 else 0)| ≤ ε

end ShortAP
