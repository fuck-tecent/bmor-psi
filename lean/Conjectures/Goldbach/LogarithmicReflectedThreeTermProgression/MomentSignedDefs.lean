import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionDefs

/-! ## The contribution from distinct local coordinates and the collision cost -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

variable {ι β γ : Type} [Fintype β] [Fintype γ] {q : ℕ} [NeZero q]

def collisionCost (Ω : Finset ι) (w : ι → ZMod q → ℝ)
    (g : γ → β → ZMod q) (s : Finset β) : ℝ :=
  𝔼 i ∈ Ω, 𝔼 x, if 0 < loss g x then ∏ j ∈ s, w i (g x j) else 0

def separated [Zero β] [DecidableEq β] (Ω : Finset ι) (w F : ι → ZMod q → ℝ)
    (g : γ → β → ZMod q) : ℝ :=
  𝔼 i ∈ Ω, 𝔼 x, if loss g x = 0 then
    Δ (w i) (g x 0) * (∏ j ∈ univ.erase 0, F i (g x j)) else 0

omit [Fintype γ] [NeZero q] in
theorem loss_eq_zero_iff_injective (g : γ → β → ZMod q) (x : γ) :
    loss g x = 0 ↔ Function.Injective (g x) := by
  rw [loss, Nat.sub_eq_zero_iff_le, ← card_univ]
  have he : (univ.image (g x)).card ≤ (univ : Finset β).card := card_image_le
  exact ⟨fun h => Set.injOn_univ.mp
    (by simpa using card_image_iff.mp (le_antisymm he h)),
    fun h => (card_image_of_injective univ h).symm.le⟩

end ShortAP
