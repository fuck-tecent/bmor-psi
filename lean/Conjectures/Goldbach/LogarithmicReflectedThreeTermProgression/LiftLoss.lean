import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftSlots
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LossDirectional

/-! Collision probabilities for the two directed squares of both configurations. -/
noncomputable section
namespace ShortAP
open Filter

theorem loss_liftP : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ A B r s, LiftP q A B r s → LiftEstimate q A B r s C := by
  obtain ⟨C,hC,h₁⟩ := loss_1P
  obtain ⟨D,hD,h₂⟩ := loss_2P
  refine ⟨C+D, add_nonneg hC hD, ?_⟩
  filter_upwards [h₁,h₂] with q h₁ h₂
  intro _ hp A B r s hl
  apply Lift.estimate_of forms1P forms2P (Lift.loss1P hl) (Lift.loss2P hl)
  · intro m hm
    exact (h₁ hp m hm).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  · intro m hm
    exact (h₂ hp m hm).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))

theorem loss_liftT : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
    ∀ A B r s, LiftT q A B r s → LiftEstimate q A B r s C := by
  obtain ⟨C,hC,h₁⟩ := loss_1T
  obtain ⟨D,hD,h₂⟩ := loss_2T
  refine ⟨C+D, add_nonneg hC hD, ?_⟩
  filter_upwards [h₁,h₂] with q h₁ h₂
  intro _ hp A B r s hl
  apply Lift.estimate_of forms1T forms2T (Lift.loss1T hl) (Lift.loss2T hl)
  · intro m hm
    exact (h₁ hp m hm).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  · intro m hm
    exact (h₂ hp m hm).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))

end ShortAP
