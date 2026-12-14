import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftLoss
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WeightedLoss

/-! Uniform smallness of both exceptional contributions. -/
noncomputable section
namespace ShortAP.Directional
open Filter

theorem loss_P_small (D ε : ℝ) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → n^59 ≤ q^10 →
    ∀ A B r s, LiftP q A B r s →
      lossOne q (D*n) A B r s ≤ ε ∧ lossTwo q (D*n) A B r s ≤ ε :=
  loss_small_of_estimate (by decide) (by decide) LiftP loss_liftP D ε hD he

theorem loss_T_small (D ε : ℝ) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → n^59 ≤ q^10 →
    ∀ A B r s, LiftT q A B r s →
      lossOne q (D*n) A B r s ≤ ε ∧ lossTwo q (D*n) A B r s ≤ ε :=
  loss_small_of_estimate (by decide) (by decide) LiftT loss_liftT D ε hD he

end ShortAP.Directional
