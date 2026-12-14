import Conjectures.Goldbach.Ogp00ElliottMoving.ProgressionBounds

-- Adapted from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667, Apache 2.0.
-- AllScalesEPSElliott.Stage2Elliott.UniformRate with relocated dependencies and adjusted expressions for the proof bundle.

namespace AllScalesEPSElliott
open Real
noncomputable section

def ElliottUnnormalizedRate (A lam C : ℝ) : Prop :=
  ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
    IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100 : ℝ) →
    1 ≤ l → (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*(elliottScaleL A (1/40) f X)^(-lam)

end
end AllScalesEPSElliott
