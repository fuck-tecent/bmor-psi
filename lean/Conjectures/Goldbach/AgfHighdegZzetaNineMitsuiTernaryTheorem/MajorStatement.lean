import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Boxes
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SingularBasic

open NumberField
namespace CMGoldNine

def MajorEstimate (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ r h : Fr K,
    0 < addOrderOf r → addOrderOf r ≤ scale A X → near (scale A X) X h →
    ‖vSum c X (r + h) - (κ : ℂ) * ram r * uSum c X h‖ ≤ skipBound K B X

end CMGoldNine
