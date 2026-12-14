import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBoxes
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSingularBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
namespace CMGold

def MajorEstimate (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ r h : Fr K,
    0 < addOrderOf r → addOrderOf r ≤ scale A X → near (scale A X) X h →
    ‖vSum c X (r + h) - (κ : ℂ) * ram r * uSum c X h‖ ≤ skipBound K B X

end CMGold
