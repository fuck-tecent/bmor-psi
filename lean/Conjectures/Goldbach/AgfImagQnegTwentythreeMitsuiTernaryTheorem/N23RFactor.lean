import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RJoin
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Class

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP

variable {K : Type} [Field K] [NumberField K]

theorem factor_bound {c : ℤ} (hc : geoConst K + 1 ≤ |(c : ℝ)|) (B : ℕ) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, 1 ≤ scale D X ∧
      (∀ x ∈ box K c X, scale D X < nrm x ∧ nrm x ≤ M * scale D X) ∧
      ∀ t : Fr K, ¬ major (scale A X) X t →
        ‖vaughanTypeII (scale D X) M c X t‖ ≤ skipBound K B X := by
  obtain ⟨d,T,pick,g,L,hd,hL,hT,hg⟩ := class_cover K
  exact factor_bound_of_cover (g := g) (pick := pick) hc B hd hL hT hg

end CMGold.NP
end
