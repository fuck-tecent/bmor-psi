import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Close
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Main
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Minor
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Singular

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

theorem Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem : (by
  classical
  exact ∃ N₀ : ℕ, ∀ z : QuadraticAlgebra ℤ (-6) 1,
    Odd z.re → Even z.im → (N₀ : ℤ) ≤ z.norm →
    ∃ p q r : QuadraticAlgebra ℤ (-6) 1,
      Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z) := by
  let _ := D23.finiteUnits
  refine ⟨0, fun z ho he _ => ?_⟩
  exact D23.representation (fun {_} hc => N23Main.major D23.K hc)
    (CMGold.NP.minor_estimate D23.K) z (D23.series_lower z ho he)
