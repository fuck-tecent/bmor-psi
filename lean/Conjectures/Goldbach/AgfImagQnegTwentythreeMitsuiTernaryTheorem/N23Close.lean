import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Assembly
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Finite

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter CMGold
noncomputable section
namespace D23

theorem representation
    (hmajor : ∀ {c : ℤ}, geoConst K + 2 ≤ |(c : ℝ)| →
      MajorEstimate K c (dedekindZeta_residue K)⁻¹)
    (hminor : ∀ᶠ c : ℤ in atTop, MinorEstimate K c ∧ MinorEstimate K (-2 * c))
    (z : R)
    (hseries : ∀ Q : ℕ, 0 < Q → (1/20 : ℝ) ≤ (MajorMethod.seriesPart Q (intEquiv z)).re) :
    ∃ p q r : R, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  have hl : ∀ᶠ c : ℤ in atTop, geoConst K + 2 ≤ (c : ℝ) :=
    tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨c, hc, _, hm⟩ := (hl.and hminor).exists
  have hc' := hc.trans (le_abs_self _)
  have h2 : geoConst K + 2 ≤ |((-2*c : ℤ) : ℝ)| := by
    have hmul : |((-2*c : ℤ) : ℝ)| = 2 * |(c:ℝ)| := by
      rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hmul]
    linarith [abs_nonneg (c : ℝ)]
  apply rep_of_prime_sum
  exact NP.ternary_of_fourier_bounds (inv_pos.mpr (dedekindZeta_residue_pos K))
    (show geoConst K < |(c : ℝ)| by linarith) (hmajor hc') (hmajor h2) hm (intEquiv z)
    ((eventually_gt_atTop 0).mono hseries)

end D23
end
