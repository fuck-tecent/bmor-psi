import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RFactor
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23TypeI
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMinorReduction

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP

theorem minor_estimate_of_large (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (c : ℤ) (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    MinorEstimate K c := by
  intro B
  obtain ⟨D, A₂, h₂⟩ := factor_bound hc (B + 1)
  obtain ⟨A₁, h₁⟩ := typeI_bound K c hc (B + 1) D
  refine ⟨max A₁ A₂, ?_⟩
  filter_upwards [h₁, h₂, Minor.log_ge 3] with X hI hII hlog
  obtain ⟨M, hU, hX, hlarge⟩ := hII
  intro t ht
  have hL : 1 ≤ Real.log (X : ℝ) := by linarith
  have hminor {A : ℕ} (ha : A ≤ max A₁ A₂) : ¬ major (scale A X) X t :=
    mt (Minor.major_mono (Minor.scale_mono hL ha)) ht
  obtain ⟨ha, hb⟩ := hI t (hminor (le_max_left _ _))
  rw [vaughan_decomposition (scale D X) M c X t hU hX]
  refine Minor.combine K B hlog ha hb ?_
  exact hlarge t (hminor (le_max_right _ _))

theorem minor_estimate (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∀ᶠ c : ℤ in atTop, MinorEstimate K c ∧ MinorEstimate K (-2 * c) := by
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (geoConst K + 1))]
    with c hc
  have h : geoConst K + 1 ≤ |(c : ℝ)| := hc.trans (le_abs_self _)
  refine ⟨minor_estimate_of_large K c h, minor_estimate_of_large K (-2 * c) ?_⟩
  push_cast
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (c : ℝ)]

end CMGold.NP
end
