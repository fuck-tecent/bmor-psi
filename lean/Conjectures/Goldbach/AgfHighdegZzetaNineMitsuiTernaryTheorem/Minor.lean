import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MinorReduction
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.IdealMoments
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.TypeI
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.TypeII

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine

/-- The two large-factor lengths fix the truncation in both short sums.
The larger of the two major arc parameters then suffices for all three terms. -/
theorem minor_estimate_of_large (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    MinorEstimate K c := by
  intro B
  obtain ⟨D, A₂, h₂⟩ := Minor.factor_bound hc (sum_idealDivisors_card_sq_le K)
    (typeII_bound K c) (B + 1)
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
  exact hlarge (quotientBox c X) (fun I => (vaughanCoeffA (scale D X) I : ℂ))
    (fun _ hI _ => mem_quotientBox hI)
    (fun I => by rw [Complex.norm_intCast]; exact abs_vaughanCoeffA_le _ I)
    t (hminor (le_max_right _ _))

/-- Simultaneous minor arc bounds at the two centers used in the ternary sum. -/
theorem minor_estimate (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∀ᶠ c : ℤ in atTop, MinorEstimate K c ∧ MinorEstimate K (-2 * c) := by
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (geoConst K + 1))]
    with c hc
  have h : geoConst K + 1 ≤ |(c : ℝ)| := hc.trans (le_abs_self _)
  refine ⟨minor_estimate_of_large K c h, minor_estimate_of_large K (-2 * c) ?_⟩
  push_cast
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (c : ℝ)]

end CMGoldNine
end
