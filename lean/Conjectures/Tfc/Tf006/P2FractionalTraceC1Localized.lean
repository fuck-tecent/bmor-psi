import Conjectures.Tfc.Tf006.P2FractionalTraceGradientLocalized
import Conjectures.Tfc.Tf006.P2FractionalTraceCompactHolder
import Conjectures.Tfc.Tf006.P2FractionalTraceC1Singular
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original potential C1 at alpha=1 and alpha>1, then the full slice

F044 / TF006. The previously derived original density half-power modulus
pays the finite-ball cancellation threshold. Actual raw-density far L1
and pointwise Riesz trace then pay the genuine uniform derivative limit.
No original density Holder or trace derivative is a theorem premise.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem ground_localizedGradient_tendstoUniformly {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    TendstoUniformly (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w))
      (localizedTraceGradient params.N params.alpha (plasmaDensity (params := params) w)) (𝓝[>] 0) := by
  exact localizedHeightGradient_tendstoUniformly hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : 1 - params.alpha < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    (plasmaDensity_continuous w hu hp.p_eq_two) (plasmaDensity_integrable w hu hp.p_eq_two)
    (ground_plasmaDensity_halfPower_modulus hp w hu ha1)

/-- The actual original derivative for alpha>=1, including the free boundary and origin. -/
theorem ground_potential_hasFDerivAt_localized {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) (x : Space params.N) :
    HasFDerivAt (potential params u)
      (localizedTraceGradient params.N params.alpha (plasmaDensity (params := params) w) x) x := by
  have hU := ground_localizedGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hD : ∀ᶠ p : ℝ × Space params.N in (𝓝[>] 0) ×ˢ 𝓝 x,
      HasFDerivAt (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v p.1)
        (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) p.1 p.2) p.2 := by
    have htrue : ∀ᶠ v : Space params.N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
    exact (hpos.prod_mk htrue).mono fun p hp' =>
      (rieszExtension_localized_hasFDerivAt hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) p.2 hp'.1).2
  have htrace : ∀ᶠ v : Space params.N in 𝓝 x,
      Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
        (𝓝[>] 0) (𝓝 (potential params u v)) :=
    Eventually.of_forall fun v => ground_rieszExtension_tendsto_potential w hu hp.p_eq_two v
  exact hasFDerivAt_of_tendstoUniformlyOnFilter
    (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace

/-- Original alpha>=1 global C1 follows from actual continuous positive-height derivatives. -/
theorem ground_potential_contDiff_one_localized {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    ContDiff ℝ 1 (potential params u) := by
  have hU := ground_localizedGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Continuous (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y) := by
    refine hpos.mono fun y hy => ?_
    have he : (fderiv ℝ (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v y)) =
        localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y := by
      funext v
      exact (rieszExtension_localized_hasFDerivAt hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).2.fderiv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun v =>
      (rieszExtension_fderiv_hasFDerivAt_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).continuousAt
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, hU.continuous hc.frequently, ?_⟩
  intro x
  exact ground_potential_hasFDerivAt_localized hp w hu ha1 x

/-- Every original TF006 ground has global C1 potential, across the entire original alpha range. -/
theorem ground_potential_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (potential params u) := by
  by_cases ha1 : params.alpha < 1
  · exact ground_potential_contDiff_one_singular hp w hu ha1
  · exact ground_potential_contDiff_one_localized hp w hu (le_of_not_gt ha1)

end TfcTf000.P2Fractional
