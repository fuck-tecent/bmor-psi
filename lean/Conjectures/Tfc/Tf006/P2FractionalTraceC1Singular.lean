import Conjectures.Tfc.Tf006.P2FractionalTraceGradientMajorant
import Conjectures.Tfc.Tf006.P2FractionalTraceGradientConvolution
import Conjectures.Tfc.Tf006.P2FractionalRieszTrace
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original singular-branch potential C1 from genuine derivative limits

F044 / TF006. The bounded near/far error integral gives uniform convergence
of the true positive-height derivatives. The original density bootstrap,
L1 and pointwise trace pay every input of the derivative-limit theorem.
This is the alpha<1 branch only, not Hamiltonian or final uniqueness.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def cancelledTraceGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ z, (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N

def cancelledHeightGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (y : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ z, (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N

private theorem cancelledGradient_error_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta H K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (ha1 : alpha < 1) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K)
    (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖cancelledHeightGradient N alpha rho y x - cancelledTraceGradient N alpha rho x‖ ≤
      ∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N := by
  have ht : Integrable (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (lebesgue N) :=
    traceGradient_cancelled_integrable_of_modulus hN ha haN ha1 hb hb1 hc hK hbound ⟨H, hH, hmod⟩ x
  have hh := (rieszExtension_cancelled_hasFDerivAt hN ha haN ha1 hrho x hy).1
  unfold cancelledHeightGradient cancelledTraceGradient
  rw [← integral_sub hh ht]
  apply norm_integral_le_of_norm_le (traceGradientLimitError_integrable hN ha haN ha1 hb hH hK hy)
  exact Eventually.of_forall fun z => by
    have hm := hmod (x - z) x
    rw [show (x - z) - x = -z by abel, norm_neg] at hm
    have hk : ‖rho (x - z) - rho x‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hbound (x - z), hbound x])
    have hd : ‖rho (x - z) - rho x‖ ≤ min (H * ‖z‖ ^ beta) (2 * K) := le_min hm hk
    have hs : (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y -
        (rho (x - z) - rho x) • rieszTraceGradient N alpha z =
        (rho (x - z) - rho x) •
          (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) := by
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
    rw [hs, norm_smul]
    change ‖rho (x - z) - rho x‖ *
      ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
        ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
          min (H * ‖z‖ ^ beta) (2 * K)
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The actual cancelled positive-height derivative converges uniformly with every analytic input paid. -/
theorem cancelledHeightGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N)
    {alpha beta K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1)
    (hb : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hK : 0 ≤ K) (hbound : ∀ x, ‖rho x‖ ≤ K) (hmod : HasUniformPowerModulus rho beta) :
    TendstoUniformly (cancelledHeightGradient N alpha rho) (cancelledTraceGradient N alpha rho)
      (𝓝[>] 0) := by
  obtain ⟨H, hH, hm⟩ := hmod
  have hE := traceGradientLimitError_integral_tendsto_zero hN ha haN ha1 hb hH hK
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ z, traceGradientLimitError N alpha beta H K y z ∂lebesgue N) < epsilon :=
    hE.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hpos, hs] with y hy hsmall
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (cancelledGradient_error_bound hN ha haN ha1 hb hb1 hc hrho hH hK hbound hm x hy).trans_lt hsmall

private theorem ground_cancelledGradient_tendstoUniformly {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    TendstoUniformly (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w))
      (cancelledTraceGradient params.N params.alpha (plasmaDensity (params := params) w)) (𝓝[>] 0) := by
  obtain ⟨beta, hb, hb1, hmod⟩ := ground_plasmaDensity_holder_above_threshold hp w hu ha1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  exact cancelledHeightGradient_tendstoUniformly hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N ha1 hb hb1 (plasmaDensity_continuous w hu hp.p_eq_two)
    (plasmaDensity_integrable w hu hp.p_eq_two) hK hbound hmod

/-- The actual original potential derivative is obtained from genuine functions, not assumed. -/
theorem ground_potential_hasFDerivAt_singular {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) (x : Space params.N) :
    HasFDerivAt (potential params u)
      (cancelledTraceGradient params.N params.alpha (plasmaDensity (params := params) w) x) x := by
  have hU := ground_cancelledGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hD : ∀ᶠ p : ℝ × Space params.N in (𝓝[>] 0) ×ˢ 𝓝 x,
      HasFDerivAt (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v p.1)
        (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) p.1 p.2) p.2 := by
    have htrue : ∀ᶠ v : Space params.N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
    exact (hpos.prod_mk htrue).mono fun p hp' =>
      (ground_rieszExtension_cancelled_hasFDerivAt hp w hu ha1 p.2 hp'.1).2
  have htrace : ∀ᶠ v : Space params.N in 𝓝 x,
      Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
        (𝓝[>] 0) (𝓝 (potential params u v)) :=
    Eventually.of_forall fun v => ground_rieszExtension_tendsto_potential w hu hp.p_eq_two v
  exact hasFDerivAt_of_tendstoUniformlyOnFilter
    (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace

/-- Every original alpha<1 ground has a genuine global C1 potential, including the origin and free boundary. -/
theorem ground_potential_contDiff_one_singular {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    ContDiff ℝ 1 (potential params u) := by
  have hU := ground_cancelledGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Continuous (cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y) := by
    refine hpos.mono fun y hy => ?_
    have he : (fderiv ℝ (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v y)) =
        cancelledHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y := by
      funext v
      exact (ground_rieszExtension_cancelled_hasFDerivAt hp w hu ha1 v hy).2.fderiv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun v =>
      (rieszExtension_fderiv_hasFDerivAt_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).continuousAt
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, hU.continuous hc.frequently, ?_⟩
  intro x
  exact ground_potential_hasFDerivAt_singular hp w hu ha1 x

end TfcTf000.P2Fractional
