import Conjectures.Tfc.Tf009.P2FractionalDensity
import Conjectures.Tfc.Tf009.P2FractionalTraceC1Singular
import Conjectures.Tfc.Tf009.P2FractionalTraceCompactHolder
import Conjectures.Tfc.Tf009.P2FractionalTraceGradientLocalized
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.UniformApproximation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

/-!
# The actual compact original plasma source is C1

F044 / TF006, original consumer Section 6. The strictly superlinear
positive-part power has a genuine derivative at its zero threshold.
Composition with the already paid original potential C1 result therefore
pays C1 and bounded derivative of the actual compact plasma density.
No regularity of the original source is a theorem premise.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaNonlinearity (kappa : ℝ) (t : ℝ) : ℝ :=
  max t 0 ^ kappa

private theorem plasmaNonlinearity_hasDerivAt_nonzero {kappa x : ℝ}
    (hk : 1 < kappa) (hx : x ≠ 0) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  by_cases hxp : 0 < x
  · have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun t : ℝ => t ^ kappa) := by
      filter_upwards [Ioi_mem_nhds hxp] with t ht
      have htpos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
      simp only [plasmaNonlinearity, max_eq_left htpos.le]
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := kappa) (Or.inl hx)).congr_of_eventuallyEq he
    simpa only [max_eq_left hxp.le] using hd
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hxn] with t ht
      have htneg : t < (0 : ℝ) := Set.mem_Iio.mp ht
      simp only [plasmaNonlinearity, max_eq_right htneg.le,
        Real.zero_rpow (by linarith : kappa ≠ 0)]
    have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
    simpa only [max_eq_right hxn.le, Real.zero_rpow (by linarith : kappa - 1 ≠ 0),
      mul_zero] using hd

/-- The literal positive-part nonlinearity has a genuine derivative even at zero. -/
theorem plasmaNonlinearity_hasDerivAt {kappa : ℝ} (hk : 1 < kappa) (x : ℝ) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  have hc : Continuous (plasmaNonlinearity kappa) := by
    exact (continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa))
  have hD : Continuous (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))
  exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (fun t ht => plasmaNonlinearity_hasDerivAt_nonzero hk ht)
    hc.continuousAt hD.continuousAt x

/-- Strictly superlinear positive-part power is globally C1, including its threshold. -/
theorem plasmaNonlinearity_contDiff_one {kappa : ℝ} (hk : 1 < kappa) :
    ContDiff ℝ 1 (plasmaNonlinearity kappa) := by
  have hderiv : deriv (plasmaNonlinearity kappa) =
      (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) := by
    funext t
    exact (plasmaNonlinearity_hasDerivAt hk t).deriv
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (plasmaNonlinearity_hasDerivAt hk t).differentiableAt, ?_⟩
  rw [hderiv]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))

/-- Every original ground has a genuine compact C1 source across its free boundary. -/
theorem ground_plasmaDensity_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (plasmaDensity (params := params) w) := by
  have hV : ContDiff ℝ 1 (fun x : Space params.N => potential params u x - 1) :=
    (ground_potential_contDiff_one hp w hu).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  have hc := (plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hV
  have he : (plasmaNonlinearity (plasmaExponent params.q) ∘
      (fun x : Space params.N => potential params u x - 1)) =
      plasmaDensity (params := params) w := by
    funext x
    exact (plasmaDensity_eq_positivePart w hu hp.p_eq_two x).symm
  rw [he] at hc
  exact hc

/-- The actual compact source's continuous Frechet derivative has a global finite bound. -/
theorem ground_plasmaDensity_fderiv_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (plasmaDensity (params := params) w) x‖ ≤ C := by
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hcompact : HasCompactSupport (fderiv ℝ (plasmaDensity (params := params) w)) :=
    (plasmaDensity_hasCompactSupport (params := params) w).fderiv ℝ
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg (fderiv ℝ (plasmaDensity (params := params) w) 0)).trans (hC 0), hC⟩

/-- The actual original compact source is globally Lipschitz; no input modulus is assumed. -/
theorem ground_plasmaDensity_lipschitz {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N,
      ‖plasmaDensity (params := params) w x - plasmaDensity (params := params) w y‖ ≤
        C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (plasmaDensity_hasCompactSupport (params := params) w)
    (ground_plasmaDensity_contDiff_one hp w hu) one_ne_zero
  refine ⟨(C : ℝ), C.property, fun x y => ?_⟩
  simpa only [dist_eq_norm] using hC.dist_le_mul x y

end TfcTf000.P2Fractional
end
end


section

/-!
# The real threshold and actual compact signed Jacobi source

F046 / TF009, kernel-map Sections1-2. The already proved generic positive-part
C1 theorem is composed with the genuine shift by1. The actual original p=2
threshold/exterior theorem pays compactness of Fprime(V)*Z for EVERY continuous
signed variation. These are real signed-representation inputs, not a kernel,
Fredholm inverse, common-radius or original capture premise.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2NearNewtonScalar

open TfcTf000.P2Fractional TfcTf000.RadialBoundary

/-- Literal source threshold, including every real negative trial level. -/
def threshold (q t : ℝ) : ℝ :=
  plasmaNonlinearity (plasmaExponent q) (t-1)

/-- Literal real derivative, genuinely zero at and below the moving threshold. -/
def thresholdDerivative (q t : ℝ) : ℝ :=
  plasmaExponent q * max (t-1) 0 ^ (plasmaExponent q-1)

/-- The physical signed source, with no positivity hypothesis on Z. -/
def signedDensity {N : ℕ} (q : ℝ) (V Z : Profile N) : Profile N :=
  fun x => thresholdDerivative q (V x) * Z x

private theorem exponent_gt_one {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) :
    1 < plasmaExponent q := by
  unfold plasmaExponent
  apply (lt_div_iff₀ (sub_pos.mpr hq)).2
  linarith

theorem threshold_eq (q t : ℝ) :
    threshold q t = max (t-1) 0 ^ plasmaExponent q := rfl

/-- Generic foreign C1 is reused only at its actual k>1 input. -/
theorem threshold_hasDerivAt {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) (t : ℝ) :
    HasDerivAt (threshold q) (thresholdDerivative q t) t := by
  have hd := (plasmaNonlinearity_hasDerivAt (exponent_gt_one hq hqUpper) (t-1)).comp t
    ((hasDerivAt_id t).sub_const 1)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := hd.hasFDerivAt.isLittleOTVS
  exact hrem.congr_left fun a => by
    simp only [threshold, thresholdDerivative, Function.comp_def, id_eq, mul_one,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem threshold_contDiff_one {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) :
    ContDiff ℝ 1 (threshold q) := by
  have hc : ContDiff ℝ 1 (fun x : ℝ => plasmaNonlinearity (plasmaExponent q) (x-1)) := by
    simpa only [Function.comp_def, id_eq] using
      (plasmaNonlinearity_contDiff_one (exponent_gt_one hq hqUpper)).comp
        (contDiff_id.sub contDiff_const)
  have he : (fun x : ℝ => plasmaNonlinearity (plasmaExponent q) (x-1)) = threshold q := by
    funext x
    rfl
  rw [he] at hc
  exact hc

theorem thresholdDerivative_continuous {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) :
    Continuous (thresholdDerivative q) := by
  have hk : 0 ≤ plasmaExponent q-1 := (sub_pos.mpr (exponent_gt_one hq hqUpper)).le
  have hmax : Continuous (fun t : ℝ => max (t-1) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact continuous_const.mul (hmax.rpow_const (fun _ => Or.inr hk))

theorem threshold_of_le_one {q t : ℝ} (hq : 2 < q) (ht : t ≤ 1) :
    threshold q t = 0 := by
  have hk : plasmaExponent q ≠ 0 :=
    (div_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hq)).ne'
  simp only [threshold, plasmaNonlinearity, max_eq_right (sub_nonpos.mpr ht),
    Real.zero_rpow hk]

theorem thresholdDerivative_of_le_one {q t : ℝ} (hq : 2 < q)
    (hqUpper : q < 4) (ht : t ≤ 1) : thresholdDerivative q t = 0 := by
  have hk : plasmaExponent q-1 ≠ 0 := (sub_pos.mpr (exponent_gt_one hq hqUpper)).ne'
  simp only [thresholdDerivative, max_eq_right (sub_nonpos.mpr ht), Real.zero_rpow hk, mul_zero]

/-- Original density relation, at every admissible alpha, not only alpha<2. -/
theorem ground_density_ae_threshold {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N] fun x => threshold params.q (potential params u x) :=
  ground_density_ae_positivePart w hu hp2

theorem signedDensity_continuous {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    {V Z : Profile N} (hV : Continuous V) (hZ : Continuous Z) :
    Continuous (signedDensity q V Z) :=
  ((thresholdDerivative_continuous hq hqUpper).comp hV).mul hZ

/-- Strict exterior sublevel is already paid from the unchanged original
weak-radial ground. No compactness/support premise is added to the variation. -/
theorem ground_signedDensity_zero_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (Z : Profile params.N)
    {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    signedDensity params.q (potential params u) Z x = 0 := by
  change thresholdDerivative params.q (potential params u x) * Z x = 0
  rw [thresholdDerivative_of_le_one hu.isAdmissible.q_gt_two hqUpper
    (ground_potential_le_one_exterior w hu hp2 hx), zero_mul]

/-- Actual compactness of the signed source follows from the literal coefficient. -/
theorem ground_signedDensity_hasCompactSupport {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (Z : Profile params.N) :
    HasCompactSupport (signedDensity params.q (potential params u) Z) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space params.N) w.supportRadius)
  intro x hx
  have hr : w.supportRadius < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact ground_signedDensity_zero_exterior w hu hp2 hqUpper Z hr.le

/-- True signed L1 needed by the all-radius Newton representation. No H1,
second derivative, source-integrability or sign premise is imposed. -/
theorem ground_signedDensity_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) {Z : Profile params.N} (hZ : Continuous Z) :
    Integrable (signedDensity params.q (potential params u) Z) (lebesgue params.N) := by
  have hc : Continuous (signedDensity params.q (potential params u) Z) :=
    signedDensity_continuous hu.isAdmissible.q_gt_two hqUpper
      (hu.isSolution.potential_continuous hu.isAdmissible) hZ
  have hs := ground_signedDensity_hasCompactSupport w hu hp2 hqUpper Z
  change Integrable (signedDensity params.q (potential params u) Z) volume
  exact hc.integrable_of_hasCompactSupport hs

/-- The actual signed source is radial when the actual continuous variation is. -/
theorem ground_signedDensity_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {Z : Profile params.N} (hZ : ∀ x y : Space params.N, ‖x‖ = ‖y‖ → Z x = Z y)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    signedDensity params.q (potential params u) Z x =
      signedDensity params.q (potential params u) Z y := by
  simp only [signedDensity, ground_potential_same_norm w hu hxy, hZ x y hxy]

end TfcTf000.P2NearNewtonScalar
end
end
