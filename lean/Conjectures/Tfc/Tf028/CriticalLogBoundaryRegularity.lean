import Conjectures.Tfc.Tf028.CriticalLogGradientLocalized
import Conjectures.Tfc.Tf028.CriticalLogPotentialC1
import Conjectures.Tfc.Tf028.CriticalLogTrueBoundary
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual finite boundary log-force and its strict radial sign

F045 / TF028, original Section 4. Zero boundary density removes the
constant from the paid Holder-cancelled near row. Actual near/far
integrability then pays the whole boundary row even for N=1. Its real
unit-direction evaluation has strictly negative integral by the genuine
positive interior ball. No boundary derivative sign is assumed here;
the classical derivative consumer separately uses the actual C1 proof.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- This is a genuine finite whole boundary row. The N=1 singularity
is paid by the actual zero value and Holder difference, not discarded
from an otherwise divergent raw integral. -/
theorem localizedLogGradient_uncancelled_of_zero {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Continuous rho) (h1 : Integrable rho (lebesgue N))
    {gamma C : ℝ} (hg : 0 < gamma) (hC : 0 ≤ C)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma)
    {x : Space N} (hzero : rho x = 0) :
    Integrable (fun y : Space N => rho y • logSpatialGradient N (x - y)) (lebesgue N) ∧
      localizedLogGradient N rho x =
        ∫ y, rho y • logSpatialGradient N (x - y) ∂lebesgue N := by
  have hnear : IntegrableOn (fun z : Space N => rho (x - z) • logSpatialGradient N z)
      (Metric.ball (0 : Space N) 1) (lebesgue N) := by
    apply (logSpatialGradient_near_row_integrable hN hrho hg hC hHolder x).congr
    exact Eventually.of_forall fun z => by simp only [hzero, sub_zero]
  have hfar := logSpatialGradient_far_row_integrable h1 x
  have hwhole : Integrable (fun z : Space N => rho (x - z) • logSpatialGradient N z)
      (lebesgue N) := by
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar
  have hrow : Integrable (fun y : Space N => rho y • logSpatialGradient N (x - y))
      (lebesgue N) := by
    simpa only [sub_sub_cancel] using hwhole.comp_sub_left x
  refine ⟨hrow, ?_⟩
  calc
    localizedLogGradient N rho x =
        (∫ z in Metric.ball (0 : Space N) 1,
          rho (x - z) • logSpatialGradient N z ∂lebesgue N) +
        (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
          rho (x - z) • logSpatialGradient N z ∂lebesgue N) := by
      simp only [localizedLogGradient, hzero, sub_zero]
    _ = ∫ z, rho (x - z) • logSpatialGradient N z ∂lebesgue N :=
      integral_add_compl measurableSet_ball hwhole
    _ = ∫ y, rho (x - (x - y)) • logSpatialGradient N (x - y) ∂lebesgue N :=
      (integral_sub_left_eq_self (fun z : Space N =>
        rho (x - z) • logSpatialGradient N z) (lebesgue N) x).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
      change rho (x - (x - y)) • logSpatialGradient N (x - y) =
        rho y • logSpatialGradient N (x - y)
      rw [sub_sub_cancel])

/-- The exact original radial force is strictly negative at a positive
ball boundary. Every sign and finite-row input is derived in this body
from the supplied generic ball/density shape; the original source caller
has already proved that shape rather than adding it as a new hypothesis. -/
theorem boundaryLogGradient_apply_neg {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Continuous rho) (h1 : Integrable rho (lebesgue N)) {gamma C R : ℝ}
    (hg : 0 < gamma) (hC : 0 ≤ C) (hR : 0 < R)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma)
    (hpositive : ∀ y : Space N, ‖y‖ < R → 0 < rho y)
    (houtside : ∀ y : Space N, R ≤ ‖y‖ → rho y = 0)
    {e : Space N} (he : ‖e‖ = 1) :
    (localizedLogGradient N rho (R • e)) e < 0 := by
  let x : Space N := R • e
  have hxn : ‖x‖ = R := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hR, he, mul_one]
  have hzero : rho x = 0 := houtside x hxn.ge
  have hunc := localizedLogGradient_uncancelled_of_zero hN hrho h1 hg hC hHolder hzero
  let F : Profile N := fun y => -((rho y • logSpatialGradient N (x - y)) e)
  let L : (Space N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hJ : Integrable (fun y : Space N => (rho y • logSpatialGradient N (x - y)) e)
      (lebesgue N) := L.integrable_comp hunc.1
  have hFI : Integrable F (lebesgue N) := hJ.neg
  have hinner (y : Space N) : ⟪x - y, e⟫_ℝ = R - ⟪y, e⟫_ℝ := by
    simp only [x, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
  have hformula (y : Space N) :
      F y = ((R - ⟪y, e⟫_ℝ) / (‖x - y‖ ^ 2)) * rho y := by
    simp only [F, logSpatialGradient, smul_apply, smul_eq_mul,
      innerSL_apply_apply, hinner y, div_eq_mul_inv]
    ring
  have hFpositive (y : Space N) (hy : ‖y‖ < R) : 0 < F y := by
    have hiy : ⟪y, e⟫_ℝ ≤ ‖y‖ := by
      simpa only [he, mul_one] using real_inner_le_norm y e
    have hgap : 0 < R - ⟪y, e⟫_ℝ := by linarith only [hiy, hy]
    have hdist : 0 < ‖x - y‖ := by
      have htriangle := norm_sub_norm_le x y
      rw [hxn] at htriangle
      linarith only [htriangle, hy]
    rw [hformula y]
    exact mul_pos (div_pos hgap (sq_pos_of_pos hdist)) (hpositive y hy)
  have hFnonnegative : 0 ≤ F := by
    intro y
    change (0 : ℝ) ≤ F y
    by_cases hy : ‖y‖ < R
    · exact (hFpositive y hy).le
    · have hz : rho y = 0 := houtside y (le_of_not_gt hy)
      simpa only [F, hz, zero_smul, zero_apply, neg_zero] using (le_rfl : (0 : ℝ) ≤ 0)
  have hB : 0 < (lebesgue N) (Metric.ball (0 : Space N) R) :=
    Metric.isOpen_ball.measure_pos (lebesgue N) ⟨0, mem_ball_zero_iff.mpr (by simpa only [norm_zero] using hR)⟩
  have hsupport : Metric.ball (0 : Space N) R ⊆ Function.support F := by
    intro y hy
    change F y ≠ 0
    exact (hFpositive y (mem_ball_zero_iff.mp hy)).ne'
  have hmeasure : 0 < (lebesgue N) (Function.support F) := hB.trans_le (measure_mono hsupport)
  have hpositiveIntegral : 0 < ∫ y, F y ∂lebesgue N :=
    (integral_pos_iff_support_of_nonneg hFnonnegative hFI).mpr hmeasure
  have hsign : (∫ y, rho y • logSpatialGradient N (x - y) ∂lebesgue N) e < 0 := by
    rw [ContinuousLinearMap.integral_apply hunc.1 e]
    have hneg : (∫ y, F y ∂lebesgue N) =
        -(∫ y, (rho y • logSpatialGradient N (x - y)) e ∂lebesgue N) := integral_neg _
    linarith only [hpositiveIntegral, hneg]
  have heval : (localizedLogGradient N rho x) e =
      (∫ y, rho y • logSpatialGradient N (x - y) ∂lebesgue N) e :=
    congrArg (fun A : Space N →L[ℝ] ℝ => A e) hunc.2
  exact heval.trans_lt hsign

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual negative boundary derivative and inner density power law

F045 / TF028, original Section 4 (4.6)-(4.7). Every centered radial
global maximizer supplies its own actual positive ball and Euler law.
The already paid C1 potential and finite negative boundary force give a
genuine derivative, shared by all unit rays through actual radiality.
Its one-sided slope limit pays the exact positive density power
asymptotic. Neither derivative, convergence nor RegularRadialData is
assumed by the original source consumer. Every beta>1 is retained,
including beta>=2; no density C1 at the support edge is asserted.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.CriticalLog

private theorem boundary_positive_part_power_limit {f : ℝ → ℝ} {R ell c k : ℝ}
    (hderiv : HasDerivAt f ell R) (hell : ell < 0) (hc : 0 < c) (hk : 0 < k) :
    Tendsto (fun r : ℝ => (max 0 ((2 * (f r - f R)) / c)) ^ k / (R - r) ^ k)
      (𝓝[<] R) (𝓝 (((-2 * ell) / c) ^ k)) := by
  let q : ℝ → ℝ := fun r => (2 * (f r - f R)) / c
  have hslope : Tendsto (slope f R) (𝓝[<] R) (𝓝 ell) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).1
  have hraw : Tendsto (fun r : ℝ => ((-2 : ℝ) / c) * slope f R r)
      (𝓝[<] R) (𝓝 (((-2 : ℝ) / c) * ell)) := hslope.const_mul _
  have hvalue : ((-2 : ℝ) / c) * ell = (-2 * ell) / c := by ring
  rw [hvalue] at hraw
  have hquotient : Tendsto (fun r : ℝ => q r / (R - r))
      (𝓝[<] R) (𝓝 ((-2 * ell) / c)) := by
    apply hraw.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrR : r < R := mem_Iio.mp hr
    rw [slope_def_field]
    dsimp only [q]
    field_simp [hc.ne', sub_ne_zero.mpr hrR.ne, sub_ne_zero.mpr hrR.ne'] <;> ring
  have hpositiveLimit : 0 < (-2 * ell) / c :=
    div_pos (by linarith only [hell]) hc
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] R, 0 < q r / (R - r) :=
    hquotient.eventually (Ioi_mem_nhds hpositiveLimit)
  have hpower : Tendsto (fun r : ℝ => (q r / (R - r)) ^ k)
      (𝓝[<] R) (𝓝 (((-2 * ell) / c) ^ k)) :=
    hquotient.rpow_const (Or.inl hpositiveLimit.ne')
  apply hpower.congr'
  filter_upwards [hpositive, self_mem_nhdsWithin] with r hqr hr
  have hden : 0 < R - r := sub_pos.mpr (mem_Iio.mp hr)
  have hq : 0 < q r := (div_pos_iff_of_pos_right hden).mp hqr
  change (q r / (R - r)) ^ k = (max 0 (q r)) ^ k / (R - r) ^ k
  rw [max_eq_right hq.le]
  exact Real.div_rpow hq.le hden.le k


theorem IsGlobalMaximizer.logContinuousRepresentative_boundary_regular
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    let eta := logContinuousRepresentative N beta rho
    ∃ R : ℝ, 0 < R ∧
      (∀ x : Space N, ‖x‖ < R → 0 < eta x) ∧
      (∀ x : Space N, R ≤ ‖x‖ → eta x = 0) ∧
      (∀ x y : Space N, ‖x‖ < ‖y‖ → ‖y‖ < R → eta y < eta x) ∧
      ∃ ell : ℝ, ell < 0 ∧
        (∀ e : Space N, ‖e‖ = 1 →
          HasDerivAt (fun r : ℝ => logPotential eta (r • e)) ell R) ∧
        ∃ d : ℝ, 0 < d ∧ ∀ e : Space N, ‖e‖ = 1 →
          Tendsto (fun r : ℝ => eta (r • e) / (R - r) ^ (1 / (beta - 1)))
            (𝓝[<] R) (𝓝 d) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hdata.2.1
  have hcont : Continuous eta := hdata.2.2.1
  have h1 : Integrable eta (lebesgue N) := memLp_one_iff_integrable.mp hmeta.1.memLp_one
  have hradEta : CenteredRadial eta :=
    CenteredRadial.logContinuousRepresentative hN hb hrad hmax
  obtain ⟨R, hR, hinside, houtside, hstrict, hboundary⟩ :=
    hmax.logContinuousRepresentative_true_boundary hN hb hrad
  obtain ⟨gamma, hg, _hgmin, C, hC, hHolder⟩ :=
    hmax.logContinuousRepresentative_holder hN hb
  have hC1 := hmax.logContinuousRepresentative_potential_contDiff_one hN hb hrad
  let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let e0 : Space N := ReflectionCenter.axis i
  have he0 : ‖e0‖ = 1 := ReflectionCenter.axis_norm i
  let ell : ℝ := (localizedLogGradient N eta (R • e0)) e0
  have hell : ell < 0 :=
    boundaryLogGradient_apply_neg hN hcont h1 hg hC hR hHolder hinside houtside he0
  let f : ℝ → ℝ := fun r => logPotential eta (r • e0)
  have hline : HasDerivAt (fun r : ℝ => r • e0) e0 R := by
    change HasFDerivAt (fun r : ℝ => r • e0)
      (ContinuousLinearMap.toSpanSingleton ℝ e0) R
    apply HasFDerivAt.of_isLittleOTVS
    have hz := Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) (E := Space N)
      (fun r : ℝ => r - R) (𝓝 R)
    have hzero : (0 : ℝ → Space N) = (fun _ : ℝ => 0) := by rfl
    rw [hzero] at hz
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, sub_smul, sub_self] using hz
  have hraw := (hC1.2 (R • e0)).comp_hasDerivAt R hline
  have hderiv0 : HasDerivAt f ell R := by
    simpa only [f, ell, Function.comp_def] using hraw
  have hsame (e : Space N) (he : ‖e‖ = 1) :
      (fun r : ℝ => logPotential eta (r • e)) = f := by
    funext r
    change logPotential eta (r • e) = logPotential eta (r • e0)
    apply CenteredRadial.logPotential_eq_of_norm_eq hN hradEta hcont
    simp only [norm_smul, Real.norm_eq_abs, he, he0, mul_one]
  have hderiv (e : Space N) (he : ‖e‖ = 1) :
      HasDerivAt (fun r : ℝ => logPotential eta (r • e)) ell R := by
    rw [hsame e he]
    exact hderiv0
  let c : ℝ := logMu N beta * beta
  let k : ℝ := 1 / (beta - 1)
  have hc : 0 < c := mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have hk : 0 < k := one_div_pos.mpr (sub_pos.mpr hb)
  let d : ℝ := ((-2 * ell) / c) ^ k
  have hbase : 0 < (-2 * ell) / c := div_pos (by linarith only [hell]) hc
  have hd : 0 < d := Real.rpow_pos_of_pos hbase k
  have hformula (x : Space N) : eta x =
      (max 0 ((2 * logPotential eta x - logEulerLambda N beta eta) / c)) ^ k :=
    hdata.2.2.2.2.2 x
  refine ⟨R, hR, hinside, houtside, hstrict, ell, hell, hderiv, d, hd, ?_⟩
  intro e he
  have hthreshold : logPotential eta (R • e) = logEulerLambda N beta eta / 2 := by
    apply hboundary
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR, he, mul_one]
  have ht : Tendsto (fun r : ℝ =>
      (max 0 ((2 * (logPotential eta (r • e) - logPotential eta (R • e))) / c)) ^ k /
        (R - r) ^ k) (𝓝[<] R) (𝓝 d) :=
    boundary_positive_part_power_limit (hderiv e he) hell hc hk
  apply ht.congr'
  exact Eventually.of_forall fun r => by
    have hnum : 2 * logPotential eta (r • e) - logEulerLambda N beta eta =
        2 * (logPotential eta (r • e) - logPotential eta (R • e)) := by
      rw [hthreshold]
      ring
    change (max 0 (2 * (logPotential eta (r • e) - logPotential eta (R • e)) / c)) ^ k /
        (R - r) ^ k = eta (r • e) / (R - r) ^ k
    rw [hformula (r • e), hnum]

/-- All source regularity fields are produced for every centered radial
global maximizer. No regularity package is supplied as a hypothesis. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_regular
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    RegularRadialData N beta (logContinuousRepresentative N beta rho) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hcont : Continuous eta := hdata.2.2.1
  have hlog : FiniteLogMoment eta := hdata.2.2.2.2.1
  have hHolder := hmax.logContinuousRepresentative_holder hN hb
  have hC1 : ContDiff ℝ 1 (logPotential eta) :=
    (hmax.logContinuousRepresentative_potential_contDiff_one hN hb hrad).1
  obtain ⟨R, hR, hinside, houtside, hstrict, ell, hell, hderiv, d, hd, hpower⟩ :=
    hmax.logContinuousRepresentative_boundary_regular hN hb hrad
  exact ⟨hcont, hlog, hHolder, hC1,
    ⟨R, hR, hinside, houtside, hstrict, ⟨ell, hell, hderiv⟩, ⟨d, hd, hpower⟩⟩⟩

end TfcTf000.CriticalLog
end
end
