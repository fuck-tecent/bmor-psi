import Conjectures.Tfc.Tf039.CriticalProfileTestRiesz
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual compact nonnegative Lipschitz tests for a bounded measurable density

F042 / TF029, the supporting classical approximation passage in Section 1.
Continuous compact L2 approximation produces a genuine AE subsequence.
Uniform smooth approximation, a literal fixed smooth ball cutoff, and
scalar max/min clipping give actual nonnegative compact Lipschitz tests
with the SAME bound and support ball, converging AE to the actual source.
Neither this sequence nor any AE convergence is assumed. The later moment
and Riesz DCT consumers retain all finite positive powers, including m<1.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).Regular := by
  unfold lebesgue
  infer_instance

/-- The only source inputs are the actual bounded measurable compact test
class. The limit and its compact Lipschitz approximants are constructed. -/
theorem exists_bounded_compact_lipschitz_tests {N : ℕ} {f : Profile N} {B R : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ B) ∧
      (∀ j x, R + 2 < ‖x‖ → g j x = 0) ∧
      ∀ᵐ x ∂lebesgue N, Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
  classical
  have hf : MemLp f 2 (lebesgue N) :=
    (compact_test_hasCompactSupport hsupport).memLp_of_bound hm B
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hB x).1] using (hB x).2)
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hepsilon (j : ℕ) : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have hE : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc (j : ℕ) : ∃ c : Profile N, HasCompactSupport c ∧
      eLpNorm (f - c) 2 (lebesgue N) ≤ ENNReal.ofReal (epsilon j) ∧
      Continuous c ∧ MemLp c 2 (lebesgue N) :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (hepsilon j)).ne'
  choose c hcSupp hcNorm hcCont hcMem using hc
  have hNorm : Tendsto (fun j => eLpNorm (c j - f) 2 (lebesgue N))
      atTop (𝓝 (0 : ENNReal)) := by
    have hUpper : Tendsto (fun j => ENNReal.ofReal (epsilon j)) atTop (𝓝 (0 : ENNReal)) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hE
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    · intro j
      exact (zero_le : (0 : ENNReal) ≤ eLpNorm (c j - f) 2 (lebesgue N))
    · intro j
      change eLpNorm (c j - f) 2 (lebesgue N) ≤ ENNReal.ofReal (epsilon j)
      rw [eLpNorm_sub_comm]
      exact hcNorm j
  have hMeasure : TendstoInMeasure (lebesgue N) c atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      hNorm
  obtain ⟨sigma, hsigma, hAE⟩ := hMeasure.exists_seq_tendsto_ae
  have hSmooth (j : ℕ) : ∃ s : Profile N, ContDiff ℝ ∞ s ∧
      ∀ x, dist (s x) (c (sigma j) x) < epsilon j :=
    ((hcSupp (sigma j)).uniformContinuous_of_continuous (hcCont (sigma j))).exists_contDiff_dist_le
      (hepsilon j)
  choose s hsCont hsError using hSmooth
  have hsAE : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => s j x) atTop (𝓝 (f x)) := by
    filter_upwards [hAE] with x hx
    have herr : Tendsto (fun j => s j x - c (sigma j) x) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero_norm (fun j => by simpa only [dist_eq_norm] using (hsError j x).le) hE
    have hsum := herr.add hx
    simpa only [sub_add_cancel, zero_add] using hsum
  let phi : ContDiffBump (0 : Space N) :=
    { rIn := R + 1
      rOut := R + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let g : ℕ → Profile N := fun j x => max 0 (min (phi x * s j x) B)
  have hLip (j : ℕ) : ∃ K : NNReal, LipschitzWith K (g j) := by
    have hComp : HasCompactSupport (fun x => phi x * s j x) := phi.hasCompactSupport.mul_right
    have hDiff : ContDiff ℝ ∞ (fun x => phi x * s j x) := phi.contDiff.mul (hsCont j)
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hComp hDiff (by simp)
    exact ⟨K, (hK.min_const B).const_max 0⟩
  have hgB (j : ℕ) (x : Space N) : 0 ≤ g j x ∧ g j x ≤ B :=
    ⟨le_max_left _ _, max_le hB0 (min_le_right _ _)⟩
  have hgSupport (j : ℕ) (x : Space N) (hx : R + 2 < ‖x‖) : g j x = 0 := by
    have hphi : phi x = 0 := phi.zero_of_le_dist (by
      change R + 2 ≤ dist x 0
      simpa only [dist_zero_right] using hx.le)
    simp only [g, hphi, zero_mul, min_eq_left hB0, max_self]
  have hPhi (x : Space N) : phi x * f x = f x := by
    by_cases hx : ‖x‖ ≤ R
    · have hphi : phi x = 1 := phi.one_of_mem_closedBall (by
        change dist x 0 ≤ R + 1
        rw [dist_zero_right]
        linarith)
      simp only [hphi, one_mul]
    · rw [hsupport x (lt_of_not_ge hx), mul_zero]
  refine ⟨g, hLip, hgB, hgSupport, ?_⟩
  filter_upwards [hsAE] with x hx
  have hmul : Tendsto (fun j => phi x * s j x) atTop (𝓝 (phi x * f x)) := hx.const_mul _
  have hclip : Tendsto (fun j => max 0 (min (phi x * s j x) B)) atTop
      (𝓝 (max 0 (min (phi x * f x) B))) :=
    tendsto_const_nhds.max (hmul.min tendsto_const_nhds)
  simpa only [g, hPhi, min_eq_left (hB x).2, max_eq_right (hB x).1] using hclip

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine positive-power and Riesz transport for the bounded test approximation

F042 / TF029, original Section 1 classical approximation consumer. Actual
common support and value bounds pay every positive-power majorant, including
exponents below one. A genuine Riesz pair of the common ball indicator pays
the singular product majorant. AE convergence is lifted to actual product
AE convergence with Haar Fubini projections. The final consumer invokes the
proved construction of compact Lipschitz tests; its convergence inputs are
not assumed. The original full-class passage remains separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- No continuity is required for this actual bounded finite-support Lp fact. -/
theorem bounded_compact_memLp {N : ℕ} {f : Profile N} {B R : ℝ}
    (hm : AEStronglyMeasurable f (lebesgue N)) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (e : ENNReal) :
    MemLp f e (lebesgue N) :=
  (compact_test_hasCompactSupport hsupport).memLp_of_bound hm B
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hB x).1] using (hB x).2)

/-- The literal singular common-ball pair, not an assumed kernel bound. -/
def commonBallRieszBound (N : ℕ) (alpha B R : ℝ) (z : Space N × Space N) : ℝ :=
  B ^ 2 * AlphaZero.pairIntegrand (rieszKernel N alpha)
    ((Metric.closedBall (0 : Space N) R).indicator (fun _ => (1 : ℝ)))
    ((Metric.closedBall (0 : Space N) R).indicator (fun _ => (1 : ℝ))) z

theorem commonBallRieszBound_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (B R : ℝ) :
    Integrable (commonBallRieszBound N alpha B R)
      ((lebesgue N).prod (lebesgue N)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let b : Profile N := S.indicator (fun _ => (1 : ℝ))
  have hbN : NonnegativeAE b := Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [b, hx]
  have hbL (e : ENNReal) : MemLp b e (lebesgue N) :=
    memLp_indicator_const e measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
      (Or.inr (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne)
  exact (riesz_pair_integrable_of_memLp_one_two hN ha haN hbN (hbL 1) (hbL 2)).const_mul (B ^ 2)

theorem norm_pair_le_commonBallRieszBound {N : ℕ} {alpha B R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hB0 : 0 ≤ B)
    {f : Profile N} (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (z : Space N × Space N) :
    ‖AlphaZero.pairIntegrand (rieszKernel N alpha) f f z‖ ≤
      commonBallRieszBound N alpha B R z := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let b : Profile N := S.indicator (fun _ => (1 : ℝ))
  have hb0 (x : Space N) : 0 ≤ b x := by
    by_cases hx : x ∈ S <;> simp [b, hx]
  have hfB (x : Space N) : f x ≤ B * b x := by
    by_cases hx : x ∈ S
    · simpa only [b, indicator_of_mem hx, mul_one] using (hB x).2
    · have hxR : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [hsupport x hxR, b, indicator_of_notMem hx, mul_zero, le_refl]
  have hk : 0 ≤ rieszKernel N alpha (z.1 - z.2) := rieszKernel_nonneg ha haN _
  have hpair : 0 ≤ AlphaZero.pairIntegrand (rieszKernel N alpha) f f z :=
    mul_nonneg (mul_nonneg (hB z.1).1 hk) (hB z.2).1
  rw [Real.norm_eq_abs, abs_of_nonneg hpair]
  calc
    _ = f z.1 * (rieszKernel N alpha (z.1 - z.2) * f z.2) := by
      simp only [AlphaZero.pairIntegrand, mul_assoc]
    _ ≤ (B * b z.1) * (rieszKernel N alpha (z.1 - z.2) * (B * b z.2)) :=
      mul_le_mul (hfB z.1) (mul_le_mul_of_nonneg_left (hfB z.2) hk)
        (mul_nonneg hk (hB z.2).1) (mul_nonneg hB0 (hb0 z.1))
    _ = _ := by simp only [commonBallRieszBound, b, S, AlphaZero.pairIntegrand]; ring

/-- Every positive power is genuinely transported, without an r>=1 premise. -/
theorem bounded_ae_power_tendsto {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    {B R r : ℝ} (hr : 0 < r) (hB0 : 0 ≤ B)
    (hm : ∀ j, AEStronglyMeasurable (f j) (lebesgue N))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => f j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => localLq r (f j)) atTop (𝓝 (localLq r v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let bound : Profile N := S.indicator (fun _ => B ^ r)
  have hbI : Integrable bound (lebesgue N) :=
    (integrableOn_const (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N, ‖absPow r (f j) x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · change ‖absPow r (f j) x‖ ≤ S.indicator (fun _ => B ^ r) x
      rw [indicator_of_mem hx]
      simp only [absPow, Real.norm_eq_abs,
        abs_of_nonneg (hB j x).1, abs_of_nonneg (Real.rpow_nonneg (hB j x).1 r)]
      exact Real.rpow_le_rpow (hB j x).1 (hB j x).2 hr.le
    · have hxR : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [absPow, hsupport j x hxR, abs_zero, Real.zero_rpow hr.ne', norm_zero,
        bound, indicator_of_notMem hx, le_refl]
  have hmeas (j : ℕ) : AEStronglyMeasurable (absPow r (f j)) (lebesgue N) :=
    (finite_power_integrable hr (bounded_compact_memLp (hm j) (hB j) (hsupport j)
      (ENNReal.ofReal r))).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun j => absPow r (f j) x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr hr.le)
  exact tendsto_integral_of_dominated_convergence bound hmeas hbI hbound hlim

/-- The singular actual pair is transported by genuine product AE DCT. -/
theorem bounded_ae_rieszDensityEnergy_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {v : Profile N} {B R : ℝ} (hB0 : 0 ≤ B)
    (hm : ∀ j, AEStronglyMeasurable (f j) (lebesgue N))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => f j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => rieszDensityEnergy N alpha (f j)) atTop
      (𝓝 (rieszDensityEnergy N alpha v)) := by
  have hfI (j : ℕ) : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j))
      ((lebesgue N).prod (lebesgue N)) :=
    riesz_pair_integrable_of_memLp_one_two hN ha haN
      (Eventually.of_forall fun x => (hB j x).1)
      (bounded_compact_memLp (hm j) (hB j) (hsupport j) 1)
      (bounded_compact_memLp (hm j) (hB j) (hsupport j) 2)
  have hfst := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hpoint
  have hsnd := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hpoint
  have hlim : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      Tendsto (fun j => AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j) z) atTop
        (𝓝 (AlphaZero.pairIntegrand (rieszKernel N alpha) v v z)) := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    exact (hz1.mul_const (rieszKernel N alpha (z.1 - z.2))).mul hz2
  exact tendsto_integral_of_dominated_convergence (commonBallRieszBound N alpha B R)
    (fun j => (hfI j).aestronglyMeasurable) (commonBallRieszBound_integrable hN ha haN B R)
    (fun j => Eventually.of_forall fun z =>
      norm_pair_le_commonBallRieszBound ha haN hB0 (hB j) (hsupport j) z) hlim

/-- Actual compact Lipschitz approximants with ALL positive-power moments
and the original singular interaction converging to the bounded source. -/
theorem exists_bounded_compact_tests_moments_energy {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {f : Profile N} {B R : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ B) ∧
      (∀ j x, R + 2 < ‖x‖ → g j x = 0) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun j => localLq r (g j)) atTop (𝓝 (localLq r f))) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop (𝓝 (rieszDensityEnergy N alpha f)) := by
  obtain ⟨g, hgLip, hgB, hgSupport, hgAE⟩ :=
    exists_bounded_compact_lipschitz_tests hR hB0 hm hB hsupport
  have hgMeas (j : ℕ) : AEStronglyMeasurable (g j) (lebesgue N) :=
    (hgLip j).choose_spec.continuous.aestronglyMeasurable
  have hpower (r : ℝ) (hr : 0 < r) :=
    bounded_ae_power_tendsto hr hB0 hgMeas hgB hgSupport hgAE
  have hmass : Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) := by
    simpa only [localLq, massL2, absPow, Real.rpow_two] using hpower 2 (by norm_num)
  exact ⟨g, hgLip, hgB, hgSupport, hpower, hmass,
    bounded_ae_rieszDensityEnergy_tendsto hN ha haN hB0 hgMeas hgB hgSupport hgAE⟩

end TfcTf000.CriticalProfile
end
end
