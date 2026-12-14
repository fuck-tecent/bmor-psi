import Mathlib
import Conjectures.Tfc.Tf057Part01.Radial

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual Riesz comparison for the constructed compact test rearrangement

F042 / TF029, the classical non-strict Riesz dependency of original
Section 1. The true uniform finite-polarization limit is already constructed.
Here every compact test pair and a common finite-ball product majorant are
proved integrable in the original Gamma-Riesz kernel. Actual dominated
convergence and the frozen one-polarization inequality then compare the
source with its actual canonical Schwarz rearrangement. The auxiliary
p=2 original-domain membership proves only this general kernel finiteness;
it does not restrict the original p>1 theorem. Extension to the entire
finite-power density class remains a separate analytic obligation.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile
open HalfspacePolarization OriginalRearrangement

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

theorem compact_test_hasCompactSupport {N : ℕ} {f : Profile N} {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
  intro x hx
  apply hR x
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx

theorem compact_test_memLp {N : ℕ} {f : Profile N} {R : ℝ}
    (hc : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) (e : ENNReal) :
    MemLp f e (lebesgue N) :=
  hc.memLp_of_hasCompactSupport (compact_test_hasCompactSupport hR)

/-- Nonnegative L1 and L2 densities already pay genuine product
integrability for every 0<alpha<N. These inputs have no moment equality. -/
theorem riesz_pair_integrable_of_memLp_one_two {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : Profile N} (hnn : NonnegativeAE f)
    (h1 : MemLp f 1 (lebesgue N)) (h2 : MemLp f 2 (lebesgue N)) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) f f)
      ((lebesgue N).prod (lebesgue N)) := by
  have hac : alpha < (N : ℝ) * ((2 : ℝ) - 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 from by norm_num, mul_one] using haN
  have hp := criticalParameters_isAdmissible hN (by norm_num : 1 < (2 : ℝ)) ha haN hac
  have hm : MemLp f (ENNReal.ofReal (2 / (2 : ℝ))) (lebesgue N) := by
    simpa using h1
  exact partial_density_riesz_pair_integrable hp hnn hm h2

theorem compact_test_riesz_pair_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : Profile N} {R : ℝ} (hc : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) f f)
      ((lebesgue N).prod (lebesgue N)) :=
  riesz_pair_integrable_of_memLp_one_two hN ha haN (Eventually.of_forall hnn)
    (compact_test_memLp hc hR 1) (compact_test_memLp hc hR 2)

/-- The actual singular product has a genuine integrable common-ball
majorant. Uniform convergence of the densities gives true pair convergence. -/
theorem rieszDensityEnergy_tendsto_of_uniform {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {v : Profile N} {B R : ℝ}
    (hc : ∀ j, Continuous (f j)) (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (h : TendstoUniformly f v atTop) :
    Tendsto (fun j => rieszDensityEnergy N alpha (f j)) atTop
      (𝓝 (rieszDensityEnergy N alpha v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let b : Profile N := S.indicator (fun _ => (1 : ℝ))
  let bound : Space N × Space N → ℝ := fun z =>
    B ^ 2 * AlphaZero.pairIntegrand (rieszKernel N alpha) b b z
  have hB0 : 0 ≤ B := ((hB 0 0).1).trans (hB 0 0).2
  have hbN : NonnegativeAE b := Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp only [b, indicator, hx, if_true, if_false] <;> norm_num
  have hbL (e : ENNReal) : MemLp b e (lebesgue N) :=
    memLp_indicator_const e measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
      (Or.inr (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne)
  have hbI : Integrable bound ((lebesgue N).prod (lebesgue N)) :=
    (riesz_pair_integrable_of_memLp_one_two hN ha haN hbN (hbL 1) (hbL 2)).const_mul (B ^ 2)
  have hfB (j : ℕ) (x : Space N) : f j x ≤ B * b x := by
    by_cases hx : x ∈ S
    · simpa only [b, indicator_of_mem hx, mul_one] using (hB j x).2
    · have hxR : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [hsupport j x hxR, b, indicator_of_notMem hx, mul_zero, le_refl]
  have hb0 (x : Space N) : 0 ≤ b x := by
    by_cases hx : x ∈ S <;> simp only [b, indicator, hx, if_true, if_false] <;> norm_num
  have hbound (j : ℕ) : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ‖AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j) z‖ ≤ bound z := by
    apply Eventually.of_forall
    intro z
    have hk : 0 ≤ rieszKernel N alpha (z.1 - z.2) := rieszKernel_nonneg ha haN _
    have hpair : 0 ≤ AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j) z :=
      mul_nonneg (mul_nonneg (hB j z.1).1 hk) (hB j z.2).1
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    calc
      _ = f j z.1 * (rieszKernel N alpha (z.1 - z.2) * f j z.2) := by
        simp only [AlphaZero.pairIntegrand, mul_assoc]
      _ ≤ (B * b z.1) * (rieszKernel N alpha (z.1 - z.2) * (B * b z.2)) :=
        mul_le_mul (hfB j z.1) (mul_le_mul_of_nonneg_left (hfB j z.2) hk)
          (mul_nonneg hk (hB j z.2).1) (mul_nonneg hB0 (hb0 z.1))
      _ = bound z := by simp only [bound, AlphaZero.pairIntegrand]; ring
  have hpoint : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      Tendsto (fun j => AlphaZero.pairIntegrand (rieszKernel N alpha) (f j) (f j) z)
        atTop (𝓝 (AlphaZero.pairIntegrand (rieszKernel N alpha) v v z)) := by
    apply Eventually.of_forall
    intro z
    exact ((h.tendsto_at z.1).mul_const (rieszKernel N alpha (z.1 - z.2))).mul
      (h.tendsto_at z.2)
  exact tendsto_integral_of_dominated_convergence bound
    (fun j => (compact_test_riesz_pair_integrable hN ha haN (hc j)
      (fun x => (hB j x).1) (hsupport j)).aestronglyMeasurable) hbI hbound hpoint

/-- A finite actual polarization word increases the true Gamma-Riesz
integral; both product integrability obligations are paid at each step. -/
theorem FiniteInwardPolarization.rieszDensityEnergy_le {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f g : Profile N} (h : FiniteInwardPolarization f g) {K : NNReal} {B R : ℝ}
    (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    rieszDensityEnergy N alpha f ≤ rieszDensityEnergy N alpha g := by
  have hac : alpha < (N : ℝ) * ((2 : ℝ) - 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 from by norm_num, mul_one] using haN
  have hp := criticalParameters_isAdmissible hN (by norm_num : 1 < (2 : ℝ)) ha haN hac
  induction h with
  | refl => exact le_rfl
  | @step g hg n t hn ht ih =>
    have hd := hg.test_class hf hB hR
    have hpData := (FiniteInwardPolarization.step hg n t hn ht).test_class hf hB hR
    have hgI := compact_test_riesz_pair_integrable hN ha haN hd.1.continuous
      (fun x => (hd.2.1 x).1) hd.2.2
    have hpI := compact_test_riesz_pair_integrable hN ha haN hpData.1.continuous
      (fun x => (hpData.2.1 x).1) hpData.2.2
    have hgO : Integrable
        (PolarizationOrbit.pairIntegrand (AlphaZero.zeroParameters N 2 (2 * 2) alpha) g)
        ((lebesgue N).prod (lebesgue N)) :=
      hgI.congr (Eventually.of_forall fun z => by
        change g z.1 * rieszKernel N alpha (z.1 - z.2) * g z.2 =
          g z.1 * (rieszKernel N alpha (z.1 - z.2) * g z.2)
        ring)
    have hpO : Integrable
        (PolarizationOrbit.pairIntegrand (AlphaZero.zeroParameters N 2 (2 * 2) alpha)
          (polarize n t g)) ((lebesgue N).prod (lebesgue N)) :=
      hpI.congr (Eventually.of_forall fun z => by
        change polarize n t g z.1 * rieszKernel N alpha (z.1 - z.2) * polarize n t g z.2 =
          polarize n t g z.1 * (rieszKernel N alpha (z.1 - z.2) * polarize n t g z.2)
        ring)
    have hs := PolarizationOrbit.integral_polarize_ge hp hn t hgO hpO
    apply ih.trans
    simp only [rieszDensityEnergy, AlphaZero.pairEnergy, AlphaZero.pairIntegrand,
      PolarizationOrbit.pairIntegrand, AlphaZero.zeroParameters, mul_assoc] at hs ⊢
    convert hs using 1 <;> rfl

/-- The actual canonical rearrangement of each ordinary compact Lipschitz
nonnegative test density has a finite Riesz pair and at least the source's
interaction. The true rearrangement limit is constructed rather than assumed. -/
theorem compact_test_schwarz_riesz_data {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (schwarzRearrangement f) (schwarzRearrangement f))
      ((lebesgue N).prod (lebesgue N)) ∧
      rieszDensityEnergy N alpha f ≤ rieszDensityEnergy N alpha (schwarzRearrangement f) := by
  obtain ⟨v, hvLip, hvB, hvSupport, hvCriterion, hcanonical, g, hg, hUniform⟩ :=
    exists_schwarz_finite_inward_uniform_limit hN hR hf hB hsupport
  have hvI := compact_test_riesz_pair_integrable hN ha haN hvLip.continuous
    (fun x => (hvB x).1) hvSupport
  have heq := pairIntegrand_congr_ae hcanonical (rieszKernel N alpha)
  refine ⟨hvI.congr heq, ?_⟩
  have hdata (j : ℕ) := (hg j).test_class hf hB hsupport
  have hlim := rieszDensityEnergy_tendsto_of_uniform hN ha haN
    (fun j => (hdata j).1.continuous) (fun j => (hdata j).2.1)
    (fun j => (hdata j).2.2) hUniform
  calc
    _ ≤ rieszDensityEnergy N alpha v := ge_of_tendsto hlim
      (Eventually.of_forall fun j => (hg j).rieszDensityEnergy_le hN ha haN hf hB hsupport)
    _ = _ := integral_congr_ae heq

end TfcTf000.CriticalProfile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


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
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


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

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual ball-and-height truncations on the entire critical density class

F042 / TF029, original Section 1 classical approximation passage. No
regularity or finite support of the original density is assumed. Genuine
truncations converge AE and are dominated by the nonnegative source; its
already-paid finite positive-power and original Riesz product integrals
pay simultaneous moment and interaction convergence. All m=2/p in (0,2),
including every m<1, are preserved. No centered sequence or optimizer is
supplied by a hypothesis.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- Literal height and ball truncation; max handles arbitrary null-set
representative values without imposing pointwise positivity on the source. -/
def densityTruncation {N : ℕ} (rho : Profile N) (j : ℕ) : Profile N :=
  (Metric.closedBall (0 : Space N) ((j : ℝ) + 1)).indicator
    (fun x => min (max 0 (rho x)) ((j : ℝ) + 1))

theorem densityTruncation_measurable {N : ℕ} {rho : Profile N}
    (hm : AEStronglyMeasurable rho (lebesgue N)) (j : ℕ) :
    AEStronglyMeasurable (densityTruncation rho j) (lebesgue N) := by
  have h : AEMeasurable (fun x : Space N => min (max 0 (rho x)) ((j : ℝ) + 1))
      (lebesgue N) := (aemeasurable_const.max hm.aemeasurable).min aemeasurable_const
  exact (h.indicator measurableSet_closedBall).aestronglyMeasurable

theorem densityTruncation_bounds {N : ℕ} (rho : Profile N) (j : ℕ) (x : Space N) :
    0 ≤ densityTruncation rho j x ∧ densityTruncation rho j x ≤ (j : ℝ) + 1 := by
  classical
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) ((j : ℝ) + 1)
  · simp only [densityTruncation, indicator_of_mem hx]
    exact ⟨le_min (le_max_left _ _) (by positivity), min_le_right _ _⟩
  · simp only [densityTruncation, indicator_of_notMem hx]
    exact ⟨le_refl _, by positivity⟩

theorem densityTruncation_zero_exterior {N : ℕ} (rho : Profile N) (j : ℕ)
    (x : Space N) (hx : (j : ℝ) + 1 < ‖x‖) : densityTruncation rho j x = 0 := by
  classical
  have hxnot : x ∉ Metric.closedBall (0 : Space N) ((j : ℝ) + 1) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact indicator_of_notMem hxnot _

theorem densityTruncation_le {N : ℕ} {rho : Profile N} {x : Space N}
    (hnn : 0 ≤ rho x) (j : ℕ) : densityTruncation rho j x ≤ rho x := by
  classical
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) ((j : ℝ) + 1)
  · simp only [densityTruncation, indicator_of_mem hx, max_eq_right hnn]
    exact min_le_left _ _
  · simp only [densityTruncation, indicator_of_notMem hx]
    exact hnn

/-- Actual eventual equality at each nonnegative source point, with both
height and spatial thresholds chosen by the Archimedean property. -/
theorem densityTruncation_point_tendsto {N : ℕ} {rho : Profile N} {x : Space N}
    (hnn : 0 ≤ rho x) :
    Tendsto (fun j => densityTruncation rho j x) atTop (𝓝 (rho x)) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ (rho x))
  have heq : (fun j => densityTruncation rho j x) =ᶠ[atTop] (fun _ => rho x) := by
    apply eventually_atTop.mpr
    refine ⟨k, ?_⟩
    intro j hj
    have hcast : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hxN : ‖x‖ ≤ (j : ℝ) + 1 := by
      have hmax := le_max_left ‖x‖ (rho x)
      linarith
    have hrhoN : rho x ≤ (j : ℝ) + 1 := by
      have hmax := le_max_right ‖x‖ (rho x)
      linarith
    have hxBall : x ∈ Metric.closedBall (0 : Space N) ((j : ℝ) + 1) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxN
    simp only [densityTruncation, indicator_of_mem hxBall, max_eq_right hnn, min_eq_left hrhoN]
  exact tendsto_const_nhds.congr' heq.symm

/-- Original finite positive power supplies the true common integrable
majorant; there is no Banach-exponent restriction. -/
theorem densityTruncation_power_tendsto {N : ℕ} {rho : Profile N} {r : ℝ}
    (hr : 0 < r) (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    Tendsto (fun j => localLq r (densityTruncation rho j)) atTop (𝓝 (localLq r rho)) := by
  have hI := finite_power_integrable hr hm
  have hjI (j : ℕ) : Integrable (absPow r (densityTruncation rho j)) (lebesgue N) :=
    finite_power_integrable hr (bounded_compact_memLp (densityTruncation_measurable hm.aestronglyMeasurable j)
      (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j) (ENNReal.ofReal r))
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N,
      ‖absPow r (densityTruncation rho j) x‖ ≤ absPow r rho x := by
    filter_upwards [hnn] with x hx
    change |(|densityTruncation rho j x| ^ r)| ≤ |rho x| ^ r
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (densityTruncation_bounds rho j x).1, abs_of_nonneg hx]
    exact Real.rpow_le_rpow (densityTruncation_bounds rho j x).1 (densityTruncation_le hx j) hr.le
  have hpoint : ∀ᵐ x ∂lebesgue N, Tendsto
      (fun j => absPow r (densityTruncation rho j) x) atTop (𝓝 (absPow r rho x)) := by
    filter_upwards [hnn] with x hx
    exact (densityTruncation_point_tendsto hx).abs.rpow_const (Or.inr hr.le)
  exact tendsto_integral_of_dominated_convergence (absPow r rho)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

end TfcTf000.CriticalProfile
end
end

section
noncomputable section

open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF57

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem costMoment_absPow {N : ℕ} (w : Profile N) {p : ℝ} (hp : 0 < p)
    (r : ℝ) : localLq (r / p) (absPow p w) = localLq r w := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change |(|w x| ^ p)| ^ (r / p) = |w x| ^ r
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  field_simp [hp.ne']

private theorem costMoment_root {N : ℕ} {rho : Profile N} {p : ℝ} (hp : 0 < p)
    (hρ : NonnegativeAE rho) (r : ℝ) :
    localLq r (densityRoot p rho) = localLq (r / p) rho :=
  (costMoment_absPow (densityRoot p rho) hp r).symm.trans
    (localLq_congr_ae (densityRoot_density_ae hp hρ) _)

private theorem truncation_energy {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) :
    Tendsto (fun j => rieszDensityEnergy P.N P.alpha (densityTruncation (absPow P.p u) j))
      atTop (𝓝 (interaction P u)) := by
  let ρ := absPow P.p u
  let tr := densityTruncation ρ
  let K := rieszKernel P.N P.alpha
  let μ := (lebesgue P.N).prod (lebesgue P.N)
  have hn (x : Space P.N) : 0 ≤ ρ x := Real.rpow_nonneg (abs_nonneg _) _
  have hρ : AEStronglyMeasurable ρ (lebesgue P.N) :=
    (memLp_absPow (rho := u) (r := 2) hP.p_pos (by
      simpa only [ENNReal.ofReal_ofNat] using hu.1)).aestronglyMeasurable
  have hI : Integrable (AlphaZero.pairIntegrand K ρ ρ) μ :=
    (hu.coulomb_integrable hP).congr (Eventually.of_forall fun z =>
      (mul_assoc (ρ z.1) (K (z.1 - z.2)) (ρ z.2)).symm)
  have hjI (j : ℕ) : Integrable (AlphaZero.pairIntegrand K (tr j) (tr j)) μ :=
    riesz_pair_integrable_of_memLp_one_two hP.1 hP.2.1 hP.2.2.1
      (Eventually.of_forall fun x => (densityTruncation_bounds ρ j x).1)
      (bounded_compact_memLp (densityTruncation_measurable hρ j)
        (densityTruncation_bounds ρ j) (densityTruncation_zero_exterior ρ j) 1)
      (bounded_compact_memLp (densityTruncation_measurable hρ j)
        (densityTruncation_bounds ρ j) (densityTruncation_zero_exterior ρ j) 2)
  have hbound (j : ℕ) : ∀ᵐ z ∂μ,
      ‖AlphaZero.pairIntegrand K (tr j) (tr j) z‖ ≤ AlphaZero.pairIntegrand K ρ ρ z := by
    apply Eventually.of_forall
    intro z
    have hk : 0 ≤ K (z.1 - z.2) := rieszKernel_nonneg hP.2.1 hP.2.2.1 _
    have htr1 : 0 ≤ tr j z.1 := (densityTruncation_bounds ρ j z.1).1
    have htr2 : 0 ≤ tr j z.2 := (densityTruncation_bounds ρ j z.2).1
    have hpair : 0 ≤ AlphaZero.pairIntegrand K (tr j) (tr j) z :=
      mul_nonneg (mul_nonneg htr1 hk) htr2
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    change tr j z.1 * K (z.1 - z.2) * tr j z.2 ≤ ρ z.1 * K (z.1 - z.2) * ρ z.2
    exact mul_le_mul (mul_le_mul_of_nonneg_right (densityTruncation_le (hn z.1) j) hk)
      (densityTruncation_le (hn z.2) j) htr2 (mul_nonneg (hn z.1) hk)
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun j => AlphaZero.pairIntegrand K (tr j) (tr j) z)
      atTop (𝓝 (AlphaZero.pairIntegrand K ρ ρ z)) := by
    apply Eventually.of_forall
    intro z
    exact ((densityTruncation_point_tendsto (hn z.1)).mul_const (K (z.1 - z.2))).mul
      (densityTruncation_point_tendsto (hn z.2))
  rw [AlphaZero.interaction_eq_pairEnergy hP hu]
  exact tendsto_integral_of_dominated_convergence (AlphaZero.pairIntegrand K ρ ρ)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

theorem approximate {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {u : Profile P.N} (hu : AdmissibleFunction P u) {b : ℝ} (hb : b < interaction P u)
    (hc : localEnergy P u < 1) :
    ∃ v, AdmissibleFunction P v ∧ NonnegativeAE v ∧ CenteredRadial v ∧
      localEnergy P v ≤ 1 ∧ b < interaction P v := by
  classical
  have hp0 : 0 < P.p := two_pos.trans hp
  have hq0 : 0 < P.q := hP.q_pos
  have h2p : 0 < 2 / P.p := div_pos two_pos hp0
  have hqp : 0 < P.q / P.p := div_pos hq0 hp0
  let ρ := absPow P.p u
  let cost (f : Profile P.N) : ℝ := localLq (2 / P.p) f / 2 + localLq (P.q / P.p) f / P.q
  have hmass (w : Profile P.N) : localLq 2 w = massL2 w := by
    simp only [localLq, absPow, Real.rpow_two, massL2]
  have hρn : NonnegativeAE ρ := Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hρ2 : MemLp ρ (ENNReal.ofReal (2 / P.p)) (lebesgue P.N) :=
    memLp_absPow hp0 (by simpa only [ENNReal.ofReal_ofNat] using hu.1)
  have hρq : MemLp ρ (ENNReal.ofReal (P.q / P.p)) (lebesgue P.N) := memLp_absPow hp0 hu.2
  have hcost : cost ρ = localEnergy P u := by
    change localLq (2 / P.p) (absPow P.p u) / 2 +
      localLq (P.q / P.p) (absPow P.p u) / P.q = _
    rw [costMoment_absPow u hp0 2, costMoment_absPow u hp0 P.q, hmass] <;> rfl
  have htrcost : Tendsto (fun j => cost (densityTruncation ρ j)) atTop (𝓝 (cost ρ)) :=
    ((densityTruncation_power_tendsto h2p hρn hρ2).div_const 2).add
      ((densityTruncation_power_tendsto hqp hρn hρq).div_const P.q)
  obtain ⟨i, hic, hib⟩ : ∃ i, cost (densityTruncation ρ i) < 1 ∧
      b < rieszDensityEnergy P.N P.alpha (densityTruncation ρ i) :=
    ((htrcost.eventually (gt_mem_nhds (show cost ρ < 1 by rwa [hcost]))).and
      ((truncation_energy hP hu).eventually (lt_mem_nhds hb))).exists
  let f := densityTruncation ρ i
  have hi : 0 ≤ (i : ℝ) + 1 := by positivity
  obtain ⟨g, hLip, hB, hR, hPower, _, hD⟩ :=
    exists_bounded_compact_tests_moments_energy hP.1 hP.2.1 hP.2.2.1 hi hi
      (densityTruncation_measurable hρ2.aestronglyMeasurable i)
      (densityTruncation_bounds ρ i) (densityTruncation_zero_exterior ρ i)
  have hgcost : Tendsto (fun j => cost (g j)) atTop (𝓝 (cost f)) :=
    ((hPower _ h2p).div_const 2).add ((hPower _ hqp).div_const P.q)
  obtain ⟨j, hjc, hjb⟩ : ∃ j, cost (g j) < 1 ∧ b < rieszDensityEnergy P.N P.alpha (g j) :=
    ((hgcost.eventually (gt_mem_nhds hic)).and (hD.eventually (lt_mem_nhds hib))).exists
  obtain ⟨L, hL⟩ := hLip j
  let r := OriginalRearrangement.schwarzRearrangement (g j)
  have hgMem (e : ℝ≥0∞) : MemLp (g j) e (lebesgue P.N) :=
    compact_test_memLp hL.continuous (hR j) e
  have hr := schwarzRearrangement_spec_of_nonnegative_memLp_two hP.1 (hgMem 2)
    (Eventually.of_forall fun x => (hB j x).1)
  have hrn : NonnegativeAE r := Eventually.of_forall hr.target_nonnegative
  have hr2 := hr.memLp h2p (hgMem (ENNReal.ofReal (2 / P.p)))
  have hrq := hr.memLp hqp (hgMem (ENNReal.ofReal (P.q / P.p)))
  have hcostr : cost r = cost (g j) := by
    unfold cost
    rw [hr.localLq_eq h2p (hgMem _), hr.localLq_eq hqp (hgMem _)]
  have hcomparison : rieszDensityEnergy P.N P.alpha (g j) ≤ rieszDensityEnergy P.N P.alpha r :=
    (compact_test_schwarz_riesz_data hP.1 hP.2.1 hP.2.2.1
      (show 0 ≤ (i : ℝ) + 1 + 2 by positivity) hL (hB j) (hR j)).2
  let v := densityRoot P.p r
  have hrootExp (s : ℝ) : (s / P.p) / (1 / P.p) = s := by
    field_simp [hp0.ne'] <;> ring
  have hv : AdmissibleFunction P v := by
    refine ⟨?_, ?_⟩
    · simpa only [v, densityRoot, hrootExp, ENNReal.ofReal_ofNat] using
        memLp_absPow (one_div_pos.mpr hp0) hr2
    · simpa only [v, densityRoot, hrootExp] using memLp_absPow (one_div_pos.mpr hp0) hrq
  refine ⟨v, hv, Eventually.of_forall (densityRoot_nonnegative _ _), ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hUn, hrepr⟩ := hr.target_radial
    refine ⟨fun t => (U t) ^ (1 / P.p), ?_, ?_, ?_⟩
    · intro s hs t ht hst
      exact Real.rpow_le_rpow (hUn t ht) (hU hs ht hst) (one_div_pos.mpr hp0).le
    · intro t ht
      exact Real.rpow_nonneg (hUn t ht) _
    · haveI : Nonempty (Fin P.N) := ⟨⟨0, hP.1⟩⟩
      have hne : ∀ᵐ x ∂lebesgue P.N, x ≠ (0 : Space P.N) := by
        simpa only [lebesgue] using (volume : Measure (Space P.N)).ae_ne (0 : Space P.N)
      filter_upwards [hne] with x hx
      simp only [v, densityRoot, absPow, OriginalRearrangement.radialRepresentative, r,
        ite_eq_right hx, hrepr x hx, abs_of_nonneg (hUn ‖x‖ (norm_pos_iff.mpr hx))]
  · have hvCost : localEnergy P v = cost r := by
      unfold localEnergy
      rw [← hmass]
      change localLq 2 v / 2 + localLq P.q v / P.q = _
      rw [costMoment_root hp0 hrn 2, costMoment_root hp0 hrn P.q]
    rw [hvCost, hcostr]
    exact hjc.le
  · have hd : interaction P v = rieszDensityEnergy P.N P.alpha r := by
      rw [AlphaZero.interaction_eq_pairEnergy hP hv]
      exact integral_congr_ae (pairIntegrand_congr_ae (densityRoot_density_ae hp0 hrn) _)
    rw [hd]
    exact hjb.trans_le hcomparison

end TF57
end
end

section
/-! Compactness of the interaction under the radial two-power envelope.
The two endpoint powers themselves need not give finite endpoint integrals.
Apply the near/far Young estimate with a strictly smaller upper exponent. -/
noncomputable section
open MeasureTheory Filter Set TfcTf000
open scoped Topology ENNReal
namespace TF57

private def env (P : Parameters) (C : ℝ) (x : Space P.N) : ℝ :=
  C * min (‖x‖ ^ (-(P.N:ℝ) / P.q)) (‖x‖ ^ (-(P.N:ℝ) / 2))

private lemma env_nonneg (P : Parameters) {C : ℝ} (hC : 0 ≤ C) (x : Space P.N) :
    0 ≤ env P C x := by
  unfold env
  positivity

private lemma power_integrable {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : -(N : ℝ) < a) (hb : b < -(N : ℝ)) :
    Integrable (fun x : Space N => if ‖x‖ < 1 then ‖x‖ ^ a else ‖x‖ ^ b) (lebesgue N) := by
  let : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let g := fun y : ℝ => if y < 1 then y ^ a else y ^ b
  have h₁ : IntegrableOn (fun y : ℝ => y ^ (N-1) * g y) (Ioo 0 1) volume := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (N:ℝ)-1+a)
      (show (0:ℝ) < 1 by norm_num)).mpr (by linarith)
    apply h.congr_fun _ measurableSet_Ioo
    intro y hy
    dsimp only [g]
    rw [ite_eq_left hy.2, ← Real.rpow_natCast y (N-1), Nat.cast_sub hN, Nat.cast_one,
        Real.rpow_add hy.1]
  have h₂ : IntegrableOn (fun y : ℝ => y ^ (N-1) * g y) (Ici 1) volume := by
    have h : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1+b)) (Ici 1) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
    apply h.congr_fun _ measurableSet_Ici
    intro y hy
    have hy' : 1 ≤ y := hy
    dsimp only [g]
    rw [ite_eq_right (not_lt.mpr hy'), ← Real.rpow_natCast y (N-1), Nat.cast_sub hN, Nat.cast_one,
        Real.rpow_add (zero_lt_one.trans_le hy')]
  have h₃ : IntegrableOn (fun y : ℝ => y ^ (N-1) * g y) (Ioi 0) volume := by
    apply (h₁.union h₂).mono_set
    intro x hx
    exact (lt_or_ge x 1).imp (fun h => ⟨hx,h⟩) id
  change Integrable (fun x : Space N => g ‖x‖) (lebesgue N)
  exact (integrable_fun_norm_addHaar (lebesgue N)).2 (by simpa [Space, smul_eq_mul] using h₃)

private lemma env_mem {P : Parameters} (hP : P.IsAdmissible) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 1 < r) (hlo : 2 < P.p * r) (hhi : P.p * r < P.q) :
    MemLp (absPow P.p (env P C)) (ENNReal.ofReal r) (lebesgue P.N) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hm : Measurable (absPow P.p (env P C)) := by
    unfold absPow env
    fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top).1
  simp only [ENNReal.toReal_ofReal hr0.le]
  have hn := hP.N_pos_real
  have hq := hP.q_pos
  have ha : -(P.N : ℝ) < (-(P.N:ℝ)/P.q) * (P.p*r) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hq]
    nlinarith
  have hb : (-(P.N:ℝ)/2) * (P.p*r) < -(P.N:ℝ) := by nlinarith
  apply ((power_integrable hP.1 ha hb).const_mul (C ^ (P.p*r))).mono'
  · exact (hm.norm.pow measurable_const).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), abs_of_nonneg (env_nonneg P hC x)]
  unfold env
  rw [Real.mul_rpow hC (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · rw [Real.rpow_mul (norm_nonneg x)]
    exact Real.rpow_le_rpow (by positivity) (min_le_left _ _) (by positivity)
  · rw [Real.rpow_mul (norm_nonneg x)]
    exact Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by positivity)

private lemma env_integrable {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun z : Space P.N × Space P.N =>
      absPow P.p (env P C) z.1 *
      (rieszKernel P.N P.alpha (z.1-z.2) * absPow P.p (env P C) z.2))
      ((lebesgue P.N).prod (lebesgue P.N)) := by
  obtain ⟨q',h₁,h₂⟩ := exists_between hP.2.2.2.2
  let R : Parameters := {P with q := q'}
  have hR : R.IsAdmissible := ⟨hP.1,hP.2.1,hP.2.2.1,hP.2.2.2.1,h₁⟩
  have hlow {r : ℝ} (hr : 1 < r) : 2 < P.p*r := hp.trans (lt_mul_of_one_lt_right hP.p_pos hr)
  obtain ⟨rn,rf,tn,tf,⟨hn,hn',ht,he,_,hu,hk⟩,⟨hf,hf',hs,hd,_,hv,hl⟩⟩ := hR.exists_split_exponents
  have hnear := YoungEnergy.self_energy_integrable hn hn' (zero_lt_one.trans ht) he
    (env_mem hP hC hn (hlow hn) (lt_of_le_of_lt hu h₂))
    (rieszNearKernel_memLp hP.1 hP.alpha_pos hP.alpha_lt_N (zero_lt_one.trans ht) hk)
  have hfar := YoungEnergy.self_energy_integrable hf hf' (zero_lt_one.trans hs) hd
    (env_mem hP hC hf (hlow hf) (lt_of_le_of_lt hv h₂))
    (rieszFarKernel_memLp hP.1 hP.alpha_pos hP.alpha_lt_N (zero_lt_one.trans hs) hl)
  apply (hnear.add hfar).congr
  filter_upwards [] with z
  simp only [Pi.add_apply, rieszKernel_eq_near_add_far, add_mul, mul_add, mul_assoc]

theorem interaction_tendsto {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {f : ℕ → Profile P.N} {u : Profile P.N}
    (hf : ∀ i, AdmissibleFunction P (f i)) (hu : AdmissibleFunction P u)
    (hlim : ∀ᵐ x ∂lebesgue P.N, Tendsto (fun i => f i x) atTop (𝓝 (u x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ᵐ x ∂lebesgue P.N, |f i x| ≤ C * min (‖x‖ ^ (-(P.N:ℝ) / P.q)) (‖x‖ ^ (-(P.N:ℝ) / 2))) :
    Tendsto (fun i => interaction P (f i)) atTop (𝓝 (interaction P u)) := by
  let μ := lebesgue P.N
  let : SFinite μ := by unfold μ lebesgue; infer_instance
  let J := fun (w : Profile P.N) (z : Space P.N × Space P.N) =>
    absPow P.p w z.1 * (rieszKernel P.N P.alpha (z.1-z.2) * absPow P.p w z.2)
  have h1 := Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)
  have h2 := Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)
  simp_rw [fun i => (hf i).interaction_eq_coulomb hP, hu.interaction_eq_coulomb hP]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖J (env P C) z‖)
    (fun i => ((hf i).coulomb_integrable hP).aestronglyMeasurable) (env_integrable hP hp hC).norm
  · intro i
    have hpow : ∀ᵐ x ∂μ, ‖absPow P.p (f i) x‖ ≤ ‖absPow P.p (env P C) x‖ := by
      filter_upwards [hb i] with x hx
      simp only [absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (env_nonneg P hC x), abs_of_nonneg (Real.rpow_nonneg (env_nonneg P hC x) P.p)]
      exact Real.rpow_le_rpow (abs_nonneg _) hx hP.p_pos.le
    filter_upwards [h1.ae hpow, h2.ae hpow] with z hx hy
    simp only [J, norm_mul]
    exact mul_le_mul hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      (by positivity) (norm_nonneg _)
  · have hpow : ∀ᵐ x ∂μ, Tendsto (fun i => absPow P.p (f i) x) atTop (𝓝 (absPow P.p u x)) := by
      filter_upwards [hlim] with x hx
      exact hx.abs.rpow_const (Or.inr hP.p_pos.le)
    filter_upwards [h1.ae hpow, h2.ae hpow] with z hx hy
    exact hx.mul (hy.const_mul (rieszKernel P.N P.alpha (z.1-z.2)))

end TF57
end
end

section
-- Radial extraction adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0.

/-!
# Compactness in the unit sublevel of the local energy

The argument uses the radial extraction of TF029 (CriticalProfileRadialExtraction)
with general powers 2 and q. Applying Fatou to the sum retains the single budget
for the two moments, even when neither moment has a prescribed value.
-/

noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal

namespace TF57

private def cost (q z : ℝ) := |z| ^ 2 / 2 + |z| ^ q / q

private lemma cost_nonneg {q : ℝ} (hq : 0 < q) (z : ℝ) : 0 ≤ cost q z := by
  exact add_nonneg (div_nonneg (sq_nonneg _) two_pos.le)
    (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq.le)

private lemma integral_cost {P : Parameters} (hP : P.IsAdmissible) {u : Profile P.N}
    (hu : AdmissibleFunction P u) :
    (∫ x, cost P.q (u x) ∂lebesgue P.N) = localEnergy P u := by
  change (∫ x, |u x| ^ 2 / 2 + absPow P.q u x / P.q ∂lebesgue P.N) = _
  rw [integral_add (hu.massL2_integrable.div_const 2)
    ((hu.localLq_integrable hP.q_pos).div_const P.q), integral_div, integral_div]
  rfl

private lemma memLp_of_cost {N : ℕ} {r q : ℝ} {u : Profile N} (hr : 0 < r)
    (hu : AEStronglyMeasurable u (lebesgue N))
    (hi : Integrable (fun x => cost q (u x)) (lebesgue N))
    (hle : ∀ z : ℝ, |z| ^ r / r ≤ cost q z) :
    MemLp u (ENNReal.ofReal r) (lebesgue N) := by
  apply (integrable_norm_rpow_iff hu (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hr.le]
  refine (hi.mul_const r).mono' (hu.norm.aemeasurable.pow_const r).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  exact (div_le_iff₀ hr).mp (hle _)

private lemma cost_fatou {P : Parameters} (hP : P.IsAdmissible)
    {f : ℕ → Profile P.N} {u : Profile P.N}
    (hf : ∀ i, AdmissibleFunction P (f i)) (hc : ∀ i, localEnergy P (f i) ≤ 1)
    (hlim : ∀ᵐ x ∂lebesgue P.N, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    AdmissibleFunction P u ∧ localEnergy P u ≤ 1 := by
  let B (i : ℕ) (x : Space P.N) := ENNReal.ofReal (cost P.q (f i x))
  have hi (i : ℕ) : Integrable (fun x => cost P.q (f i x)) (lebesgue P.N) :=
    (hf i).localEnergy_integrable hP
  have hB (i : ℕ) : AEMeasurable (B i) (lebesgue P.N) :=
    (hi i).aemeasurable.ennreal_ofReal
  have hunit (i : ℕ) : (∫⁻ x, B i x ∂lebesgue P.N) ≤ 1 := by
    calc
      _ = ENNReal.ofReal (∫ x, cost P.q (f i x) ∂lebesgue P.N) :=
        (ofReal_integral_eq_lintegral_ofReal (hi i)
          (Eventually.of_forall fun x => cost_nonneg hP.q_pos _)).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal ((integral_cost hP (hf i)).trans_le (hc i))
      _ = 1 := ENNReal.ofReal_one
  have hcont : Continuous (cost P.q) :=
    ((continuous_abs.pow 2).div_const 2).add
      ((continuous_abs.rpow_const (fun _ => Or.inr hP.q_pos.le)).div_const P.q)
  have hpoint : ∀ᵐ x ∂lebesgue P.N,
      Tendsto (fun i => cost P.q (f i x)) atTop (𝓝 (cost P.q (u x))) := by
    filter_upwards [hlim] with x hx using (hcont.tendsto _).comp hx
  have hbound : (∫⁻ x, ENNReal.ofReal (cost P.q (u x)) ∂lebesgue P.N) ≤ 1 := by
    calc
      _ = ∫⁻ x, liminf (fun i => B i x) atTop ∂lebesgue P.N := by
        apply lintegral_congr_ae
        filter_upwards [hpoint] with x hx using (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ x, B i x ∂lebesgue P.N) atTop :=
        lintegral_liminf_le' hB
      _ ≤ 1 := liminf_le_of_frequently_le' (.of_forall hunit)
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hf i).1.aestronglyMeasurable) hlim
  have hcost : Integrable (fun x => cost P.q (u x)) (lebesgue P.N) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hi i).aestronglyMeasurable) hpoint,
     (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
        cost_nonneg hP.q_pos (u x))).mpr (hbound.trans_lt (by norm_num))⟩
  have hu : AdmissibleFunction P u := by
    constructor
    · have h2 := memLp_of_cost (r := 2) two_pos hmeas hcost (by
        intro z
        rw [Real.rpow_two]
        exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hP.q_pos.le))
      simpa only [ENNReal.ofReal_ofNat] using h2
    · exact memLp_of_cost hP.q_pos hmeas hcost fun z =>
        le_add_of_nonneg_left (div_nonneg (sq_nonneg _) two_pos.le)
  refine ⟨hu, ?_⟩
  rw [← integral_cost hP hu, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => cost_nonneg hP.q_pos (u x)) hcost.aestronglyMeasurable]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hbound

private def coeff (N : ℕ) (r : ℝ) := (r / AlphaZero.unitVolume N) ^ r⁻¹

private lemma radial_bound {N : ℕ} {r R : ℝ} {f : Profile N} {U : ℝ → ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp f (ENNReal.ofReal r) (lebesgue N)) (hm : localLq r f ≤ r)
    (ha : AntitoneOn U (Ioi 0)) (hn : ∀ t : ℝ, 0 < t → 0 ≤ U t)
    (he : f =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ≤ coeff N r * R ^ (-(N : ℝ) / r) := by
  have hv := ball_real_pos (N := N) hR
  have hpow := (le_div_iff₀ hv).mpr
    ((radial_power_integral_bound hN hr hR hmem ha hn he).trans hm)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hn R hR) r) hpow
    (inv_nonneg.mpr hr.le)
  rw [Real.rpow_rpow_inv (hn R hR) hr.ne', ball_real_eq hR] at hroot
  apply hroot.trans_eq
  rw [div_mul_eq_div_div_swap, Real.div_rpow
    (div_nonneg hr.le (AlphaZero.unitVolume_pos N).le) (pow_nonneg hR.le _),
    ← Real.rpow_natCast, ← Real.rpow_mul hR.le, neg_div, Real.rpow_neg hR.le,
    div_eq_mul_inv, div_eq_mul_inv (N : ℝ)]
  rfl

theorem radial_subsequence {P : Parameters} (hP : P.IsAdmissible)
    {f : ℕ → Profile P.N} (hf : ∀ i, AdmissibleFunction P (f i))
    (hn : ∀ i, NonnegativeAE (f i)) (hr : ∀ i, CenteredRadial (f i))
    (hc : ∀ i, localEnergy P (f i) ≤ 1) :
    ∃ (s : ℕ → ℕ) (u : Profile P.N) (C : ℝ),
      StrictMono s ∧ AdmissibleFunction P u ∧ NonnegativeAE u ∧ localEnergy P u ≤ 1 ∧
      (∀ᵐ x ∂lebesgue P.N, Tendsto (fun i => f (s i) x) atTop (𝓝 (u x))) ∧
      0 ≤ C ∧ ∀ i, ∀ᵐ x ∂lebesgue P.N,
        |f (s i) x| ≤ C * min (‖x‖ ^ (-(P.N : ℝ) / P.q)) (‖x‖ ^ (-(P.N : ℝ) / 2)) := by
  classical
  let : Nonempty (Fin P.N) := ⟨⟨0, hP.N_pos⟩⟩
  choose U ha hnn he using hr
  let C := max (coeff P.N P.q) (coeff P.N 2)
  have hC : 0 ≤ C := le_max_of_le_left (Real.rpow_nonneg
    (div_nonneg hP.q_pos.le (AlphaZero.unitVolume_pos P.N).le) _)
  have hbound (R : ℝ) (hR : 0 < R) (i : ℕ) :
      U i R ≤ C * min (R ^ (-(P.N : ℝ) / P.q)) (R ^ (-(P.N : ℝ) / 2)) := by
    have h := hc i
    unfold localEnergy at h
    have hq : localLq P.q (f i) ≤ P.q := by
      apply (div_le_one hP.q_pos).mp
      exact (le_add_of_nonneg_left (div_nonneg (massL2_nonneg _) two_pos.le)).trans h
    have h2 : localLq 2 (f i) ≤ 2 := by
      have h2' : massL2 (f i) / 2 ≤ 1 :=
        (le_add_of_nonneg_right (div_nonneg (localLq_nonneg _ _) hP.q_pos.le)).trans h
      simpa only [localLq, absPow, Real.rpow_two, massL2] using (div_le_one two_pos).mp h2'
    rw [mul_min_of_nonneg _ _ hC]
    refine le_min ?_ ?_
    · exact (radial_bound hP.1 hP.q_pos hR (hf i).2 hq (ha i) (hnn i) (he i)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _))
    · have hm : MemLp (f i) (ENNReal.ofReal (2 : ℝ)) (lebesgue P.N) := by
        simpa only [ENNReal.ofReal_ofNat] using (hf i).1
      exact (radial_bound hP.1 two_pos hR hm h2 (ha i) (hnn i) (he i)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le _))
  obtain ⟨s, hs, F, _, hF, hcount, hlim⟩ :=
    positive_radius_helly_subsequence ha hnn (fun R hR => ⟨_, hbound R hR⟩)
  let u : Profile P.N := OriginalRearrangement.radialRepresentative (N := P.N) F
  have hne : ∀ᵐ x ∂lebesgue P.N, x ≠ (0 : Space P.N) := by
    simpa only [lebesgue] using (volume : Measure (Space P.N)).ae_ne (0 : Space P.N)
  have heq : ∀ᵐ x ∂lebesgue P.N, ∀ i, f i x =
      OriginalRearrangement.radialRepresentative (N := P.N) (U i) x := ae_all_iff.2 he
  have hpoint : ∀ᵐ x ∂lebesgue P.N,
      Tendsto (fun i => f (s i) x) atTop (𝓝 (u x)) := by
    filter_upwards [hne, heq, ae_norm_not_mem_countable hP.1 hcount] with x hx hex hgood
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hct : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
      by_contra hnt
      exact hgood ⟨hxpos, hnt⟩
    have hvalue (i : ℕ) : U (s i) ‖x‖ = f (s i) x := by
      simpa only [OriginalRearrangement.radialRepresentative, ite_eq_right hx] using (hex (s i)).symm
    simp only [u, OriginalRearrangement.radialRepresentative, ite_eq_right hx]
    exact (hlim _ hxpos hct).congr hvalue
  obtain ⟨hu, hcost⟩ := cost_fatou hP (fun i => hf (s i)) (fun i => hc (s i)) hpoint
  refine ⟨s, u, C, hs, hu, Eventually.of_forall
    (OriginalRearrangement.radialRepresentative_nonnegative hF), hcost, hpoint, hC, ?_⟩
  intro i
  filter_upwards [hne, he (s i), hn (s i)] with x hx hex hnx
  rw [abs_of_nonneg hnx, hex, OriginalRearrangement.radialRepresentative, ite_eq_right hx]
  exact hbound _ (norm_pos_iff.mpr hx) _

end TF57
end
end

section
noncomputable section
open MeasureTheory Filter TfcTf000
open scoped Topology

namespace TF57

/-- The interaction is sequentially compact on the nonnegative centered decreasing
profiles with local energy at most one. -/
theorem compact {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {f : ℕ → Profile P.N} (hf : ∀ i, AdmissibleFunction P (f i))
    (hn : ∀ i, NonnegativeAE (f i)) (hr : ∀ i, CriticalProfile.CenteredRadial (f i))
    (hc : ∀ i, localEnergy P (f i) ≤ 1) :
    ∃ (s : ℕ → ℕ) (u : Profile P.N), StrictMono s ∧ AdmissibleFunction P u ∧
      NonnegativeAE u ∧ localEnergy P u ≤ 1 ∧
      Tendsto (fun j => interaction P (f (s j))) atTop (𝓝 (interaction P u)) := by
  obtain ⟨s, u, C, hs, hu, hn', hc', hlim, hC, hb⟩ := radial_subsequence hP hf hn hr hc
  exact ⟨s, u, hs, hu, hn', hc', interaction_tendsto (f := fun i => f (s i)) hP hp
    (fun i => hf (s i)) hu hlim hC hb⟩

end TF57
end
end

section
noncomputable section
open Filter TfcTf000
open scoped Topology

namespace TF57

/-- Compactness bounds the interaction on the radial class and gives a
profile attaining its supremum, with the same local energy budget. -/
theorem attain {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    (hex : ∃ v, AdmissibleFunction P v ∧ NonnegativeAE v ∧
      CriticalProfile.CenteredRadial v ∧ localEnergy P v ≤ 1 ∧ 0 < interaction P v) :
    ∃ u, AdmissibleFunction P u ∧ NonnegativeAE u ∧ localEnergy P u ≤ 1 ∧
      0 < interaction P u ∧ ∀ v, AdmissibleFunction P v → NonnegativeAE v →
        CriticalProfile.CenteredRadial v → localEnergy P v ≤ 1 →
          interaction P v ≤ interaction P u := by
  classical
  let S : Set ℝ := {t | ∃ v, AdmissibleFunction P v ∧ NonnegativeAE v ∧
    CriticalProfile.CenteredRadial v ∧ localEnergy P v ≤ 1 ∧ interaction P v = t}
  have subseq (a : ℕ → ℝ) (ha : ∀ i, a i ∈ S) :
      ∃ (s : ℕ → ℕ) (u : Profile P.N), StrictMono s ∧ AdmissibleFunction P u ∧
        NonnegativeAE u ∧ localEnergy P u ≤ 1 ∧
        Tendsto (a ∘ s) atTop (𝓝 (interaction P u)) := by
    change ∀ i, ∃ v, AdmissibleFunction P v ∧ NonnegativeAE v ∧
      CriticalProfile.CenteredRadial v ∧ localEnergy P v ≤ 1 ∧ interaction P v = a i at ha
    choose f hf hn hr hc heq using ha
    obtain ⟨s, u, hs, hu, hn', hc', hlim⟩ := compact hP hp hf hn hr hc
    exact ⟨s, u, hs, hu, hn', hc', hlim.congr (fun j => heq (s j))⟩
  have hb : BddAbove S := by
    by_contra h
    choose a ha hgt using (fun i : ℕ => not_bddAbove_iff.mp h (i : ℝ))
    obtain ⟨s, u, hs, _, _, _, hlim⟩ := subseq a ha
    have ht : Tendsto a atTop atTop :=
      tendsto_atTop_mono (fun i => (hgt i).le) tendsto_natCast_atTop_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hlim (ht.comp hs.tendsto_atTop)
  obtain ⟨v, hv, hn, hr, hc, hpos⟩ := hex
  have hvS : interaction P v ∈ S := ⟨v, hv, hn, hr, hc, rfl⟩
  obtain ⟨a, _, ha, haS⟩ := exists_seq_tendsto_sSup ⟨_, hvS⟩ hb
  obtain ⟨s, u, hs, hu, hn', hc', hlim⟩ := subseq a haS
  have heq : interaction P u = sSup S := tendsto_nhds_unique hlim (ha.comp hs.tendsto_atTop)
  refine ⟨u, hu, hn', hc', ?_, ?_⟩
  · rw [heq]
    exact hpos.trans_le (le_csSup hb hvS)
  · intro w hw hwn hwr hwc
    rw [heq]
    exact le_csSup hb ⟨w, hw, hwn, hwr, hwc, rfl⟩

end TF57
end
end

section
/-!
The Euler equation on the full Pohozaev constraint.

Following the set variations in Route256, multiply the profile by a positive
constant on an arbitrary measurable set. For general real exponents the
moments then vary by real powers of that constant. The mixed interaction
is evaluated by the finite Coulomb identities of TF001. Spatial restoration
turns these variations into actual competitors, so their restored energy
has derivative zero. This determines the equation on the positive set,
and both sides vanish at zero.
-/

noncomputable section

namespace TF57
open TfcTf000 MeasureTheory Filter Set
open scoped Topology

private def vary {N : ℕ} (s : Set (Space N)) (u : Profile N) (t : ℝ) (x : Space N) : ℝ := by
  classical
  exact if x ∈ s then t * u x else u x

private theorem vary_admissible {P : Parameters} {u : Profile P.N}
    (hu : AdmissibleFunction P u) {s : Set (Space P.N)} (hs : MeasurableSet s)
    (t : ℝ) : AdmissibleFunction P (vary s u t) := by
  classical
  exact ⟨MemLp.piecewise hs.nullMeasurableSet ((hu.1.const_mul t).restrict s) (hu.1.restrict sᶜ),
    MemLp.piecewise hs.nullMeasurableSet ((hu.2.const_mul t).restrict s) (hu.2.restrict sᶜ)⟩

private theorem vary_nonzero {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    (s : Set (Space N)) {t : ℝ} (ht : 0 < t) : NonzeroAE (vary s u t) := by
  classical
  intro hz
  apply hu
  filter_upwards [hz] with x hx
  change vary s u t x = 0 at hx
  change u x = 0
  by_cases h : x ∈ s <;> simpa [vary, h, ht.ne'] using hx

private theorem vary_density {N : ℕ} (u : Profile N) (s : Set (Space N))
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    absPow r (vary s u t) = absPow r u + (t^r-1) • s.indicator (absPow r u) := by
  classical
  funext x
  by_cases hx : x ∈ s
  · simp only [vary, absPow, ite_eq_left hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      indicator_of_mem hx, abs_mul, abs_of_nonneg ht.le, Real.mul_rpow ht.le (abs_nonneg _)]
    ring
  · simp [vary, absPow, hx]

private theorem vary_moment {N : ℕ} {u : Profile N} {s : Set (Space N)}
    (hs : MeasurableSet s) {r : ℝ} (hr : Integrable (absPow r u) (lebesgue N))
    {t : ℝ} (ht : 0 < t) :
    localLq r (vary s u t) = localLq r u +
      (t^r-1) * (∫ x in s, absPow r u x ∂lebesgue N) := by
  unfold localLq
  rw [vary_density u s r ht]
  have hi : Integrable ((t^r-1) • s.indicator (absPow r u)) (lebesgue N) :=
    (hr.indicator hs).const_mul _
  rw [integral_add' hr hi]
  change _ + (∫ x, (t^r-1) * s.indicator (absPow r u) x ∂lebesgue N) = _
  rw [integral_const_mul, integral_indicator hs]

private theorem vary_local {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) {s : Set (Space P.N)}
    (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t) :
    localEnergy P (vary s u t) = localEnergy P u +
      (t^2-1) * (∫ x in s, |u x|^2 ∂lebesgue P.N) / 2 +
      (t^P.q-1) * (∫ x in s, absPow P.q u x ∂lebesgue P.N) / P.q := by
  have hi : Integrable (absPow 2 u) (lebesgue P.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue P.N)
    simpa only [Real.rpow_ofNat] using hu.massL2_integrable
  have h2 : massL2 (vary s u t) = massL2 u +
      (t^2-1) * (∫ x in s, |u x|^2 ∂lebesgue P.N) := by
    simpa only [massL2, localLq, absPow, Real.rpow_ofNat] using vary_moment hs hi ht
  unfold localEnergy
  rw [h2, vary_moment hs (hu.localLq_integrable hP.q_pos) ht]
  ring

private theorem pair_scale {P : Parameters} {f g : Profile P.N}
    (a b : ℝ) (h : Integrable (coulombPairIntegrand P f g)
      ((lebesgue P.N).prod (lebesgue P.N))) :
    Integrable (coulombPairIntegrand P (a • f) (b • g))
      ((lebesgue P.N).prod (lebesgue P.N)) := by
  apply (h.const_mul (a*b)).congr
  filter_upwards with z
  simp only [coulombPairIntegrand, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vary_interaction {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) {s : Set (Space P.N)}
    (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t) :
    interaction P (vary s u t) = interaction P u +
      2 * (t^P.p-1) * (∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N) +
      (t^P.p-1)^2 * coulombPair P (s.indicator (absPow P.p u)) (s.indicator (absPow P.p u)) := by
  have hff : Integrable (coulombPairIntegrand P (absPow P.p u) (absPow P.p u))
      ((lebesgue P.N).prod (lebesgue P.N)) := hu.coulomb_integrable hP
  obtain ⟨hfg, hgg⟩ := hu.shell_coulomb_integrable hP hs
  have hcross : coulombPair P (absPow P.p u) (s.indicator (absPow P.p u)) =
      ∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N := by
    rw [coulombPair_symm, coulombPair_density_eq_potential u _ (coulombPair_integrable_swap hfg)]
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [hx]
  have htfg := pair_scale 1 (t^P.p-1) hfg
  rw [one_smul] at htfg
  have htgg := pair_scale (t^P.p-1) (t^P.p-1) hgg
  rw [(vary_admissible hu hs t).interaction_eq_coulombPair hP,
    hu.interaction_eq_coulombPair hP, vary_density u s P.p ht,
    coulombPair_add_self hff htfg htgg, coulombPair_smul_right,
    coulombPair_smul_left, coulombPair_smul_right, hcross]
  ring

private theorem power_derivative (r : ℝ) :
    HasDerivAt (fun t : ℝ => t^r - 1) r 1 := by
  simpa only [Real.one_rpow, mul_one] using
    (Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero)).sub_const 1

private theorem stationarity {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : IsPohozaevCompetitor P u)
    (hmin : ∀ w, IsPohozaevCompetitor P w → energy P u ≤ energy P w)
    {s : Set (Space P.N)} (hs : MeasurableSet s) :
    (∫ x in s, |u x|^2 ∂lebesgue P.N) + (∫ x in s, absPow P.q u x ∂lebesgue P.N) =
      ∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N := by
  let A := ∫ x in s, |u x|^2 ∂lebesgue P.N
  let B := ∫ x in s, absPow P.q u x ∂lebesgue P.N
  let I := ∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N
  let J := coulombPair P (s.indicator (absPow P.p u)) (s.indicator (absPow P.p u))
  let C (t : ℝ) := localEnergy P u + (t^2-1)*A/2 + (t^P.q-1)*B/P.q
  let D (t : ℝ) := interaction P u + 2*(t^P.p-1)*I + (t^P.p-1)^2*J
  have hC : C 1 = localEnergy P u := by simp [C]
  have hD : D 1 = interaction P u := by simp [D]
  have hc : HasDerivAt C (A+B) 1 := by
    have da := ((((hasDerivAt_id (1:ℝ)).pow 2).sub_const 1).mul_const A).div_const 2
    have db := ((power_derivative P.q).mul_const B).div_const P.q
    refine (((hasDerivAt_const (1:ℝ) (localEnergy P u)).add da).add db).congr_deriv ?_
    have hq := hP.q_pos
    norm_num
    field_simp
  have hd : HasDerivAt D (2*P.p*I) 1 := by
    have dp := power_derivative P.p
    refine (((hasDerivAt_const (1:ℝ) (interaction P u)).add
      ((dp.const_mul 2).mul_const I)).add ((dp.pow 2).mul_const J)).congr_deriv ?_
    simp
  have hc0 : 0 < C 1 := hC.symm ▸ hu.localEnergy_pos hP
  have hd0 : 0 < D 1 := hD.symm ▸ hu.interaction_pos hP
  have hcstr : Restoration.scalarPohozaev (P.N : ℝ) P.alpha P.p (C 1) (D 1) = 0 := by
    rw [hC, hD, Restoration.scalarPohozaev]
    exact sub_eq_zero.mpr hu.cost_balance
  have hder := Restoration.restoredEnergy_variation_hasDerivAt_at_constraint
    hP.N_pos_real hP.alpha_pos hP.p_pos hc0 hd0 hcstr hc hd
  have hloc : IsLocalMin
      (fun t => Restoration.restoredEnergy (P.N : ℝ) P.alpha P.p (C t) (D t)) 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with t ht
    have hw := vary_admissible hu.1 hs t
    have hn := vary_nonzero hu.2.1 s ht
    have h := hmin _ (hw.restoration_competitor hP hn)
    rw [hw.restoration_energy hP hn, vary_local hP hu.1 hs ht, vary_interaction hP hu.1 hs ht] at h
    change Restoration.restoredEnergy (P.N : ℝ) P.alpha P.p (C 1) (D 1) ≤
      Restoration.restoredEnergy (P.N : ℝ) P.alpha P.p (C t) (D t)
    rw [hC, hD, hu.restoredEnergy_eq_energy hP]
    exact h
  have hzero := sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hder)
  exact hzero.trans (mul_div_cancel_left₀ I (mul_ne_zero two_ne_zero hP.p_pos.ne'))

/-- A nonnegative minimizer over all real Pohozaev competitors solves the
original equation, without any auxiliary support or boundedness assumptions. -/
theorem equation {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p)
    {u : Profile P.N} (hu : IsPohozaevCompetitor P u) (hn : NonnegativeAE u)
    (hmin : ∀ w, IsPohozaevCompetitor P w → energy P u ≤ energy P w) :
    SatisfiesEquation P u := by
  have h2 := hu.1.massL2_integrable
  have hq := hu.1.localLq_integrable hP.q_pos
  have hi := hu.outer_integrable hP
  have hae : (fun x => |u x|^2 + absPow P.q u x) =ᵐ[lebesgue P.N]
      (fun x => potential P u x * absPow P.p u x) := by
    apply (h2.add hq).ae_eq_of_forall_setIntegral_eq _ _ hi
    intro s hs _
    simp only [Pi.add_apply]
    rw [integral_add h2.integrableOn hq.integrableOn]
    exact stationarity hP hu hmin hs
  filter_upwards [hn, hae] with x hnn hx
  by_cases hz : u x = 0
  · have hq1 : P.q - 1 ≠ 0 := by linarith [hP.q_gt_two]
    have hp1 : P.p - 1 ≠ 0 := by linarith
    simp [hz, Real.zero_rpow hq1, Real.zero_rpow hp1]
  · apply mul_right_cancel₀ hz
    rw [add_mul, mul_assoc, rpow_sub_one_mul_of_nonneg _ _ hnn hP.q_pos,
      rpow_sub_one_mul_of_nonneg _ _ hnn hP.p_pos]
    simpa only [absPow, abs_of_nonneg hnn, pow_two] using hx

end TF57
end
end

section
/-! Scaling a constrained maximizer back to the original Pohozaev manifold. -/

noncomputable section
open MeasureTheory Filter Set TfcTf000
open scoped Topology
namespace TF57

private lemma cost_scale {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : 0 < localEnergy P u) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ t ^ P.N * localEnergy P u = c := by
  refine ⟨(c / localEnergy P u) ^ ((P.N:ℝ)⁻¹), by positivity, ?_⟩
  rw [Real.rpow_inv_natCast_pow (div_pos hc hu).le (Nat.ne_of_gt hP.1),
    div_mul_cancel₀ _ hu.ne']

theorem positive_trial {P : Parameters} (hP : P.IsAdmissible) :
    ∃ f, AdmissibleFunction P f ∧ 0 < interaction P f ∧ localEnergy P f < 1 := by
  let w := ballIndicator P.N 1
  have hw : AdmissibleFunction P w := ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
  have hn : NonzeroAE w := by
    intro hz
    have hm : volume (Metric.ball (0 : Space P.N) 1) = 0 := by
      apply measure_mono_null _ (ae_iff.mp hz)
      intro x hx
      change ¬ w x = 0
      simp [w, ballIndicator, hx]
    exact (Metric.measure_ball_pos (volume : Measure (Space P.N)) (0 : Space P.N) zero_lt_one).ne' hm
  obtain ⟨t,ht,he⟩ := cost_scale hP (hw.localEnergy_pos hP hn) (by norm_num : (0:ℝ) < 1/2)
  refine ⟨dilate t w, hw.dilate ht, (hw.dilate ht).interaction_pos hP (hn.dilate ht), ?_⟩
  rw [localEnergy_dilate P w ht, he]
  norm_num

theorem closed_budget {P : Parameters} (hP : P.IsAdmissible) {b : ℝ}
    (h : ∀ v, AdmissibleFunction P v → localEnergy P v < 1 → interaction P v ≤ b)
    (v : Profile P.N) (hv : AdmissibleFunction P v) (hc : localEnergy P v ≤ 1) :
    interaction P v ≤ b := by
  have ht : Tendsto (fun t : ℝ => t ^ ((P.N:ℝ)+P.alpha) * interaction P v)
      (𝓝[<] 1) (𝓝 (interaction P v)) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (hi.rpow_const (p := (P.N:ℝ)+P.alpha) (Or.inl one_ne_zero)).mul_const
      (interaction P v)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht₁ ht₀
  have hp : 0 < t := ht₀
  have htN := pow_lt_one₀ hp.le (show t < 1 from ht₁) (Nat.ne_of_gt hP.1)
  rw [← interaction_dilate P v hp]
  apply h _ (hv.dilate hp)
  rw [localEnergy_dilate P v hp]
  exact (mul_le_of_le_one_right (pow_nonneg hp.le _) hc).trans_lt htN

private lemma nz_of_pos {P : Parameters} (hP : P.IsAdmissible) {u : Profile P.N}
    (hd : 0 < interaction P u) : NonzeroAE u := by
  intro hz
  apply hd.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  change u x = 0 at hx
  simp [absPow, hx, Real.zero_rpow hP.p_pos.ne']

private lemma maximize_dilate {P : Parameters} {u : Profile P.N}
    (hc : localEnergy P u ≤ 1)
    (hmax : ∀ v, AdmissibleFunction P v → localEnergy P v ≤ 1 →
        interaction P v ≤ interaction P u) {t : ℝ} (ht : 0 < t)
    {v : Profile P.N} (hv : AdmissibleFunction P v)
    (he : localEnergy P v = localEnergy P (dilate t u)) :
    interaction P v ≤ interaction P (dilate t u) := by
  have hti := inv_pos.mpr ht
  have hbudget : localEnergy P (dilate t⁻¹ v) ≤ 1 := by
    rw [localEnergy_dilate P v hti, he, localEnergy_dilate P u ht,
      inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]
    exact hc
  have h := hmax _ (hv.dilate hti) hbudget
  rw [interaction_dilate P v hti, Real.inv_rpow ht.le, inv_mul_le_iff₀ (by positivity)] at h
  rwa [interaction_dilate P u ht]

private lemma minimizes {P : Parameters} (hP : P.IsAdmissible)
    {y : Profile P.N} (hy : IsPohozaevCompetitor P y)
    (hmax : ∀ v, AdmissibleFunction P v → localEnergy P v = localEnergy P y →
      interaction P v ≤ interaction P y)
    (w : Profile P.N) (hw : IsPohozaevCompetitor P w) :
    energy P y ≤ energy P w := by
  rw [hy.energy_eq_local hP,hw.energy_eq_local hP]
  apply mul_le_mul_of_nonneg_left _ (div_pos hP.alpha_pos hP.N_add_alpha_pos).le
  by_contra! hlt
  have hcw := hw.localEnergy_pos hP
  obtain ⟨s,hs,hsC⟩ := cost_scale hP hcw (hy.localEnergy_pos hP)
  have hs1 : 1 < s := by
    by_contra! h
    exact hlt.not_ge (hsC ▸ mul_le_of_le_one_left hcw.le (pow_le_one₀ hs.le h))
  have hcomp := hmax _ (hw.1.dilate hs) ((localEnergy_dilate P w hs).trans hsC)
  rw [interaction_dilate P w hs, Real.rpow_add hs, Real.rpow_natCast] at hcomp
  have hsD : s ^ P.N * interaction P w = interaction P y := by
    have hew := hw.cost_balance
    have hey := hy.cost_balance
    have hk : (P.N:ℝ)+P.alpha ≠ 0 := hP.N_add_alpha_pos.ne'
    have hp : 2 * P.p ≠ 0 := by have := hP.p_pos; positivity
    apply mul_left_cancel₀ hk
    rw [mul_left_comm, ← (eq_div_iff hp).mp hew, ← (eq_div_iff hp).mp hey, ← hsC]
    ring
  have hD := hy.interaction_pos hP
  have ha := Real.one_lt_rpow hs1 hP.alpha_pos
  rw [mul_right_comm,hsD] at hcomp
  exact (lt_mul_of_one_lt_right hD ha).not_ge hcomp

set_option maxHeartbeats 600000 in
theorem restore {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) (hn : NonnegativeAE u)
    (hc : localEnergy P u ≤ 1) (hd : 0 < interaction P u)
    (hmax : ∀ v, AdmissibleFunction P v → localEnergy P v ≤ 1 →
      interaction P v ≤ interaction P u) :
    ∃ y, IsPohozaevCompetitor P y ∧ NonnegativeAE y ∧
      ∀ w, IsPohozaevCompetitor P w → energy P y ≤ energy P w := by
  have hnz := nz_of_pos hP hd
  let t := originalRestoringScale P u
  have ht : 0 < t := hu.restoringScale_pos hP hnz
  have hy : IsPohozaevCompetitor P (dilate t u) := hu.restoration_competitor hP hnz
  refine ⟨dilate t u, hy, ?_, minimizes hP hy (fun _ hv he =>
    maximize_dilate hc hmax ht hv he)⟩
  have hn' : ∀ᵐ x ∂(volume : Measure (Space P.N)), 0 ≤ u x := hn
  have hcomp := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space P.N))
    (inv_ne_zero ht.ne')).ae hn'
  exact hcomp

end TF57
end
end

section
open TfcTf000
namespace TF57

theorem parameters {N : ℕ} {α p q : ℝ} (hN : 1 ≤ N) (ha : 0 < α) (haN : α < (N : ℝ))
    (hp : 2 < p) (hm : p * (2 - α/(N:ℝ)) ≤ q) :
    Parameters.IsAdmissible ⟨N, α, p, q⟩ := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp' : 0 < p := by linarith
  refine ⟨hN,ha,haN,?_,?_⟩
  · change ((N:ℝ) + α) / N < p
    exact lt_trans ((div_lt_iff₀ hn).mpr (show (N:ℝ) + α < 2*N by linarith)) hp
  · change 2*(N:ℝ)*p/((N:ℝ)+α) < q
    refine lt_of_lt_of_le ?_ hm
    apply (div_lt_iff₀ (add_pos hn ha)).mpr
    have h : 0 < α*((N:ℝ)-α) := mul_pos ha (sub_pos.mpr haN)
    field_simp
    linarith only [h]

theorem small_ratio {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 < α) :
    ∃ e : ℝ, 0 < e ∧ e < min (1/4) (α/((N:ℝ)+α)) ∧
      ∀ p q : ℝ, 0 < 2/p → 2/p < e → |q/p-2| < e → 2 < p ∧ p * (2-α/(N:ℝ)) ≤ q := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let b : ℝ := min (1/4) (α/((N:ℝ)+α))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  refine ⟨b/2,half_pos hb,half_lt_self hb,?_⟩
  intro p q hpos hp hq
  have hp0 : 0 < p := by
    by_contra! h
    exact hpos.not_ge (div_nonpos_of_nonneg_of_nonpos (by norm_num) h)
  have hb1 : b ≤ 1/4 := min_le_left _ _
  have hb2 : b ≤ α/(N:ℝ) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left ha.le hn (le_add_of_nonneg_right ha.le))
  constructor
  · exact (div_lt_one hp0).mp (by linarith)
  · rw [mul_comm, ← le_div_iff₀ hp0]
    linarith only [(abs_lt.mp hq).1,hb2,hb]

theorem near_two {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (ha : 0 < α) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ, 2 < p → p < 2 + d → p * (2 - α/(N:ℝ)) ≤ 4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' := div_pos ha hn
  refine ⟨α/(N:ℝ),hn',?_⟩
  intro p hp hp'
  linarith only [hp', mul_lt_mul_of_pos_right hp hn']

end TF57
end

section
open TfcTf000
namespace TF57

/-- Maximize interaction below a fixed local cost and use spatial
restoration, keeping the variational comparison over all real profiles. -/
theorem exists_ground {P : Parameters} (hP : P.IsAdmissible) (hp : 2 < P.p) :
    ∃ y : Profile P.N, IsGroundState P y := by
  obtain ⟨f,hf,hd,hc⟩ := positive_trial hP
  obtain ⟨u,hu,hn,huC,huD,hm⟩ := attain hP hp (approximate hP hp hf hd hc)
  have hmax : ∀ v, AdmissibleFunction P v → localEnergy P v < 1 →
      interaction P v ≤ interaction P u := by
    intro v hv hvC
    by_contra! hvD
    obtain ⟨w,hw,hnw,hrw,hwC,hwD⟩ := approximate hP hp hv hvD hvC
    exact hwD.not_ge (hm w hw hnw hrw hwC)
  obtain ⟨y,hy,hny,hmin⟩ := restore hP hu hn huC huD (closed_budget hP hmax)
  exact ⟨y, hP, ⟨hy.1,hny,hy.2.1,equation hP hp hy hny hmin⟩,hy,hmin⟩

end TF57
end

section
/- Translate between the original problem's functions and the shared
variational formulation. The comparison is used in its full dimension range. -/
set_option maxHeartbeats 1500000 in
theorem TF57.sector
    (uniq : ∀ {P : TfcTf000.Parameters} {u v : TfcTf000.Profile P.N},
      TfcTf000.IsGroundState P u → TfcTf000.IsGroundState P v → 2 < P.p →
      P.p * (2 - P.alpha/(P.N:ℝ)) ≤ P.q → TfcTf000.TranslationEquivalent u v) : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (∃ u : X → ℝ, ground u) ∧ (∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a));
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < (N:ℝ) → 2 < p →
      p*(2 - α/(N:ℝ)) ≤ q → target N α p q) := by
  classical
  intro target N α p q hN ha haN hp hm
  unfold target
  intro X K potential D C E P admissible ground
  let par : TfcTf000.Parameters := ⟨N,α,p,q⟩
  have hpar : par.IsAdmissible := TF57.parameters hN ha haN hp hm
  have hc (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor par j ↔ admissible j := by
    have hP : TfcTf000.pohozaev par j = P j := by
      rw [TfcTf000.pohozaev_eq_localEnergy]
      rfl
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
  have hg (j : X → ℝ) : TfcTf000.IsGroundState par j ↔ ground j := by
    constructor
    · intro hj
      exact ⟨(hc j).mp hj.2.2.1,hj.2.1.2.1,hj.2.1.2.2.2,fun w hw => hj.2.2.2 w ((hc w).mpr hw)⟩
    · intro hj
      have hv := (hc j).mpr hj.1
      exact ⟨hpar,⟨hv.1,hj.2.1,hv.2.1,hj.2.2.1⟩,hv,fun w hw => hj.2.2.2 w ((hc w).mp hw)⟩
  obtain ⟨u,hu⟩ := TF57.exists_ground hpar hp
  exact ⟨⟨u,(hg u).mp hu⟩, fun i j hi hj => uniq ((hg i).mpr hi) ((hg j).mpr hj) hp hm⟩
end
