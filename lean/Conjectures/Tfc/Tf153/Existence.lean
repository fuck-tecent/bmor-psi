import Conjectures.Tfc.Tf153.Radial

/- Adapted from Conjectures.Tfc.Tf032.Minimizer by tommommot (52afadbb6) and
   Conjectures.Tfc.Tf031.Existence by kamyururi (712124b5f), Apache-2.0.
   The fixed-budget argument uses the rearrangement lemmas of the first source. -/
open TF153Prior
namespace TF153Prior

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

namespace TfcTf000.Window32Profile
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
    Integrable (AlphaZero.window32_pairIntegrand (rieszKernel N alpha) f f)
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
    Integrable (AlphaZero.window32_pairIntegrand (rieszKernel N alpha) f f)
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
    B ^ 2 * AlphaZero.window32_pairIntegrand (rieszKernel N alpha) b b z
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
      ‖AlphaZero.window32_pairIntegrand (rieszKernel N alpha) (f j) (f j) z‖ ≤ bound z := by
    apply Eventually.of_forall
    intro z
    have hk : 0 ≤ rieszKernel N alpha (z.1 - z.2) := rieszKernel_nonneg ha haN _
    have hpair : 0 ≤ AlphaZero.window32_pairIntegrand (rieszKernel N alpha) (f j) (f j) z :=
      mul_nonneg (mul_nonneg (hB j z.1).1 hk) (hB j z.2).1
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    calc
      _ = f j z.1 * (rieszKernel N alpha (z.1 - z.2) * f j z.2) := by
        simp only [AlphaZero.window32_pairIntegrand, mul_assoc]
      _ ≤ (B * b z.1) * (rieszKernel N alpha (z.1 - z.2) * (B * b z.2)) :=
        mul_le_mul (hfB j z.1) (mul_le_mul_of_nonneg_left (hfB j z.2) hk)
          (mul_nonneg hk (hB j z.2).1) (mul_nonneg hB0 (hb0 z.1))
      _ = bound z := by simp only [bound, AlphaZero.window32_pairIntegrand]; ring
  have hpoint : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      Tendsto (fun j => AlphaZero.window32_pairIntegrand (rieszKernel N alpha) (f j) (f j) z)
        atTop (𝓝 (AlphaZero.window32_pairIntegrand (rieszKernel N alpha) v v z)) := by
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
        (PolarizationOrbit.pairIntegrand (AlphaZero.window32_zeroParameters N 2 (2 * 2) alpha) g)
        ((lebesgue N).prod (lebesgue N)) :=
      hgI.congr (Eventually.of_forall fun z => by
        change g z.1 * rieszKernel N alpha (z.1 - z.2) * g z.2 =
          g z.1 * (rieszKernel N alpha (z.1 - z.2) * g z.2)
        ring)
    have hpO : Integrable
        (PolarizationOrbit.pairIntegrand (AlphaZero.window32_zeroParameters N 2 (2 * 2) alpha)
          (polarize n t g)) ((lebesgue N).prod (lebesgue N)) :=
      hpI.congr (Eventually.of_forall fun z => by
        change polarize n t g z.1 * rieszKernel N alpha (z.1 - z.2) * polarize n t g z.2 =
          polarize n t g z.1 * (rieszKernel N alpha (z.1 - z.2) * polarize n t g z.2)
        ring)
    have hs := PolarizationOrbit.integral_polarize_ge hp hn t hgO hpO
    apply ih.trans
    simp only [rieszDensityEnergy, AlphaZero.window32_pairEnergy, AlphaZero.window32_pairIntegrand,
      PolarizationOrbit.pairIntegrand, AlphaZero.window32_zeroParameters, mul_assoc] at hs ⊢
    convert hs using 1 <;> rfl

/-- The actual canonical rearrangement of each ordinary compact Lipschitz
nonnegative test density has a finite Riesz pair and at least the source's
interaction. The true rearrangement limit is constructed rather than assumed. -/
theorem compact_test_schwarz_riesz_data {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (AlphaZero.window32_pairIntegrand (rieszKernel N alpha)
      (schwarzRearrangement f) (schwarzRearrangement f))
      ((lebesgue N).prod (lebesgue N)) ∧
      rieszDensityEnergy N alpha f ≤ rieszDensityEnergy N alpha (schwarzRearrangement f) := by
  obtain ⟨v, hvLip, hvB, hvSupport, hvCriterion, hcanonical, g, hg, hUniform⟩ :=
    exists_schwarz_finite_inward_uniform_limit hN hR hf hB hsupport
  have hvI := compact_test_riesz_pair_integrable hN ha haN hvLip.continuous
    (fun x => (hvB x).1) hvSupport
  have heq := window32_pairIntegrand_congr_ae hcanonical (rieszKernel N alpha)
  refine ⟨hvI.congr heq, ?_⟩
  have hdata (j : ℕ) := (hg j).test_class hf hB hsupport
  have hlim := rieszDensityEnergy_tendsto_of_uniform hN ha haN
    (fun j => (hdata j).1.continuous) (fun j => (hdata j).2.1)
    (fun j => (hdata j).2.2) hUniform
  calc
    _ ≤ rieszDensityEnergy N alpha v := ge_of_tendsto hlim
      (Eventually.of_forall fun j => (hg j).rieszDensityEnergy_le hN ha haN hf hB hsupport)
    _ = _ := integral_congr_ae heq

end TfcTf000.Window32Profile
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

namespace TfcTf000.Window32Profile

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

end TfcTf000.Window32Profile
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

namespace TfcTf000.Window32Profile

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
  B ^ 2 * AlphaZero.window32_pairIntegrand (rieszKernel N alpha)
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
    ‖AlphaZero.window32_pairIntegrand (rieszKernel N alpha) f f z‖ ≤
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
  have hpair : 0 ≤ AlphaZero.window32_pairIntegrand (rieszKernel N alpha) f f z :=
    mul_nonneg (mul_nonneg (hB z.1).1 hk) (hB z.2).1
  rw [Real.norm_eq_abs, abs_of_nonneg hpair]
  calc
    _ = f z.1 * (rieszKernel N alpha (z.1 - z.2) * f z.2) := by
      simp only [AlphaZero.window32_pairIntegrand, mul_assoc]
    _ ≤ (B * b z.1) * (rieszKernel N alpha (z.1 - z.2) * (B * b z.2)) :=
      mul_le_mul (hfB z.1) (mul_le_mul_of_nonneg_left (hfB z.2) hk)
        (mul_nonneg hk (hB z.2).1) (mul_nonneg hB0 (hb0 z.1))
    _ = _ := by simp only [commonBallRieszBound, b, S, AlphaZero.window32_pairIntegrand]; ring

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
  have hfI (j : ℕ) : Integrable (AlphaZero.window32_pairIntegrand (rieszKernel N alpha) (f j) (f j))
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
      Tendsto (fun j => AlphaZero.window32_pairIntegrand (rieszKernel N alpha) (f j) (f j) z) atTop
        (𝓝 (AlphaZero.window32_pairIntegrand (rieszKernel N alpha) v v z)) := by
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

end TfcTf000.Window32Profile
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

namespace TfcTf000.Window32Profile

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

end TfcTf000.Window32Profile
end
end

namespace Tf031Proof

section
/- Direct compactness at a fixed local-energy budget. The two moment
   envelope becomes admissible at (p/c,Q/c), where 2<2c<2Np/(N+α)<Q<q.
   This supplies a single integrable majorant for the exact double
   interaction, without restricting p to either side of 2. -/

section
noncomputable section
open MeasureTheory Filter Set Topology TfcTf000 TfcTf000.Restoration
open scoped ENNReal

namespace Direct057
def stretch {N : ℕ} (u : Profile N) (S : Set (Space N)) (t : ℝ) :
    Profile N := u + fun x => (t - 1) * S.indicator u x

theorem stretch_mem {N : ℕ} {u : Profile N} {S : Set (Space N)} {x : Space N}
    (hx : x ∈ S) (t : ℝ) : stretch u S t x = t * u x := by
  simp only [stretch, Pi.add_apply, Set.indicator_of_mem hx]
  ring

theorem stretch_out {N : ℕ} {u : Profile N} {S : Set (Space N)} {x : Space N}
    (hx : x ∉ S) (t : ℝ) : stretch u S t x = u x := by
  simp [stretch, hx]

theorem stretch_one {N : ℕ} (u : Profile N) (S : Set (Space N)) :
    stretch u S 1 = u := by
  ext x
  simp [stretch]

theorem stretch_adm {a : Parameters} {u : Profile a.N} (hu : AdmissibleFunction a u)
    {S : Set (Space a.N)} (hS : MeasurableSet S) (t : ℝ) :
    AdmissibleFunction a (stretch u S t) :=
  ⟨hu.1.add ((MemLp.indicator hS.nullMeasurableSet hu.1).const_mul (t - 1)),
   hu.2.add ((MemLp.indicator hS.nullMeasurableSet hu.2).const_mul (t - 1))⟩

theorem stretch_ne {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    (S : Set (Space N)) {t : ℝ} (ht : 0 < t) : NonzeroAE (stretch u S t) := by
  intro hz
  apply hu
  filter_upwards [hz] with x hx
  by_cases h : x ∈ S
  · rw [stretch_mem h] at hx
    exact (mul_eq_zero.mp hx).resolve_left ht.ne'
  · rwa [stretch_out h] at hx

theorem stretch_pow {N : ℕ} (u : Profile N) (S : Set (Space N))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    absPow r (stretch u S t) =
      absPow r u + (t ^ r - 1) • S.indicator (absPow r u) := by
  ext x
  by_cases hx : x ∈ S
  · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hx, smul_eq_mul,
      absPow, stretch_mem hx, abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem hx,
      smul_zero, add_zero, absPow, stretch_out hx]

theorem integral_stretch {N : ℕ} {u : Profile N} {S : Set (Space N)}
    (hS : MeasurableSet S) {r : ℝ} (hr : Integrable (absPow r u) (lebesgue N))
    {t : ℝ} (ht : 0 < t) :
    localLq r (stretch u S t) =
      localLq r u + (t ^ r - 1) * ∫ x in S, absPow r u x ∂lebesgue N := by
  unfold localLq
  rw [stretch_pow u S ht]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add hr ((hr.indicator hS).const_mul _), integral_const_mul, integral_indicator hS]

theorem integral_stretch_deriv {N : ℕ} {u : Profile N} {S : Set (Space N)}
    (hS : MeasurableSet S) {r : ℝ} (hr : Integrable (absPow r u) (lebesgue N)) :
    HasDerivAt (fun t => localLq r (stretch u S t))
      (r * ∫ x in S, absPow r u x ∂lebesgue N) 1 := by
  have hd : HasDerivAt (fun t : ℝ => t ^ r - 1) r 1 := by
    simpa using (((hasDerivAt_id' (1 : ℝ)).rpow_const
      (p := r) (Or.inl one_ne_zero)).sub_const 1)
  apply ((hd.mul_const (∫ x in S, absPow r u x ∂lebesgue N)).const_add
    (localLq r u)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact integral_stretch hS hr ht

theorem local_stretch_deriv {a : Parameters} (ha : a.IsAdmissible)
    {u : Profile a.N} (hu : AdmissibleFunction a u)
    {S : Set (Space a.N)} (hS : MeasurableSet S) :
    HasDerivAt (fun t => localEnergy a (stretch u S t))
      ((∫ x in S, absPow 2 u x ∂lebesgue a.N) +
       (∫ x in S, absPow a.q u x ∂lebesgue a.N)) 1 := by
  have h₂ := integral_stretch_deriv hS
    (hu.absPow_integrable_between ha le_rfl ha.q_gt_two.le)
  have hq := integral_stretch_deriv hS (hu.localLq_integrable ha.q_pos)
  have hm (w : Profile a.N) : massL2 w = localLq 2 w := by
    simp [massL2, localLq, absPow]
  simpa only [localEnergy, hm, mul_div_cancel_left₀ _ ha.q_pos.ne',
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using!
      (h₂.div_const 2).add (hq.div_const a.q)

theorem pair_smul_expand {a : Parameters} {f h : Profile a.N}
    (hff : Integrable (coulombPairIntegrand a f f) ((lebesgue a.N).prod (lebesgue a.N)))
    (hfh : Integrable (coulombPairIntegrand a f h) ((lebesgue a.N).prod (lebesgue a.N)))
    (hhh : Integrable (coulombPairIntegrand a h h) ((lebesgue a.N).prod (lebesgue a.N)))
    (c : ℝ) :
    coulombPair a (f + c • h) (f + c • h) =
      coulombPair a f f + c * (2 * coulombPair a f h) + c ^ 2 * coulombPair a h h := by
  have h₁ : Integrable (coulombPairIntegrand a f (c • h))
      ((lebesgue a.N).prod (lebesgue a.N)) := by
    refine (hfh.const_mul c).congr (Eventually.of_forall ?_)
    intro z
    simp only [coulombPairIntegrand, Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ : Integrable (coulombPairIntegrand a (c • h) (c • h))
      ((lebesgue a.N).prod (lebesgue a.N)) := by
    refine (hhh.const_mul (c ^ 2)).congr (Eventually.of_forall ?_)
    intro z
    simp only [coulombPairIntegrand, Pi.smul_apply, smul_eq_mul]
    ring
  rw [coulombPair_add_self hff h₁ h₂, coulombPair_smul_right, coulombPair_smul_left,
    coulombPair_smul_right]
  ring

theorem stretch_interaction {a : Parameters} (ha : a.IsAdmissible)
    {u : Profile a.N} (hu : AdmissibleFunction a u)
    {S : Set (Space a.N)} (hS : MeasurableSet S) {t : ℝ} (ht : 0 < t) :
    interaction a (stretch u S t) = interaction a u +
      (t ^ a.p - 1) * (2 * ∫ x in S, potential a u x * absPow a.p u x ∂lebesgue a.N) +
      (t ^ a.p - 1) ^ 2 * coulombPair a (S.indicator (absPow a.p u))
        (S.indicator (absPow a.p u)) := by
  have h := hu.shell_coulomb_integrable ha hS
  have hcross : coulombPair a (absPow a.p u) (S.indicator (absPow a.p u)) =
      ∫ x in S, potential a u x * absPow a.p u x ∂lebesgue a.N := by
    rw [coulombPair_symm, coulombPair_density_eq_potential u _ (coulombPair_integrable_swap h.1),
      ← integral_indicator hS]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  rw [(stretch_adm hu hS t).interaction_eq_coulombPair ha, stretch_pow u S ht,
    pair_smul_expand (a := a) (hu.coulomb_integrable ha) h.1 h.2, hcross,
    hu.interaction_eq_coulombPair ha]

theorem inter_stretch_deriv {a : Parameters} (ha : a.IsAdmissible)
    {u : Profile a.N} (hu : AdmissibleFunction a u)
    {S : Set (Space a.N)} (hS : MeasurableSet S) :
    HasDerivAt (fun t => interaction a (stretch u S t))
      (2 * a.p * ∫ x in S, potential a u x * absPow a.p u x ∂lebesgue a.N) 1 := by
  let J := ∫ x in S, potential a u x * absPow a.p u x ∂lebesgue a.N
  let H := coulombPair a (S.indicator (absPow a.p u)) (S.indicator (absPow a.p u))
  have hd : HasDerivAt (fun t : ℝ => t ^ a.p - 1) a.p 1 := by
    simpa using (((hasDerivAt_id' (1 : ℝ)).rpow_const
      (p := a.p) (Or.inl one_ne_zero)).sub_const 1)
  have he : HasDerivAt (fun t : ℝ => interaction a u +
      (t ^ a.p - 1) * (2 * J) + (t ^ a.p - 1) ^ 2 * H) (2 * a.p * J) 1 := by
    have hp := ((hd.mul_const (2 * J)).const_add (interaction a u)).add ((hd.pow 2).mul_const H)
    rw [show 2 * a.p * J = a.p * (2 * J) by ring]
    simpa using! hp
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact stretch_interaction ha hu hS ht

theorem balance_set {a : Parameters} (ha : a.IsAdmissible)
    {u : Profile a.N} (hu : IsPohozaevCompetitor a u)
    (hmin : ∀ w, IsPohozaevCompetitor a w → energy a u ≤ energy a w)
    {S : Set (Space a.N)} (hS : MeasurableSet S) :
    (∫ x in S, (absPow 2 u x + absPow a.q u x) ∂lebesgue a.N) =
      ∫ x in S, potential a u x * absPow a.p u x ∂lebesgue a.N := by
  let C := fun t => localEnergy a (stretch u S t)
  let D := fun t => interaction a (stretch u S t)
  have hc := local_stretch_deriv ha hu.1 hS
  have hd := inter_stretch_deriv ha hu.1 hS
  have hC : 0 < C 1 := by simpa [C, stretch_one] using hu.localEnergy_pos ha
  have hD : 0 < D 1 := by simpa [D, stretch_one] using hu.interaction_pos ha
  have hP : scalarPohozaev a.N a.alpha a.p (C 1) (D 1) = 0 := by
    simp only [C, D, stretch_one, scalarPohozaev, ← pohozaev_eq_localEnergy]
    exact hu.2.2
  have hder := restoredEnergy_variation_hasDerivAt_at_constraint
    ha.N_pos_real ha.alpha_pos ha.p_pos hC hD hP hc hd
  have hloc : IsLocalMin
      (fun t => restoredEnergy a.N a.alpha a.p (C t) (D t)) 1 := by
    have hcp : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < C t :=
      hc.continuousAt.eventually (lt_mem_nhds hC)
    have hdp : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < D t :=
      hd.continuousAt.eventually (lt_mem_nhds hD)
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num), hcp, hdp] with t ht htC htD
    have he := hmin _ (original_restoration_competitor ha (stretch u S t)
      (stretch_adm hu.1 hS t) (stretch_ne hu.2.1 S ht) htC htD)
    rw [original_restoration_energy ha _ htC htD] at he
    simpa only [C, D, stretch_one, hu.restoredEnergy_eq_energy ha] using he
  have hz := sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hder)
  rw [integral_add
    (hu.1.absPow_integrable_between ha le_rfl ha.q_gt_two.le).integrableOn
    (hu.1.localLq_integrable ha.q_pos).integrableOn]
  rwa [mul_div_cancel_left₀ _ (mul_pos (show (0 : ℝ) < 2 by norm_num)
    ha.p_pos).ne'] at hz

theorem balance_ae {a : Parameters} (ha : a.IsAdmissible)
    {u : Profile a.N} (hu : IsPohozaevCompetitor a u)
    (hmin : ∀ w, IsPohozaevCompetitor a w → energy a u ≤ energy a w) :
    (fun x => absPow 2 u x + absPow a.q u x) =ᵐ[lebesgue a.N]
      (fun x => potential a u x * absPow a.p u x) := by
  let : SigmaFinite (lebesgue a.N) := by unfold lebesgue; infer_instance
  have hl := (hu.1.absPow_integrable_between ha le_rfl ha.q_gt_two.le).add
    (hu.1.localLq_integrable ha.q_pos)
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hl.integrableOn)
    (fun _ _ _ => (hu.outer_integrable ha).integrableOn) (fun _ hS _ => balance_set ha hu hmin hS)

theorem ground_of_min {a : Parameters} (ha : a.IsAdmissible) {u : Profile a.N}
    (hu : IsPohozaevCompetitor a u) (hpos : NonnegativeAE u)
    (hmin : ∀ w, IsPohozaevCompetitor a w → energy a u ≤ energy a w) :
    IsGroundState a u := by
  refine ⟨ha, ⟨hu.1, hpos, hu.2.1, ?_⟩, hu, hmin⟩
  filter_upwards [hpos, balance_ae ha hu hmin] with x hx he
  rcases eq_or_lt_of_le hx with hz | ht
  · have hp : 0 < a.p - 1 := sub_pos.mpr ha.p_gt_one
    have hq : 0 < a.q - 1 := by linarith [ha.q_gt_two]
    simp only [← hz, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne', mul_zero, add_zero]
  · simp only [absPow, abs_of_pos ht, Real.rpow_two] at he
    apply mul_right_cancel₀ ht.ne'
    rw [add_mul, mul_assoc, rpow_sub_one_mul_of_nonneg _ _ ht.le ha.p_pos,
      rpow_sub_one_mul_of_nonneg _ _ ht.le ha.q_pos, ← sq]
    exact he

end Direct057
end
end

section
noncomputable section
open MeasureTheory Filter Set Topology TfcTf000 TfcTf000.Restoration
open scoped ENNReal

namespace Direct057
def e (a : Parameters) : ℝ := ((a.N : ℝ) + a.alpha) / (a.N : ℝ)

theorem trial_adm (a : Parameters) :
    AdmissibleFunction a (ballIndicator a.N 1) :=
  ⟨ballIndicator_memLp _ _ _, ballIndicator_memLp _ _ _⟩

theorem trial_nonzero (N : ℕ) : NonzeroAE (ballIndicator N 1) := by
  intro hz
  have hp : 0 < (lebesgue N) (Metric.ball 0 1) := by
    unfold lebesgue
    exact Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr one_pos)
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp hz)
  intro x hx
  change ballIndicator N 1 x ≠ (0 : Profile N) x
  simp [ballIndicator, hx]

theorem trial_positive {a : Parameters} (ha : a.IsAdmissible) :
    0 < interaction a (ballIndicator a.N 1) :=
  (trial_adm a).interaction_pos ha (trial_nonzero a.N)

theorem optimizer_nonzero {a : Parameters} (ha : a.IsAdmissible) {u : Profile a.N}
    (hmax : ∀ w : Profile a.N, AdmissibleFunction a w →
      interaction a w ≤ interaction a u * localEnergy a w ^ e a) : NonzeroAE u := by
  intro hz
  have hm := hmax _ (trial_adm a)
  have hzero : interaction a u = 0 := by
    rw [interaction_congr_ae (params := a) hz]
    simp [interaction, absPow, Real.zero_rpow ha.p_pos.ne']
  rw [hzero, zero_mul] at hm
  exact (trial_positive ha).not_ge hm

theorem pohozaev_ratio {a : Parameters} (ha : a.IsAdmissible) {w : Profile a.N}
    (hw : IsPohozaevCompetitor a w) :
    interaction a w = (2 * a.p * (a.N : ℝ) / ((a.N : ℝ) + a.alpha)) *
      localEnergy a w := by
  rw [div_mul_eq_mul_div, eq_div_iff ha.N_add_alpha_pos.ne']
  linarith only [(eq_div_iff (mul_pos two_pos ha.p_pos).ne').mp hw.cost_balance]

theorem exponent_split {a : Parameters} (ha : a.IsAdmissible) :
    e a = a.alpha / (a.N : ℝ) + 1 := by
  rw [e, add_div, div_self ha.N_pos_real.ne', add_comm]

theorem objective_order {a : Parameters} (ha : a.IsAdmissible)
    {v w : Profile a.N} (hv : IsPohozaevCompetitor a v)
    (hw : IsPohozaevCompetitor a w) {M : ℝ} (hM : 0 < M)
    (hlo : M * localEnergy a v ^ e a ≤ interaction a v)
    (hhi : interaction a w ≤ M * localEnergy a w ^ e a) :
    energy a v ≤ energy a w := by
  have hvp := hv.localEnergy_pos ha
  have hwp := hw.localEnergy_pos ha
  rw [pohozaev_ratio ha hv, exponent_split ha, Real.rpow_add_one hvp.ne', ← mul_assoc M] at hlo
  rw [pohozaev_ratio ha hw, exponent_split ha, Real.rpow_add_one hwp.ne', ← mul_assoc M] at hhi
  have hl := (mul_le_mul_iff_left₀ hvp).mp hlo
  have hr := (mul_le_mul_iff_left₀ hwp).mp hhi
  have hc := (mul_le_mul_iff_right₀ hM).mp (hl.trans hr)
  have hle := (Real.rpow_le_rpow_iff hvp.le hwp.le (div_pos ha.alpha_pos ha.N_pos_real)).mp hc
  rw [hv.energy_eq_local ha, hw.energy_eq_local ha]
  exact mul_le_mul_of_nonneg_left hle (div_pos ha.alpha_pos ha.N_add_alpha_pos).le

theorem dilate_lower {a : Parameters} (ha : a.IsAdmissible)
    {u : Profile a.N} (hc : localEnergy a u ≤ 1)
    (hD : 0 < interaction a u) {t : ℝ} (ht : 0 < t)
    (hv : IsPohozaevCompetitor a (dilate t u)) :
    interaction a u * localEnergy a (dilate t u) ^ e a ≤ interaction a (dilate t u) := by
  have hC := hv.localEnergy_pos ha
  have hle : localEnergy a (dilate t u) ≤ t ^ a.N := by
    rw [localEnergy_dilate a u ht]
    exact mul_le_of_le_one_right (pow_pos ht _).le hc
  have hE := div_pos ha.N_add_alpha_pos ha.N_pos_real
  have hpow := Real.rpow_le_rpow hC.le hle hE.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    mul_div_cancel₀ _ ha.N_pos_real.ne'] at hpow
  rw [interaction_dilate a u ht, mul_comm _ (interaction a u)]
  exact mul_le_mul_of_nonneg_left hpow hD.le

theorem dilate_nonnegative {N : ℕ} {u : Profile N} (hn : NonnegativeAE u)
    {t : ℝ} (ht : 0 < t) : NonnegativeAE (dilate t u) := by
  unfold NonnegativeAE at hn ⊢
  unfold lebesgue at hn ⊢
  unfold dilate
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N))
    (r := t⁻¹) (inv_pos.mpr ht).ne').ae (p := fun x => 0 ≤ u x) hn

theorem restore_max {a : Parameters} (ha : a.IsAdmissible) {u : Profile a.N}
    (hu : AdmissibleFunction a u) (hn : NonnegativeAE u) (hc : localEnergy a u ≤ 1)
    (hmax : ∀ w : Profile a.N, AdmissibleFunction a w →
      interaction a w ≤ interaction a u * localEnergy a w ^ e a) :
    ∃ v : Profile a.N, IsGroundState a v := by
  have hz := optimizer_nonzero ha hmax
  have hC := hu.localEnergy_pos ha hz
  have hD := hu.interaction_pos ha hz
  have ht := originalRestoringScale_pos ha u hC hD
  have hv := original_restoration_competitor ha u hu hz hC hD
  refine ⟨_, ground_of_min ha hv (dilate_nonnegative hn ht) ?_⟩
  intro w hw
  exact objective_order ha hv hw hD (dilate_lower ha hc hD ht hv) (hmax w hw.1)

end Direct057
end
end

section
noncomputable section
open MeasureTheory Filter Set Topology TfcTf000 TfcTf000.Restoration
open scoped ENNReal

namespace Direct057
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement

theorem dilate_centered {N : ℕ} {u : Profile N} (hr : CenteredRadial u)
    {t : ℝ} (ht : 0 < t) : CenteredRadial (dilate t u) := by
  obtain ⟨U, hm, hn, he⟩ := hr
  have hp := inv_pos.mpr ht
  refine ⟨fun r => U (t⁻¹ * r), ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    exact hm (mul_pos hp (mem_Ioi.mp hr)) (mul_pos hp (mem_Ioi.mp hs))
      (mul_le_mul_of_nonneg_left hrs hp.le)
  · exact fun r hr => hn _ (mul_pos hp hr)
  · unfold lebesgue at he ⊢
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N))
      (r := t⁻¹) hp.ne').ae_eq_comp he
    filter_upwards [h] with x hx
    change u (t⁻¹ • x) = radialRepresentative U (t⁻¹ • x) at hx
    rw [dilate, hx]
    by_cases hx0 : x = 0
    · simp [hx0, radialRepresentative]
    · simp only [radialRepresentative, ite_eq_right (smul_ne_zero hp.ne' hx0), ite_eq_right hx0,
        norm_smul, Real.norm_eq_abs, abs_of_pos hp]

theorem unit_bound {a : Parameters} (ha : a.IsAdmissible) {M : ℝ}
    (h : ∀ w : Profile a.N, AdmissibleFunction a w → CenteredRadial w → localEnergy a w = 1 →
      interaction a w ≤ M) (w : Profile a.N) (hw : AdmissibleFunction a w) (hr : CenteredRadial w) :
    interaction a w ≤ M * localEnergy a w ^ e a := by
  by_cases hz : NonzeroAE w
  · have hC := hw.localEnergy_pos ha hz
    let t := (localEnergy a w)⁻¹ ^ ((a.N : ℝ)⁻¹)
    have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hC) _
    have htN : t ^ a.N = (localEnergy a w)⁻¹ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_inv_rpow (inv_pos.mpr hC).le ha.N_pos_real.ne'
    have hte : t ^ ((a.N : ℝ) + a.alpha) = (localEnergy a w ^ e a)⁻¹ := by
      have hN : (a.N : ℝ) * e a = (a.N : ℝ) + a.alpha :=
        mul_div_cancel₀ _ ha.N_pos_real.ne'
      rw [← hN, Real.rpow_mul ht.le, Real.rpow_natCast, htN, Real.inv_rpow hC.le]
    have hnorm : localEnergy a (dilate t w) = 1 := by
      rw [localEnergy_dilate a w ht, htN, inv_mul_cancel₀ hC.ne']
    have hk := h _ (hw.dilate ht) (dilate_centered hr ht) hnorm
    rw [interaction_dilate a w ht, hte, mul_comm, ← div_eq_mul_inv] at hk
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hC _)).mp hk
  · have hz' : w =ᵐ[lebesgue a.N] 0 := not_not.mp hz
    have he : 0 < e a := div_pos ha.N_add_alpha_pos ha.N_pos_real
    rw [interaction_congr_ae (params := a) hz', localEnergy_congr_ae (params := a) hz']
    simp [interaction, localEnergy, massL2, localLq, absPow,
      Real.zero_rpow ha.p_pos.ne', Real.zero_rpow ha.q_pos.ne', Real.zero_rpow he.ne']

end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

structure Eligible (a : Parameters) (u : Profile a.N) : Prop where
  adm : AdmissibleFunction a u
  radial : CenteredRadial u
  cost : localEnergy a u ≤ 1

theorem cost_nonneg (ha : a.IsAdmissible) (u : Profile a.N) : 0 ≤ localEnergy a u := add_nonneg (div_nonneg (massL2_nonneg u) two_pos.le)
    (div_nonneg (localLq_nonneg _ _) ha.q_pos.le)

theorem Eligible.nonneg (h : Eligible a u) : NonnegativeAE u := by
  obtain ⟨_,_,hn,he⟩ := h.radial
  filter_upwards [he] with x hx
  rw [hx]
  exact radialRepresentative_nonnegative hn _

def scaleCap (N : ℕ) (b r : ℝ) : ℝ :=
  (b / AlphaZero.unitVolume N) ^ b⁻¹ * r ^ (-((N:ℝ) / b))

theorem scaleCap_nonneg {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) : 0 ≤ scaleCap N b r :=
  mul_nonneg (Real.rpow_nonneg (div_pos hb (AlphaZero.unitVolume_pos N)).le _)
    (Real.rpow_nonneg hr _)

theorem scaleCap_power {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    (scaleCap N b r)^b * (lebesgue N).real (ball 0 r) = b := by
  have hv := AlphaZero.unitVolume_pos N
  rw [scaleCap,Real.mul_rpow (Real.rpow_nonneg (div_pos hb hv).le _)
    (Real.rpow_nonneg hr.le _),Real.rpow_inv_rpow (div_pos hb hv).le hb.ne',
    ← Real.rpow_mul hr.le,neg_mul,div_mul_cancel₀ _ hb.ne',Real.rpow_neg hr.le,
    Real.rpow_natCast,ball_real_eq hr]
  field_simp; rfl

theorem cap_bound {b r : ℝ} {f : Profile N} {U : ℝ → ℝ} (hN : 1 ≤ N)
    (hm : MemLp f (ENNReal.ofReal b) (lebesgue N)) (hb : 0 < b) (hr : 0 < r)
    (hc : localLq b f ≤ b) (ha : AntitoneOn U (Ioi 0)) (hn : ∀ t, 0 < t → 0 ≤ U t)
    (he : f =ᵐ[lebesgue N] radialRepresentative U) :
    U r ≤ scaleCap N b r := by
  have hp := ball_real_pos (N:=N) hr
  apply (Real.rpow_le_rpow_iff (hn r hr) (scaleCap_nonneg hb hr.le) hb).mp
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [scaleCap_power hb hr]
  exact (radial_power_integral_bound hN hb hr hm ha hn he).trans hc

def ceiling (a : Parameters) (r : ℝ) : ℝ := min (scaleCap a.N 2 r) (scaleCap a.N a.q r)

theorem ceiling_nonneg (ha : a.IsAdmissible) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ceiling a r :=
  le_min (scaleCap_nonneg two_pos hr) (scaleCap_nonneg ha.q_pos hr)

theorem ceiling_meas (a : Parameters) : Measurable (ceiling a) := by
  have hm (b : ℝ) : Measurable (scaleCap a.N b) :=
    measurable_const.mul ((measurable_id : Measurable (fun x : ℝ => x)).pow_const (-((a.N:ℝ)/b)))
  exact (hm 2).min (hm a.q)

theorem Eligible.point (h : Eligible a u) (ha : a.IsAdmissible) {U : ℝ → ℝ}
    (hm : AntitoneOn U (Ioi 0)) (hn : ∀ t, 0 < t → 0 ≤ U t)
    (he : u =ᵐ[lebesgue a.N] radialRepresentative U) {r : ℝ} (hr : 0 < r) :
    U r ≤ ceiling a r := by
  have h2 : MemLp u (ENNReal.ofReal 2) (lebesgue a.N) := by
    simpa only [ENNReal.ofReal_ofNat] using h.adm.1
  have hc := h.cost
  unfold localEnergy at hc
  refine le_min (cap_bound ha.1 h2 two_pos hr ?_ hm hn he)
    (cap_bound ha.1 h.adm.2 ha.q_pos hr ?_ hm hn he)
  · have hp := div_nonneg (localLq_nonneg a.q u) ha.q_pos.le
    have heq : localLq 2 u = massL2 u := by simp only [localLq,massL2,absPow,Real.rpow_two]
    rw [heq]
    linarith
  · exact (div_le_one ha.q_pos).mp (le_trans
      (le_add_of_nonneg_left (div_nonneg (massL2_nonneg u) two_pos.le)) hc)

theorem Eligible.ae_bound (h : Eligible a u) (ha : a.IsAdmissible) :
    ∀ᵐ x ∂lebesgue a.N, |u x| ≤ ceiling a ‖x‖ := by
  obtain ⟨U,hm,hn,he⟩ := h.radial
  filter_upwards [he] with x hx
  rw [hx,radialRepresentative]
  split
  next h0 =>
    rw [abs_zero]
    exact ceiling_nonneg ha (norm_nonneg _)
  next h0 =>
    have hr := norm_pos_iff.mpr h0
    rw [abs_of_nonneg (hn _ hr)]
    exact h.point ha hm hn he hr

theorem shifted_parameters (ha : a.IsAdmissible) :
    ∃ c Q : ℝ, 0 < c ∧ 2 < c * 2 ∧ c * 2 < a.q ∧
      2 < c * (Q / c) ∧ c * (Q / c) < a.q ∧
      Parameters.IsAdmissible ⟨a.N,a.alpha,a.p/c,Q/c⟩ := by
  let n := (a.N:ℝ)
  let z := 2*n*a.p/(n+a.alpha)
  have hn : 0 < n := ha.N_pos_real
  have ht : 0 < n+a.alpha := ha.N_add_alpha_pos
  have hp : n+a.alpha < a.p*n := (div_lt_iff₀ hn).mp ha.2.2.2.1
  have h2 : 2 < z := (lt_div_iff₀ ht).mpr (by linarith only [hp])
  obtain ⟨t,ht2,htz⟩ := exists_between h2
  obtain ⟨Q,hQz,hQ⟩ := exists_between (show z < a.q from ha.2.2.2.2)
  let c := t/2
  have hc : 0 < c := div_pos (two_pos.trans ht2) two_pos
  have e : c*2=t := div_mul_cancel₀ _ two_ne_zero
  refine ⟨c,Q,hc,by rwa [e],by rw [e]; exact htz.trans (hQz.trans hQ),?_,?_,
    ha.1,ha.alpha_pos,ha.alpha_lt_N,?_,?_⟩
  · rw [mul_div_cancel₀ _ hc.ne']
    exact h2.trans hQz
  · rwa [mul_div_cancel₀ _ hc.ne']
  · change (n+a.alpha)/n < a.p/c
    rw [div_lt_div_iff₀ hn hc]
    have h := (lt_div_iff₀ ht).mp htz
    unfold c
    linarith only [h]
  · change 2*n*(a.p/c)/(n+a.alpha) < Q/c
    rw [← mul_div_assoc,div_right_comm]
    exact (div_lt_div_iff_of_pos_right hc).mpr hQz

end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

def decay (N : ℕ) (b s : ℝ) : ℝ := (N:ℝ)-1 - ((N:ℝ)/b)*s

theorem cap_weighted {N : ℕ} (hN : 1 ≤ N) {b r s : ℝ} (hb : 0 < b) (hr : 0 < r) :
    r^(N-1) * scaleCap N b r ^ s =
    (b / AlphaZero.unitVolume N) ^ (b⁻¹*s) * r ^ decay N b s := by
  have hc := (div_pos hb (AlphaZero.unitVolume_pos N)).le
  rw [scaleCap,Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hc,← Real.rpow_mul hr.le,neg_mul,
    ← Real.rpow_natCast r (N-1),Nat.cast_sub hN,Nat.cast_one,decay,sub_eq_add_neg _ (_*s),
    Real.rpow_add hr]
  ring

theorem ceiling_integrableOn (ha : a.IsAdmissible) {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    {S : Set ℝ} (hS : MeasurableSet S) (hp : S ⊆ Ioi 0)
    (hcap : ∀ r, ceiling a r ≤ scaleCap a.N b r)
    (hi : IntegrableOn (fun r => r ^ decay a.N b s) S volume) :
    IntegrableOn (fun r : ℝ => r^(a.N-1) * ceiling a r ^ s) S volume := by
  have hm : Measurable (fun r : ℝ => r^(a.N-1) * ceiling a r ^ s) :=
    ((measurable_id : Measurable (fun r : ℝ => r)).pow_const (a.N-1)).mul
      ((ceiling_meas a).pow_const s)
  refine (Integrable.const_mul hi ((b/AlphaZero.unitVolume a.N)^(b⁻¹*s))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with r hr
  have hr0 : 0 < r := hp hr
  have hc := ceiling_nonneg ha hr0.le
  change ‖r^(a.N-1)*ceiling a r ^ s‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _)
    (Real.rpow_nonneg hc _)),← cap_weighted ha.1 hb hr0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc (hcap r) hs.le)
    (pow_nonneg hr0.le _)

theorem ceiling_integrable (ha : a.IsAdmissible) {s : ℝ} (hs : 2 < s) (hsq : s < a.q) :
    Integrable (fun x : Space a.N => ceiling a ‖x‖ ^ s) (lebesgue a.N) := by
  have hpos := two_pos.trans hs
  have hn := ha.N_pos_real
  have hnear : -1 < decay a.N a.q s := by
    have h : ((a.N:ℝ)/a.q)*s < a.N := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ ha.q_pos]
      exact mul_lt_mul_of_pos_left hsq hn
    unfold decay
    linarith
  have hfar : decay a.N 2 s < -1 := by
    have h := mul_lt_mul_of_pos_left hs hn
    unfold decay
    linarith
  have hw : IntegrableOn (fun r : ℝ => r^(a.N-1) * ceiling a r ^ s) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
    exact ⟨ceiling_integrableOn ha hpos ha.q_pos measurableSet_Ioc (fun _ hr => hr.1)
      (fun _ => min_le_right _ _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hnear)),
      ceiling_integrableOn ha hpos two_pos measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
        (fun _ => min_le_left _ _) (integrableOn_Ioi_rpow_of_lt hfar zero_lt_one)⟩
  let : Nonempty (Fin a.N) := ⟨⟨0,ha.1⟩⟩
  let : (lebesgue a.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  apply (integrable_fun_norm_addHaar (lebesgue a.N) (f:=fun r => ceiling a r ^ s)).mpr
  simpa only [Space,finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using hw

def envelope (a : Parameters) (c : ℝ) : Profile a.N := fun x => ceiling a ‖x‖ ^ c

theorem envelope_memLp (ha : a.IsAdmissible) {c b : ℝ} (hb : 0 < b)
    (h2 : 2 < c*b) (hq : c*b < a.q) :
    MemLp (envelope a c) (ENNReal.ofReal b) (lebesgue a.N) := by
  have hm : Measurable (envelope a c) := ((ceiling_meas a).comp measurable_norm).pow_const c
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by positivity : ENNReal.ofReal b ≠ 0)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hb.le]
  refine (ceiling_integrable ha h2 hq).congr (Eventually.of_forall fun x => ?_)
  have hn := ceiling_nonneg ha (norm_nonneg x)
  simp only [envelope,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn c),Real.rpow_mul hn]

def pair (a : Parameters) (f : Profile a.N) :=
  AlphaZero.pairIntegrand (rieszKernel a.N a.alpha) f f

theorem pair_int (ha : a.IsAdmissible) (hu : AdmissibleFunction a u) :
    Integrable (pair a (absPow a.p u)) ((lebesgue a.N).prod (lebesgue a.N)) := by
  unfold pair AlphaZero.pairIntegrand
  simpa only [mul_assoc] using hu.coulomb_integrable ha

set_option maxHeartbeats 600000 in
theorem envelope_pair (ha : a.IsAdmissible) :
    Integrable (pair a (envelope a a.p)) ((lebesgue a.N).prod (lebesgue a.N)) := by
  obtain ⟨c,Q,hc,h2,h2q,hQ,hQq,hd⟩ := shifted_parameters ha
  have hpos : 0 < Q / c := hd.q_pos
  have hv : AdmissibleFunction ⟨a.N,a.alpha,a.p/c,Q/c⟩ (envelope a c) :=
    ⟨by simpa only [ENNReal.ofReal_ofNat] using envelope_memLp ha two_pos h2 h2q,
      envelope_memLp ha hpos hQ hQq⟩
  have he : absPow (a.p/c) (envelope a c) = envelope a a.p := by
    funext x
    have hn := ceiling_nonneg ha (norm_nonneg x)
    rw [absPow,envelope,abs_of_nonneg (Real.rpow_nonneg hn c),← Real.rpow_mul hn,
      mul_div_cancel₀ _ hc.ne']
    rfl
  have hx := pair_int hd hv
  change Integrable (pair a (absPow (a.p/c) (envelope a c))) ((lebesgue a.N).prod (lebesgue a.N)) at hx
  rwa [he] at hx

end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

theorem dominated_pair (ha : a.IsAdmissible) {f : ℕ → Profile a.N} {g L : Profile a.N}
    (hi : ∀ n, Integrable (pair a (f n)) ((lebesgue a.N).prod (lebesgue a.N)))
    (hL : Integrable (pair a L) ((lebesgue a.N).prod (lebesgue a.N)))
    (hb : ∀ n, ∀ᵐ x ∂lebesgue a.N, 0 ≤ f n x ∧ f n x ≤ L x)
    (ht : ∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => rieszDensityEnergy a.N a.alpha (f n)) atTop
      (𝓝 (rieszDensityEnergy a.N a.alpha g)) := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := lebesgue a.N) (ν := lebesgue a.N)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := lebesgue a.N) (ν := lebesgue a.N)
  refine tendsto_integral_of_dominated_convergence (F:=fun n => pair a (f n))
    (f:=pair a g) (pair a L) (fun n => (hi n).aestronglyMeasurable) hL ?_ ?_
  · intro n
    filter_upwards [h1.ae (hb n),h2.ae (hb n)] with z hx hy
    have hk := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N (z.1-z.2)
    unfold pair AlphaZero.pairIntegrand
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hx.1 hk) hy.1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hx.2 hk) hy.2 hy.1
      (mul_nonneg (hx.1.trans hx.2) hk)
  · filter_upwards [h1.ae ht,h2.ae ht] with z hx hy
    exact (hx.mul_const (rieszKernel a.N a.alpha (z.1-z.2))).mul hy

theorem eligible_tendsto (ha : a.IsAdmissible) {f : ℕ → Profile a.N} {g : Profile a.N}
    (hf : ∀ n, Eligible a (f n)) (hg : AdmissibleFunction a g)
    (ht : ∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => interaction a (f n)) atTop (𝓝 (interaction a g)) := by
  have hh := dominated_pair ha (f := fun n => absPow a.p (f n)) (g := absPow a.p g)
    (fun n => pair_int ha (hf n).adm) (envelope_pair ha)
    (fun n => ((hf n).ae_bound ha).mono fun x hx =>
      ⟨Real.rpow_nonneg (abs_nonneg _) _,Real.rpow_le_rpow (abs_nonneg _) hx ha.p_pos.le⟩)
    (ht.mono fun x hx => hx.abs.rpow_const (Or.inr ha.p_pos.le))
  simpa only [fun n => AlphaZero.interaction_eq_pairEnergy ha (hf n).adm,
    AlphaZero.interaction_eq_pairEnergy ha hg, rieszDensityEnergy, AlphaZero.window32_pairEnergy, AlphaZero.window32_pairIntegrand, AlphaZero.pairEnergy, AlphaZero.pairIntegrand] using hh
end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

def J (a : Parameters) (u : Profile a.N) : Profile a.N :=
  fun x => |u x|^2/2 + absPow a.q u x / a.q

theorem J_nonneg (ha : a.IsAdmissible) (u : Profile a.N) (x : Space a.N) :
    0 ≤ J a u x := add_nonneg (div_nonneg (sq_nonneg _) two_pos.le)
    (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ha.q_pos.le)

theorem J_int (ha : a.IsAdmissible) (hu : AdmissibleFunction a u) :
    Integrable (J a u) (lebesgue a.N) :=
  (hu.massL2_integrable.div_const 2).add ((hu.localLq_integrable ha.q_pos).div_const a.q)

theorem J_eq (ha : a.IsAdmissible) (hu : AdmissibleFunction a u) :
    ∫ x, J a u x ∂lebesgue a.N = localEnergy a u := by
  unfold J
  rw [integral_add (hu.massL2_integrable.div_const 2)
    ((hu.localLq_integrable ha.q_pos).div_const a.q),integral_div,integral_div]
  rfl

theorem J_adm (ha : a.IsAdmissible) (hm : AEStronglyMeasurable u (lebesgue a.N))
    (hj : Integrable (J a u) (lebesgue a.N)) : AdmissibleFunction a u := by
  have hp := ha.q_pos
  constructor
  · apply (integrable_norm_rpow_iff hm (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (hj.const_mul 2).mono' (hm.norm.pow 2) (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg |u x|),J]
    have hv : 0 ≤ absPow a.q u x / a.q :=
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp.le
    linarith
  · apply (integrable_norm_rpow_iff hm (by positivity : ENNReal.ofReal a.q ≠ 0)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    refine (hj.const_mul a.q).mono' (hm.norm.aemeasurable.pow_const a.q).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    unfold J absPow
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    exact le_add_of_nonneg_left (mul_nonneg hp.le (div_nonneg (sq_nonneg _) two_pos.le))

theorem cost_fatou (ha : a.IsAdmissible) {f : ℕ → Profile a.N}
    (hf : ∀ n, Eligible a (f n))
    (ht : ∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AdmissibleFunction a u ∧ localEnergy a u ≤ 1 := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hf n).adm.1.aestronglyMeasurable) ht
  let B (n : ℕ) (x : Space a.N) := ENNReal.ofReal (J a (f n) x)
  have hB (n : ℕ) : AEMeasurable (B n) (lebesgue a.N) :=
    (J_int ha (hf n).adm).aemeasurable.ennreal_ofReal
  have hle (n : ℕ) : (∫⁻ x, B n x ∂lebesgue a.N) ≤ 1 := by
    change (∫⁻ x, ENNReal.ofReal (J a (f n) x) ∂lebesgue a.N) ≤ 1
    rw [← ofReal_integral_eq_lintegral_ofReal (J_int ha (hf n).adm)
      (Eventually.of_forall (J_nonneg ha _)),J_eq ha (hf n).adm]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf n).cost
  have hj : ∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => J a (f n) x) atTop (𝓝 (J a u x)) := by
    filter_upwards [ht] with x hx
    exact ((hx.abs.pow 2).div_const 2).add ((hx.abs.rpow_const
      (Or.inr ha.q_pos.le)).div_const a.q)
  have hlim : (∫⁻ x, ENNReal.ofReal (J a u x) ∂lebesgue a.N) ≤ 1 := by
    have he : (∫⁻ x, ENNReal.ofReal (J a u x) ∂lebesgue a.N) =
        ∫⁻ x, liminf (fun n => B n x) atTop ∂lebesgue a.N := by
      apply lintegral_congr_ae
      filter_upwards [hj] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    rw [he]
    exact (lintegral_liminf_le' (u := atTop) hB).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hle).frequently)
  have hJ : Integrable (J a u) (lebesgue a.N) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (J_int ha (hf n).adm).aestronglyMeasurable) hj,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (J_nonneg ha u))).mpr
        (hlim.trans_lt ENNReal.one_lt_top)⟩
  have hu := J_adm ha hm hJ
  refine ⟨hu,?_⟩
  rw [← J_eq ha hu,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (J_nonneg ha u)) hJ.aestronglyMeasurable]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hlim
end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

theorem eligible_helly (ha : a.IsAdmissible) {f : ℕ → Profile a.N}
    (hf : ∀ n, Eligible a (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Profile a.N, Eligible a g ∧
      Tendsto (fun n => interaction a (f (φ n))) atTop (𝓝 (interaction a g)) := by
  choose U hm hn he using fun n => (hf n).radial
  have hb : ∀ r, 0 < r → ∃ C, ∀ n, U n r ≤ C :=
    fun r hr => ⟨ceiling a r,fun n => (hf n).point ha (hm n) (hn n) (he n) hr⟩
  obtain ⟨φ,hφ,F,hF,hFn,hcount,hconv⟩ := positive_radius_helly_subsequence hm hn hb
  let g : Profile a.N := radialRepresentative F
  have hall : ∀ᵐ x ∂lebesgue a.N, ∀ n, f n x = radialRepresentative (U n) x :=
    ae_all_iff.mpr he
  have ht : ∀ᵐ x ∂lebesgue a.N, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
    filter_upwards [hall,ae_norm_not_mem_countable ha.1 hcount] with x hx hm0
    have hsub : (fun n => f (φ n) x) = (fun n => radialRepresentative (U (φ n)) x) :=
      funext fun n => hx (φ n)
    rw [hsub]
    by_cases hz : x = 0
    · simp only [g,radialRepresentative,hz,ite_true]
      exact tendsto_const_nhds
    · have hr := norm_pos_iff.mpr hz
      have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
        by_contra h
        exact hm0 ⟨hr,h⟩
      simp only [g,radialRepresentative,hz,ite_false]
      exact hconv _ hr hc
  obtain ⟨hg,hc⟩ := cost_fatou ha (f:=fun n => f (φ n)) (fun n => hf _) ht
  exact ⟨φ,hφ,g,⟨hg,⟨F,hF,hFn,EventuallyEq.rfl⟩,hc⟩,
    eligible_tendsto ha (f:=fun n => f (φ n)) (fun n => hf _) hg ht⟩

theorem eligible_zero (ha : a.IsAdmissible) : Eligible a 0 := by
  refine ⟨⟨MemLp.zero,MemLp.zero⟩,⟨fun _ => 0,fun _ _ _ _ _ => le_rfl,
    fun _ _ => le_rfl,?_⟩,?_⟩
  · exact Eventually.of_forall fun x => by simp [radialRepresentative]
  · simp [localEnergy,massL2,localLq,absPow,Real.zero_rpow ha.q_pos.ne']

theorem eligible_maximum (ha : a.IsAdmissible) :
    ∃ u : Profile a.N, Eligible a u ∧ ∀ v : Profile a.N, Eligible a v →
      interaction a v ≤ interaction a u := by
  let S := {d : ℝ | ∃ v : Profile a.N, Eligible a v ∧ interaction a v = d}
  have he : S.Nonempty := ⟨_,0,eligible_zero ha,rfl⟩
  have hc : IsCompact S := by
    apply isCompact_iff_isSeqCompact.mpr
    intro d hd
    choose f hf hfd using hd
    obtain ⟨φ,hφ,g,hg,ht⟩ := eligible_helly ha hf
    refine ⟨interaction a g,⟨g,hg,rfl⟩,φ,hφ,?_⟩
    exact ht.congr (fun n => hfd (φ n))
  obtain ⟨d,⟨u,hu,rfl⟩,h⟩ := hc.exists_isMaxOn he (f:=id) continuousOn_id
  exact ⟨u,hu,fun v hv => h (show interaction a v ∈ S from ⟨v,hv,rfl⟩)⟩
end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

open scoped NNReal

def DensityBound (a : Parameters) (M : ℝ) (g : Profile a.N) : Prop :=
  rieszDensityEnergy a.N a.alpha g ≤
    M * (localLq (2/a.p) g / 2 + localLq (a.q/a.p) g / a.q) ^ e a

def CompactBound (a : Parameters) (M : ℝ) : Prop :=
  ∀ {g : Profile a.N} {K : ℝ≥0} {B R : ℝ}, 0 ≤ R → LipschitzWith K g →
    (∀ x, 0 ≤ g x ∧ g x ≤ B) → (∀ x, R < ‖x‖ → g x = 0) → DensityBound a M g

theorem passing_bound (ha : a.IsAdmissible) {M : ℝ} {f : ℕ → Profile a.N} {g : Profile a.N}
    (hd : Tendsto (fun j => rieszDensityEnergy a.N a.alpha (f j)) atTop
      (𝓝 (rieszDensityEnergy a.N a.alpha g)))
    (h2 : Tendsto (fun j => localLq (2/a.p) (f j)) atTop (𝓝 (localLq (2/a.p) g)))
    (hq : Tendsto (fun j => localLq (a.q/a.p) (f j)) atTop (𝓝 (localLq (a.q/a.p) g)))
    (hf : ∀ j, DensityBound a M (f j)) :
    DensityBound a M g := by
  have he : 0 < e a := div_pos ha.N_add_alpha_pos ha.N_pos_real
  have ht := (h2.div_const 2).add (hq.div_const a.q)
  exact le_of_tendsto_of_tendsto' hd ((ht.rpow_const (Or.inr he.le)).const_mul M) hf

theorem bounded_transfer (ha : a.IsAdmissible) {M : ℝ} (h : CompactBound a M)
    {g : Profile a.N} {B R : ℝ} (hR : 0 ≤ R)
    (hm : AEStronglyMeasurable g (lebesgue a.N))
    (hB : ∀ x, 0 ≤ g x ∧ g x ≤ B) (hs : ∀ x, R < ‖x‖ → g x = 0) :
    DensityBound a M g := by
  have hb := (hB 0).1.trans (hB 0).2
  obtain ⟨f,hk,hbnd,hsup,ht⟩ := exists_bounded_compact_lipschitz_tests hR hb hm hB hs
  choose K hK using hk
  have hmeas (n : ℕ) := (hK n).continuous.aestronglyMeasurable (μ:=lebesgue a.N)
  refine passing_bound ha
    (bounded_ae_rieszDensityEnergy_tendsto ha.1 ha.alpha_pos ha.alpha_lt_N hb hmeas hbnd hsup ht)
    (bounded_ae_power_tendsto (div_pos two_pos ha.p_pos) hb hmeas hbnd hsup ht)
    (bounded_ae_power_tendsto (div_pos ha.q_pos ha.p_pos) hb hmeas hbnd hsup ht) ?_
  exact fun j => h (by positivity : 0 ≤ R + 2) (hK j) (hbnd j) (hsup j)

theorem transfer_density (ha : a.IsAdmissible) {M : ℝ} (h : CompactBound a M)
    {g : Profile a.N} (hn : NonnegativeAE g)
    (h2 : MemLp g (ENNReal.ofReal (2/a.p)) (lebesgue a.N))
    (hq : MemLp g (ENNReal.ofReal (a.q/a.p)) (lebesgue a.N))
    (hi : Integrable (pair a g) ((lebesgue a.N).prod (lebesgue a.N))) :
    DensityBound a M g := by
  have hm := densityTruncation_measurable h2.aestronglyMeasurable
  have hmem (j : ℕ) := bounded_compact_memLp (hm j) (densityTruncation_bounds g j)
    (densityTruncation_zero_exterior g j)
  have hp (j : ℕ) : NonnegativeAE (densityTruncation g j) :=
    Eventually.of_forall fun x => (densityTruncation_bounds g j x).1
  have hpair (j : ℕ) := riesz_pair_integrable_of_memLp_one_two ha.1 ha.alpha_pos ha.alpha_lt_N
    (hp j) (hmem j 1) (hmem j 2)
  have hd := dominated_pair ha (f:=densityTruncation g) (g:=g) hpair hi
    (fun j => hn.mono fun x hx => ⟨(densityTruncation_bounds g j x).1,densityTruncation_le hx j⟩)
    (hn.mono fun _ hx => densityTruncation_point_tendsto hx)
  exact passing_bound ha hd
    (densityTruncation_power_tendsto (div_pos two_pos ha.p_pos) hn h2)
    (densityTruncation_power_tendsto (div_pos ha.q_pos ha.p_pos) hn hq)
    (fun j => bounded_transfer ha h (by positivity : 0 ≤ (j:ℝ) + 1) (hm j)
      (densityTruncation_bounds g j) (densityTruncation_zero_exterior g j))

theorem power_restore {p : ℝ} (hp : 0 < p) (b : ℝ) (w : Profile N) :
    absPow (b/p) (absPow p w) = absPow b w := by
  funext x
  simp only [absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp.ne']

theorem density_memLp {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {w : Profile N}
    (hm : MemLp w (ENNReal.ofReal b) (lebesgue N)) :
    MemLp (absPow p w) (ENNReal.ofReal (b/p)) (lebesgue N) := by
  have hs : AEStronglyMeasurable (absPow p w) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |w x| ^ p) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hm.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hs (by positivity : ENNReal.ofReal (b/p) ≠ 0)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_pos hb hp).le]
  simp only [Real.norm_eq_abs]
  change Integrable (absPow (b/p) (absPow p w)) (lebesgue N)
  rw [power_restore hp]
  exact finite_power_integrable hb hm

theorem transfer_all (ha : a.IsAdmissible) {M : ℝ} (h : CompactBound a M)
    (w : Profile a.N) (hw : AdmissibleFunction a w) :
    interaction a w ≤ M * localEnergy a w ^ e a := by
  have h2 : MemLp w (ENNReal.ofReal 2) (lebesgue a.N) := by
    simpa only [ENNReal.ofReal_ofNat] using hw.1
  have hn : NonnegativeAE (absPow a.p w) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hh := transfer_density ha h hn (density_memLp ha.p_pos two_pos h2)
    (density_memLp ha.p_pos ha.q_pos hw.2) (pair_int ha hw)
  unfold DensityBound rieszDensityEnergy localLq at hh
  rw [power_restore ha.p_pos,power_restore ha.p_pos] at hh
  rw [AlphaZero.interaction_eq_pairEnergy ha hw]
  simpa only [localEnergy,massL2,localLq,absPow,Real.rpow_two, AlphaZero.window32_pairEnergy, AlphaZero.window32_pairIntegrand, AlphaZero.pairEnergy, AlphaZero.pairIntegrand] using hh
end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

theorem schwarz_root_centered {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p)
    {f g : Profile N} (hr : IsSymmetricDecreasingRearrangement f g) :
    CenteredRadial (densityRoot p g) := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨U,hU,hpos,he⟩ := hr.target_radial
  refine ⟨fun r => U r ^ (1/p),?_,fun r h => Real.rpow_nonneg (hpos r h) _,?_⟩
  · intro r hr t ht hrt
    exact Real.rpow_le_rpow (hpos _ ht) (hU hr ht hrt) (one_div_pos.mpr hp).le
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  filter_upwards [hne] with x hx
  rw [densityRoot,absPow,abs_of_nonneg (hr.target_nonnegative x),he x hx,radialRepresentative,
    ite_eq_right hx]

theorem schwarz_root_moment {N : ℕ} (p q : ℝ) (g : Profile N) :
    localLq q (densityRoot p g) = localLq (q/p) g := by
  apply integral_congr_ae
  filter_upwards with x
  rw [densityRoot,absPow,absPow,absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _),one_div,inv_mul_eq_div]

theorem schwarz_transfer_bound {a : Parameters} (ha : a.IsAdmissible) {M : ℝ}
    (h : ∀ w : Profile a.N, AdmissibleFunction a w → CenteredRadial w →
      interaction a w ≤ M * localEnergy a w ^ e a)
    {g : Profile a.N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K g)
    (hB : ∀ x, 0 ≤ g x ∧ g x ≤ B) (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    rieszDensityEnergy a.N a.alpha g ≤ M *
      (localLq (2/a.p) g / 2 + localLq (a.q/a.p) g / a.q) ^ e a := by
  have hgm := compact_test_memLp hf.continuous hsupport
  have hr := schwarzRearrangement_spec_of_nonnegative_memLp_two ha.1 (hgm 2)
    (Eventually.of_forall fun x => (hB x).1)
  have hn := Eventually.of_forall (f := ae (lebesgue a.N)) hr.target_nonnegative
  have hm := div_pos two_pos ha.p_pos
  have hq := div_pos ha.q_pos ha.p_pos
  have hp := ha.p_pos
  have hmem := memLp_absPow (one_div_pos.mpr hp) (hr.window32_memLp hq (hgm _))
  rw [show a.q/a.p / (1/a.p) = a.q by field_simp] at hmem
  have hadm : AdmissibleFunction a (densityRoot a.p (schwarzRearrangement g)) :=
    ⟨partial_root_memLp_two hp (hr.window32_memLp hm (hgm _)),hmem⟩
  have hs := h _ hadm (schwarz_root_centered ha.1 hp hr)
  rw [localEnergy,show massL2 (densityRoot a.p (schwarzRearrangement g)) = localLq (2/a.p) (schwarzRearrangement g) by simpa only [massL2,localLq,absPow,Real.rpow_two] using schwarz_root_moment a.p 2 (schwarzRearrangement g),schwarz_root_moment,hr.window32_localLq_eq hm (hgm _),
    hr.window32_localLq_eq hq (hgm _),AlphaZero.interaction_eq_pairEnergy ha hadm] at hs
  have he := window32_pairIntegrand_congr_ae (densityRoot_density_ae hp hn) (rieszKernel a.N a.alpha)
  have hcomp := (compact_test_schwarz_riesz_data ha.1 ha.alpha_pos ha.alpha_lt_N hR hf hB hsupport).2
  exact hcomp.trans ((integral_congr_ae he).symm.trans_le hs)

theorem schwarz_transfer {a : Parameters} (ha : a.IsAdmissible) {M : ℝ}
    (h : ∀ w : Profile a.N, AdmissibleFunction a w → CenteredRadial w →
      interaction a w ≤ M * localEnergy a w ^ e a)
    {g : Profile a.N} {K : NNReal} (hgn : ∀ x, 0 ≤ g x) (hgl : LipschitzWith K g)
    (hgc : HasCompactSupport g) :
    rieszDensityEnergy a.N a.alpha g ≤ M *
      (localLq (2/a.p) g / 2 + localLq (a.q/a.p) g / a.q) ^ e a := by
  obtain ⟨B,hB⟩ := hgl.continuous.bddAbove_range_of_hasCompactSupport hgc
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport g) from hgc).isBounded.subset_closedBall 0
  apply schwarz_transfer_bound ha h (le_max_left 0 R) hgl (B:=B) (fun x => ⟨hgn x,hB ⟨x,rfl⟩⟩)
  intro x hx
  by_contra hne
  have h' := hR (subset_tsupport g (show x ∈ Function.support g from hne))
  rw [mem_closedBall,dist_zero_right] at h'
  exact (not_lt.mpr (h'.trans (le_max_right 0 R))) hx

end Direct057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.Window32Profile TfcTf000.OriginalRearrangement
open scoped ENNReal
noncomputable section
namespace Direct057

variable {N : ℕ} {a : Parameters} {u : Profile a.N}

theorem ground_exists {a : Parameters} (ha : a.IsAdmissible) :
    ∃ u : Profile a.N, IsGroundState a u := by
  obtain ⟨u,hu,hm⟩ := eligible_maximum ha
  have hr := unit_bound ha (M:=interaction a u)
    (fun w hw hwc hcost => hm w ⟨hw,hwc,hcost.le⟩)
  have hb : CompactBound a (interaction a u) := by
    intro g K B R hR hf hB hs
    exact schwarz_transfer_bound ha hr hR hf hB hs
  exact restore_max ha hu.adm hu.nonneg hu.cost (transfer_all ha hb)

end Direct057
end
end
end

end Tf031Proof
end TF153Prior
