import Conjectures.Tfc.Tf039.CriticalProfileFiniteAlpha
import Conjectures.Tfc.Tf039.CriticalProfilePolarizationLevels
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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
