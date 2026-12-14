import Conjectures.Tfc.Tf074.Tf000Group1
import Conjectures.Tfc.Tf074.Tf001Group1
import Conjectures.Tfc.Tf074.Tf039Group1
import Conjectures.Tfc.Tf074.Tf039Group3
import Mathlib
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf039 by epiclolia (ef69c7130), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf039.AlphaZeroFixedTrialFirstOrder
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-trial Gamma interaction expansion

F040, original (6.1). A measurable real L1/L2 trial with an actual linear
translation-error bound has a finite zero-alpha near energy. Genuine DCT
pays the near limit. The actual L1 bounded-kernel pair criterion pays an
integrable correlation majorant for the whole far limit. The proved exact
original Gamma first-order identity then yields the literal interaction
quotient limit. These explicit analytic inputs are later paid by the
concrete finite combination of interior ball indicators; they are not
extra hypotheses of the original critical separation theorem.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem correlation_measurable_of_measurable {N : ℕ} {rho : Profile N}
    (hrho : Measurable rho) : Measurable (correlation rho) := by
  have hF : Measurable (fun zx : Space N × Space N => rho zx.2 * rho (zx.2 - zx.1)) :=
    (hrho.comp measurable_snd).mul (hrho.comp (measurable_snd.sub measurable_fst))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem translationError_measurable_of_measurable {N : ℕ} {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) :
    Measurable (translationError rho) := by
  have heq : translationError rho = fun z => 2 * massL2 rho - 2 * correlation rho z := by
    funext z
    exact translationError_eq h2 z
  rw [heq]
  exact measurable_const.sub (measurable_const.mul (correlation_measurable_of_measurable hrho))

/-- A proved linear displacement estimate pays the actual singular near
integrability at alpha=0. No zero-alpha finiteness is an input. -/
theorem fixedTrial_zero_near_integrable {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError rho z) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hmeas : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hdecay : ∀ᵐ z ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 1),
      ‖f z‖ ≤ C * ‖z‖ ^ (-((N : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hz0
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hp : ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (-((N : ℝ) - 1)) := by
      calc
        _ = ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ ((0 - (N : ℝ)) + 1) := (Real.rpow_add hn _ _).symm
        _ = _ := by congr 1; ring
    change ‖criticalNearKernel N 0 z * translationError rho z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (criticalNearIntegrand_nonneg 0 rho z),
      criticalNearKernel, indicator_of_mem hz]
    calc
      _ ≤ ‖z‖ ^ (0 - (N : ℝ)) * (C * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hlinear z) (Real.rpow_nonneg (norm_nonneg z) _)
      _ = C * (‖z‖ ^ (0 - (N : ℝ)) * ‖z‖) := by ring
      _ = _ := by rw [hp]
  have hI : IntegrableOn f (Metric.ball (0 : Space N) 1) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow (by simpa only [finrank_euclideanSpace_fin] using hN)
      (by simp only [finrank_euclideanSpace_fin]; linarith) hdecay hmeas.aestronglyMeasurable
  have hsupp : (Metric.ball (0 : Space N) 1).indicator f = f := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, f, criticalNearKernel, indicator_of_notMem hz, zero_mul]
  simpa only [hsupp] using hI.integrable_indicator measurableSet_ball

theorem fixedTrial_near_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun alpha : ℝ => nearTranslationIntegral alpha rho) (𝓝[>] (0 : ℝ))
      (𝓝 (nearTranslationIntegral 0 rho)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let bound : Profile N := fun z => criticalNearKernel N 0 z * translationError rho z
  have hI : Integrable bound (lebesgue N) := fixedTrial_zero_near_integrable hN hrho h2 hlinear
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => criticalNearKernel N alpha z * translationError rho z) (lebesgue N) := by
    apply Eventually.of_forall
    intro alpha
    exact (((measurable_norm.pow_const (alpha - (N : ℝ))).indicator measurableSet_ball).mul
      (translationError_measurable_of_measurable hrho h2)).aestronglyMeasurable
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖criticalNearKernel N alpha z * translationError rho z‖ ≤ bound z := by
    filter_upwards [self_mem_nhdsWithin] with alpha ha
    filter_upwards [hne] with z hz0
    rw [Real.norm_eq_abs, abs_of_nonneg (criticalNearIntegrand_nonneg alpha rho z)]
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hn1 : ‖z‖ ≤ 1 := by
        exact (show ‖z‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
      have hp := Real.rpow_le_rpow_of_exponent_ge hn hn1
        (show 0 - (N : ℝ) ≤ alpha - (N : ℝ) by linarith [show 0 < alpha from ha])
      simpa only [bound, criticalNearKernel, indicator_of_mem hz, translationError] using
        mul_le_mul_of_nonneg_right hp (massL2_nonneg (rho - translate z rho))
    · simp only [bound, criticalNearKernel, indicator_of_notMem hz, zero_mul, le_refl]
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => criticalNearKernel N alpha z * translationError rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (bound z)) := by
    filter_upwards [hne] with z hz0
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hp := (Real.continuousAt_const_rpow (norm_pos_iff.mpr hz0).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [bound, criticalNearKernel, indicator_of_mem hz, Function.comp_def] using
        hp.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => translationError rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (translationError rho z)))
    · simp only [bound, criticalNearKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hI hpoint

/-- L1 pays an actual integrable majorant for the whole signed correlation. -/
theorem correlation_integrable_of_L1 {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) : Integrable (correlation rho) (lebesgue N) := by
  have h := weighted_correlation_integrable
    (pairIntegrable_L1_bounded (K := fun _ : Space N => (1 : ℝ)) h1 measurable_const
      zero_le_one (fun _ => by norm_num))
  simpa only [one_mul] using h

theorem fixedTrial_far_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h1 : Integrable rho (lebesgue N)) :
    Tendsto (fun alpha : ℝ => farCorrelationIntegral alpha rho) (𝓝[>] (0 : ℝ))
      (𝓝 (farCorrelationIntegral 0 rho)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N) :=
    Eventually.of_forall fun alpha =>
      ((criticalFarKernel_measurable N alpha).mul
        (correlation_measurable_of_measurable hrho)).aestronglyMeasurable
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNr).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖criticalFarKernel N alpha z * correlation rho z‖ ≤ |correlation rho z| := by
    filter_upwards [hsmall] with alpha ha
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (criticalFarKernel_abs_le_one ha.le z) (abs_nonneg (correlation rho z))
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => criticalFarKernel N alpha z * correlation rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalFarKernel N 0 z * correlation rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hp := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hp.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => correlation rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (correlation rho z)))
    · simp only [criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence (fun z => |correlation rho z|)
    hmeas hbound (by simpa only [Real.norm_eq_abs] using (correlation_integrable_of_L1 h1).norm) hpoint

theorem fixedTrial_pair_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (h2 : MemLp rho 2 (lebesgue N)) (h1 : Integrable rho (lebesgue N)) :
    Integrable (pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hn := pairIntegrable_L2_L1 h2 (rieszNear_integrable hN ha haN)
  have hf := pairIntegrable_L1_bounded h1 (criticalFarKernel_measurable N alpha)
    zero_le_one (criticalFarKernel_abs_le_one haN.le)
  apply (hn.add (hf.const_mul (rieszConstant N alpha))).congr
  exact Eventually.of_forall fun z => by
    simp only [pairIntegrand, Pi.add_apply]
    rw [congrFun (rieszKernel_eq_near_add_far N alpha) (z.1 - z.2),
      congrFun (rieszFar_eq_coefficient_raw haN) (z.1 - z.2)]
    ring

/-- Actual source fixed-trial expansion in the full real alpha variable,
with original Gamma coefficient and no supplied expansion or J value. -/
theorem fixedTrial_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Measurable rho) (h2 : MemLp rho 2 (lebesgue N))
    (h1 : Integrable rho (lebesgue N)) {C : ℝ}
    (hlinear : ∀ z, translationError rho z ≤ C * ‖z‖) :
    Tendsto (fun alpha : ℝ =>
      (pairEnergy (rieszKernel N alpha) rho rho - massL2 rho) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) := by
  have hn := fixedTrial_near_tendsto hN hrho h2 hlinear
  have hf := fixedTrial_far_tendsto hN hrho h1
  have hc := rieszConstant_div_alpha_tendsto hN
  have hm := kernelMassFactor_first_order hN
  have hlim := ((hm.mul_const (massL2 rho)).sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hresult : Tendsto (fun alpha : ℝ =>
      ((kernelMassFactor N alpha - 1) / alpha) * massL2 rho -
        (rieszConstant N alpha / (2 * alpha)) * nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm rho)) := by
    convert hlim using 1
    · funext alpha
      ring
    · dsimp only [criticalForm]
      ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNr).filter_mono nhdsWithin_le_nhds
  apply hresult.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha ha haN
  exact (pairEnergy_first_order_identity hN ha haN h2
    (fixedTrial_pair_integrable hN ha haN h2 h1)).2.symm

/-- The actual volume-one ball pays every analytic fixed-trial input. -/
theorem ballTrial_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun alpha : ℝ => (pairEnergy (rieszKernel N alpha) (ballTrial N) (ballTrial N) - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (ballTrial N))) := by
  simpa only [ballTrial_massL2 hN] using fixedTrial_pairEnergy_first_order_tendsto hN
    (ballTrial_measurable N) (ballTrial_memLp N 2) (ballTrial_integrable N)
    (ballTrial_translationError_linear hN)

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroInteriorTrial
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Concrete separated interior indicator perturbation

F040, original Section 6, with the explicitly recorded and approved
smooth-bump-to-indicator adaptation. Two unit-mass radial pieces are a ball
of relative radius 1/4 and the annulus from 1/2 to 3/4 of the same original
volume-one radius. Their actual difference has zero integral, finite L1/L2
moments and a proved linear translation error. Every fixed perturbed ball
therefore pays the actual Gamma first-order expansion inputs. Positivity
is paid on the explicit small scalar interval. The finite-part pairing,
scalar moment variation and exact restoration remain separate consumers.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def scaledBall (N : ℕ) (k : ℝ) : Profile N :=
  TfcTf000.ballIndicator N (k * unitRadius N)

theorem scaledBall_bounds (N : ℕ) (k : ℝ) (x : Space N) :
    0 ≤ scaledBall N k x ∧ scaledBall N k x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem hx, zero_le_one, le_refl, and_self]
  · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem hx, le_refl, zero_le_one, and_self]

theorem scaledBall_measurable (N : ℕ) (k : ℝ) : Measurable (scaledBall N k) :=
  measurable_const.indicator measurableSet_ball

theorem scaledBall_memLp (N : ℕ) (k : ℝ) (r : ℝ≥0∞) : MemLp (scaledBall N k) r (lebesgue N) :=
  TfcTf000.ballIndicator_memLp N r _

theorem scaledBall_integrable (N : ℕ) (k : ℝ) : Integrable (scaledBall N k) (lebesgue N) :=
  memLp_one_iff_integrable.mp (scaledBall_memLp N k 1)

theorem scaledBall_eq_dilate {N : ℕ} {k : ℝ} (hk : 0 < k) :
    scaledBall N k = dilate k (ballTrial N) := by
  funext x
  have hnorm : ‖k⁻¹ • x‖ < unitRadius N ↔ ‖x‖ < k * unitRadius N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    have hdiv : k⁻¹ * ‖x‖ = ‖x‖ / k := by ring
    rw [hdiv, div_lt_iff₀ hk]
    simp only [mul_comm]
  have hmem : x ∈ Metric.ball (0 : Space N) (k * unitRadius N) ↔
      k⁻¹ • x ∈ Metric.ball (0 : Space N) (unitRadius N) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.symm
  by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
  · simp only [scaledBall, dilate, ballTrial, TfcTf000.ballIndicator, indicator_of_mem hx,
      indicator_of_mem (hmem.mp hx)]
  · have hxt : k⁻¹ • x ∉ Metric.ball (0 : Space N) (unitRadius N) :=
      fun h => hx (hmem.mpr h)
    simp only [scaledBall, dilate, ballTrial, TfcTf000.ballIndicator,
      indicator_of_notMem hx, indicator_of_notMem hxt]

theorem scaledBall_massL2 {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) :
    massL2 (scaledBall N k) = k ^ N := by
  rw [scaledBall_eq_dilate hk, massL2_dilate _ hk, ballTrial_massL2 hN, mul_one]

theorem scaledBall_integral {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) :
    (∫ x, scaledBall N k x ∂lebesgue N) = k ^ N := by
  calc
    _ = massL2 (scaledBall N k) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Space N) (k * unitRadius N)
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_mem hx, abs_one, one_pow]
        · simp only [scaledBall, TfcTf000.ballIndicator, indicator_of_notMem hx, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ = _ := scaledBall_massL2 hN hk

theorem scaledBall_zero_of_radius_le {N : ℕ} (k : ℝ) {x : Space N}
    (hx : k * unitRadius N ≤ ‖x‖) : scaledBall N k x = 0 := by
  have hn : x ∉ Metric.ball (0 : Space N) (k * unitRadius N) := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
  simpa only [scaledBall, TfcTf000.ballIndicator] using
    (indicator_of_notMem hn (fun _ : Space N => (1 : ℝ)))

private theorem massL2_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (f + g) ≤ 2 * massL2 f + 2 * massL2 g := by
  have hIf : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIg : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIs : Integrable (fun x => |(f + g) x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using (hf.add hg).integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hmajor : Integrable (fun x => 2 * |f x| ^ 2 + 2 * |g x| ^ 2) (lebesgue N) :=
    ((hIf.const_mul 2).add (hIg.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIs hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (f x - g x)])
  rw [integral_add (hIf.const_mul 2) (hIg.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle

theorem translationError_amplitude {N : ℕ} (c : ℝ) (f : Profile N) (z : Space N) :
    translationError (P2Mass.amplitude c f) z = c ^ 2 * translationError f z := by
  have heq : P2Mass.amplitude c f - translate z (P2Mass.amplitude c f) =
      P2Mass.amplitude c (f - translate z f) := by
    funext x
    simp only [P2Mass.amplitude, translate, Pi.sub_apply]
    ring
  change massL2 (P2Mass.amplitude c f - translate z (P2Mass.amplitude c f)) = _
  rw [heq, P2Mass.massL2_amplitude]
  rfl

theorem translationError_dilate {N : ℕ} {t : ℝ} (ht : 0 < t) (f : Profile N) (z : Space N) :
    translationError (dilate t f) z = t ^ N * translationError f (t⁻¹ • z) := by
  have heq : dilate t f - translate z (dilate t f) =
      dilate t (f - translate (t⁻¹ • z) f) := by
    funext x
    simp only [dilate, translate, Pi.sub_apply, smul_sub]
  change massL2 (dilate t f - translate z (dilate t f)) = _
  rw [heq, massL2_dilate _ ht]
  rfl

theorem translationError_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    translationError (f + g) z ≤ 2 * translationError f z + 2 * translationError g z := by
  have heq : (f + g) - translate z (f + g) =
      (f - translate z f) + (g - translate z g) := by
    funext x
    simp only [translate, Pi.add_apply, Pi.sub_apply]
    ring
  change massL2 ((f + g) - translate z (f + g)) ≤ _
  rw [heq]
  exact massL2_add_le (hf.sub (memLp_translate hf z)) (hg.sub (memLp_translate hg z))

theorem translationError_sub_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    translationError (f - g) z ≤ 2 * translationError f z + 2 * translationError g z := by
  have heq : f - g = f + P2Mass.amplitude (-1) g := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, P2Mass.amplitude]
    ring
  rw [heq]
  have h := translationError_add_le hf (hg.const_mul (-1 : ℝ)) z
  change translationError (f + P2Mass.amplitude (-1) g) z ≤
    2 * translationError f z + 2 * translationError (P2Mass.amplitude (-1) g) z at h
  rw [translationError_amplitude] at h
  norm_num at h
  exact h

def scaledBallLinearConstant (N : ℕ) (k : ℝ) : ℝ :=
  k ^ N * ballLayerConstant N * k⁻¹

theorem scaledBall_translationError_linear {N : ℕ} (hN : 1 ≤ N) {k : ℝ}
    (hk : 0 < k) (z : Space N) :
    translationError (scaledBall N k) z ≤ scaledBallLinearConstant N k * ‖z‖ := by
  rw [scaledBall_eq_dilate hk, translationError_dilate hk]
  have h := mul_le_mul_of_nonneg_left (ballTrial_translationError_linear hN (k⁻¹ • z))
    (pow_pos hk N).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)] at h
  simpa only [scaledBallLinearConstant, mul_assoc] using h

def innerTrialMass (N : ℕ) : ℝ := (1 / 4 : ℝ) ^ N
def outerTrialMass (N : ℕ) : ℝ := (3 / 4 : ℝ) ^ N - (1 / 2 : ℝ) ^ N

theorem innerTrialMass_pos (N : ℕ) : 0 < innerTrialMass N := pow_pos (by norm_num) N

theorem outerTrialMass_pos {N : ℕ} (hN : 1 ≤ N) : 0 < outerTrialMass N :=
  sub_pos.mpr (pow_lt_pow_left₀ (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : N ≠ 0))

def interiorPerturbation (N : ℕ) : Profile N :=
  P2Mass.amplitude (1 / innerTrialMass N) (scaledBall N (1 / 4)) -
    P2Mass.amplitude (1 / outerTrialMass N) (scaledBall N (3 / 4) - scaledBall N (1 / 2))

def interiorPerturbationBound (N : ℕ) : ℝ := 1 / innerTrialMass N + 2 / outerTrialMass N

def interiorPerturbationLinearConstant (N : ℕ) : ℝ :=
  2 * (1 / innerTrialMass N) ^ 2 * scaledBallLinearConstant N (1 / 4) +
    2 * (1 / outerTrialMass N) ^ 2 *
      (2 * scaledBallLinearConstant N (3 / 4) + 2 * scaledBallLinearConstant N (1 / 2))

theorem interiorPerturbation_measurable (N : ℕ) : Measurable (interiorPerturbation N) :=
  (measurable_const.mul (scaledBall_measurable N (1 / 4))).sub
    (measurable_const.mul ((scaledBall_measurable N (3 / 4)).sub (scaledBall_measurable N (1 / 2))))

theorem interiorPerturbation_memLp (N : ℕ) (r : ℝ≥0∞) :
    MemLp (interiorPerturbation N) r (lebesgue N) :=
  ((scaledBall_memLp N (1 / 4) r).const_mul (1 / innerTrialMass N)).sub
    (((scaledBall_memLp N (3 / 4) r).sub (scaledBall_memLp N (1 / 2) r)).const_mul
      (1 / outerTrialMass N))

theorem interiorPerturbation_integrable (N : ℕ) : Integrable (interiorPerturbation N) (lebesgue N) :=
  memLp_one_iff_integrable.mp (interiorPerturbation_memLp N 1)

/-- Actual unit-mass interior pieces, not supplied moment constraints. -/
theorem interiorPerturbation_integral_zero {N : ℕ} (hN : 1 ≤ N) :
    (∫ x, interiorPerturbation N x ∂lebesgue N) = 0 := by
  unfold interiorPerturbation P2Mass.amplitude
  simp only [Pi.sub_apply]
  have hi : Integrable (fun x : Space N => 1 / innerTrialMass N * scaledBall N (1 / 4) x)
      (lebesgue N) := (scaledBall_integrable N (1 / 4)).const_mul _
  have ho : Integrable (fun x : Space N => 1 / outerTrialMass N *
      (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)) (lebesgue N) :=
    ((scaledBall_integrable N (3 / 4)).sub (scaledBall_integrable N (1 / 2))).const_mul _
  rw [integral_sub hi ho,
    integral_const_mul, integral_const_mul,
    integral_sub (scaledBall_integrable N (3 / 4)) (scaledBall_integrable N (1 / 2)),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 3 / 4),
    scaledBall_integral hN (by norm_num : (0 : ℝ) < 1 / 2)]
  change 1 / innerTrialMass N * innerTrialMass N - 1 / outerTrialMass N * outerTrialMass N = 0
  field_simp [(innerTrialMass_pos N).ne', (outerTrialMass_pos hN).ne']
  <;> ring

theorem interiorPerturbation_support {N : ℕ} {x : Space N}
    (hx : (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖) : interiorPerturbation N x = 0 := by
  have hR := unitRadius_pos N
  have h1 : (1 / 4 : ℝ) * unitRadius N ≤ ‖x‖ := by linarith
  have h2 : (1 / 2 : ℝ) * unitRadius N ≤ ‖x‖ := by linarith
  simp only [interiorPerturbation, Pi.sub_apply, P2Mass.amplitude,
    scaledBall_zero_of_radius_le (1 / 4) h1, scaledBall_zero_of_radius_le (1 / 2) h2,
    scaledBall_zero_of_radius_le (3 / 4) hx, sub_zero, mul_zero]

theorem interiorPerturbationBound_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < interiorPerturbationBound N := by
  exact add_pos (div_pos zero_lt_one (innerTrialMass_pos N)) (div_pos (by norm_num) (outerTrialMass_pos hN))

theorem interiorPerturbation_abs_le {N : ℕ} (hN : 1 ≤ N) (x : Space N) :
    |interiorPerturbation N x| ≤ interiorPerturbationBound N := by
  have h1 := scaledBall_bounds N (1 / 4) x
  have h2 := scaledBall_bounds N (1 / 2) x
  have h3 := scaledBall_bounds N (3 / 4) x
  have ha : 0 < 1 / innerTrialMass N := div_pos zero_lt_one (innerTrialMass_pos N)
  have hb : 0 < 1 / outerTrialMass N := div_pos zero_lt_one (outerTrialMass_pos hN)
  have hd : |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| ≤ 2 := by
    have h : |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| ≤
        |scaledBall N (3 / 4) x| + |scaledBall N (1 / 2) x| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (scaledBall N (3 / 4) x) (scaledBall N (1 / 2) x)
    rw [abs_of_nonneg h3.1, abs_of_nonneg h2.1] at h
    linarith
  have hs : |(1 / innerTrialMass N) * scaledBall N (1 / 4) x -
      (1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| ≤
      |(1 / innerTrialMass N) * scaledBall N (1 / 4) x| +
      |(1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le ((1 / innerTrialMass N) * scaledBall N (1 / 4) x)
        ((1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x))
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_nonneg h1.1] at hs
  have hi := mul_le_mul_of_nonneg_left h1.2 ha.le
  have ho := mul_le_mul_of_nonneg_left hd hb.le
  change |(1 / innerTrialMass N) * scaledBall N (1 / 4) x -
    (1 / outerTrialMass N) * (scaledBall N (3 / 4) x - scaledBall N (1 / 2) x)| ≤ _
  dsimp only [interiorPerturbationBound]
  calc
    _ ≤ (1 / innerTrialMass N) * scaledBall N (1 / 4) x +
        (1 / outerTrialMass N) * |scaledBall N (3 / 4) x - scaledBall N (1 / 2) x| := hs
    _ ≤ (1 / innerTrialMass N) * 1 + (1 / outerTrialMass N) * 2 := add_le_add hi ho
    _ = _ := by ring

theorem interiorPerturbation_translationError_linear {N : ℕ} (hN : 1 ≤ N) (z : Space N) :
    translationError (interiorPerturbation N) z ≤ interiorPerturbationLinearConstant N * ‖z‖ := by
  let a := 1 / innerTrialMass N
  let b := 1 / outerTrialMass N
  have hsub := translationError_sub_le (scaledBall_memLp N (3 / 4) 2)
    (scaledBall_memLp N (1 / 2) 2) z
  have h3 := scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 3 / 4) z
  have h2 := scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 1 / 2) z
  have houter : translationError (scaledBall N (3 / 4) - scaledBall N (1 / 2)) z ≤
      (2 * scaledBallLinearConstant N (3 / 4) + 2 * scaledBallLinearConstant N (1 / 2)) * ‖z‖ := by
    linarith
  have hi := mul_le_mul_of_nonneg_left
    (scaledBall_translationError_linear hN (by norm_num : (0 : ℝ) < 1 / 4) z) (sq_nonneg a)
  have ho := mul_le_mul_of_nonneg_left houter (sq_nonneg b)
  have h := translationError_sub_le ((scaledBall_memLp N (1 / 4) 2).const_mul a)
    (((scaledBall_memLp N (3 / 4) 2).sub (scaledBall_memLp N (1 / 2) 2)).const_mul b) z
  change translationError
      (P2Mass.amplitude a (scaledBall N (1 / 4)) -
        P2Mass.amplitude b (scaledBall N (3 / 4) - scaledBall N (1 / 2))) z ≤
      2 * translationError (P2Mass.amplitude a (scaledBall N (1 / 4))) z +
        2 * translationError (P2Mass.amplitude b
          (scaledBall N (3 / 4) - scaledBall N (1 / 2))) z at h
  rw [translationError_amplitude, translationError_amplitude] at h
  change translationError (interiorPerturbation N) z ≤ _ at h
  dsimp only [interiorPerturbationLinearConstant]
  dsimp only [a, b] at hi ho h
  nlinarith

def perturbedBall (N : ℕ) (t : ℝ) : Profile N :=
  ballTrial N + P2Mass.amplitude t (interiorPerturbation N)

def perturbedBallLinearConstant (N : ℕ) (t : ℝ) : ℝ :=
  2 * ballLayerConstant N + 2 * t ^ 2 * interiorPerturbationLinearConstant N

theorem perturbedBall_measurable (N : ℕ) (t : ℝ) : Measurable (perturbedBall N t) :=
  (ballTrial_measurable N).add (measurable_const.mul (interiorPerturbation_measurable N))

theorem perturbedBall_memLp (N : ℕ) (t : ℝ) (r : ℝ≥0∞) :
    MemLp (perturbedBall N t) r (lebesgue N) :=
  (ballTrial_memLp N r).add ((interiorPerturbation_memLp N r).const_mul t)

theorem perturbedBall_integrable (N : ℕ) (t : ℝ) : Integrable (perturbedBall N t) (lebesgue N) :=
  memLp_one_iff_integrable.mp (perturbedBall_memLp N t 1)

theorem perturbedBall_zero_outside {N : ℕ} (t : ℝ) {x : Space N}
    (hx : unitRadius N ≤ ‖x‖) : perturbedBall N t x = 0 := by
  have hR := unitRadius_pos N
  have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
  have hb : ballTrial N x = 0 := by
    have hn : x ∉ Metric.ball (0 : Space N) (unitRadius N) := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
    simpa only [ballTrial, TfcTf000.ballIndicator] using
      (indicator_of_notMem hn (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb, hh, mul_zero, add_zero]

theorem perturbedBall_translationError_linear {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z : Space N) :
    translationError (perturbedBall N t) z ≤ perturbedBallLinearConstant N t * ‖z‖ := by
  have h := translationError_add_le (ballTrial_memLp N 2)
    ((interiorPerturbation_memLp N 2).const_mul t) z
  change translationError (ballTrial N + P2Mass.amplitude t (interiorPerturbation N)) z ≤
    2 * translationError (ballTrial N) z +
      2 * translationError (P2Mass.amplitude t (interiorPerturbation N)) z at h
  rw [translationError_amplitude] at h
  have hi := mul_le_mul_of_nonneg_left (interiorPerturbation_translationError_linear hN z) (sq_nonneg t)
  have hb := ballTrial_translationError_linear hN z
  change translationError (perturbedBall N t) z ≤ _ at h
  dsimp only [perturbedBallLinearConstant]
  nlinarith

theorem perturbedBall_bounds {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (x : Space N) :
    0 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hR := unitRadius_pos N
  by_cases hx : x ∈ volumeOneBall N
  · have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
    have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
    constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hh := interiorPerturbation_support (show (3 / 4 : ℝ) * unitRadius N ≤ ‖x‖ by linarith)
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb, hh, mul_zero, add_zero, le_refl]
    norm_num

/-- Every concrete fixed perturbation, even signed, pays the actual full-real
Gamma expansion. The original legal trial later chooses one positive small t. -/
theorem perturbedBall_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Tendsto (fun alpha : ℝ =>
      (pairEnergy (rieszKernel N alpha) (perturbedBall N t) (perturbedBall N t) -
        massL2 (perturbedBall N t)) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (criticalForm (perturbedBall N t))) :=
  fixedTrial_pairEnergy_first_order_tendsto hN (perturbedBall_measurable N t)
    (perturbedBall_memLp N t 2) (perturbedBall_integrable N t)
    (perturbedBall_translationError_linear hN t)

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroTrialRoot
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The concrete interior trial is legal in the original L2 intersection Lq domain

F040, original Section 6. The density perturbation has its actual positive
range on a proved scalar neighborhood. Its literal 1/p root is measurable,
bounded on the same finite ball and zero outside. Direct domination pays
all Lr memberships, without using a Banach Lm argument when 2/p<1. The
original p-th density, L2 moment, critical L2p moment and Gamma interaction
are identified with their actual density quantities. Neither admissibility
nor the density/root relation is supplied as a target premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialRoot (N : ℕ) (p t : ℝ) : Profile N :=
  absPow p⁻¹ (perturbedBall N t)

/-- The actual positive range is proved only on the ball; the density is
identically zero on its exterior. This distinction is needed for m<1. -/
theorem perturbedBall_positive_range {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2)
    {x : Space N} (hx : x ∈ volumeOneBall N) :
    1 / 2 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
  have hb : ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
  constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]

theorem perturbedBall_integral_one {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (∫ x, perturbedBall N t x ∂lebesgue N) = 1 := by
  change (∫ x, ballTrial N x + t * interiorPerturbation N x ∂lebesgue N) = 1
  rw [integral_add (ballTrial_integrable N) ((interiorPerturbation_integrable N).const_mul t),
    integral_const_mul, interiorPerturbation_integral_zero hN, mul_zero, add_zero]
  have h := scaledBall_integral hN (by norm_num : (0 : ℝ) < 1)
  simpa only [scaledBall, one_mul, ballTrial, one_pow] using h

theorem trialRoot_measurable (N : ℕ) (p t : ℝ) : Measurable (trialRoot N p t) :=
  ((measurable_abs.comp (perturbedBall_measurable N t)).pow_const p⁻¹)

/-- The explicit original root is controlled by a constant times the actual
finite-volume ball indicator. This pays Lr membership also for r<1. -/
theorem trialRoot_memLp {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (r : ℝ≥0∞) :
    MemLp (trialRoot N p t) r (lebesgue N) := by
  let D : ℝ := (2 : ℝ) ^ p⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (by norm_num) _
  apply ((ballTrial_memLp N r).const_mul D).mono'
    (trialRoot_measurable N p t).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    have hr := perturbedBall_bounds hN ht x
    have habs : |perturbedBall N t x| ≤ 2 := by rw [abs_of_nonneg hr.1]; linarith
    have hpow := Real.rpow_le_rpow (abs_nonneg (perturbedBall N t x)) habs (inv_pos.mpr hp).le
    simpa only [P2Mass.amplitude, trialRoot, absPow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _), hb, mul_one, D] using hpow
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hz := perturbedBall_zero_outside t hn
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [trialRoot, absPow, hz, abs_zero, Real.zero_rpow (inv_pos.mpr hp).ne',
      norm_zero, P2Mass.amplitude, hb, mul_zero, le_refl]

theorem trialRoot_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (hp : 0 < params.p) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    AdmissibleFunction params (trialRoot params.N params.p t) :=
  ⟨trialRoot_memLp hN hp ht 2, trialRoot_memLp hN hp ht (ENNReal.ofReal params.q)⟩

theorem trialRoot_nonnegative (N : ℕ) (p t : ℝ) (x : Space N) :
    0 ≤ trialRoot N p t x := Real.rpow_nonneg (abs_nonneg _) _

/-- The original p-th density is exactly the concrete positive perturbation. -/
theorem trialRoot_density {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    absPow (N := N) p (trialRoot N p t) = perturbedBall N t := by
  funext x
  have hnn := (perturbedBall_bounds hN ht x).1
  dsimp only [trialRoot, absPow]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
    ← Real.rpow_mul (abs_nonneg (perturbedBall N t x)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one, abs_of_nonneg hnn]

theorem trialRoot_nonzero {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    NonzeroAE (trialRoot N p t) := by
  intro hz
  have hrho : perturbedBall N t =ᵐ[lebesgue N] (0 : Profile N) := by
    filter_upwards [hz] with x hx
    have hd := congrFun (trialRoot_density hN hp ht) x
    change |trialRoot N p t x| ^ p = perturbedBall N t x at hd
    have hx0 : trialRoot N p t x = 0 := hx
    rw [hx0, abs_zero, Real.zero_rpow hp.ne'] at hd
    exact hd.symm
  have hzero : (∫ x, perturbedBall N t x ∂lebesgue N) = 0 := integral_eq_zero_of_ae hrho
  rw [perturbedBall_integral_one hN t] at hzero
  norm_num at hzero

theorem trialRoot_massL2 {N : ℕ} (p t : ℝ) :
    massL2 (trialRoot N p t) = localLq (2 / p) (perturbedBall N t) := by
  unfold massL2 localLq trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ 2 = abs (perturbedBall N t x) ^ (2 / p)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    congr 1
    ring

theorem trialRoot_critical_localLq {N : ℕ} {p t : ℝ} (hp : 0 < p) :
    localLq (2 * p) (trialRoot N p t) = massL2 (perturbedBall N t) := by
  unfold localLq massL2 trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ (2 * p) = abs (perturbedBall N t x) ^ 2
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    have hexp : p⁻¹ * (2 * p) = (2 : ℝ) := by field_simp [hp.ne']
    rw [hexp, Real.rpow_two]

/-- The literal original Gamma interaction, after paid root admissibility,
is the actual signed-density pair quantity used by the fixed trial expansion. -/
theorem trialRoot_interaction {params : Parameters} (hparams : params.IsAdmissible)
    {t : ℝ} (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    interaction params (trialRoot params.N params.p t) =
      pairEnergy (rieszKernel params.N params.alpha)
        (perturbedBall params.N t) (perturbedBall params.N t) := by
  have hv := trialRoot_admissible hparams.1 hparams.p_pos ht
  have h := interaction_eq_pairEnergy hparams hv
  rw [trialRoot_density hparams.1 hparams.p_pos ht] at h
  exact h

/-- The concrete trial is transported by the already proved ORIGINAL
two-moment normalization and all-real own-P comparison. No constraint,
restoration or admissibility of this profile is supplied as a premise. -/
theorem trialRoot_normalized_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    let v := normalizedProfile params (trialRoot params.N params.p t)
    AdmissibleFunction params v ∧ NonzeroAE v ∧ massL2 v = 1 ∧
      localLq params.q v = 1 ∧
      interaction params v ≤ interaction params (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have hv := trialRoot_admissible hp.1 hp.p_pos ht
  have hn := trialRoot_nonzero hp.1 hp.p_pos ht
  have hA := normalizedProfile_massL2 hp hv hn
  have hB := normalizedProfile_localLq hp hv hn
  have hnorm := normalizedProfile_admissible hp hv hn
  exact ⟨hnorm, normalizedProfile_nonzero hp hv hn, hA, hB,
    ground_normalized_interaction_ge hu hnorm hA hB⟩

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.NewtonRadial
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The first Newton integral-to-ODE consumer in G1

Claim TFC-F027, a supporting consumer of the existing all-dimensional Newton
proof, not the full TF-002 uniqueness theorem. The Gamma coefficient is exact.
The concrete one-dimensional representation in G1.2 has the stated flux
derivative and interior radial ODE. No initial-value uniqueness or shooting
conclusion is asserted. Equality of this representation with the original
N-dimensional convolution requires the separately proved spherical shell theorem.

Only pointwise density continuity at the interior point is used for the ODE.
No global density continuity, boundary reaction Lipschitz condition, or absence
of a compact-support jump is assumed. The flux function is continuous even
when the density jumps. The original-ground proofs of the stated radial
integrability hypotheses remain source obligations.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NewtonRadial

/-- The explicit Gamma expression for the angular factor used in G1. A
surface-measure identification is not asserted merely by this definition. -/
def angularFactor (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

theorem angularFactor_pos {N : ℕ} (hN : 3 ≤ N) : 0 < angularFactor N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos hNr))

/-- The literal source coefficient at alpha=2, with no arbitrary multiplier. -/
theorem rieszConstant_eq_newton {N : ℕ} (hN : 3 ≤ N) :
    rieszConstant N 2 = 1 / (((N : ℝ) - 2) * angularFactor N) := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hx : 0 < ((N : ℝ) - 2) / 2 := by linarith
  have hg : 0 < Real.Gamma (((N : ℝ) - 2) / 2) := Real.Gamma_pos_of_pos hx
  have hp : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have he : ((N : ℝ) - 2) / 2 + 1 = (N : ℝ) / 2 := by ring
  have hgamma : Real.Gamma ((N : ℝ) / 2) =
      (((N : ℝ) - 2) / 2) * Real.Gamma (((N : ℝ) - 2) / 2) := by
    simpa only [he] using Real.Gamma_add_one hx.ne'
  simp only [rieszConstant, angularFactor, Real.rpow_two]
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, pow_two, mul_one]
  rw [hgamma]
  field_simp [hp.ne', hg.ne', hx.ne', (sub_pos.mpr hNr).ne'] <;> ring

theorem rieszKernel_eq_newton {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N 2 x = ‖x‖ ^ (2 - (N : ℝ)) /
      (((N : ℝ) - 2) * angularFactor N) := by
  rw [rieszKernel_eq_of_ne_zero N 2 hx, rieszConstant_eq_newton hN]
  ring

def radialMass (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1) * rho s

def radialTail (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi r, s * rho s

/-- The exact one-dimensional Newton representation G1.2. It is not defined
to be the original convolution; the angular/polar bridge remains separate. -/
def radialPotential (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ (2 - (N : ℝ)) * radialMass N rho r + radialTail rho r) / ((N : ℝ) - 2)

def radialSlope (N : ℕ) (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  -radialMass N rho r * r ^ (1 - (N : ℝ))

private theorem intervalIntegrable_of_positive_tail {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable f volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
    (hf.mono_set Ioc_subset_Ioi_self)

/-- The flux is continuous across a density jump; this does not claim a
second derivative of the potential through that jump. -/
theorem radialMass_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialMass N rho) r := by
  let g : ℝ → ℝ := (Ioi 0).indicator (fun s => s ^ ((N : ℝ) - 1) * rho s)
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ioi
  apply (hg.continuous_primitive 0).continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  change (∫ s in (0 : ℝ)..t, s ^ ((N : ℝ) - 1) * rho s) = ∫ s in (0 : ℝ)..t, g s
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall (fun s hs => by
    have hs' : s ∈ Ioc (0 : ℝ) t := by simpa only [uIoc_of_le ht0.le] using hs
    have hs0 : s ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hs'.1
    simp only [g, indicator_of_mem hs0])

theorem radialSlope_continuousAt {N : ℕ} {rho : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ContinuousAt (radialSlope N rho) r :=
  (radialMass_continuousAt hi hr).neg.mul
    (continuousAt_id.rpow_const (Or.inl hr.ne'))

theorem radialSlope_eq_quotient {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  have he : 1 - (N : ℝ) = -((N : ℝ) - 1) := by ring
  rw [radialSlope, he, Real.rpow_neg hr.le, div_eq_mul_inv]

theorem radialMass_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialMass N rho) (r ^ ((N : ℝ) - 1) * rho r) r := by
  have hwmeas : Measurable (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) :=
    (measurable_id.pow measurable_const).mul hmeas
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hwmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousAt_id.rpow_const (Or.inl hr.ne')).mul hcont)

theorem radialTail_hasDerivAt {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hi : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialTail rho) (-(r * rho r)) r := by
  have hm : Measurable (fun s : ℝ => s * rho s) := measurable_id.mul hmeas
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_positive_tail hi hr)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_id.mul hcont)
  have hdt : HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (-(r * rho r)) r := by
    have hsub :=
      (hasDerivAt_const r (∫ s in Ioi (0 : ℝ), s * rho s)).sub hd
    change HasDerivAt
      (fun t => (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s)
      (0 - r * rho r) r at hsub
    simpa only [zero_sub] using hsub
  apply hdt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hid := intervalIntegral.integral_Ioi_sub_Ioi hi ht0.le
  change (∫ s in Ioi t, s * rho s) =
    (∫ s in Ioi (0 : ℝ), s * rho s) - ∫ s in (0 : ℝ)..t, s * rho s
  linarith only [hid]

/-- Actual differentiation of G1.2, including cancellation of the local
density terms. The derivative is the integrated source mass, not a premise. -/
theorem radialPotential_hasDerivAt {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialPotential N rho) (radialSlope N rho r) r := by
  have hNr : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have he : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 - (N : ℝ)))
      ((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ (2 - (N : ℝ)) * r ^ ((N : ℝ) - 1) = r := by
    rw [← Real.rpow_add hr]
    have he' : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    rw [he', Real.rpow_one]
  have hd := ((hp.mul (radialMass_hasDerivAt hmeas hmass hr hcont)).add
    (radialTail_hasDerivAt hmeas htail hr hcont)).div_const ((N : ℝ) - 2)
  apply hd.congr_deriv
  change (((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) * radialMass N rho r +
      r ^ (2 - (N : ℝ)) * (r ^ ((N : ℝ) - 1) * rho r) - r * rho r) / ((N : ℝ) - 2) =
    -radialMass N rho r * r ^ (1 - (N : ℝ))
  rw [← mul_assoc (r ^ (2 - (N : ℝ))), hcancel]
  field_simp [(sub_pos.mpr hNr).ne'] <;> ring

/-- The source's radial ODE G1.3 at an interior density-continuity point.
The density value at a compact-support jump is not used as an interior limit. -/
theorem radialSlope_hasDerivAt {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    HasDerivAt (radialSlope N rho)
      (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) r := by
  have he : (1 - (N : ℝ)) - 1 = -(N : ℝ) := by ring
  have hp : HasDerivAt (fun t : ℝ => t ^ (1 - (N : ℝ)))
      ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) r := by
    simpa only [he] using Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ)) (Or.inl hr.ne')
  have hcancel : r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr]
    have he' : ((N : ℝ) - 1) + (1 - (N : ℝ)) = 0 := by ring
    rw [he', Real.rpow_zero]
  have hcd : r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) = rho r := by
    calc
      _ = (r ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) * rho r := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hdiv : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
    calc
      _ = r ^ ((1 - (N : ℝ)) - 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hr (1 - (N : ℝ)) 1).symm
      _ = _ := by rw [he]
  apply ((radialMass_hasDerivAt hmeas hmass hr hcont).neg.mul hp).congr_deriv
  change -(r ^ ((N : ℝ) - 1) * rho r) * r ^ (1 - (N : ℝ)) +
      (-radialMass N rho r) * ((1 - (N : ℝ)) * r ^ (-(N : ℝ))) =
    -((N : ℝ) - 1) / r * (-radialMass N rho r * r ^ (1 - (N : ℝ))) - rho r
  calc
    _ = -(r ^ ((N : ℝ) - 1) * rho r * r ^ (1 - (N : ℝ)) +
        radialMass N rho r * ((1 - (N : ℝ)) * r ^ (-(N : ℝ)))) := by ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * r ^ (-(N : ℝ)) := by rw [hcd]; ring
    _ = -rho r + ((N : ℝ) - 1) * radialMass N rho r * (r ^ (1 - (N : ℝ)) / r) := by rw [hdiv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem radial_ode {N : ℕ} {rho : ℝ → ℝ} (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialSlope N rho) r + ((N : ℝ) - 1) / r * radialSlope N rho r + rho r = 0 := by
  rw [(radialSlope_hasDerivAt hmeas hmass hr hcont).deriv]
  ring

theorem radialPotential_deriv {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmeas : Measurable rho)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt rho r) :
    deriv (radialPotential N rho) r = -radialMass N rho r / r ^ ((N : ℝ) - 1) := by
  rw [(radialPotential_hasDerivAt hN hmeas hmass htail hr hcont).deriv,
    radialSlope_eq_quotient hr]

end TfcTf000.NewtonRadial
end
end

-- Conjectures.Tfc.Tf039.NewtonRepresentation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The literal Newton convolution in polar coordinates

F027, G1.2 of the reviewed original Newton proof. The polar change of variables
is proved from Mathlib's measure-preserving sphere/radius homeomorphism. Its
integrability input is discharged for the literal Gamma convolution using
the proved L1/local-density-bound theorem. The actual angular measure is
identified with the Gamma angular factor. The origin value and its first
moment integrability are consequently proved without a representation oracle.

The nonzero-radius shell value is a separate G1.1 obligation. In particular,
no equality with omega * max(r,s)^(2-N), no harmonic identity, and no claim
that the equal-radius singularity is integrable is assumed here. The original
ground-state proofs of the explicit L1 and local-density-bound premises must
still be supplied in the p<2 and p=2 sectors. This file is not full TF-002.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.NewtonRepresentation

open TfcTf000.NewtonRadial TfcTf000.SmallSetInteraction

abbrev UnitSphere (N : ℕ) := Metric.sphere (0 : Space N) 1

/-- The angular measure constructed from the unchanged original volume. -/
def angularMeasure (N : ℕ) : Measure (UnitSphere N) :=
  (lebesgue N).toSphere

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The polar pullback retains the original origin-zero representative. -/
def polarIntegrand (N : ℕ) (f : Profile N) : UnitSphere N × Ioi (0 : ℝ) → ℝ :=
  f ∘ Subtype.val ∘ (homeomorphUnitSphereProd (Space N)).symm

theorem polarIntegrand_apply (N : ℕ) (f : Profile N)
    (θ : UnitSphere N) (s : Ioi (0 : ℝ)) :
    polarIntegrand N f (θ, s) = f (s.1 • θ.1) := by
  simp only [polarIntegrand, Function.comp_def, homeomorphUnitSphereProd_symm_apply_coe]

/-- Actual whole-space integrability passes through the polar map. -/
theorem polar_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    Integrable (polarIntegrand N f)
      ((angularMeasure N).prod (Measure.volumeIoiPow (N - 1))) := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hsub : Integrable (fun y : ({(0 : Space N)}ᶜ : Set (Space N)) => f y)
      ((lebesgue N).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.restrict
  have h := ((lebesgue N).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd (Space N)).measurableEmbedding
    (g := polarIntegrand N f)).mp
      (by simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply] using hsub)
  simpa only [angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h

private theorem integral_positive_radius (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

private theorem integrable_positive_radius_iff (n : ℕ) {g : ℝ → ℝ} :
    Integrable (fun s : Ioi (0 : ℝ) => g s) (Measure.volumeIoiPow n) ↔
      IntegrableOn (fun s => s ^ n * g s) (Ioi (0 : ℝ)) := by
  unfold Measure.volumeIoiPow
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_subtype_coe.pow_const n).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  apply integrable_congr
  exact Eventually.of_forall (fun s => by
    simp only [Function.comp_def, ENNReal.toReal_ofReal (pow_nonneg s.2.out.le n), smul_eq_mul])

/-- The angular average is integrable with its actual radial Jacobian. -/
theorem polar_average_integrable {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    IntegrableOn (fun s => s ^ (N - 1) *
      ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N) (Ioi (0 : ℝ)) := by
  apply (integrable_positive_radius_iff (N - 1)).mp
  simpa only [polarIntegrand_apply] using (polar_integrable hN hf).integral_prod_right

/-- Fubini is used only after the polar pullback is proved integrable. -/
theorem integral_eq_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ y, f y ∂lebesgue N) =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) *
        ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N := by
  let : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ y, f y ∂lebesgue N) =
        ∫ y : ({(0 : Space N)}ᶜ : Set (Space N)), f y
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, Space, finrank_euclideanSpace, Fintype.card_fin] using h
    _ = ∫ s : Ioi (0 : ℝ),
          (∫ θ : UnitSphere N, f (s.1 • θ.1) ∂angularMeasure N)
          ∂Measure.volumeIoiPow (N - 1) := by
      simpa only [polarIntegrand_apply] using integral_prod_symm (polarIntegrand N f) hprod
    _ = _ := integral_positive_radius (N - 1)
      (fun s => ∫ θ : UnitSphere N, f (s • θ.1) ∂angularMeasure N)

theorem norm_positive_smul_sphere {N : ℕ} (θ : UnitSphere N) {s : ℝ} (hs : 0 < s) :
    ‖s • θ.1‖ = s := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hθ, mul_one]

/-- This is an actual angular integral, not a presumed Newton shell value. -/
def kernelShell (N : ℕ) (x : Space N) (s : ℝ) : ℝ :=
  ∫ θ : UnitSphere N, rieszKernel N 2 (x - s • θ.1) ∂angularMeasure N

/-- The exact original Gamma convolution in angular polar coordinates. -/
theorem densityPotential_eq_polar {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) {x : Space N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x =
      ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * (kernelShell N x s * rho s) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  change (∫ y, rieszKernel N 2 (x - y) * rho ‖y‖ ∂lebesgue N) = _
  rw [integral_eq_polar (by omega : 1 ≤ N) hrow]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs0
  congr 1
  simp only [hn, kernelShell, integral_mul_const]

/-- The original TFC potential returns to the same actual polar integral.
The radial representation is only an a.e. density representation. -/
theorem potential_eq_polar_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N}
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x =
      ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) := by
  calc
    potential params u x = densityPotential params.N 2 (fun y => rho ‖y‖) x := by
      unfold potential densityPotential
      rw [ha]
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    _ = _ := densityPotential_eq_polar hN hrho hlocal

/-- Genuine surface-measure normalization, rather than naming a constant. -/
theorem angularMeasure_mass {N : ℕ} (hN : 3 ≤ N) :
    (angularMeasure N).real univ = angularFactor N := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hNr)
  have hg1 : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  have hball : (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) := by
    unfold Measure.real lebesgue
    rw [EuclideanSpace.volume_ball (Fin N)]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hsqrt,
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hg1.le)]
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
  rw [hball]
  unfold angularFactor
  rw [Real.Gamma_add_one (half_pos hNr).ne']
  field_simp [hNr.ne', hg.ne']

theorem kernelShell_origin {N : ℕ} (hN : 3 ≤ N) {s : ℝ} (hs : 0 < s) :
    kernelShell N 0 s = s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
    fun θ => norm_positive_smul_sphere θ hs
  unfold kernelShell
  simp only [rieszKernel_eq_norm_rpow hNr, zero_sub, norm_neg,
    hn]
  rw [integral_const, smul_eq_mul, angularMeasure_mass hN, rieszConstant_eq_newton hN]
  have hω := angularFactor_pos hN
  field_simp [hω.ne', (sub_pos.mpr hNr).ne']

/-- The integrable original row proves, rather than assumes, its first moment. -/
theorem firstMoment_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hm : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have havg := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hweighted : IntegrableOn (fun s => (s * rho s) / ((N : ℝ) - 2)) (Ioi 0) := by
    apply havg.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ θ : UnitSphere N, ‖s • θ.1‖ = s :=
      fun θ => norm_positive_smul_sphere θ hs0
    simp only [hn, integral_mul_const]
    change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
      (s * rho s) / ((N : ℝ) - 2)
    rw [kernelShell_origin hN hs0]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      ring
    have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
          (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
      _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
      _ = (s * rho s) / ((N : ℝ) - 2) := by ring
  have hscaled := hweighted.const_mul ((N : ℝ) - 2)
  apply hscaled.congr
  exact Eventually.of_forall (fun s => by
    change ((N : ℝ) - 2) * ((s * rho s) / ((N : ℝ) - 2)) = s * rho s
    field_simp [hm.ne'])

/-- The G1.2 origin formula is paid from the literal N-dimensional convolution. -/
theorem densityPotential_origin {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball (0 : Space N) R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) 0 =
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) := by
  rw [densityPotential_eq_polar hN hrho hlocal, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  change s ^ (N - 1) * (kernelShell N 0 s * rho s) =
    (s * rho s) / ((N : ℝ) - 2)
  rw [kernelShell_origin hN hs0]
  have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have hp : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
  calc
    s ^ (N - 1) * (s ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) * rho s) =
        (s ^ (N - 1) * s ^ (2 - (N : ℝ))) * (rho s / ((N : ℝ) - 2)) := by ring
    _ = s * (rho s / ((N : ℝ) - 2)) := by rw [hp]
    _ = (s * rho s) / ((N : ℝ) - 2) := by ring

end TfcTf000.NewtonRepresentation
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroBallRay
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual Newton angular integral is radial

F027, the invariance and off-shell integrability inputs in original G1.1.
The angular measure's rotation invariance is proved from its actual cone
definition and the original volume's invariance under linear isometries.
The actual angular integral is consequently radial. No radiality, Newton
shell value, harmonic identity, or equal-radius integrability is an oracle.
The remaining derivative interchange, radial harmonic classification and
equal-radius cap estimate are explicitly outside this supporting module.
-/

noncomputable section

open Set MeasureTheory
open scoped Pointwise Topology

namespace TfcTf000.NewtonAngular

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

/-- The genuine restriction of an orthogonal map to the unit sphere. -/
def sphereMap {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) : UnitSphere N ≃ₜ UnitSphere N :=
  e.toHomeomorph.subtype (fun x => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change (‖x‖ = 1) ↔ (‖e x‖ = 1)
    rw [e.norm_map])

theorem sphereMap_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : (sphereMap e θ).1 = e θ.1 := rfl

theorem sphereMap_symm_apply_coe {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (θ : UnitSphere N) : ((sphereMap e).symm θ).1 = e.symm θ.1 := rfl

private theorem angularCone_preimage {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (S : Set (UnitSphere N)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' S)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [← hxy]
    change e (r • θ.1) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' S)
    rw [e.map_smul]
    apply Set.smul_mem_smul hr
    exact ⟨sphereMap e θ, hθ, sphereMap_apply_coe e θ⟩
  · intro hx
    obtain ⟨r, hr, y, hy, hxy⟩ := Set.mem_smul.mp hx
    obtain ⟨θ, hθ, rfl⟩ := hy
    apply Set.mem_smul.mpr
    refine ⟨r, hr, e.symm θ.1, ?_, ?_⟩
    · refine ⟨(sphereMap e).symm θ, ?_, sphereMap_symm_apply_coe e θ⟩
      change sphereMap e ((sphereMap e).symm θ) ∈ S
      simpa only [Homeomorph.apply_symm_apply] using hθ
    · apply e.injective
      simpa only [e.map_smul, e.apply_symm_apply] using hxy

/-- The actual angular measure is preserved; this is not an extra hypothesis. -/
theorem sphereMap_measurePreserving {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N) :
    MeasurePreserving (sphereMap e) (angularMeasure N) (angularMeasure N) := by
  refine ⟨(sphereMap e).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (sphereMap e).measurable hS]
  change (lebesgue N).toSphere (sphereMap e ⁻¹' S) = (lebesgue N).toSphere S
  rw [Measure.toSphere_apply' _ ((sphereMap e).measurable hS),
    Measure.toSphere_apply' _ hS, angularCone_preimage]
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  rw [he.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]

theorem angular_integral_comp {N : ℕ} (e : Space N ≃ₗᵢ[ℝ] Space N)
    (f : UnitSphere N → ℝ) :
    (∫ θ, f (sphereMap e θ) ∂angularMeasure N) = ∫ θ, f θ ∂angularMeasure N :=
  (sphereMap_measurePreserving e).integral_comp (sphereMap e).measurableEmbedding f

/-- Orthogonal invariance of the literal Gamma kernel, including its null origin. -/
theorem kernel_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) : rieszKernel N 2 (e x) = rieszKernel N 2 x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  rw [rieszKernel_eq_norm_rpow hNr]
  simp only [e.norm_map]

/-- This invariance is proved for the actual angular integral. -/
theorem kernelShell_isometry {N : ℕ} (hN : 3 ≤ N) (e : Space N ≃ₗᵢ[ℝ] Space N)
    (x : Space N) (s : ℝ) : kernelShell N (e x) s = kernelShell N x s := by
  unfold kernelShell
  rw [← angular_integral_comp e (fun θ => rieszKernel N 2 (e x - s • θ.1))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun θ => by
    change rieszKernel N 2 (e x - s • (sphereMap e θ).1) = rieszKernel N 2 (x - s • θ.1)
    rw [sphereMap_apply_coe, ← e.map_smul, ← e.map_sub, kernel_isometry hN e])

/-- The source's radiality assertion follows from an actual orthogonal reflection. -/
theorem kernelShell_eq_of_norm_eq {N : ℕ} (hN : 3 ≤ N) {x y : Space N}
    (hxy : ‖x‖ = ‖y‖) (s : ℝ) : kernelShell N x s = kernelShell N y s := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    kernelShell N x s = kernelShell N (e x) s := (kernelShell_isometry hN e x s).symm
    _ = kernelShell N y s := by rw [he]

/-- Off the shell, the pole is excluded pointwise and the integrand is continuous. -/
theorem shell_integrand_continuous {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Continuous (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hne : ∀ θ : UnitSphere N, x - s • θ.1 ≠ 0 := by
    intro θ hθ
    apply hxs
    rw [sub_eq_zero.mp hθ, norm_positive_smul_sphere θ hs]
  have hz : Continuous (fun θ : UnitSphere N => x - s • θ.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  have hp : Continuous (fun θ : UnitSphere N =>
      ‖x - s • θ.1‖ ^ (2 - (N : ℝ))) :=
    hz.norm.rpow_const (fun θ => Or.inl (norm_ne_zero_iff.mpr (hne θ)))
  have heq : (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) =
      fun θ : UnitSphere N => rieszConstant N 2 * ‖x - s • θ.1‖ ^ (2 - (N : ℝ)) := by
    funext θ
    exact congrFun (rieszKernel_eq_norm_rpow hNr) (x - s • θ.1)
  rw [heq]
  exact hp.const_mul (rieszConstant N 2)

/-- Finite angular integrability is proved off the shell. Equal radii still
require the separate singular cap estimate from G1.1. -/
theorem shell_integrand_integrable {N : ℕ} (hN : 3 ≤ N) {x : Space N}
    {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ ≠ s) :
    Integrable (fun θ : UnitSphere N => rieszKernel N 2 (x - s • θ.1)) (angularMeasure N) :=
  (shell_integrand_continuous hN hs hxs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end TfcTf000.NewtonAngular
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual ball rays and their antipodal logarithmic average

F040, original shape-proof (6.3). The literal convolution uses x-r*theta,
so its positive backward ray distance is used; it is the source's forward
distance after theta -> -theta. The actual angular measure is the unchanged
Haar-to-sphere measure, including S^0 for N=1. Its antipodal invariance is
reused from the generic proved orthogonal-map theorem. Positivity, the ball
ray interval, the opposite-distance product, angular log integrability and
its exact mean are all proved. Identifying this angular mean with the actual
truncated convolution remains the next distinct integral obligation.
-/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation TfcTf000.NewtonAngular

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def antipodalSphere (N : ℕ) : UnitSphere N ≃ₜ UnitSphere N :=
  sphereMap (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N)

theorem antipodalSphere_coe {N : ℕ} (theta : UnitSphere N) :
    (antipodalSphere N theta).1 = -theta.1 := rfl

theorem unitSphere_norm {N : ℕ} (theta : UnitSphere N) : ‖theta.1‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using theta.2

/-- Distance from x to the boundary along the literal convolution ray x-r*theta. -/
def backwardRayDistance {N : ℕ} (R : ℝ) (x : Space N) (theta : UnitSphere N) : ℝ :=
  (inner ℝ x theta.1) +
    Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)

theorem interior_radius_square_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) : 0 < R ^ 2 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

theorem backwardRayDistance_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) :
    0 < backwardRayDistance R x theta := by
  have hk := interior_radius_square_pos hR hx
  have hsq : (-(inner ℝ x theta.1)) ^ 2 <
      (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by nlinarith
  have hs := Real.lt_sqrt_of_sq_lt hsq
  dsimp only [backwardRayDistance]
  linarith

theorem backwardRayDistance_product {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) :
    backwardRayDistance R x theta * backwardRayDistance R x (antipodalSphere N theta) =
      R ^ 2 - ‖x‖ ^ 2 := by
  have hk := interior_radius_square_pos hR hx
  have hq : 0 ≤ (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ x theta.1)]
  have hs := Real.sq_sqrt hq
  simp only [backwardRayDistance, antipodalSphere_coe, inner_neg_right, neg_sq]
  nlinarith

/-- A positive radial coordinate belongs to the actual translated ball
exactly until its positive ray distance. No geometric representation is assumed. -/
theorem norm_sub_smul_lt_radius_iff {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N) {r : ℝ} (hr : 0 ≤ r) :
    ‖x - r • theta.1‖ < R ↔ r < backwardRayDistance R x theta := by
  have hk := interior_radius_square_pos hR hx
  have hq : 0 ≤ (inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ x theta.1)]
  have hs := Real.sq_sqrt hq
  have hopp := backwardRayDistance_pos hR hx (antipodalSphere N theta)
  have hb : 0 < r - (inner ℝ x theta.1) +
      Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2) := by
    simp only [backwardRayDistance, antipodalSphere_coe, inner_neg_right, neg_sq] at hopp
    linarith
  have hnorm : ‖x - r • theta.1‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * r * (inner ℝ x theta.1) + r ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr, unitSphere_norm, mul_one]
    ring
  have hfactor : ‖x - r • theta.1‖ ^ 2 - R ^ 2 =
      (r - backwardRayDistance R x theta) *
        (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) := by
    rw [hnorm]
    dsimp only [backwardRayDistance]
    nlinarith [hs]
  constructor
  · intro hinside
    have hneg : (r - backwardRayDistance R x theta) *
        (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) <
        0 * (r - (inner ℝ x theta.1) + Real.sqrt ((inner ℝ x theta.1) ^ 2 + R ^ 2 - ‖x‖ ^ 2)) := by
      rw [← hfactor, zero_mul]
      nlinarith [norm_nonneg (x - r • theta.1)]
    have hsub := (mul_lt_mul_iff_of_pos_right hb).mp hneg
    linarith
  · intro hout
    have hneg := mul_lt_mul_of_pos_right (sub_neg.mpr hout) hb
    rw [zero_mul, ← hfactor] at hneg
    nlinarith [norm_nonneg (x - r • theta.1)]

theorem backwardRayDistance_gt_clearance {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) (theta : UnitSphere N)
    {delta : ℝ} (hd : 0 ≤ delta) (hdx : delta < R - ‖x‖) :
    delta < backwardRayDistance R x theta := by
  apply (norm_sub_smul_lt_radius_iff hR hx theta hd).mp
  have hsmul : ‖delta • theta.1‖ = delta := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, unitSphere_norm, mul_one]
  have hn := norm_sub_le x (delta • theta.1)
  rw [hsmul] at hn
  linarith

theorem backwardRayDistance_continuous {N : ℕ} (R : ℝ) (x : Space N) :
    Continuous (fun theta : UnitSphere N => backwardRayDistance R x theta) := by
  have hi : Continuous (fun theta : UnitSphere N => (inner ℝ x theta.1)) :=
    continuous_const.inner continuous_subtype_val
  exact hi.add (((hi.pow 2).add continuous_const).sub continuous_const).sqrt

theorem backwardRayLog_continuous {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    Continuous (fun theta : UnitSphere N => Real.log (backwardRayDistance R x theta)) :=
  (backwardRayDistance_continuous R x).log
    (fun theta => (backwardRayDistance_pos hR hx theta).ne')

theorem backwardRayLog_integrable {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    Integrable (fun theta : UnitSphere N => Real.log (backwardRayDistance R x theta))
      (angularMeasure N) :=
  (backwardRayLog_continuous hR hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The angular coefficient is the actual all-N surface measure. -/
theorem angularMeasure_mass_allN {N : ℕ} (hN : 1 ≤ N) :
    (angularMeasure N).real univ = sphereCoefficient N := by
  rw [angularMeasure, Measure.toSphere_real_apply_univ]
  simpa only [finrank_euclideanSpace_fin] using
    (sphereCoefficient_eq_dimension_ballVolume hN).symm

/-- Exact original opposite-ray log average, with actual angular integration.
The proof uses the positive distance product and proved antipodal invariance. -/
theorem backwardRayLog_average {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {x : Space N} (hx : ‖x‖ < R) :
    (∫ theta : UnitSphere N, Real.log (backwardRayDistance R x theta) ∂angularMeasure N) =
      sphereCoefficient N / 2 * Real.log (R ^ 2 - ‖x‖ ^ 2) := by
  let f : UnitSphere N → ℝ := fun theta => Real.log (backwardRayDistance R x theta)
  have hf : Integrable f (angularMeasure N) := backwardRayLog_integrable hR hx
  have hcont : Continuous (fun theta => f (antipodalSphere N theta)) :=
    (backwardRayLog_continuous hR hx).comp (antipodalSphere N).continuous
  have hfc : Integrable (fun theta => f (antipodalSphere N theta)) (angularMeasure N) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinv : (∫ theta, f (antipodalSphere N theta) ∂angularMeasure N) =
      ∫ theta, f theta ∂angularMeasure N :=
    angular_integral_comp (LinearIsometryEquiv.neg ℝ : Space N ≃ₗᵢ[ℝ] Space N) f
  have hpair (theta : UnitSphere N) :
      f theta + f (antipodalSphere N theta) = Real.log (R ^ 2 - ‖x‖ ^ 2) := by
    dsimp only [f]
    rw [← Real.log_mul (backwardRayDistance_pos hR hx theta).ne'
      (backwardRayDistance_pos hR hx (antipodalSphere N theta)).ne',
      backwardRayDistance_product hR hx]
  have hsum : (∫ theta, f theta ∂angularMeasure N) +
      (∫ theta, f (antipodalSphere N theta) ∂angularMeasure N) =
      sphereCoefficient N * Real.log (R ^ 2 - ‖x‖ ^ 2) := by
    rw [← integral_add hf hfc]
    calc
      _ = ∫ _theta : UnitSphere N, Real.log (R ^ 2 - ‖x‖ ^ 2) ∂angularMeasure N :=
        integral_congr_ae (Filter.Eventually.of_forall hpair)
      _ = _ := by rw [integral_const, smul_eq_mul, angularMeasure_mass_allN hN]
  rw [hinv] at hsum
  dsimp only [f] at hsum ⊢
  linarith

/-- The source's eventual finite-part expression is strictly decreasing in
radius inside the ball; its actual integral identification is separate. -/
theorem ball_log_expression_strict {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) (hy : ‖y‖ < R) :
    firstCoefficient N + Real.log (R ^ 2 - ‖y‖ ^ 2) / 2 <
      firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hky := interior_radius_square_pos hR hy
  have hless : R ^ 2 - ‖y‖ ^ 2 < R ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hl := Real.log_lt_log hky hless
  linarith

end TfcTf000.AlphaZero
end
end
end

-- Conjectures.Tfc.Tf039.AlphaZeroBallFinitePart
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual interior ball finite-part convolution

F040, original (6.2)-(6.3). The truncated singular row is proved integrable
by its literal cutoff and finite ball support. The existing actual polar
pullback and Fubini give the angular-first integral; the scalar radial row
is the proved integral of 1/r between the cutoff and the actual ray distance.
Opposite rays, including the actual S^0 measure, then give the source's
explicit logarithmic finite part. No representation or convergence oracle
is used. The interior indicator trial and its pairing/restoration remain
separate consumers of this formula.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

open TfcTf000.NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def cutoffBallIntegrand (N : ℕ) (R delta : ℝ) (x : Space N) : Profile N :=
  {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R}.indicator
    (fun z => ‖z‖ ^ (-(N : ℝ)))

def cutoffBallIntegral (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  ∫ z, cutoffBallIntegrand N R delta x z ∂lebesgue N

def ballFinitePart (N : ℕ) (R delta : ℝ) (x : Space N) : ℝ :=
  firstCoefficient N * TfcTf000.ballIndicator N R x +
    (cutoffBallIntegral N R delta x - sphereCoefficient N * Real.log (1 / delta) *
      TfcTf000.ballIndicator N R x) / sphereCoefficient N

theorem cutoffBallIntegrand_measurable (N : ℕ) (R delta : ℝ) (x : Space N) :
    Measurable (cutoffBallIntegrand N R delta x) := by
  have hS : MeasurableSet {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)
  exact (measurable_norm.pow_const _).indicator hS

/-- The cutoff is positive and the literal translated ball has finite support;
these facts pay whole-row integrability before the polar change of variables. -/
theorem cutoffBallIntegrand_integrable {N : ℕ} {R delta : ℝ} (hd : 0 < delta)
    (x : Space N) : Integrable (cutoffBallIntegrand N R delta x) (lebesgue N) := by
  let C : ℝ := delta ^ (-(N : ℝ))
  let L : ℝ := ‖x‖ + R + 1
  have hC : 0 ≤ C := Real.rpow_nonneg hd.le _
  have hmajor : Integrable (fun z => C * TfcTf000.ballIndicator N L z) (lebesgue N) :=
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 L)).const_mul C
  apply hmajor.mono' (cutoffBallIntegrand_measurable N R delta x).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  by_cases hz : delta < ‖z‖ ∧ ‖x - z‖ < R
  · have htriangle : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc
        _ = ‖x - (x - z)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hzL : z ∈ Metric.ball (0 : Space N) L := by
      simp only [Metric.mem_ball, dist_zero_right]
      dsimp only [L]
      linarith
    have hpower : ‖z‖ ^ (-(N : ℝ)) ≤ C :=
      Real.rpow_le_rpow_of_nonpos hd hz.1.le (neg_nonpos.mpr (Nat.cast_nonneg N))
    have hS : z ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = ‖z‖ ^ (-(N : ℝ)) :=
      indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      TfcTf000.ballIndicator, indicator_of_mem hzL, mul_one]
    exact hpower
  · have hb : 0 ≤ TfcTf000.ballIndicator N L z := by
      by_cases hzb : z ∈ Metric.ball (0 : Space N) L
      · simp only [TfcTf000.ballIndicator, indicator_of_mem hzb, zero_le_one]
      · simp only [TfcTf000.ballIndicator, indicator_of_notMem hzb, le_refl]
    have hS : z ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hz
    have hc : cutoffBallIntegrand N R delta x z = 0 :=
      indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
    rw [hc, norm_zero]
    exact mul_nonneg hC hb

/-- Binding to the literal source cutoff convolution, including the unchanged
open cutoff and actual translated ball indicator. -/
theorem cutoffBallIntegral_eq_literal (N : ℕ) (R delta : ℝ) (x : Space N) :
    cutoffBallIntegral N R delta x =
      ∫ z in {z : Space N | delta < ‖z‖},
        ‖z‖ ^ (-(N : ℝ)) * TfcTf000.ballIndicator N R (x - z) ∂lebesgue N := by
  rw [cutoffBallIntegral, ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hd : delta < ‖z‖ <;> by_cases hb : ‖x - z‖ < R <;>
    simp [cutoffBallIntegral, cutoffBallIntegrand, TfcTf000.ballIndicator,
      Metric.mem_ball, dist_zero_right, hd, hb]

private theorem integral_radial_weight (n : ℕ) (g : ℝ → ℝ) :
    (∫ s : Ioi (0 : ℝ), g s ∂Measure.volumeIoiPow n) =
      ∫ s in Ioi (0 : ℝ), s ^ n * g s := by
  unfold Measure.volumeIoiPow
  change (∫ s : Ioi (0 : ℝ), g s
      ∂(volume.comap Subtype.val).withDensity
        (fun s => (Real.toNNReal (s.1 ^ n) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const n).real_toNNReal]
  calc
    (∫ s : Ioi (0 : ℝ), Real.toNNReal (s.1 ^ n) • g s
        ∂volume.comap Subtype.val) =
        ∫ s : Ioi (0 : ℝ), s.1 ^ n * g s ∂volume.comap Subtype.val := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun s => by
        change Real.toNNReal (s.1 ^ n) • g s.1 = s.1 ^ n * g s.1
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.2.out.le n), smul_eq_mul])
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun s => s ^ n * g s)

/-- The paid polar pullback is integrated in the angular-first order needed
for the actual nonradial translated cutoff row. -/
theorem integral_eq_angular_polar {N : ℕ} (hN : 1 ≤ N) {f : Profile N}
    (hf : Integrable f (lebesgue N)) :
    (∫ z, f z ∂lebesgue N) =
      ∫ theta : UnitSphere N,
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f (r • theta.1)) ∂angularMeasure N := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hprod := polar_integrable hN hf
  calc
    (∫ z, f z ∂lebesgue N) =
        ∫ z : ({(0 : Space N)}ᶜ : Set (Space N)), f z
          ∂(lebesgue N).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫ z, polarIntegrand N f z
          ∂(angularMeasure N).prod (Measure.volumeIoiPow (N - 1)) := by
      have h := (lebesgue N).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd (Space N)).measurableEmbedding (polarIntegrand N f)
      simpa only [polarIntegrand, Function.comp_def, Homeomorph.symm_apply_apply,
        angularMeasure, finrank_euclideanSpace_fin] using h
    _ = ∫ theta : UnitSphere N, (∫ r : Ioi (0 : ℝ),
          f (r.1 • theta.1) ∂Measure.volumeIoiPow (N - 1)) ∂angularMeasure N := by
      simpa only [polarIntegrand_apply] using integral_prod (polarIntegrand N f) hprod
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun theta =>
        integral_radial_weight (N - 1) (fun r => f (r • theta.1))

theorem cutoffBall_radial_row {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) (theta : UnitSphere N) :
    (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1)) =
      Real.log (backwardRayDistance R x theta) - Real.log delta := by
  let d := backwardRayDistance R x theta
  have hdpos : 0 < d := backwardRayDistance_pos hR hx theta
  have hdd : delta < d := backwardRayDistance_gt_clearance hR hx theta hd.le hdx
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change r ^ (N - 1) * cutoffBallIntegrand N R delta x (r • theta.1) =
        (Ioo delta d).indicator (fun r : ℝ => r⁻¹) r
      have hrpos : 0 < r := hr
      have hn := norm_positive_smul_sphere theta hrpos
      have hball := norm_sub_smul_lt_radius_iff hR hx theta hrpos.le
      by_cases hcut : r ∈ Ioo delta d
      · have hδ : delta < ‖r • theta.1‖ := by rw [hn]; exact hcut.1
        have hB : ‖x - r • theta.1‖ < R := hball.mpr hcut.2
        have hS : r • theta.1 ∈ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hδ, hB⟩
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) =
            ‖r • theta.1‖ ^ (-(N : ℝ)) :=
          indicator_of_mem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        rw [hc, hn, indicator_of_mem hcut]
        rw [← Real.rpow_natCast, Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
        convert Real.rpow_neg_one r using 1 <;> ring
      · have hnot : ¬(delta < ‖r • theta.1‖ ∧ ‖x - r • theta.1‖ < R) := by
          intro h
          apply hcut
          exact ⟨by simpa only [hn] using h.1, hball.mp h.2⟩
        have hS : r • theta.1 ∉ {z : Space N | delta < ‖z‖ ∧ ‖x - z‖ < R} := hnot
        have hc : cutoffBallIntegrand N R delta x (r • theta.1) = 0 :=
          indicator_of_notMem hS (fun z : Space N => ‖z‖ ^ (-(N : ℝ)))
        simp only [hc, indicator_of_notMem hcut, mul_zero]
    _ = ∫ r in Ioo delta d, r⁻¹ := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hsub : Ioo delta d ⊆ Ioi (0 : ℝ) := fun r hr => hd.trans hr.1
      rw [inter_eq_right.mpr hsub]
    _ = Real.log (d / delta) := by
      have h := integral_inv_of_pos hd hdpos
      rw [intervalIntegral.integral_of_le hdd.le, integral_Ioc_eq_integral_Ioo] at h
      exact h
    _ = _ := Real.log_div hdpos.ne' hd.ne'

/-- Exact actual cutoff row, obtained only after its whole-space integrability,
the actual polar map and radial log integral have been paid. -/
theorem cutoffBallIntegral_exact {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    cutoffBallIntegral N R delta x =
      sphereCoefficient N * (Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 - Real.log delta) := by
  rw [cutoffBallIntegral, integral_eq_angular_polar hN (cutoffBallIntegrand_integrable hd x)]
  calc
    _ = ∫ theta : UnitSphere N,
        (Real.log (backwardRayDistance R x theta) - Real.log delta) ∂angularMeasure N :=
      integral_congr_ae (Eventually.of_forall (cutoffBall_radial_row hN hR hd hx hdx))
    _ = _ := by
      rw [integral_sub (backwardRayLog_integrable hR hx) (integrable_const _),
        integral_const, smul_eq_mul, backwardRayLog_average hN hR hx,
        angularMeasure_mass_allN hN]
      ring

/-- The source's actual finite-part convolution has the explicit all-N
interior log value, already constant for every sufficiently small cutoff. -/
theorem ballFinitePart_interior {N : ℕ} (hN : 1 ≤ N) {R delta : ℝ}
    (hR : 0 < R) (hd : 0 < delta) {x : Space N} (hx : ‖x‖ < R)
    (hdx : delta < R - ‖x‖) :
    ballFinitePart N R delta x = firstCoefficient N + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2 := by
  have hB : x ∈ Metric.ball (0 : Space N) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  simp only [ballFinitePart, TfcTf000.ballIndicator, indicator_of_mem hB, mul_one,
    cutoffBallIntegral_exact hN hR hd hx hdx, one_div, Real.log_inv]
  field_simp [(sphereCoefficient_pos hN).ne']
  <;> ring

end TfcTf000.AlphaZero
end
end

end TF075Prior
