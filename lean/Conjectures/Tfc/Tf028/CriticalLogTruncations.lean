import Conjectures.Tfc.Tf028.CriticalLogSupremum
import Conjectures.Tfc.Tf028.CriticalProfileTruncations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine full L1/Lbeta raw-energy truncation passage

F045 / TF028, original Section 1. The existing actual ball/height truncations
and every-positive-power DCT are reused unchanged. The full-class raw pair is
an actual integrable singular majorant from the original root/domain bridge.
Product AE projections and literal bounds pay genuine raw-energy convergence.
The changed L1/Lbeta input includes every beta>1 below two, without a density
L2, support, radiality, height, ground or supplied convergence premise.

The generic Gamma identity is an integral identity, with genuine finiteness
paid separately by the consumers. No attainment or original existence follows
from this supporting classical approximation passage alone.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The literal original Gamma factor identifies the two density integrals. -/
theorem rieszDensityEnergy_eq_gamma_raw {N : ℕ} (epsilon : ℝ) (f : Profile N) :
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) f =
      rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon f := by
  change AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon)) f f = _
  calc
    _ = ∫ z, rieszConstant N ((N : ℝ) - epsilon) *
        AlphaZero.pairIntegrand (rawRieszKernel N epsilon) f f z
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp only [AlphaZero.pairIntegrand, rieszKernel_eq_gamma_raw]
      ring
    _ = _ := integral_const_mul _ _

/-- A bounded compact density has a true finite raw singular product. -/
theorem bounded_compact_raw_pair_integrable {N : ℕ} (hN : 1 ≤ N)
    {epsilon B R : ℝ} (he : 0 < epsilon) (heN : epsilon < (N : ℝ))
    {f : Profile N} (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (AlphaZero.pairIntegrand (rawRieszKernel N epsilon) f f)
      ((lebesgue N).prod (lebesgue N)) := by
  have ha : 0 < (N : ℝ) - epsilon := sub_pos.mpr heN
  have haN : (N : ℝ) - epsilon < (N : ℝ) := sub_lt_self _ he
  have hi := CriticalProfile.riesz_pair_integrable_of_memLp_one_two hN ha haN
    (Eventually.of_forall fun x => (hB x).1)
    (CriticalProfile.bounded_compact_memLp hm hB hR 1)
    (CriticalProfile.bounded_compact_memLp hm hB hR 2)
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) := rieszConstant_pos ha haN
  apply (hi.const_mul (rieszConstant N ((N : ℝ) - epsilon))⁻¹).congr
  apply Eventually.of_forall
  intro z
  simp only [AlphaZero.pairIntegrand, rieszKernel_eq_gamma_raw]
  field_simp [hGamma.ne'] <;> ring

/-- Full original class finiteness pays the actual singular product DCT. -/
theorem DensityClass.densityTruncation_rawDensityEnergy_tendsto
    {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    Tendsto (fun j => rawDensityEnergy epsilon
      (CriticalProfile.densityTruncation rho j)) atTop
      (𝓝 (rawDensityEnergy epsilon rho)) := by
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hI := hrho.raw_pair_integrable hN hb he heN hedual
  have hjI (j : ℕ) : Integrable (AlphaZero.pairIntegrand (rawRieszKernel N epsilon)
      (CriticalProfile.densityTruncation rho j) (CriticalProfile.densityTruncation rho j))
      ((lebesgue N).prod (lebesgue N)) :=
    bounded_compact_raw_pair_integrable hN he heN
      (CriticalProfile.densityTruncation_measurable hrho.memLp_one.aestronglyMeasurable j)
      (CriticalProfile.densityTruncation_bounds rho j)
      (CriticalProfile.densityTruncation_zero_exterior rho j)
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hbound (j : ℕ) : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)),
      ‖AlphaZero.pairIntegrand (rawRieszKernel N epsilon)
        (CriticalProfile.densityTruncation rho j) (CriticalProfile.densityTruncation rho j) z‖ ≤
      AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho z := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    have hz1' : 0 ≤ rho z.1 := hz1
    have hz2' : 0 ≤ rho z.2 := hz2
    have hk : 0 ≤ rawRieszKernel N epsilon (z.1 - z.2) := rawRieszKernel_nonneg N epsilon _
    have ht1 := (CriticalProfile.densityTruncation_bounds rho j z.1).1
    have ht2 := (CriticalProfile.densityTruncation_bounds rho j z.2).1
    have hpair : 0 ≤ AlphaZero.pairIntegrand (rawRieszKernel N epsilon)
        (CriticalProfile.densityTruncation rho j) (CriticalProfile.densityTruncation rho j) z :=
      mul_nonneg (mul_nonneg ht1 hk) ht2
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    change CriticalProfile.densityTruncation rho j z.1 * rawRieszKernel N epsilon (z.1 - z.2) *
      CriticalProfile.densityTruncation rho j z.2 ≤
        rho z.1 * rawRieszKernel N epsilon (z.1 - z.2) * rho z.2
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (CriticalProfile.densityTruncation_le hz1' j) hk)
      (CriticalProfile.densityTruncation_le hz2' j) ht2 (mul_nonneg hz1' hk)
  have hpoint : ∀ᵐ z ∂((lebesgue N).prod (lebesgue N)), Tendsto
      (fun j => AlphaZero.pairIntegrand (rawRieszKernel N epsilon)
        (CriticalProfile.densityTruncation rho j) (CriticalProfile.densityTruncation rho j) z) atTop
      (𝓝 (AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho z)) := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    have hz1' : 0 ≤ rho z.1 := hz1
    have hz2' : 0 ≤ rho z.2 := hz2
    exact ((CriticalProfile.densityTruncation_point_tendsto hz1').mul_const
      (rawRieszKernel N epsilon (z.1 - z.2))).mul
        (CriticalProfile.densityTruncation_point_tendsto hz2')
  exact tendsto_integral_of_dominated_convergence
    (AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

/-- Both original unit moments and the actual raw interaction of EVERY
full nonradial density are approached by the literal existing truncations. -/
theorem DensityClass.densityTruncation_moments_rawEnergy
    {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    Tendsto (fun j => localLq 1 (CriticalProfile.densityTruncation rho j))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun j => localLq beta (CriticalProfile.densityTruncation rho j))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun j => rawDensityEnergy epsilon
      (CriticalProfile.densityTruncation rho j)) atTop
      (𝓝 (rawDensityEnergy epsilon rho)) := by
  have h1 : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho.memLp_one
  have hA := CriticalProfile.densityTruncation_power_tendsto
    (by norm_num : (0 : ℝ) < 1) hrho.nonnegative h1
  have hB := CriticalProfile.densityTruncation_power_tendsto
    (zero_lt_one.trans hb) hrho.nonnegative hrho.memLp_beta
  have hAunit : localLq 1 rho = 1 := by
    calc
      _ = ∫ x, rho x ∂lebesgue N := by
        apply integral_congr_ae
        filter_upwards [hrho.nonnegative] with x hx
        have hx' : 0 ≤ rho x := hx
        change |rho x| ^ (1 : ℝ) = rho x
        rw [Real.rpow_one, abs_of_nonneg hx']
      _ = 1 := hrho.mass
  rw [hAunit] at hA
  rw [hrho.beta_moment] at hB
  exact ⟨hA, hB, hrho.densityTruncation_rawDensityEnergy_tendsto hN hb he hedual⟩

end TfcTf000.CriticalLog
