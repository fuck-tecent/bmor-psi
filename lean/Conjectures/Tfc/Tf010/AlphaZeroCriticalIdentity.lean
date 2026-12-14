import Conjectures.Tfc.Tf010.AlphaZeroCorrelationIntegral
import Conjectures.Tfc.Tf010.AlphaZeroInteractionBounds
import Conjectures.Tfc.Tf010.AlphaZeroPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Critical source (3.3): the actual NEGATIVE near translation correction

F040, original shape-proof Section 3. The bare near/far powers are defined
also at alpha=0; they are never obtained there by division by the vanishing
Gamma coefficient. At positive original alpha the exact coefficient is
bound to these kernels. Actual L2 plus the paid pair-integrability criterion
provides all finite integrals. The generic real-density identity applies to
signed legal trials once their criterion is paid. Its original-ground
consumer pays that criterion from the full original admissible domain and
derives the critical unit density mass. No first-order limit, logarithmic
regularity, limsup, state convergence or improving trial is an input.
This identity alone does not prove critical uniform separation.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalNearKernel (N : ℕ) (alpha : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) 1).indicator (fun z => ‖z‖ ^ (alpha - (N : ℝ)))

def criticalFarKernel (N : ℕ) (alpha : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) 1)ᶜ.indicator (fun z => ‖z‖ ^ (alpha - (N : ℝ)))

def nearTranslationIntegral {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ :=
  ∫ z, criticalNearKernel N alpha z * translationError rho z ∂lebesgue N

def farCorrelationIntegral {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ :=
  ∫ z, criticalFarKernel N alpha z * correlation rho z ∂lebesgue N

def criticalForm {N : ℕ} (rho : Profile N) : ℝ :=
  firstCoefficient N * massL2 rho - nearTranslationIntegral 0 rho / (2 * sphereCoefficient N) +
    farCorrelationIntegral 0 rho / sphereCoefficient N

theorem rieszNear_eq_coefficient_raw {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ)) :
    rieszNearKernel N alpha = fun z => rieszConstant N alpha * criticalNearKernel N alpha z := by
  funext z
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · simp only [rieszNearKernel, criticalNearKernel, indicator_of_mem hz,
      congrFun (rieszKernel_eq_norm_rpow haN) z]
  · simp only [rieszNearKernel, criticalNearKernel, indicator_of_notMem hz, mul_zero]

theorem rieszFar_eq_coefficient_raw {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ)) :
    rieszFarKernel N alpha = fun z => rieszConstant N alpha * criticalFarKernel N alpha z := by
  funext z
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · simp only [rieszFarKernel, criticalFarKernel, indicator_of_mem hz,
      congrFun (rieszKernel_eq_norm_rpow haN) z]
  · simp only [rieszFarKernel, criticalFarKernel, indicator_of_notMem hz, mul_zero]

/-- This comparison is only used at positive original alpha. The genuine
bare critical kernel at zero is retained separately. -/
theorem criticalFarKernel_eq_rawFarKernel {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    criticalFarKernel N alpha = rawFarKernel N alpha := by
  funext z
  rw [rawFarKernel, congrFun (rieszFar_eq_coefficient_raw haN) z]
  rw [← mul_assoc, inv_mul_cancel₀ (rieszConstant_pos ha haN).ne', one_mul]

private theorem criticalNearKernel_eq_inverse_near {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    criticalNearKernel N alpha = fun z => (rieszConstant N alpha)⁻¹ * rieszNearKernel N alpha z := by
  funext z
  rw [congrFun (rieszNear_eq_coefficient_raw haN) z]
  rw [← mul_assoc, inv_mul_cancel₀ (rieszConstant_pos ha haN).ne', one_mul]

theorem criticalNearKernel_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    Integrable (criticalNearKernel N alpha) (lebesgue N) := by
  rw [criticalNearKernel_eq_inverse_near ha haN]
  exact (rieszNear_integrable hN ha haN).const_mul _

theorem criticalNearKernel_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ z, criticalNearKernel N alpha z ∂lebesgue N) =
      (rieszConstant N alpha)⁻¹ * kernelMassFactor N alpha := by
  rw [criticalNearKernel_eq_inverse_near ha haN, integral_const_mul,
    rieszNear_integral hN ha haN]

theorem nearTranslation_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    Integrable (fun z => criticalNearKernel N alpha z * translationError rho z) (lebesgue N) := by
  have hK := criticalNearKernel_integrable hN ha haN
  have hC := weighted_correlation_integrable (pairIntegrable_L2_L1 hrho hK)
  apply ((hK.const_mul (2 * massL2 rho)).sub (hC.const_mul 2)).congr
  exact Eventually.of_forall fun z => by
    change (2 * massL2 rho) * criticalNearKernel N alpha z -
        2 * (criticalNearKernel N alpha z * correlation rho z) =
      criticalNearKernel N alpha z * translationError rho z
    rw [translationError_eq hrho z]
    ring

/-- The near contribution is finite and nonnegative for each original
positive alpha, with its actual raw-power definition. -/
theorem nearTranslationIntegral_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N) :
    0 ≤ nearTranslationIntegral alpha rho := by
  apply integral_nonneg
  intro z
  have hK : 0 ≤ criticalNearKernel N alpha z := by
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simpa only [criticalNearKernel, indicator_of_mem hz] using Real.rpow_nonneg (norm_nonneg z) _
    · simp only [criticalNearKernel, indicator_of_notMem hz, le_refl]
  exact mul_nonneg hK (massL2_nonneg _)

private theorem near_correlation_identity {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    (∫ z, rieszNearKernel N alpha z * correlation rho z ∂lebesgue N) =
      kernelMassFactor N alpha * massL2 rho - rieszConstant N alpha / 2 * nearTranslationIntegral alpha rho := by
  have hK := criticalNearKernel_integrable hN ha haN
  have hE := nearTranslation_integrable hN ha haN hrho
  have hraw : (∫ z, criticalNearKernel N alpha z * correlation rho z ∂lebesgue N) =
      massL2 rho * (∫ z, criticalNearKernel N alpha z ∂lebesgue N) - nearTranslationIntegral alpha rho / 2 := by
    calc
      _ = ∫ z, massL2 rho * criticalNearKernel N alpha z -
          (criticalNearKernel N alpha z * translationError rho z) / 2 ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change criticalNearKernel N alpha z * correlation rho z =
            massL2 rho * criticalNearKernel N alpha z -
              criticalNearKernel N alpha z * translationError rho z / 2
          rw [correlation_eq_error hrho z]
          ring
      _ = _ := by
        rw [integral_sub (hK.const_mul (massL2 rho)) (hE.div_const 2),
          integral_const_mul, integral_div]
        rfl
  calc
    _ = rieszConstant N alpha * (∫ z, criticalNearKernel N alpha z * correlation rho z ∂lebesgue N) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change rieszNearKernel N alpha z * correlation rho z =
          rieszConstant N alpha * (criticalNearKernel N alpha z * correlation rho z)
        rw [congrFun (rieszNear_eq_coefficient_raw haN) z]
        ring
    _ = _ := by
      rw [hraw, criticalNearKernel_integral hN ha haN]
      field_simp [(rieszConstant_pos ha haN).ne']
      <;> ring

/-- Exact source (3.3) for a real L2 density whose actual signed pair is
integrable. Original states pay this criterion in the public consumer below. -/
theorem pairEnergy_first_order_identity {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N))
    (hint : Integrable (pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N))) :
    Integrable (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N) ∧
    (pairEnergy (rieszKernel N alpha) rho rho - massL2 rho) / alpha =
      ((kernelMassFactor N alpha - 1) / alpha) * massL2 rho -
        (rieszConstant N alpha / (2 * alpha)) * nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * farCorrelationIntegral alpha rho := by
  have hfull := weighted_correlation_integrable hint
  have hnear := weighted_correlation_integrable
    (pairIntegrable_L2_L1 hrho (rieszNear_integrable hN ha haN))
  have hfar : Integrable (fun z => rieszFarKernel N alpha z * correlation rho z) (lebesgue N) := by
    apply (hfull.sub hnear).congr
    exact Eventually.of_forall fun z => by
      change rieszKernel N alpha z * correlation rho z -
        rieszNearKernel N alpha z * correlation rho z = rieszFarKernel N alpha z * correlation rho z
      rw [congrFun (rieszKernel_eq_near_add_far N alpha) z]
      ring
  have hrawfar : Integrable (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N) := by
    apply (hfar.const_mul (rieszConstant N alpha)⁻¹).congr
    exact Eventually.of_forall fun z => by
      change (rieszConstant N alpha)⁻¹ * (rieszFarKernel N alpha z * correlation rho z) =
        criticalFarKernel N alpha z * correlation rho z
      rw [congrFun (rieszFar_eq_coefficient_raw haN) z]
      field_simp [(rieszConstant_pos ha haN).ne']
  have hfarI : (∫ z, rieszFarKernel N alpha z * correlation rho z ∂lebesgue N) =
      rieszConstant N alpha * farCorrelationIntegral alpha rho := by
    rw [farCorrelationIntegral, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change rieszFarKernel N alpha z * correlation rho z =
        rieszConstant N alpha * (criticalFarKernel N alpha z * correlation rho z)
      rw [congrFun (rieszFar_eq_coefficient_raw haN) z]
      ring
  have hsplit : pairEnergy (rieszKernel N alpha) rho rho =
      (∫ z, rieszNearKernel N alpha z * correlation rho z ∂lebesgue N) +
      (∫ z, rieszFarKernel N alpha z * correlation rho z ∂lebesgue N) := by
    rw [pairEnergy_eq_correlation hint, ← integral_add hnear hfar]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change rieszKernel N alpha z * correlation rho z =
        rieszNearKernel N alpha z * correlation rho z + rieszFarKernel N alpha z * correlation rho z
      rw [congrFun (rieszKernel_eq_near_add_far N alpha) z]
      change (rieszNearKernel N alpha z + rieszFarKernel N alpha z) * correlation rho z =
        rieszNearKernel N alpha z * correlation rho z + rieszFarKernel N alpha z * correlation rho z
      ring
  refine ⟨hrawfar, ?_⟩
  rw [hsplit, near_correlation_identity hN ha haN hrho, hfarI]
  field_simp [ha.ne']
  <;> ring

/-- Genuine original critical states supply all finite-integral and unit
mass inputs. The negative sign survives unchanged in the original equation. -/
theorem ground_critical_first_order_identity {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : params.q = 2 * params.p) :
    let rho := absPow params.p (normalizedProfile params u)
    Integrable (fun z => criticalNearKernel params.N params.alpha z * translationError rho z)
      (lebesgue params.N) ∧
    Integrable (fun z => criticalFarKernel params.N params.alpha z * correlation rho z)
      (lebesgue params.N) ∧
    (interaction params (normalizedProfile params u) - 1) / params.alpha =
      (kernelMassFactor params.N params.alpha - 1) / params.alpha -
        (rieszConstant params.N params.alpha / (2 * params.alpha)) * nearTranslationIntegral params.alpha rho +
        (rieszConstant params.N params.alpha / params.alpha) * farCorrelationIntegral params.alpha rho := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hw := normalizedProfile_admissible hp had hnz
  have hrho := (ground_normalized_density_data hu hq.ge).1
  have hint : Integrable (pairIntegrand (rieszKernel params.N params.alpha)
      (absPow params.p (normalizedProfile params u)) (absPow params.p (normalizedProfile params u)))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (hw.coulomb_integrable hp).congr (Eventually.of_forall fun z => by
      change absPow params.p (normalizedProfile params u) z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p (normalizedProfile params u) z.2) =
        absPow params.p (normalizedProfile params u) z.1 * rieszKernel params.N params.alpha (z.1 - z.2) *
          absPow params.p (normalizedProfile params u) z.2
      ring)
  have hidentity := pairEnergy_first_order_identity hp.1 hp.alpha_pos hp.alpha_lt_N hrho hint
  have hM := (ground_critical_density_moments hu hq).2
  have hD : interaction params (normalizedProfile params u) =
      pairEnergy (rieszKernel params.N params.alpha)
        (absPow params.p (normalizedProfile params u)) (absPow params.p (normalizedProfile params u)) :=
    interaction_eq_pairEnergy hp hw
  refine ⟨nearTranslation_integrable hp.1 hp.alpha_pos hp.alpha_lt_N hrho, hidentity.1, ?_⟩
  rw [← hD, hM, mul_one] at hidentity
  exact hidentity.2

end TfcTf000.AlphaZero
