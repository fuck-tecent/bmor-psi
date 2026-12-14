import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack05
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack09
import Conjectures.Tfc.Tf008.Pack10

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The legal ball's genuine alpha-zero interaction limit

F040, shape-proof Sections 2 and 3.3 and the admitted direct near/far
adaptation. The original parameter interval is proved admissible. The
literal volume-one ball, actual correlation continuity and exact cutoff
mass give the lower limit; the proved fixed far envelope gives the upper
limit. The Gamma-Riesz interaction, not an auxiliary kernel, tends to one.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def zeroParameters (N : ℕ) (p q alpha : ℝ) : Parameters := ⟨N, alpha, p, q⟩

/-- The exact original parameter domain holds on the fixed source window,
including q=2p and every p>1. -/
theorem zeroParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p q alpha : ℝ}
    (hp : 1 < p) (hq : 2 * p ≤ q) (ha : 0 < alpha)
    (hsmall : alpha ≤ alphaZeroWindow N p) :
    (zeroParameters N p q alpha).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have haN := hsmall.trans_lt (alphaZeroWindow_lt_N hN hp)
  have hac := hsmall.trans_lt (alphaZeroWindow_lt_critical hN hp)
  have hqpos : 0 < q := by linarith
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [div_lt_iff₀ hn]
    nlinarith
  · rw [div_lt_iff₀ (add_pos hn ha)]
    nlinarith [mul_pos ha hqpos, mul_nonneg hn.le (sub_nonneg.mpr hq)]

theorem ballTrial_nonnegativeAE (N : ℕ) : NonnegativeAE (ballTrial N) :=
  Eventually.of_forall fun x => (ballTrial_bounds N x).1

/-- The full original pair lower bound is paid for the actual legal trial. -/
theorem ballTrial_interaction_ge_cutoff_floor {params : Parameters}
    (hp : params.IsAdmissible) {R b : ℝ} (hR : 0 < R)
    (hfloor : ∀ z ∈ Metric.ball (0 : Space params.N) R, b ≤ correlation (ballTrial params.N) z) :
    b * (R ^ params.alpha * kernelMassFactor params.N params.alpha) ≤
      interaction params (ballTrial params.N) := by
  have had := ballTrial_admissible params
  have hi : Integrable (pairIntegrand (rieszKernel params.N params.alpha)
      (ballTrial params.N) (ballTrial params.N))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
    have hfull : Integrable (fun z : Space params.N × Space params.N =>
        ballTrial params.N z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * ballTrial params.N z.2))
        ((lebesgue params.N).prod (lebesgue params.N)) := by
      simpa only [ballTrial_absPow hp.p_pos] using had.coulomb_integrable hp
    exact hfull.congr (Eventually.of_forall fun z => by
      change ballTrial params.N z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * ballTrial params.N z.2) =
        ballTrial params.N z.1 * rieszKernel params.N params.alpha (z.1 - z.2) * ballTrial params.N z.2
      ring)
  rw [interaction_eq_pairEnergy hp had, ballTrial_absPow hp.p_pos]
  exact pairEnergy_ge_cutoff_floor hp.1 hp.alpha_pos hp.alpha_lt_N hR
    (ballTrial_nonnegativeAE params.N) hi hfloor

/-- The actual upper envelope for the volume-one trial uses no supplied
interaction constant or HLS limit. -/
theorem ballTrial_interaction_upper {N : ℕ} (hN : 1 ≤ N) {p q alpha : ℝ}
    (hp : 1 < p) (hq : 2 * p ≤ q) (ha : 0 < alpha)
    (hsmall : alpha ≤ alphaZeroWindow N p) :
    interaction (zeroParameters N p q alpha) (ballTrial N) ≤
      kernelMassFactor N alpha + rieszConstant N alpha * farCost N p (alphaZeroWindow N p) := by
  have hparams := zeroParameters_isAdmissible hN hp hq ha hsmall
  have h := normalized_interaction_upper hparams (ballTrial_admissible (zeroParameters N p q alpha))
    hq (ballTrial_massL2 hN) (ballTrial_localLq hN hparams.q_pos)
    (alphaZeroWindow_pos hN hp) (alphaZeroWindow_lt_N hN hp)
    (alphaZeroWindow_lt_critical hN hp) hsmall
  simpa only [zeroParameters, ballTrial_absPow (zero_lt_one.trans hp), ballTrial_massL2 hN, mul_one] using h

theorem alphaZero_upperEnvelope_tendsto {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    Tendsto (fun alpha : ℝ => kernelMassFactor N alpha +
      rieszConstant N alpha * farCost N p (alphaZeroWindow N p))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hm := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hc := (rieszConstant_tendsto_zero hN).mul_const (farCost N p (alphaZeroWindow N p))
  simpa only [zero_mul, add_zero] using hm.add hc

/-- The source lower trial limit is a theorem about the literal original
Gamma-Riesz interaction, derived from its actual correlation and integrals. -/
theorem ballTrial_interaction_tendsto {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hq : 2 * p ≤ q) :
    Tendsto (fun alpha : ℝ => interaction (zeroParameters N p q alpha) (ballTrial N))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hsmall : ∀ᶠ alpha : ℝ in 𝓝[>] 0, alpha ≤ alphaZeroWindow N p :=
    ((eventually_lt_nhds (alphaZeroWindow_pos hN hp)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.le
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let e : ℝ := (1 - b) / 2
    have he : 0 < e := by dsimp only [e]; linarith
    have hbe : b < 1 - e := by dsimp only [e]; linarith
    have hcorr : ∀ᶠ z : Space N in 𝓝 0, 1 - e < correlation (ballTrial N) z :=
      (ballTrial_correlation_tendsto_zero hN).eventually (eventually_gt_nhds (by linarith : 1 - e < 1))
    obtain ⟨R, hR, hfloor⟩ := Metric.eventually_nhds_iff_ball.mp hcorr
    have hcut : Tendsto (fun alpha : ℝ => (1 - e) *
        (∫ z, cutoffKernel N alpha R z ∂lebesgue N))
        (𝓝[>] 0) (𝓝 (1 - e)) := by
      simpa only [mul_one] using (cutoffKernel_integral_tendsto hN hR).const_mul (1 - e)
    have hlower : ∀ᶠ alpha : ℝ in 𝓝[>] 0, b < (1 - e) *
        (∫ z, cutoffKernel N alpha R z ∂lebesgue N) :=
      hcut.eventually (eventually_gt_nhds hbe)
    filter_upwards [self_mem_nhdsWithin, hsmall, hlower] with alpha ha hs hl
    have ha0 : 0 < alpha := ha
    have hparams := zeroParameters_isAdmissible hN hp hq ha0 hs
    have hbound := ballTrial_interaction_ge_cutoff_floor hparams hR
      (fun z hz => (hfloor z hz).le)
    have hmass := cutoffKernel_integral hN ha0 hparams.alpha_lt_N hR
    rw [hmass] at hl
    exact hl.trans_le hbound
  · intro b hb
    have hupper : ∀ᶠ alpha : ℝ in 𝓝[>] 0,
        kernelMassFactor N alpha + rieszConstant N alpha * farCost N p (alphaZeroWindow N p) < b :=
      (alphaZero_upperEnvelope_tendsto hN p).eventually (eventually_lt_nhds hb)
    filter_upwards [self_mem_nhdsWithin, hsmall, hupper] with alpha ha hs hu
    have ha0 : 0 < alpha := ha
    exact (ballTrial_interaction_upper hN hp hq ha0 hs).trans_lt hu

end TfcTf000.AlphaZero
end S01

section S02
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
end S02

section S03
/-!
# Actual threshold profile error controlled by the source deficit

F040, strict shape-proof Section 2. The threshold is literally 1/2. The
pointwise near-one estimate is combined with the already-proved global
coercivity; neither an Lp error bound nor a measure bound is a premise.
The actual infinite-volume integral consumer proves both error integrands
integrable and controls the sum of their L2 and Lq integral errors. No
pointwise-measurable representative is required: the threshold map is
composed with the original a.e.-measurable profile.
-/

open MeasureTheory Filter

namespace TfcTf000.AlphaZero

def phaseStep (v : ℝ) : ℝ := if (1 / 2 : ℝ) < v then 1 else 0

def phaseProfile {N : ℕ} (w : Profile N) : Profile N := fun x => phaseStep (w x)

def phaseError (q v : ℝ) : ℝ := |v - phaseStep v| ^ 2 + |v - phaseStep v| ^ q

def phaseErrorConstant (q : ℝ) : ℝ := 9 + (3 : ℝ) ^ q

theorem phaseStep_measurable : Measurable phaseStep :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem phaseError_measurable (q : ℝ) : Measurable (phaseError q) := by
  have he : Measurable (fun v : ℝ => v - phaseStep v) := measurable_id.sub phaseStep_measurable
  exact (he.abs.pow_const (2 : ℕ)).add (he.abs.pow measurable_const)

theorem phaseProfile_aestronglyMeasurable {N : ℕ} {w : Profile N}
    (hw : AEStronglyMeasurable w (lebesgue N)) :
    AEStronglyMeasurable (phaseProfile w) (lebesgue N) :=
  (phaseStep_measurable.comp_aemeasurable' hw.aemeasurable).aestronglyMeasurable

theorem phaseError_nonneg (q v : ℝ) : 0 ≤ phaseError q v :=
  (add_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) q))

theorem phaseErrorConstant_pos (q : ℝ) : 0 < phaseErrorConstant q :=
  (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 9) (Real.rpow_nonneg (by norm_num) q))

theorem phase_distance_le_three_mul {v : ℝ} (hv : 0 ≤ v) : |v - phaseStep v| ≤ 3 * v := by
  by_cases hvh : (1 / 2 : ℝ) < v
  · rw [phaseStep, if_pos hvh]
    calc
      |v - 1| ≤ |v| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 3 * v := by rw [abs_of_nonneg hv, abs_one]; linarith
  · rw [phaseStep, if_neg hvh, sub_zero, abs_of_nonneg hv]
    linarith

theorem phaseError_weight_bound {q v : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v) :
    phaseError q v ≤ phaseErrorConstant q * (v ^ 2 + v ^ q) := by
  have hd := phase_distance_le_three_mul hv
  have h2 : |v - phaseStep v| ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg (v - phaseStep v)) hd]
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans hq
  have hp : |v - phaseStep v| ^ q ≤ (3 : ℝ) ^ q * v ^ q := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hv]
    exact Real.rpow_le_rpow (abs_nonneg _) hd hq0
  have hvq := Real.rpow_nonneg hv q
  have hcq := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q
  unfold phaseError phaseErrorConstant
  nlinarith [mul_nonneg hcq (sq_nonneg v)]

/-- Close to one, the Lq error is at most the squared error. A mass weight
pays the near-one region's size on the actual infinite Euclidean measure. -/
theorem phaseError_near_one {q v delta : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v)
    (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) (hnear : |v - 1| < delta) :
    phaseError q v ≤ 8 * delta ^ 2 * v ^ 2 := by
  have hvh : (1 / 2 : ℝ) < v := by
    have hl := (abs_lt.mp hnear).1
    linarith
  have hstep : phaseStep v = 1 := by simp only [phaseStep, if_pos hvh]
  have habs1 : |v - 1| ≤ 1 := by linarith
  have hp : |v - 1| ^ q ≤ |v - 1| ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) habs1 (by norm_num) hq
  have hsq : |v - 1| ^ 2 ≤ delta ^ 2 := by nlinarith [abs_nonneg (v - 1)]
  have hvweight : 0 ≤ delta ^ 2 * (4 * v ^ 2 - 1) := by
    apply mul_nonneg (sq_nonneg delta)
    nlinarith
  unfold phaseError
  rw [hstep]
  nlinarith

/-- The constant is derived from genuine scalar coercivity at this delta. -/
theorem phaseError_deficit_bound {q s delta : ℝ} (hs : 2 < s) (hsq : s < q)
    (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ v : ℝ, 0 ≤ v →
      phaseError q v ≤ 8 * delta ^ 2 * v ^ 2 + C * scalarDeficit q s v := by
  obtain ⟨c, hc, hcoerce⟩ := scalarDeficit_coercive_away_one hs hsq hd
  have hq : 2 < q := hs.trans hsq
  have hK := phaseErrorConstant_pos q
  refine ⟨phaseErrorConstant q / c, div_pos hK hc, ?_⟩
  intro v hv
  have hPhi := scalarDeficit_nonneg hq hs.le hsq.le hv
  by_cases hn : |v - 1| < delta
  · have hnear := phaseError_near_one hq.le hv hd hdhalf hn
    exact hnear.trans (le_add_of_nonneg_right (mul_nonneg (div_pos hK hc).le hPhi))
  · have hweights : v ^ 2 + v ^ q ≤ scalarDeficit q s v / c :=
      (le_div_iff₀ hc).2 (by nlinarith [hcoerce v hv (le_of_not_gt hn)])
    have hfar := (phaseError_weight_bound hq.le hv).trans (mul_le_mul_of_nonneg_left hweights hK.le)
    have hmass : 0 ≤ 8 * delta ^ 2 * v ^ 2 := by positivity
    calc
      phaseError q v ≤ phaseErrorConstant q * (scalarDeficit q s v / c) := hfar
      _ = (phaseErrorConstant q / c) * scalarDeficit q s v := by ring
      _ ≤ _ := le_add_of_nonneg_left hmass

private theorem phase_error_integral_bound_of_scalar {params : Parameters}
    (hp : params.IsAdmissible) {w : Profile params.N}
    (hw : AdmissibleFunction params w) (hwn : NonnegativeAE w) {s delta C : ℝ}
    (hs : 2 < s) (hsq : s < params.q) (hA : massL2 w = 1)
    (hscalar : ∀ v : ℝ, 0 ≤ v → phaseError params.q v ≤
      8 * delta ^ 2 * v ^ 2 + C * scalarDeficit params.q s v) :
    Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
      Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) ∧
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
        8 * delta ^ 2 + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) := by
  have hPhi := scalarDeficit_integrable hp hw hs.le hsq.le
  have hmass := hw.massL2_integrable
  have hmajor : Integrable (fun x => 8 * delta ^ 2 * |w x| ^ 2 +
      C * scalarDeficit params.q s |w x|) (lebesgue params.N) :=
    ((hmass.const_mul (8 * delta ^ 2)).add (hPhi.const_mul C)).congr
      (Eventually.of_forall fun x => rfl)
  have hmeas : AEStronglyMeasurable (fun x => phaseError params.q (w x)) (lebesgue params.N) :=
    ((phaseError_measurable params.q).comp_aemeasurable' hw.1.aemeasurable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂lebesgue params.N, phaseError params.q (w x) ≤
      8 * delta ^ 2 * |w x| ^ 2 + C * scalarDeficit params.q s |w x| := by
    filter_upwards [hwn] with x hx
    simpa only [abs_of_nonneg hx] using hscalar (w x) hx
  have hEI : Integrable (fun x => phaseError params.q (w x)) (lebesgue params.N) := by
    apply hmajor.mono' hmeas
    filter_upwards [hbound] with x hx
    change ‖phaseError params.q (w x)‖ ≤ 8 * delta ^ 2 * |w x| ^ 2 + C * scalarDeficit params.q s |w x|
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phaseError_nonneg params.q (w x))] using hx
  have hdiff : AEStronglyMeasurable (w - phaseProfile w) (lebesgue params.N) :=
    hw.1.aestronglyMeasurable.sub (phaseProfile_aestronglyMeasurable hw.1.aestronglyMeasurable)
  have h2I : Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) :=
      (hdiff.aemeasurable.abs.pow_const (2 : ℕ)).aestronglyMeasurable
    apply hEI.mono' hm
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_pow, abs_abs, phaseError, Pi.sub_apply, phaseProfile]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) params.q)
  have hqI : Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) :=
      (hdiff.aemeasurable.abs.pow_const params.q).aestronglyMeasurable
    apply hEI.mono' hm
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, absPow, phaseError, Pi.sub_apply, phaseProfile,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w x - phaseStep (w x))) params.q)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hle := integral_mono_ae hEI hmajor hbound
  have herr : (∫ x, phaseError params.q (w x) ∂lebesgue params.N) =
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) := by
    have h2I' : Integrable (fun x => |w x - phaseStep (w x)| ^ 2) (lebesgue params.N) :=
      h2I.congr (Eventually.of_forall fun x => rfl)
    have hqI' : Integrable (fun x => |w x - phaseStep (w x)| ^ params.q) (lebesgue params.N) :=
      hqI.congr (Eventually.of_forall fun x => rfl)
    rw [show (fun x => phaseError params.q (w x)) = fun x => |w x - phaseStep (w x)| ^ 2 +
      |w x - phaseStep (w x)| ^ params.q from rfl, integral_add h2I' hqI']
    rfl
  rw [herr, integral_add (hmass.const_mul (8 * delta ^ 2)) (hPhi.const_mul C),
    integral_const_mul, integral_const_mul] at hle
  change massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
    8 * delta ^ 2 * massL2 w + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) at hle
  rw [hA, mul_one] at hle
  exact ⟨h2I, hqI, hle⟩

/-- Actual integral errors are finite, and their common bound is derived
from the source deficit; no threshold-set volume input is inserted. -/
theorem normalized_phase_error_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hwn : NonnegativeAE w)
    {s delta : ℝ} (hs : 2 < s) (hsq : s < params.q)
    (hA : massL2 w = 1) (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0,
      Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
      Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) ∧
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
        8 * delta ^ 2 + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) := by
  obtain ⟨C, hC, hscalar⟩ := phaseError_deficit_bound hs hsq hd hdhalf
  exact ⟨C, hC, phase_error_integral_bound_of_scalar hp hw hwn hs hsq hA hscalar⟩

/-- One scalar constant controls every original Euclidean dimension,
parameter tuple with this q, and admissible normalized nonnegative profile.
The constant is obtained before any parameter/profile is selected. -/
theorem normalized_phase_error_bound_uniform {q s delta : ℝ} (hs : 2 < s)
    (hsq : s < q) (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ params : Parameters, params.q = q → params.IsAdmissible →
      ∀ w : Profile params.N, AdmissibleFunction params w → NonnegativeAE w → massL2 w = 1 →
        Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
        Integrable (absPow q (w - phaseProfile w)) (lebesgue params.N) ∧
        massL2 (w - phaseProfile w) + localLq q (w - phaseProfile w) ≤
          8 * delta ^ 2 + C * (∫ x, scalarDeficit q s |w x| ∂lebesgue params.N) := by
  obtain ⟨C, hC, hscalar⟩ := phaseError_deficit_bound hs hsq hd hdhalf
  refine ⟨C, hC, ?_⟩
  intro params hqeq hp w hw hwn hA
  have hsqP : s < params.q := by simpa only [hqeq] using hsq
  have hscalarP : ∀ v : ℝ, 0 ≤ v → phaseError params.q v ≤
      8 * delta ^ 2 * v ^ 2 + C * scalarDeficit params.q s v := by
    simpa only [hqeq] using hscalar
  simpa only [hqeq] using phase_error_integral_bound_of_scalar hp hw hwn hs hsqP hA hscalarP

end TfcTf000.AlphaZero
end S03

section S04
/-!
# Actual exterior Newton shell value

F027 / G1.1. Symmetry of the squared displacement for two unit directions
interchanges the shell and observation radii in the literal Gamma angular
integral. The proved actual interior law then determines the exterior value.
This equivalent algebraic argument does not assume a decay or shell oracle.
The singular equal-radius sphere is still a separate obligation.
-/



open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonShellExterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior

private theorem displacement_norm_swap {N : ℕ} (r s : ℝ) (θ η : UnitSphere N) :
    ‖r • θ.1 - s • η.1‖ = ‖s • θ.1 - r • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Exact radius interchange for the genuine angular integral, including its
original zero-at-the-pole choice. No integrability conclusion is inferred here. -/
theorem shellProfile_swap {N : ℕ} (hN : 3 ≤ N) (s r : ℝ) (θ : UnitSphere N) :
    shellProfile s θ r = shellProfile r θ s := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  unfold shellProfile kernelShell
  apply integral_congr_ae
  exact Eventually.of_forall (fun η => by
    change rieszKernel N 2 (r • θ.1 - s • η.1) = rieszKernel N 2 (s • θ.1 - r • η.1)
    simp only [rieszKernel_eq_norm_rpow hNr, displacement_norm_swap r s θ η])

/-- Full original exterior scalar shell value for every N >= 3. -/
theorem shellProfile_eq_origin_of_gt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hsr : s < r) (θ : UnitSphere N) :
    shellProfile s θ r = r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rw [shellProfile_swap hN]
  exact shellProfile_eq_origin_of_lt hN (lt_trans hs hsr) hs hsr θ

/-- The actual exterior law in spatial variables, with no supplied unit direction. -/
theorem kernelShell_eq_origin_of_norm_gt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hsx : s < ‖x‖) :
    kernelShell N x s = ‖x‖ ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_trans hs hsx)
  let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  rw [kernelShell_eq_shellProfile hN s θ x]
  exact shellProfile_eq_origin_of_gt hN hs hsx θ

/-- The actual Newton maximum-radius formula away from the singular shell.
The equality case has deliberately not been hidden in the target. -/
theorem kernelShell_eq_max_of_norm_ne {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ ≠ s) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact kernelShell_eq_origin_of_norm_lt hN hs hlt
  · rw [max_eq_left hgt.le]
    exact kernelShell_eq_origin_of_norm_gt hN hs hgt

end TfcTf000.NewtonShellExterior
end S04

section S05
/-!
# Differentiating the actual clipped-mass integral

The derivative computation in DYY Lemma 2.1.  Its level-null input is an
explicit local property, later to be derived from a strictly decreasing
radial representative.  The derivative is the actual superlevel volume.
The domination is paid by a finite positive superlevel set of the L1
density, rather than by a globally nonintegrable constant bound.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem heightMass_hasDerivAt {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma)
    {h : ℝ} (hh : 0 < h) (hlevel : lebesgue N {x | sigma x = h} = 0) :
    HasDerivAt (heightMass sigma) ((lebesgue N).real {x | h < sigma x}) h := by
  let S : Set (Space N) := {x | h / 2 < sigma x}
  let B : Profile N := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → Space N → ℝ := fun t x => min (sigma x) t
  let F' : Profile N := {x | h < sigma x}.indicator (fun _ => (1 : ℝ))
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  have hS' : MeasurableSet {x | h < sigma x} := (isOpen_lt continuous_const hcont).measurableSet
  have hSfinite : lebesgue N S < ⊤ := hsigma.measure_gt_lt_top (by linarith : 0 < h / 2)
  have hBI : Integrable B (lebesgue N) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hSfinite.ne)
  have hFmeas : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall (fun t => clippedDensity_measurable hsigma.1 t)
  have hFI : Integrable (F h) (lebesgue N) := clippedDensity_integrable hsigma hh.le
  have hF'meas : AEStronglyMeasurable F' (lebesgue N) :=
    aestronglyMeasurable_const.indicator hS'
  have hLip : ∀ᵐ x ∂lebesgue N,
      LipschitzOnWith (Real.nnabs (B x)) (fun t => F t x) (Ioi (h / 2)) := by
    apply Eventually.of_forall
    intro x
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    by_cases hx : x ∈ S
    · have hmin : dist (min (sigma x) t) (min (sigma x) u) ≤ dist t u := by
        simpa using ((LipschitzWith.const (sigma x)).min LipschitzWith.id).dist_le_mul t u
      simpa only [F, B, Set.indicator_of_mem hx, Real.coe_nnabs, abs_one, one_mul] using hmin
    · have hxle : sigma x ≤ h / 2 := le_of_not_gt hx
      have htmin : min (sigma x) t = sigma x := min_eq_left (hxle.trans ht.le)
      have humin : min (sigma x) u = sigma x := min_eq_left (hxle.trans hu.le)
      simp only [F, B, Set.indicator_of_notMem hx, htmin, humin, dist_self,
        Real.coe_nnabs, abs_zero, zero_mul, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hdiff : ∀ᵐ x ∂lebesgue N, HasDerivAt (fun t => F t x) (F' x) h := by
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hxh | hhx
    · have hout : x ∉ {x | h < sigma x} := not_lt_of_ge hxh.le
      rw [show F' x = 0 by exact Set.indicator_of_notMem hout _]
      apply (hasDerivAt_const h (sigma x)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hxh] with t ht
      exact min_eq_left (mem_Ioi.mp ht).le
    · have hin : x ∈ {x | h < sigma x} := hhx
      rw [show F' x = 1 by exact Set.indicator_of_mem hin _]
      apply (hasDerivAt_id h).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hhx] with t ht
      exact min_eq_right (mem_Iio.mp ht).le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := lebesgue N) (F := F) (F' := F') (bound := B)
    (Ioi_mem_nhds (by linarith : h / 2 < h)) hFmeas hFI hF'meas hLip hBI hdiff).2
  have hvalue : (∫ x, F' x ∂lebesgue N) = (lebesgue N).real {x | h < sigma x} :=
    integral_indicator_one hS'
  rw [hvalue] at hd
  exact hd

end TfcTf000.P2Mass
end S05
