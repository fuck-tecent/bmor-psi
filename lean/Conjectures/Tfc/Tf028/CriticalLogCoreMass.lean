import Conjectures.Tfc.Tf028.CriticalLogDensityEuler
import Conjectures.Tfc.Tf028.CriticalProfileRadialEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine fixed radial core mass for the original log-profile route

F045 / TF028, original Section 2 between (2.3) and (2.4). The genuine
unit L1 and Lbeta moments, together with the actual height bound, force
a positive mass in a fixed ball. The paid generic radial power integral
bound is used at exponent one; no radial integration, origin nullity or
ball-volume proof is duplicated. The harmless radius enlargement to
twice the volume-one radius keeps EVERY N >= 1 and EVERY beta > 1.

The original measurable high-level calculation is combined directly with
its proved radial localization: the same pointwise power bound is integrated
against the actual ball indicator. Hence no measurability of a chosen
pointwise original representative or high-level set is imposed. These
are supporting actual-class consumers. The unconditional original-ground
height/core/tail consumer and endpoint compactness remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- A fixed actual radius whose ball has volume at least two for N >= 1. -/
def coreRadius (N : ℕ) : ℝ := 2 * AlphaZero.unitRadius N

/-- The genuine positive mass forced by the two unit moments and height M. -/
def coreMassConstant (beta M : ℝ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ (beta - 1)) / M ^ (beta - 1)

theorem coreRadius_pos (N : ℕ) : 0 < coreRadius N :=
  mul_pos two_pos (AlphaZero.unitRadius_pos N)

/-- Actual ball volume, obtained from the frozen generic Haar-volume identity. -/
theorem coreRadius_volume {N : ℕ} (hN : 1 ≤ N) :
    (lebesgue N).real (Metric.ball (0 : Space N) (coreRadius N)) = (2 : ℝ) ^ N := by
  rw [CriticalProfile.ball_real_eq (coreRadius_pos N)]
  change (2 * AlphaZero.unitRadius N) ^ N * AlphaZero.unitVolume N = (2 : ℝ) ^ N
  rw [mul_pow, AlphaZero.unitRadius_root hN]
  field_simp [(AlphaZero.unitVolume_pos N).ne']

theorem coreMassConstant_pos {beta M : ℝ} (hb : 1 < beta) (hM : 1 ≤ M) :
    0 < coreMassConstant beta M := by
  have hk : 0 < beta - 1 := sub_pos.mpr hb
  have hd : (1 / 2 : ℝ) ^ (beta - 1) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hk
  exact div_pos (sub_pos.mpr hd)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)

/-- The true height bound and radial representation force a positive actual
core integral. Neither a core-capture nor a compactness premise is used. -/
theorem DensityClass.core_mass_lower_bound {N : ℕ} {beta M : ℝ} {rho : Profile N}
    (hN : 1 ≤ N) (hb : 1 < beta) (hM : 1 ≤ M)
    (hrho : DensityClass N beta rho) (hrad : CenteredRadial rho)
    (hheight : ∀ᵐ x ∂lebesgue N, rho x ≤ M) :
    coreMassConstant beta M ≤
      ∫ x in Metric.ball (0 : Space N) (coreRadius N), rho x ∂lebesgue N := by
  classical
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hk : 0 < beta - 1 := sub_pos.mpr hb
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hR : 0 < coreRadius N := coreRadius_pos N
  obtain ⟨U, hanti, hUnn, hrepr⟩ := hrad
  have hmem1 : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho.memLp_one
  have hradial := CriticalProfile.radial_power_integral_bound hN
    (by norm_num : (0 : ℝ) < 1) hR hmem1 hanti hUnn hrepr
  rw [Real.rpow_one, coreRadius_volume hN, hrho.localLq_one_eq_one] at hradial
  have hvol : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN)
  have hU0 : 0 ≤ U (coreRadius N) := hUnn _ hR
  have hUhalf : U (coreRadius N) ≤ (1 / 2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hvol hU0
    nlinarith only [hmul, hradial]
  let B : Set (Space N) := Metric.ball (0 : Space N) (coreRadius N)
  have hB : MeasurableSet B := measurableSet_ball
  have hI : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hIb : Integrable (B.indicator rho) (lebesgue N) := hI.indicator hB
  have hIp : Integrable (TfcTf000.absPow (N := N) beta rho) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hb0 hrho.memLp_beta
  have hIlow : Integrable (fun x : Space N => (1 / 2 : ℝ) ^ (beta - 1) * rho x)
      (lebesgue N) := hI.const_mul _
  have hIhigh : Integrable (fun x : Space N => M ^ (beta - 1) * B.indicator rho x)
      (lebesgue N) := hIb.const_mul _
  have hIbound : Integrable (fun x : Space N =>
      (1 / 2 : ℝ) ^ (beta - 1) * rho x + M ^ (beta - 1) * B.indicator rho x)
      (lebesgue N) := hIlow.add hIhigh
  have hpoint : TfcTf000.absPow (N := N) beta rho ≤ᵐ[lebesgue N]
      (fun x : Space N =>
        (1 / 2 : ℝ) ^ (beta - 1) * rho x + M ^ (beta - 1) * B.indicator rho x) := by
    filter_upwards [hrho.nonnegative, hheight, hrepr] with x hxnn hxM hxrepr
    have hx0 : 0 ≤ rho x := hxnn
    have hfactor : rho x ^ beta = rho x ^ (beta - 1) * rho x := by
      by_cases hz : rho x = 0
      · simp only [hz, Real.zero_rpow hb0.ne', mul_zero]
      · have hxpos : 0 < rho x := lt_of_le_of_ne hx0 (Ne.symm hz)
        calc
          rho x ^ beta = rho x ^ ((beta - 1) + 1) := by congr 1; ring
          _ = rho x ^ (beta - 1) * rho x ^ (1 : ℝ) := Real.rpow_add hxpos _ _
          _ = rho x ^ (beta - 1) * rho x := by rw [Real.rpow_one]
    change |rho x| ^ beta ≤
      (1 / 2 : ℝ) ^ (beta - 1) * rho x + M ^ (beta - 1) * B.indicator rho x
    rw [abs_of_nonneg hx0, hfactor]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      have hpM : rho x ^ (beta - 1) ≤ M ^ (beta - 1) :=
        Real.rpow_le_rpow hx0 hxM hk.le
      have hm := mul_le_mul_of_nonneg_right hpM hx0
      have hdnn : 0 ≤ (1 / 2 : ℝ) ^ (beta - 1) * rho x :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) hx0
      linarith only [hm, hdnn]
    · rw [indicator_of_notMem hxB, mul_zero, add_zero]
      have hnorm : coreRadius N ≤ ‖x‖ := by
        apply le_of_not_gt
        intro hxlt
        apply hxB
        simpa only [B, Metric.mem_ball, dist_zero_right] using hxlt
      have hnormpos : 0 < ‖x‖ := hR.trans_le hnorm
      have hxne : x ≠ (0 : Space N) := norm_pos_iff.mp hnormpos
      have hxU : rho x = U ‖x‖ := by
        simpa only [OriginalRearrangement.radialRepresentative, if_neg hxne] using hxrepr
      have hxhalf : rho x ≤ (1 / 2 : ℝ) := by
        calc
          rho x = U ‖x‖ := hxU
          _ ≤ U (coreRadius N) := hanti hR hnormpos hnorm
          _ ≤ (1 / 2 : ℝ) := hUhalf
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0 hxhalf hk.le) hx0
  have hint := integral_mono_ae hIp hIbound hpoint
  have hsum :
      (∫ x, (1 / 2 : ℝ) ^ (beta - 1) * rho x + M ^ (beta - 1) * B.indicator rho x
        ∂lebesgue N) =
      (1 / 2 : ℝ) ^ (beta - 1) + M ^ (beta - 1) * (∫ x in B, rho x ∂lebesgue N) := by
    rw [integral_add hIlow hIhigh, integral_const_mul, integral_const_mul,
      hrho.mass, mul_one, integral_indicator hB]
  have hpone : (∫ x, TfcTf000.absPow (N := N) beta rho x ∂lebesgue N) = 1 :=
    hrho.beta_moment
  change (∫ x, TfcTf000.absPow (N := N) beta rho x ∂lebesgue N) ≤
    (∫ x, (1 / 2 : ℝ) ^ (beta - 1) * rho x + M ^ (beta - 1) * B.indicator rho x
      ∂lebesgue N) at hint
  rw [hpone, hsum] at hint
  change (1 - (1 / 2 : ℝ) ^ (beta - 1)) / M ^ (beta - 1) ≤
    ∫ x in B, rho x ∂lebesgue N
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hM0 (beta - 1))).mpr
  calc
    1 - (1 / 2 : ℝ) ^ (beta - 1) ≤
        M ^ (beta - 1) * (∫ x in B, rho x ∂lebesgue N) := by linarith only [hint]
    _ = (∫ x in B, rho x ∂lebesgue N) * M ^ (beta - 1) := mul_comm _ _

end TfcTf000.CriticalLog
