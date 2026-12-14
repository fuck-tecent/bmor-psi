import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf028.AlphaZeroBall
import Conjectures.Tfc.Tf028.AlphaZeroCorrelationIntegral
import Conjectures.Tfc.Tf028.AlphaZeroInteractionBounds
import Conjectures.Tfc.Tf028.AlphaZeroPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-radius Riesz mass and the correlation lower bound

F040, shape-proof Sections 3.1--3.3. A literal ball cutoff, spatial change
of variables, and the paid unit-radius polar integral give its exact mass.
The right alpha-zero limit is then proved for every fixed positive radius.
The lower pair bound uses actual integrability and the literal correlation;
its ball-trial consumer will derive the local floor from proved continuity.
No approximate-identity, interaction-limit or source-profile premise is used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def cutoffKernel (N : ℕ) (alpha R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (rieszKernel N alpha)

theorem cutoffKernel_nonneg {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) :
    0 ≤ cutoffKernel N alpha R x := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · simpa only [cutoffKernel, indicator_of_mem hx] using rieszKernel_nonneg ha haN x
  · simp only [cutoffKernel, indicator_of_notMem hx, le_refl]

theorem cutoffKernel_integrable {N : ℕ} (hN : 1 ≤ N) {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    Integrable (cutoffKernel N alpha R) (lebesgue N) :=
  (rieszKernel_integrableOn_ball hN ha haN R).integrable_indicator measurableSet_ball

theorem cutoffKernel_eq_dilate {N : ℕ} (alpha : ℝ) {R : ℝ} (hR : 0 < R) :
    cutoffKernel N alpha R = fun x =>
      R ^ (alpha - (N : ℝ)) * dilate R (rieszNearKernel N alpha) x := by
  funext x
  have hnorm : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_comm, div_eq_mul_inv]
  have hmem : R⁻¹ • x ∈ Metric.ball (0 : Space N) 1 ↔
      x ∈ Metric.ball (0 : Space N) R := by
    simp only [Metric.mem_ball, dist_zero_right, hnorm, div_lt_one hR]
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · rw [cutoffKernel, indicator_of_mem hx, dilate, rieszNearKernel,
      indicator_of_mem (hmem.mpr hx)]
    have hscale := rieszKernel_smul alpha hR (R⁻¹ • x)
    simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using hscale
  · rw [cutoffKernel, indicator_of_notMem hx, dilate, rieszNearKernel,
      indicator_of_notMem (mt hmem.mp hx), mul_zero]

/-- Literal kernel mass on an arbitrary positive-radius ball. -/
theorem cutoffKernel_integral {N : ℕ} (hN : 1 ≤ N) {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R) :
    (∫ x, cutoffKernel N alpha R x ∂lebesgue N) =
      R ^ alpha * kernelMassFactor N alpha := by
  have hscale : (∫ x, dilate R (rieszNearKernel N alpha) x ∂lebesgue N) =
      R ^ N * (∫ x, rieszNearKernel N alpha x ∂lebesgue N) := by
    simpa only [dilate, lebesgue, finrank_euclideanSpace_fin, smul_eq_mul] using
      MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
        (rieszNearKernel N alpha) hR.le
  have hpower : R ^ (alpha - (N : ℝ)) * R ^ N = R ^ alpha := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  rw [cutoffKernel_eq_dilate alpha hR, integral_const_mul, hscale, rieszNear_integral hN ha haN]
  calc
    _ = (R ^ (alpha - (N : ℝ)) * R ^ N) * kernelMassFactor N alpha := by ring
    _ = _ := by rw [hpower]

/-- The shrinking-exponent limit is proved for the actual cutoff integral. -/
theorem cutoffKernel_integral_tendsto {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun alpha : ℝ => ∫ x, cutoffKernel N alpha R x ∂lebesgue N)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hpow : Tendsto (fun alpha : ℝ => R ^ alpha) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (a := R) (b := (0 : ℝ)) hR.ne').tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hmass := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hprod : Tendsto (fun alpha : ℝ => R ^ alpha * kernelMassFactor N alpha)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by simpa only [one_mul] using hpow.mul hmass
  apply hprod.congr'
  have hsmall : ∀ᶠ alpha : ℝ in 𝓝[>] 0, alpha < (N : ℝ) :=
    (eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha ha haN
  have ha0 : 0 < alpha := ha
  exact (cutoffKernel_integral hN ha0 haN hR).symm

/-- A local correlation floor yields the actual full pair lower bound.
The full product integrability remains explicit for this generic interface. -/
theorem pairEnergy_ge_cutoff_floor {N : ℕ} (hN : 1 ≤ N) {alpha R b : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R)
    {rho : Profile N} (hrho : NonnegativeAE rho)
    (hint : Integrable (pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)))
    (hfloor : ∀ z ∈ Metric.ball (0 : Space N) R, b ≤ correlation rho z) :
    b * (R ^ alpha * kernelMassFactor N alpha) ≤ pairEnergy (rieszKernel N alpha) rho rho := by
  calc
    _ = ∫ z, b * cutoffKernel N alpha R z ∂lebesgue N := by
      rw [integral_const_mul, cutoffKernel_integral hN ha haN hR]
    _ ≤ ∫ z, rieszKernel N alpha z * correlation rho z ∂lebesgue N := by
      apply integral_mono_ae ((cutoffKernel_integrable hN ha haN).const_mul b)
        (weighted_correlation_integrable hint)
      exact Eventually.of_forall fun z => by
        change b * cutoffKernel N alpha R z ≤ rieszKernel N alpha z * correlation rho z
        by_cases hz : z ∈ Metric.ball (0 : Space N) R
        · rw [cutoffKernel, indicator_of_mem hz, mul_comm b]
          exact mul_le_mul_of_nonneg_left (hfloor z hz) (rieszKernel_nonneg ha haN z)
        · rw [cutoffKernel, indicator_of_notMem hz, mul_zero]
          exact mul_nonneg (rieszKernel_nonneg ha haN z) (correlation_nonneg hrho z)
    _ = _ := (pairEnergy_eq_correlation hint).symm

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The legal ball's genuine alpha-zero interaction limit

F040, shape-proof Sections 2 and 3.3 and the admitted direct near/far
adaptation. The original parameter interval is proved admissible. The
literal volume-one ball, actual correlation continuity and exact cutoff
mass give the lower limit; the proved fixed far envelope gives the upper
limit. The Gamma-Riesz interaction, not an auxiliary kernel, tends to one.
-/

noncomputable section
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
end
end
