import Conjectures.Tfc.Tf000.Covariance
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Conjectures.Tfc.Tf001.PotentialRegularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack04

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual fixed-radius Riesz mass and the correlation lower bound

F040, shape-proof Sections 3.1--3.3. A literal ball cutoff, spatial change
of variables, and the paid unit-radius polar integral give its exact mass.
The right alpha-zero limit is then proved for every fixed positive radius.
The lower pair bound uses actual integrability and the literal correlation;
its ball-trial consumer will derive the local floor from proved continuity.
No approximate-identity, interaction-limit or source-profile premise is used.
-/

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
end S01

section S02
/-!
# The actual arbitrary-p alpha-zero quotient and endpoint gauge

F040, shape-proof Section 1. The original parameters and full real own-P
ground definition are retained. The general amplitude/moment-matching APIs
in P2MassScaling are reused; its quadratic quotient theorem is not used.
This file supplies the missing c^(2p) covariance, the source exponents, the
every-ground quotient comparison, and the literal two-moment endpoint gauge.
No normalized profile is asserted to solve the original equation.
-/

open MeasureTheory

namespace TfcTf000.AlphaZero

/-- Original A exponent, without a quadratic restriction. -/
def massExponent (params : Parameters) : ℝ :=
  (params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p) /
    ((params.N : ℝ) * (params.q - 2))

/-- Original B exponent, without a quadratic restriction. -/
def localExponent (params : Parameters) : ℝ :=
  2 * ((params.N : ℝ) * (params.p - 1) - params.alpha) /
    ((params.N : ℝ) * (params.q - 2))

def momentProduct (params : Parameters) (u : Profile params.N) : ℝ :=
  massL2 u ^ massExponent params * localLq params.q u ^ localExponent params

def quotient (params : Parameters) (u : Profile params.N) : ℝ :=
  interaction params u / momentProduct params u

theorem massExponent_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < massExponent params := by
  have hnum := (div_lt_iff₀ hparams.N_add_alpha_pos).1 hparams.2.2.2.2
  unfold massExponent
  apply div_pos _ (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))
  nlinarith

theorem localExponent_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < localExponent params := by
  have hnum := (div_lt_iff₀ hparams.N_pos_real).1 hparams.2.2.2.1
  unfold localExponent
  apply div_pos _ (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))
  nlinarith

theorem exponents_amplitude {params : Parameters} (hparams : params.IsAdmissible) :
    2 * massExponent params + params.q * localExponent params = 2 * params.p := by
  unfold massExponent localExponent
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne'] <;> ring

theorem exponents_dilation {params : Parameters} (hparams : params.IsAdmissible) :
    (params.N : ℝ) * (massExponent params + localExponent params) =
      (params.N : ℝ) + params.alpha := by
  unfold massExponent localExponent
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne'] <;> ring

/-- Actual original Gamma-Riesz interaction covariance for arbitrary p. -/
theorem interaction_amplitude (params : Parameters) (u : Profile params.N)
    {c : ℝ} (hc : 0 < c) :
    interaction params (P2Mass.amplitude c u) = c ^ (2 * params.p) * interaction params u := by
  unfold interaction
  calc
    (∫ x, potential params (P2Mass.amplitude c u) x *
        absPow params.p (P2Mass.amplitude c u) x ∂lebesgue params.N) =
      ∫ x, c ^ (2 * params.p) *
        (potential params u x * absPow params.p u x) ∂lebesgue params.N := by
      congr 1
      funext x
      rw [P2Mass.potential_amplitude params u hc.le,
        P2Mass.absPow_amplitude params.p u hc.le]
      have hpow : c ^ (2 * params.p) = c ^ params.p * c ^ params.p := by
        convert Real.rpow_add hc params.p params.p using 1 <;> ring
      rw [hpow]
      ring
    _ = _ := integral_const_mul _ _

theorem momentProduct_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) (hnz : NonzeroAE u) :
    0 < momentProduct params u :=
  mul_pos (Real.rpow_pos_of_pos (hu.massL2_pos hnz) _)
    (Real.rpow_pos_of_pos (P2Mass.localLq_pos hu hq hnz) _)

/-- Both homogeneities are the source identities for the actual real profile. -/
theorem momentProduct_amplitude_dilate {params : Parameters}
    (hparams : params.IsAdmissible) (v : Profile params.N) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    momentProduct params (P2Mass.amplitude c (dilate t v)) =
      c ^ (2 * params.p) * t ^ ((params.N : ℝ) + params.alpha) *
        momentProduct params v := by
  have htp : 0 ≤ t ^ params.N := (pow_pos ht _).le
  have hA := massL2_nonneg v
  have hB := localLq_nonneg params.q v
  unfold momentProduct
  rw [P2Mass.massL2_amplitude, massL2_dilate v ht,
    P2Mass.localLq_amplitude params.q (dilate t v) hc.le, localLq_dilate params.q v ht,
    Real.mul_rpow (sq_nonneg c) (mul_nonneg htp hA), Real.mul_rpow htp hA,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg htp hB), Real.mul_rpow htp hB]
  have hcA : (c ^ 2) ^ massExponent params = c ^ (2 * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  have hcB : (c ^ params.q) ^ localExponent params = c ^ (params.q * localExponent params) :=
    (Real.rpow_mul hc.le _ _).symm
  have htA : (t ^ params.N) ^ massExponent params =
      t ^ ((params.N : ℝ) * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have htB : (t ^ params.N) ^ localExponent params =
      t ^ ((params.N : ℝ) * localExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [hcA, hcB, htA, htB]
  calc
    _ = (c ^ (2 * massExponent params) * c ^ (params.q * localExponent params)) *
        (t ^ ((params.N : ℝ) * massExponent params) *
          t ^ ((params.N : ℝ) * localExponent params)) *
        (massL2 v ^ massExponent params * localLq params.q v ^ localExponent params) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc, ← Real.rpow_add ht, exponents_amplitude hparams]
      have hd : (params.N : ℝ) * massExponent params +
          (params.N : ℝ) * localExponent params = (params.N : ℝ) + params.alpha := by
        simpa only [mul_add] using exponents_dilation hparams
      rw [hd]

/-- The full real competitor class, not just nonnegative profiles, is tested. -/
theorem ground_quotient_bound_nonzero {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) :
    interaction params v ≤ quotient params u * momentProduct params v := by
  have hparams := hu.isAdmissible
  have hAu := hu.isPohozaevCompetitor.1
  have hunz := hu.isPohozaevCompetitor.2.1
  obtain ⟨c, t, hc, ht, hA, hB⟩ := P2Mass.exists_matched_profile hparams hAu hunz hv hvnz
  let w := P2Mass.amplitude c (dilate t v)
  have hw : AdmissibleFunction params w := P2Mass.amplitude_admissible (hv.dilate ht) c
  have hwnz : NonzeroAE w := P2Mass.amplitude_nonzero (hvnz.dilate ht) hc.ne'
  have hC : localEnergy params w = localEnergy params u := by
    unfold localEnergy
    change massL2 (P2Mass.amplitude c (dilate t v)) / 2 +
      localLq params.q (P2Mass.amplitude c (dilate t v)) / params.q = _
    rw [hA, hB]
  have hD := hu.interaction_le_of_localEnergy_eq hw hwnz hC
  have hPw : momentProduct params w = momentProduct params u := by
    unfold momentProduct
    change massL2 (P2Mass.amplitude c (dilate t v)) ^ massExponent params *
      localLq params.q (P2Mass.amplitude c (dilate t v)) ^ localExponent params = _
    rw [hA, hB]
  let factor := c ^ (2 * params.p) * t ^ ((params.N : ℝ) + params.alpha)
  have hfactor : 0 < factor :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)
  have hPv := momentProduct_pos hv hparams.q_pos hvnz
  have hPu : momentProduct params u = factor * momentProduct params v :=
    hPw.symm.trans (momentProduct_amplitude_dilate hparams v hc ht)
  have hDv : factor * interaction params v ≤ interaction params u := by
    change interaction params (P2Mass.amplitude c (dilate t v)) ≤ _ at hD
    rw [interaction_amplitude params (dilate t v) hc, interaction_dilate params v ht] at hD
    simpa only [factor, mul_assoc] using hD
  unfold quotient
  rw [hPu]
  have hsimp : interaction params u / (factor * momentProduct params v) *
      momentProduct params v = interaction params u / factor := by
    field_simp [hfactor.ne', hPv.ne']
  rw [hsimp]
  exact (le_div_iff₀ hfactor).2 (by simpa only [mul_comm] using hDv)

theorem ground_quotient_bound {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : AdmissibleFunction params v) :
    interaction params v ≤ quotient params u * momentProduct params v := by
  by_cases hvnz : NonzeroAE v
  · exact ground_quotient_bound_nonzero hu hv hvnz
  · have hz : v =ᵐ[lebesgue params.N] 0 := not_not.mp hvnz
    rw [P2Mass.interaction_eq_zero_of_ae_zero hu.isAdmissible.p_pos hz]
    unfold momentProduct
    rw [hv.massL2_eq_zero_iff.mpr hz, Real.zero_rpow (massExponent_pos hu.isAdmissible).ne']
    simp

theorem quotient_amplitude_dilate {params : Parameters}
    (hparams : params.IsAdmissible) {v : Profile params.N}
    (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    quotient params (P2Mass.amplitude c (dilate t v)) = quotient params v := by
  have hPv := momentProduct_pos hv hparams.q_pos hvnz
  have hf : 0 < c ^ (2 * params.p) * t ^ ((params.N : ℝ) + params.alpha) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)
  unfold quotient
  rw [interaction_amplitude params (dilate t v) hc, interaction_dilate params v ht,
    momentProduct_amplitude_dilate hparams v hc ht]
  field_simp [hf.ne', hPv.ne'] <;> ring

/-- Source amplitude c=(A/B)^(1/(q-2)); this is only an endpoint gauge. -/
def normalizingAmplitude (params : Parameters) (u : Profile params.N) : ℝ :=
  (massL2 u / localLq params.q u) ^ (params.q - 2)⁻¹

/-- Source ell, with ell^N=c^2*A. -/
def normalizingRadius (params : Parameters) (u : Profile params.N) : ℝ :=
  (normalizingAmplitude params u ^ 2 * massL2 u) ^ ((params.N : ℝ)⁻¹)

def normalizedProfile (params : Parameters) (u : Profile params.N) : Profile params.N :=
  P2Mass.amplitude (normalizingAmplitude params u) (dilate (normalizingRadius params u)⁻¹ u)

theorem normalizingAmplitude_pos {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    0 < normalizingAmplitude params u :=
  Real.rpow_pos_of_pos (div_pos (hu.massL2_pos hnz) (P2Mass.localLq_pos hu hparams.q_pos hnz)) _

theorem normalizingAmplitude_root {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    normalizingAmplitude params u ^ (params.q - 2) = massL2 u / localLq params.q u :=
  Real.rpow_inv_rpow
    (div_pos (hu.massL2_pos hnz) (P2Mass.localLq_pos hu hparams.q_pos hnz)).le
    (sub_pos.mpr hparams.q_gt_two).ne'

theorem normalizingRadius_pos {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    0 < normalizingRadius params u :=
  Real.rpow_pos_of_pos
    (mul_pos (sq_pos_of_pos (normalizingAmplitude_pos hparams hu hnz)) (hu.massL2_pos hnz)) _

theorem normalizingRadius_root {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    normalizingRadius params u ^ params.N = normalizingAmplitude params u ^ 2 * massL2 u := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_inv_rpow
    (mul_pos (sq_pos_of_pos (normalizingAmplitude_pos hparams hu hnz)) (hu.massL2_pos hnz)).le
    hparams.N_pos_real.ne'

/-- Literal pointwise source gauge w(x)=c*u(ell*x). -/
theorem normalizedProfile_apply (params : Parameters) (u : Profile params.N)
    (x : Space params.N) :
    normalizedProfile params u x = normalizingAmplitude params u *
      u (normalizingRadius params u • x) := by
  simp only [normalizedProfile, P2Mass.amplitude, dilate, inv_inv]

theorem normalizedProfile_admissible {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    AdmissibleFunction params (normalizedProfile params u) :=
  P2Mass.amplitude_admissible (hu.dilate (inv_pos.mpr (normalizingRadius_pos hparams hu hnz))) _

theorem normalizedProfile_nonzero {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    NonzeroAE (normalizedProfile params u) :=
  P2Mass.amplitude_nonzero (hnz.dilate (inv_pos.mpr (normalizingRadius_pos hparams hu hnz)))
    (normalizingAmplitude_pos hparams hu hnz).ne'

theorem normalizedProfile_massL2 {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    massL2 (normalizedProfile params u) = 1 := by
  have hc := normalizingAmplitude_pos hparams hu hnz
  have hell := normalizingRadius_pos hparams hu hnz
  have hA := hu.massL2_pos hnz
  unfold normalizedProfile
  rw [P2Mass.massL2_amplitude, massL2_dilate u (inv_pos.mpr hell), inv_pow,
    normalizingRadius_root hparams hu hnz]
  field_simp [hc.ne', hA.ne']

theorem normalizedProfile_localLq {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    localLq params.q (normalizedProfile params u) = 1 := by
  have hc := normalizingAmplitude_pos hparams hu hnz
  have hell := normalizingRadius_pos hparams hu hnz
  have hA := hu.massL2_pos hnz
  have hB := P2Mass.localLq_pos hu hparams.q_pos hnz
  have hcq : normalizingAmplitude params u ^ params.q =
      massL2 u / localLq params.q u * normalizingAmplitude params u ^ 2 := by
    calc
      _ = normalizingAmplitude params u ^ ((params.q - 2) + 2) := by congr 1; ring
      _ = normalizingAmplitude params u ^ (params.q - 2) *
          normalizingAmplitude params u ^ (2 : ℝ) := Real.rpow_add hc _ _
      _ = _ := by rw [normalizingAmplitude_root hparams hu hnz, Real.rpow_two]
  unfold normalizedProfile
  rw [P2Mass.localLq_amplitude params.q _ hc.le,
    localLq_dilate params.q u (inv_pos.mpr hell), inv_pow,
    normalizingRadius_root hparams hu hnz, hcq]
  field_simp [hc.ne', hA.ne', hB.ne'] <;> ring

theorem normalizedProfile_momentProduct {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    momentProduct params (normalizedProfile params u) = 1 := by
  unfold momentProduct
  rw [normalizedProfile_massL2 hparams hu hnz, normalizedProfile_localLq hparams hu hnz]
  simp only [Real.one_rpow, one_mul]

/-- The normalized interaction is the actual original maximizing quotient. -/
theorem normalizedProfile_interaction_eq_quotient {params : Parameters}
    (hparams : params.IsAdmissible) {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    interaction params (normalizedProfile params u) = quotient params u := by
  have hQ : quotient params (normalizedProfile params u) = quotient params u :=
    quotient_amplitude_dilate hparams hu hnz (normalizingAmplitude_pos hparams hu hnz)
      (inv_pos.mpr (normalizingRadius_pos hparams hu hnz))
  simpa only [quotient, normalizedProfile_momentProduct hparams hu hnz, div_one] using hQ

/-- Every original ground supplies the comparison needed by BOTH alpha-zero
branches. The trial is any real admissible profile with the two unit moments. -/
theorem ground_normalized_interaction_ge {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : AdmissibleFunction params v)
    (hA : massL2 v = 1) (hB : localLq params.q v = 1) :
    interaction params v ≤ interaction params (normalizedProfile params u) := by
  have hbound := ground_quotient_bound hu hv
  have hPu : AdmissibleFunction params u := hu.isPohozaevCompetitor.1
  have hunz : NonzeroAE u := hu.isPohozaevCompetitor.2.1
  rw [normalizedProfile_interaction_eq_quotient hu.isAdmissible hPu hunz]
  have hPv : momentProduct params v = 1 := by
    simp only [momentProduct, hA, hB, Real.one_rpow, one_mul]
  simpa only [hPv, mul_one] using hbound

end TfcTf000.AlphaZero
end S02

section S03
/-!
# Uniform original Riesz decay for integrable power envelopes

F043 / TF008, weighted-map Section 2, equation (2.1). The unmodified
Gamma kernel acts on every signed measurable density with the literal
(1+|y|)^(-d) envelope, d>N. The proof derives its L1 input and the sharp
potential exponent. A two-region split at |x|/2 consolidates the original
four regions using the proved whole-density L1 envelope. The same constant
is uniform on each compact alpha interval inside (0,N). No desired decay,
operator compactness, inverse or original-ground bound is a premise.
-/


open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.NearNewtonRieszDecay

open TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by unfold lebesgue; infer_instance
local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by unfold lebesgue; infer_instance
local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance

/-- The literal source density envelope. -/
def decay {N : ℕ} (d : ℝ) (x : Space N) : ℝ := (1 + ‖x‖) ^ (-d)

theorem decay_pos {N : ℕ} (d : ℝ) (x : Space N) : 0 < decay d x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem decay_continuous {N : ℕ} (d : ℝ) : Continuous (decay (N := N) d) :=
  (continuous_const.add continuous_norm).rpow_const (fun x =>
    Or.inl (show (1 : ℝ) + ‖x‖ ≠ 0 from (by positivity)))

theorem decay_le_one {N : ℕ} {d : ℝ} (hd : 0 ≤ d) (x : Space N) : decay d x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hd)

/-- The whole-space L1 envelope is proved by the actual polar change of
variables and the pinned improper-power integral, including every N>=1. -/
theorem decay_integrable {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (hd : (N : ℝ) < d) :
    Integrable (decay (N := N) d) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  let f : ℝ → ℝ := (Ici 1).indicator (fun r => r ^ (-d))
  have hexp : (N : ℝ) - 1 - d < -1 := by linarith
  have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 - d)) (Ici 1) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one)
  have hscalar := htail.integrable_indicator measurableSet_Ici
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    by_cases hr1 : r ∈ Ici (1 : ℝ)
    · simp only [f, indicator_of_mem hr1]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
      congr 1
    · simp only [f, indicator_of_notMem hr1, mul_zero]
  have hfar : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).mpr
      (by simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hweighted)
  have hsmall : Integrable ((Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)))
      (lebesgue N) := by
    have hc : IntegrableOn (fun _ : Space N => (1 : ℝ)) (Metric.closedBall 0 1) (lebesgue N) :=
      (continuous_const : Continuous (fun _ : Space N => (1 : ℝ))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space N) 1)
    exact (hc.mono_set Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  apply (hsmall.add hfar).mono' (decay_continuous d).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_of_nonneg (decay_pos d x).le]
    change decay d x ≤ (Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) x + f ‖x‖
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hx1 : ‖x‖ ∉ Ici (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Ici, not_le] using hx
      simpa only [indicator_of_mem hx, f, indicator_of_notMem hx1, add_zero] using decay_le_one hd0.le x
    · have hx1 : 1 ≤ ‖x‖ := by
        have h : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        exact le_of_not_gt h
      simp only [indicator_of_notMem hx, f,
        indicator_of_mem (s := Ici (1 : ℝ)) hx1, zero_add]
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx1)
        (by linarith : ‖x‖ ≤ 1 + ‖x‖) (neg_nonpos.mpr hd0.le))

def decayMass (N : ℕ) (d : ℝ) : ℝ := ∫ y, decay d y ∂lebesgue N

theorem decayMass_nonneg (N : ℕ) (d : ℝ) : 0 ≤ decayMass N d :=
  integral_nonneg (fun y => (decay_pos d y).le)

/-- The derived finite L1 bound applies to signed densities too. -/
theorem density_integrable {N : ℕ} (hN : 1 ≤ N) {d M : ℝ} (hd : (N : ℝ) < d)
    {rho : Profile N} (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y) : Integrable rho (lebesgue N) :=
  ((decay_integrable hN hd).const_mul M).mono' hrho (Eventually.of_forall hb)

private theorem far_kernel_bound {N : ℕ} {alpha r : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (hr : 0 < r) {z : Space N} (hz : r ≤ ‖z‖) :
    ‖rieszKernel N alpha z‖ ≤ rieszConstant N alpha * r ^ (alpha - (N : ℝ)) := by
  rw [norm_rieszKernel ha haN]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hz (sub_nonpos.mpr haN.le)) (rieszConstant_pos ha haN).le

private theorem row_split {N : ℕ} (hN : 1 ≤ N) {alpha d M K r : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hr : 0 < r) {rho : Profile N}
    (hrho : AEStronglyMeasurable rho (lebesgue N)) (x : Space N)
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y)
    (hnear : ∀ y, ‖x - y‖ < r → ‖rho y‖ ≤ K) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x‖ ≤ K * r ^ alpha * kernelMassOne N alpha +
        M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by
  let near : Profile N := fun y => K * kernelCutoff N alpha r (x - y)
  let far : Profile N := fun y => (M * rieszConstant N alpha * r ^ (alpha - (N : ℝ))) * decay d y
  have hn : Integrable near (lebesgue N) := ((kernelCutoff_integrable hN ha haN r).comp_sub_left x).const_mul K
  have hf : Integrable far (lebesgue N) := (decay_integrable hN hd).const_mul _
  have hmajor : ∀ᵐ y ∂lebesgue N,
      ‖rieszKernel N alpha (x - y) * rho y‖ ≤ near y + far y := by
    apply Eventually.of_forall
    intro y
    rw [norm_mul]
    have hfar0 : 0 ≤ far y := by
      dsimp only [far]
      exact mul_nonneg (mul_nonneg (mul_nonneg hM (rieszConstant_pos ha haN).le)
        (Real.rpow_nonneg hr.le _)) (decay_pos d y).le
    by_cases hy : x - y ∈ Metric.ball (0 : Space N) r
    · have hy' : ‖x - y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      have hkn : ‖rieszKernel N alpha (x - y)‖ = rieszKernel N alpha (x - y) :=
        Real.norm_of_nonneg (rieszKernel_nonneg ha haN _)
      have hh : ‖rieszKernel N alpha (x - y)‖ * ‖rho y‖ ≤ near y := by
        simpa only [near, kernelCutoff, indicator_of_mem hy, hkn, mul_comm] using
          mul_le_mul_of_nonneg_left (hnear y hy') (rieszKernel_nonneg ha haN (x - y))
      exact hh.trans (le_add_of_nonneg_right hfar0)
    · have hy' : r ≤ ‖x - y‖ := by
        have h : ¬ ‖x - y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
        exact le_of_not_gt h
      have hh := mul_le_mul (far_kernel_bound ha haN hr hy') (hb y) (norm_nonneg _)
        (mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hr.le _))
      simpa only [near, kernelCutoff, indicator_of_notMem hy, mul_zero, zero_add, far,
        mul_assoc, mul_left_comm, mul_comm] using hh
  have hmeas : AEStronglyMeasurable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) :=
    ((rieszKernel_measurable N alpha).comp
      ((measurable_const : Measurable (fun _ : Space N => x)).sub measurable_id)).aestronglyMeasurable.mul hrho
  have hi : Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) :=
    (hn.add hf).mono' hmeas hmajor
  refine ⟨hi, ?_⟩
  have hbound := norm_integral_le_of_norm_le (hn.add hf) hmajor
  have hni : (∫ y, near y ∂lebesgue N) = K * r ^ alpha * kernelMassOne N alpha := by
    rw [show near = fun y => K * kernelCutoff N alpha r (x - y) from rfl, integral_const_mul,
      integral_sub_left_eq_self (kernelCutoff N alpha r) (lebesgue N) x,
      kernelCutoff, integral_indicator measurableSet_ball, kernel_ball_integral_scale hr]
    ring
  have hfi : (∫ y, far y ∂lebesgue N) =
      M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by
    rw [show far = fun y => (M * rieszConstant N alpha * r ^ (alpha - (N : ℝ))) * decay d y from rfl,
      integral_const_mul]
    rfl
  change ‖densityPotential N alpha rho x‖ ≤ ∫ y, near y + far y ∂lebesgue N at hbound
  rw [integral_add hn hf, hni, hfi] at hbound
  exact hbound

def decayConstant (N : ℕ) (alpha d : ℝ) : ℝ :=
  (3 : ℝ) ^ (N : ℝ) * (kernelMassOne N alpha + rieszConstant N alpha * decayMass N d)

theorem decayConstant_nonneg {N : ℕ} {alpha d : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : 0 ≤ decayConstant N alpha d :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (kernelMassOne_nonneg ha haN)
    (mul_nonneg (rieszConstant_pos ha haN).le (decayMass_nonneg N d)))

private theorem scaled_power_bound {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : 2 ≤ ‖x‖) :
    (‖x‖ / 2) ^ (alpha - (N : ℝ)) ≤ (3 : ℝ) ^ (N : ℝ) *
      (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
  have hs : 0 < (1 + ‖x‖) / 3 := by positivity
  have hsR : (1 + ‖x‖) / 3 ≤ ‖x‖ / 2 := by linarith
  calc
    _ ≤ ((1 + ‖x‖) / 3) ^ (alpha - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs hsR (sub_nonpos.mpr haN.le)
    _ = (1 + ‖x‖) ^ (alpha - (N : ℝ)) * (3 : ℝ) ^ ((N : ℝ) - alpha) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    _ ≤ _ := by
      rw [mul_comm ((3 : ℝ) ^ (N : ℝ))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_nonneg (by positivity) _)

/-- Exact original potential decay, with row integrability also paid.
No positivity, radiality, compact support or differentiability of rho is added. -/
theorem densityPotential_decay {N : ℕ} (hN : 1 ≤ N) {alpha d M : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d) (hM : 0 ≤ M)
    {rho : Profile N} (hrho : AEStronglyMeasurable rho (lebesgue N))
    (hb : ∀ y, ‖rho y‖ ≤ M * decay d y) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N alpha rho x‖ ≤ M * decayConstant N alpha d *
        (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  let B : ℝ := kernelMassOne N alpha + rieszConstant N alpha * decayMass N d
  have hB : 0 ≤ B := add_nonneg (kernelMassOne_nonneg ha haN)
    (mul_nonneg (rieszConstant_pos ha haN).le (decayMass_nonneg N d))
  by_cases hx : 2 ≤ ‖x‖
  · let r : ℝ := ‖x‖ / 2
    have hr1 : 1 ≤ r := by dsimp only [r]; linarith
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hn : ∀ y, ‖x - y‖ < r → ‖rho y‖ ≤ M * r ^ (-d) := by
      intro y hy
      have hnorm : r ≤ 1 + ‖y‖ := by
        have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc
            ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        dsimp only [r] at hy ⊢
        linarith
      exact (hb y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hnorm (neg_nonpos.mpr hd0.le)) hM)
    obtain ⟨hi, hbound⟩ := row_split hN ha haN hd hM
      (mul_nonneg hM (Real.rpow_nonneg hr.le _)) hr hrho x hb hn
    refine ⟨hi, ?_⟩
    have hp : r ^ (-d) * r ^ alpha ≤ r ^ (alpha - (N : ℝ)) := by
      rw [← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hb1 : M * r ^ (-d) * r ^ alpha * kernelMassOne N alpha +
        M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d ≤
        M * B * r ^ (alpha - (N : ℝ)) := by
      calc
        _ = M * (r ^ (-d) * r ^ alpha) * kernelMassOne N alpha +
          M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := by ring
        _ ≤ M * r ^ (alpha - (N : ℝ)) * kernelMassOne N alpha +
          M * rieszConstant N alpha * r ^ (alpha - (N : ℝ)) * decayMass N d := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hM)
            (kernelMassOne_nonneg ha haN)) le_rfl
        _ = _ := by dsimp only [B]; ring
    calc
      _ ≤ M * B * r ^ (alpha - (N : ℝ)) := hbound.trans hb1
      _ ≤ M * B * ((3 : ℝ) ^ (N : ℝ) * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (scaled_power_bound ha haN hx) (mul_nonneg hM hB)
      _ = _ := by dsimp only [decayConstant, B]; ring
  · have hn : ∀ y, ‖x - y‖ < 1 → ‖rho y‖ ≤ M := by
      intro y hy
      exact (hb y).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (decay_le_one hd0.le y) hM)
    obtain ⟨hi, hbound⟩ := row_split hN ha haN hd hM hM zero_lt_one hrho x hb hn
    refine ⟨hi, ?_⟩
    have hscale : 1 ≤ (3 : ℝ) ^ (N : ℝ) * (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
      have hp : (3 : ℝ) ^ (alpha - (N : ℝ)) ≤ (1 + ‖x‖) ^ (alpha - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [not_le.mp hx])
          (sub_nonpos.mpr haN.le)
      calc
        1 ≤ (3 : ℝ) ^ alpha := Real.one_le_rpow (by norm_num) ha.le
        _ = (3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (alpha - (N : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by norm_num) _)
    calc
      _ ≤ M * kernelMassOne N alpha +
          M * rieszConstant N alpha * decayMass N d := by
        simpa only [Real.one_rpow, mul_one] using hbound
      _ = M * B := by dsimp only [B]; ring
      _ ≤ M * B * ((3 : ℝ) ^ (N : ℝ) * (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (mul_nonneg hM hB))
      _ = _ := by dsimp only [decayConstant, B]; ring

private theorem gamma_differentiableAt_pos {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ Real.Gamma s := by
  apply Real.differentiableAt_Gamma
  intro n
  exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hs)

theorem rieszConstant_differentiableAt {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) : DifferentiableAt ℝ (rieszConstant N) alpha := by
  have hnum : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (((N : ℝ) - a) / 2)) alpha := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (𝕜 := ℝ) (g := Real.Gamma)
        (f := fun a : ℝ => ((N : ℝ) - a) / 2) alpha
        (gamma_differentiableAt_pos (by linarith : 0 < ((N : ℝ) - alpha) / 2))
        (by fun_prop : DifferentiableAt ℝ (fun a : ℝ => ((N : ℝ) - a) / 2) alpha)
  have hgam : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (a / 2)) alpha := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (𝕜 := ℝ) (g := Real.Gamma) (f := fun a : ℝ => a / 2) alpha
        (gamma_differentiableAt_pos (half_pos ha))
        (by fun_prop : DifferentiableAt ℝ (fun a : ℝ => a / 2) alpha)
  have hpow : DifferentiableAt ℝ (fun a : ℝ => (2 : ℝ) ^ a) alpha :=
    (Real.hasStrictDerivAt_const_rpow two_pos alpha).hasDerivAt.differentiableAt
  have hden := (hpow.const_mul (Real.pi ^ ((N : ℝ) / 2))).mul hgam
  exact hnum.div hden (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    (Real.rpow_pos_of_pos two_pos alpha).ne') (Real.Gamma_pos_of_pos (half_pos ha)).ne')

private theorem kernelMassOne_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    kernelMassOne N alpha = rieszConstant N alpha * TfcTf000.AlphaZero.sphereCoefficient N / alpha := by
  calc
    _ = ∫ z, rieszNearKernel N alpha z ∂lebesgue N := by
      rw [rieszNearKernel, integral_indicator measurableSet_ball]
      rfl
    _ = TfcTf000.AlphaZero.kernelMassFactor N alpha := TfcTf000.AlphaZero.rieszNear_integral hN ha haN
    _ = _ := TfcTf000.AlphaZero.kernelMassFactor_eq_rieszConstant hN ha

private theorem decayConstant_continuousOn {N : ℕ} (hN : 1 ≤ N) (d : ℝ) :
    ContinuousOn (fun a => decayConstant N a d) (Ioo (0 : ℝ) (N : ℝ)) := by
  have hc : ContinuousOn (fun a : ℝ => (3 : ℝ) ^ (N : ℝ) *
      (rieszConstant N a * TfcTf000.AlphaZero.sphereCoefficient N / a +
        rieszConstant N a * decayMass N d)) (Ioo (0 : ℝ) (N : ℝ)) := by
    intro a ha
    have hca := (rieszConstant_differentiableAt ha.1 ha.2).continuousAt
    exact (((hca.mul_const _).div continuousAt_id ha.1.ne').add
      (hca.mul_const _)).const_mul _ |>.continuousWithinAt
  apply hc.congr
  intro a ha
  simp only [decayConstant, kernelMassOne_eq hN ha.1 ha.2]

/-- One actual constant for every alpha in a fixed compact original interval.
Its quantification is before rho, its amplitude bound and the evaluation point. -/
theorem densityPotential_uniform_decay {N : ℕ} (hN : 1 ≤ N) {a b d : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) (hd : (N : ℝ) < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc a b, ∀ M : ℝ, 0 ≤ M →
      ∀ rho : Profile N, AEStronglyMeasurable rho (lebesgue N) →
        (∀ y, ‖rho y‖ ≤ M * decay d y) → ∀ x : Space N,
          Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) ∧
            ‖densityPotential N alpha rho x‖ ≤ M * C * (1 + ‖x‖) ^ (alpha - (N : ℝ)) := by
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) (N : ℝ) := fun alpha h =>
    ⟨ha.trans_le h.1, h.2.trans_lt hbN⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((decayConstant_continuousOn hN d).mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun alpha halpha M hM rho hrho hbound x => ?_⟩
  obtain ⟨hi, hdecay⟩ := densityPotential_decay hN (hsub halpha).1 (hsub halpha).2 hd hM hrho hbound x
  refine ⟨hi, hdecay.trans ?_⟩
  have hc1 : |decayConstant N alpha d| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC alpha halpha
  have hc : decayConstant N alpha d ≤ max C 0 :=
    (le_abs_self _).trans (hc1.trans (le_max_left _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hM) (Real.rpow_nonneg (by positivity) _)

end TfcTf000.NearNewtonRieszDecay
end S03

section S04
/-!
# The actual mixed quantitative Young bound for finite density moments

F043 / TF008, all-ground-state-compactness Section 2, mixed form of (2.4).
The complete already proved finite-three-product Holder bridge is reused
transparently because its prior declaration is private; no new mathematical
credit is attached to that unchanged helper or the Haar shear facts. The
delta permits two different arbitrary real densities and retains all three
unnormalized moments, including zero. Frozen YoungEnergy pays qualitative
product integrability. No HLS, kernel symmetry or sign input is added.
-/

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.NearNewtonYoung

open TfcTf000.AlphaZero

private theorem integral_weighted_product_three {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {F G H : X → ℝ} {a b c : ℝ}
    (hF : Integrable F mu) (hG : Integrable G mu) (hH : Integrable H mu)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (hHn : ∀ x, 0 ≤ H x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    (∫ x, F x ^ a * G x ^ b * H x ^ c ∂mu) ≤
      (∫ x, F x ∂mu) ^ a * (∫ x, G x ∂mu) ^ b * (∫ x, H x ∂mu) ^ c := by
  let v : Fin 3 → X → ℝ≥0∞ :=
    ![fun x => ENNReal.ofReal (F x), fun x => ENNReal.ofReal (G x), fun x => ENNReal.ofReal (H x)]
  let w : Fin 3 → ℝ := ![a, b, c]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (v i) mu := by
    intro i hi
    fin_cases i
    · exact hF.aemeasurable.ennreal_ofReal
    · exact hG.aemeasurable.ennreal_ofReal
    · exact hH.aemeasurable.ennreal_ofReal
  have hw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simpa [Fin.sum_univ_three, w] using hsum
  have hwn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i hi
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h := ENNReal.lintegral_prod_norm_pow_le (Finset.univ : Finset (Fin 3)) hv hw hwn
  simp only [Fin.prod_univ_three, v, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  have hFn' : 0 ≤ᵐ[mu] F := Filter.Eventually.of_forall hFn
  have hGn' : 0 ≤ᵐ[mu] G := Filter.Eventually.of_forall hGn
  have hHn' : 0 ≤ᵐ[mu] H := Filter.Eventually.of_forall hHn
  have hFt : (∫⁻ x, ENNReal.ofReal (F x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hFn').2 hF
  have hGt : (∫⁻ x, ENNReal.ofReal (G x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hGn').2 hG
  have hHt : (∫⁻ x, ENNReal.ofReal (H x) ∂mu) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hH.aestronglyMeasurable hHn').2 hH
  have htop := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha hFt)
      (ENNReal.rpow_ne_top_of_nonneg hb hGt)) (ENNReal.rpow_ne_top_of_nonneg hc hHt)
  have hreal := ENNReal.toReal_mono htop h
  have hm : AEStronglyMeasurable (fun x => F x ^ a * G x ^ b * H x ^ c) mu :=
    (((hF.aemeasurable.pow_const a).mul (hG.aemeasurable.pow_const b)).mul
      (hH.aemeasurable.pow_const c)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[mu] (fun x => F x ^ a * G x ^ b * H x ^ c) :=
    Filter.Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b))
        (Real.rpow_nonneg (hHn x) c)
  have hprod : (∫⁻ x, ENNReal.ofReal (F x ^ a * G x ^ b * H x ^ c) ∂mu) =
      ∫⁻ x, ENNReal.ofReal (F x) ^ a * ENNReal.ofReal (G x) ^ b * ENNReal.ofReal (H x) ^ c ∂mu := by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hFn x) a) (Real.rpow_nonneg (hGn x) b)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hFn x) a),
      ENNReal.ofReal_rpow_of_nonneg (hFn x) ha,
      ENNReal.ofReal_rpow_of_nonneg (hGn x) hb,
      ENNReal.ofReal_rpow_of_nonneg (hHn x) hc]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hprod]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← integral_eq_lintegral_of_nonneg_ae hFn' hF.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hGn' hG.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hHn' hH.aestronglyMeasurable] at hreal
  exact hreal

/-- Exact mixed Young bound with both independent finite density moments. -/
theorem mixed_pair_norm_integral_bound {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    (∫ z, ‖pairIntegrand K f g z‖ ∂((lebesgue N).prod (lebesgue N))) ≤
      (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |g x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let a : ℝ := 1 - 1 / t
  let b : ℝ := 1 / (2 * t)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hrel : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [hr.ne', ht0.ne'] at h
    nlinarith
  have ha : 0 ≤ a := by
    have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by simpa only [one_mul] using ht.le)
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum : a + b + b = 1 := by dsimp [a, b]; field_simp [ht0.ne'] <;> ring
  have hexp : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp [ht0.ne'] <;> nlinarith [hrel]
  have htexp : t * b + t * b = 1 := by
    dsimp [b]
    field_simp [ht0.ne'] <;> ring
  have hab : a + b = 1 / r := by
    dsimp [a, b]
    field_simp [hr.ne', ht0.ne'] <;> nlinarith [hrel]
  have hbb : b + b = 1 / t := by dsimp [b]; field_simp [ht0.ne'] <;> ring
  have hfI : Integrable (fun x => |f x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hgI : Integrable (fun x => |g x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKI : Integrable (fun x => |K x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  let F : Space N × Space N → ℝ := fun z => |f z.1| ^ r * |g z.2| ^ r
  let G : Space N × Space N → ℝ := fun z => |f z.1| ^ r * |K (z.1 - z.2)| ^ t
  let H : Space N × Space N → ℝ := fun z => |g z.2| ^ r * |K (z.1 - z.2)| ^ t
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) := hfI.mul_prod hgI
  have hGI : Integrable G ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hfI hKI ⊢
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hfI.mul_prod hKI.comp_neg)
    simpa only [Function.comp_def, G, neg_sub] using h
  have hHI : Integrable H ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hgI hKI ⊢
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKI.mul_prod hgI)
    simpa only [Function.comp_def, H, mul_comm] using h
  have hFn : ∀ z, 0 ≤ F z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hGn : ∀ z, 0 ≤ G z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hHn : ∀ z, 0 ≤ H z := fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hFint : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) =
      (∫ x, |f x| ^ r ∂lebesgue N) * (∫ x, |g x| ^ r ∂lebesgue N) :=
    integral_prod_mul (fun x : Space N => |f x| ^ r) (fun x : Space N => |g x| ^ r)
  have hGint : (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) =
      (∫ x, |f x| ^ r ∂lebesgue N) * (∫ x, |K x| ^ t ∂lebesgue N) := by
    rw [integral_prod _ hGI]
    simp only [G]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x| ^ t) (lebesgue N)]
    rw [integral_mul_const]
  have hHint : (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) =
      (∫ x, |g x| ^ r ∂lebesgue N) * (∫ x, |K x| ^ t ∂lebesgue N) := by
    rw [integral_prod_symm _ hHI]
    simp only [H]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => |K x| ^ t)]
    rw [integral_mul_const]
  have hfactor : ∀ z : Space N × Space N,
      ‖pairIntegrand K f g z‖ = F z ^ a * G z ^ b * H z ^ b := by
    intro z
    symm
    dsimp only [F, G, H]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [← Real.rpow_mul (abs_nonneg (f z.1)), ← Real.rpow_mul (abs_nonneg (g z.2)),
      ← Real.rpow_mul (abs_nonneg (K (z.1 - z.2)))]
    calc
      _ = (|f z.1| ^ (r * a) * |f z.1| ^ (r * b)) *
          (|g z.2| ^ (r * a) * |g z.2| ^ (r * b)) *
          (|K (z.1 - z.2)| ^ (t * b) * |K (z.1 - z.2)| ^ (t * b)) := by
        ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg (f z.1)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (g z.2)) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg (abs_nonneg (K (z.1 - z.2))) (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb),
          hexp, htexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]
        ring
  have hfnonneg : 0 ≤ (∫ x, |f x| ^ r ∂lebesgue N) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hgnonneg : 0 ≤ (∫ x, |g x| ^ r ∂lebesgue N) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hKnonneg : 0 ≤ (∫ x, |K x| ^ t ∂lebesgue N) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hgm := integral_weighted_product_three hFI hGI hHI hFn hGn hHn ha hb hb hsum
  rw [hFint, hGint, hHint] at hgm
  calc
    _ = ∫ z, F z ^ a * G z ^ b * H z ^ b ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall hfactor)
    _ ≤ _ := hgm
    _ = ((∫ x, |f x| ^ r ∂lebesgue N) ^ a * (∫ x, |f x| ^ r ∂lebesgue N) ^ b) *
        ((∫ x, |g x| ^ r ∂lebesgue N) ^ a * (∫ x, |g x| ^ r ∂lebesgue N) ^ b) *
        ((∫ x, |K x| ^ t ∂lebesgue N) ^ b * (∫ x, |K x| ^ t ∂lebesgue N) ^ b) := by
      rw [Real.mul_rpow hfnonneg hgnonneg, Real.mul_rpow hfnonneg hKnonneg,
        Real.mul_rpow hgnonneg hKnonneg]
      ring
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg hfnonneg ha hb,
        ← Real.rpow_add_of_nonneg hgnonneg ha hb,
        ← Real.rpow_add_of_nonneg hKnonneg hb hb, hab, hbb]

theorem mixed_pairEnergy_abs_bound {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    |pairEnergy K f g| ≤
      (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |g x| ^ r ∂lebesgue N) ^ (1 / r) *
      (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) := by
  calc
    _ ≤ ∫ z, ‖pairIntegrand K f g z‖ ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand K f g)
    _ ≤ _ := mixed_pair_norm_integral_bound hr ht hbalance hf hg hK

/-- The frozen mixed integrability theorem and the new exact norm bound. -/
theorem mixed_pair_data {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (pairIntegrand K f g) ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy K f g| ≤
        (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r) *
        (∫ x, |g x| ^ r ∂lebesgue N) ^ (1 / r) *
        (∫ x, |K x| ^ t ∂lebesgue N) ^ (1 / t) :=
  ⟨YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hf hg hK,
    mixed_pairEnergy_abs_bound hr ht hbalance hf hg hK⟩

end TfcTf000.NearNewtonYoung
end S04

section S05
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
end S05
