import Conjectures.Tfc.Tf028.P2MassScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual arbitrary-p alpha-zero quotient and endpoint gauge

F040, shape-proof Section 1. The original parameters and full real own-P
ground definition are retained. The general amplitude/moment-matching APIs
in P2MassScaling are reused; its quadratic quotient theorem is not used.
This file supplies the missing c^(2p) covariance, the source exponents, the
every-ground quotient comparison, and the literal two-moment endpoint gauge.
No normalized profile is asserted to solve the original equation.
-/

noncomputable section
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
