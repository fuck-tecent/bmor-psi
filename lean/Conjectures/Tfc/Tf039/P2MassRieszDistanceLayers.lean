import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf039.P2MassDensity
import Mathlib

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# The literal probability interaction energy

Step 4 of the existing U-P2-MASS proof.  The DYY coefficient is determined
by the derived original ground mass.  The actual Gamma kernel and actual
Lebesgue integrals are used.  The row, outer and double integrals are finite
on the whole probability domain through the legal square-root competitor.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

def gamma (params : Parameters) (A : ℝ) : ℝ :=
  params.q * A ^ (2 - entropyExponent params) / (2 * (entropyExponent params - 1))

def energyFactor (params : Parameters) (A : ℝ) : ℝ :=
  params.q / (A ^ entropyExponent params * (entropyExponent params - 1))

def densityPotential (params : Parameters) (sigma : Profile params.N)
    (x : Space params.N) : ℝ :=
  ∫ y, rieszKernel params.N params.alpha (x - y) * sigma y ∂lebesgue params.N

def densityInteraction (params : Parameters) (sigma : Profile params.N) : ℝ :=
  ∫ x, sigma x * densityPotential params sigma x ∂lebesgue params.N

def attractiveKernel (params : Parameters) (A : ℝ) (x : Space params.N) : ℝ :=
  -gamma params A * rieszKernel params.N params.alpha x

def attractivePotential (params : Parameters) (A : ℝ) (sigma : Profile params.N)
    (x : Space params.N) : ℝ :=
  ∫ y, attractiveKernel params A (x - y) * sigma y ∂lebesgue params.N

def probabilityEnergy (params : Parameters) (A : ℝ) (sigma : Profile params.N) : ℝ :=
  (∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N) /
      (entropyExponent params - 1) +
    (∫ x, sigma x * attractivePotential params A sigma x ∂lebesgue params.N) / 2

theorem gamma_pos {params : Parameters} (hq : 4 ≤ params.q) {A : ℝ} (hA : 0 < A) :
    0 < gamma params A := by
  have hm := entropyExponent_ge_two hq
  unfold gamma
  exact div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hA _))
    (mul_pos two_pos (by linarith))

theorem energyFactor_pos {params : Parameters} (hq : 4 ≤ params.q)
    {A : ℝ} (hA : 0 < A) : 0 < energyFactor params A := by
  have hm := entropyExponent_ge_two hq
  unfold energyFactor
  exact div_pos (by linarith) (mul_pos (Real.rpow_pos_of_pos hA _) (by linarith))

theorem attractivePotential_eq (params : Parameters) (A : ℝ)
    (sigma : Profile params.N) (x : Space params.N) :
    attractivePotential params A sigma x = -gamma params A * densityPotential params sigma x := by
  unfold attractivePotential attractiveKernel densityPotential
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

theorem probabilityEnergy_eq (params : Parameters) (A : ℝ) (sigma : Profile params.N) :
    probabilityEnergy params A sigma =
      (∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N) /
        (entropyExponent params - 1) - gamma params A / 2 * densityInteraction params sigma := by
  unfold probabilityEnergy densityInteraction
  simp_rw [attractivePotential_eq]
  have hi : (∫ x, sigma x * (-gamma params A * densityPotential params sigma x)
        ∂lebesgue params.N) =
      -gamma params A * ∫ x, sigma x * densityPotential params sigma x ∂lebesgue params.N := by
    calc
      _ = ∫ x, -gamma params A * (sigma x * densityPotential params sigma x)
          ∂lebesgue params.N := by congr 1; funext x; ring
      _ = _ := integral_const_mul _ _
  rw [hi]
  ring

theorem liftDensity_absPow_quadratic {params : Parameters} (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    absPow params.p (liftDensity A sigma) =ᵐ[lebesgue params.N] fun x => A * sigma x := by
  have hsq := liftDensity_square hsigma hA
  filter_upwards [hsq] with x hx
  simpa only [absPow, hp, Real.rpow_two, sq_abs] using hx

theorem liftDensity_potential {params : Parameters} (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 ≤ A) (x : Space params.N) :
    potential params (liftDensity A sigma) x = A * densityPotential params sigma x := by
  unfold potential densityPotential
  calc
    _ = ∫ y, A * (rieszKernel params.N params.alpha (x - y) * sigma y)
        ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [liftDensity_absPow_quadratic hp hsigma hA] with y hy
      rw [hy]
      ring
    _ = _ := integral_const_mul _ _

theorem liftDensity_interaction {params : Parameters} (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    interaction params (liftDensity A sigma) = A ^ 2 * densityInteraction params sigma := by
  unfold interaction densityInteraction
  calc
    _ = ∫ x, A ^ 2 * (sigma x * densityPotential params sigma x) ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [liftDensity_absPow_quadratic hp hsigma hA] with x hx
      rw [liftDensity_potential hp hsigma hA, hx]
      ring
    _ = _ := integral_const_mul _ _

theorem densityPotential_integrable_ae {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    ∀ᵐ x ∂lebesgue params.N,
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) * sigma y)
        (lebesgue params.N) := by
  have hrows := (liftDensity_admissible hparams hsigma hA.le).potential_integrable_ae hparams
  filter_upwards [hrows] with x hx
  apply (hx.const_mul A⁻¹).congr
  filter_upwards [liftDensity_absPow_quadratic hp hsigma hA.le] with y hy
  rw [hy]
  field_simp [hA.ne']

theorem densityInteraction_outer_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    Integrable (fun x => sigma x * densityPotential params sigma x) (lebesgue params.N) := by
  have hi := (liftDensity_admissible hparams hsigma hA.le).outer_integrable hparams
  apply (hi.const_mul ((A ^ 2)⁻¹)).congr
  filter_upwards [liftDensity_absPow_quadratic hp hsigma hA.le] with x hx
  rw [liftDensity_potential hp hsigma hA.le, hx]
  field_simp [hA.ne']
  <;> ring

theorem densityInteraction_double_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    Integrable (fun z : Space params.N × Space params.N =>
      sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hi := (liftDensity_admissible hparams hsigma hA.le).coulomb_integrable hparams
  have hsq := liftDensity_absPow_quadratic hp hsigma hA.le
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsq
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsq
  apply (hi.const_mul ((A ^ 2)⁻¹)).congr
  filter_upwards [hfst, hsnd] with z hz₁ hz₂
  change absPow params.p (liftDensity A sigma) z.1 = A * sigma z.1 at hz₁
  change absPow params.p (liftDensity A sigma) z.2 = A * sigma z.2 at hz₂
  rw [hz₁, hz₂]
  field_simp [hA.ne']
  <;> ring

theorem densityInteraction_eq_double {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    densityInteraction params sigma =
      ∫ z : Space params.N × Space params.N,
        sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  rw [integral_prod _ (densityInteraction_double_integrable hparams hp hsigma hA)]
  unfold densityInteraction densityPotential
  congr 1
  funext x
  change sigma x * (∫ y, rieszKernel params.N params.alpha (x - y) * sigma y
      ∂lebesgue params.N) =
    ∫ y, sigma x * (rieszKernel params.N params.alpha (x - y) * sigma y)
      ∂lebesgue params.N
  exact (integral_const_mul (sigma x) _).symm

theorem gamma_eq {params : Parameters} {A : ℝ} (hA : 0 < A) :
    gamma params A = params.q * A ^ 2 /
      (2 * (A ^ entropyExponent params) * (entropyExponent params - 1)) := by
  unfold gamma
  rw [Real.rpow_sub hA, Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact DYY energy is a positive multiple of the actual original F. -/
theorem probabilityEnergy_eq_fixedMassEnergy {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2) (hq : 4 ≤ params.q)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    probabilityEnergy params A sigma =
      energyFactor params A * fixedMassEnergy params (liftDensity A sigma) := by
  have hm : entropyExponent params - 1 ≠ 0 := by have := entropyExponent_ge_two hq; linarith
  have hAm := (Real.rpow_pos_of_pos hA (entropyExponent params)).ne'
  rw [probabilityEnergy_eq, gamma_eq hA]
  unfold fixedMassEnergy energyFactor
  rw [liftDensity_localLq hsigma hA.le, liftDensity_interaction hp hsigma hA.le]
  field_simp [hm, hAm, hparams.q_pos.ne']
  <;> ring

theorem ground_probabilityEnergy_eq {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q) :
    probabilityEnergy params (massL2 u) (normalizedDensity u) =
      energyFactor params (massL2 u) * fixedMassEnergy params u := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  rw [probabilityEnergy_eq_fixedMassEnergy hu.isAdmissible hp hq
    (ground_normalizedDensity_domain hu) hA]
  have hAE := liftDensity_normalizedDensity hu.isSolution.2.1 hA
  unfold fixedMassEnergy
  rw [localLq_congr_ae hAE, interaction_congr_ae hAE]

/-- An actual original ground density globally minimizes the literal
probability energy.  Legality, common mass and energy conversion are proved
inside this consumer; no stationary-density or H1 assumption is added. -/
theorem ground_probabilityEnergy_minimizes {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    probabilityEnergy params (massL2 u) (normalizedDensity u) ≤
      probabilityEnergy params (massL2 u) sigma := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  rw [ground_probabilityEnergy_eq hu hp hq,
    probabilityEnergy_eq_fixedMassEnergy hu.isAdmissible hp hq hsigma hA]
  apply mul_le_mul_of_nonneg_left _ (energyFactor_pos hq hA).le
  exact ground_fixed_mass_minimizes hu hp hq
    (liftDensity_admissible hu.isAdmissible hsigma hA.le) (liftDensity_massL2 hsigma hA.le)

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Actual convergent distance-layer rows for the original Riesz kernel

The weight keeps the literal Gamma-normalized rieszConstant. Every positive
distance row is a genuine integrable improper real-power integral. The
singular origin is excluded in the pointwise statement and by an actual
product null-set proof in positive dimension. No integrability at distance
zero or layer-parameter Fubini/strictness conclusion is asserted here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def rieszDistanceWeight (N : ℕ) (alpha s : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * s ^ (alpha - (N : ℝ) - 1)

def rieszDistanceRow (N : ℕ) (alpha d s : ℝ) : ℝ :=
  if d < s then rieszDistanceWeight N alpha s else 0

theorem rieszDistanceWeight_pos {N : ℕ} {alpha s : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hs : 0 < s) :
    0 < rieszDistanceWeight N alpha s :=
  mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos hs _)

theorem rieszDistanceRow_eq_indicator (N : ℕ) (alpha d : ℝ) :
    rieszDistanceRow N alpha d = (Ioi d).indicator (rieszDistanceWeight N alpha) := rfl

theorem rieszDistanceRow_integrable {N : ℕ} {alpha d : ℝ}
    (haN : alpha < (N : ℝ)) (hd : 0 < d) :
    IntegrableOn (rieszDistanceRow N alpha d) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (rieszDistanceWeight N alpha) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : alpha - (N : ℝ) - 1 < -1) hd).const_mul
      (rieszConstant N alpha * ((N : ℝ) - alpha))
  rw [rieszDistanceRow_eq_indicator]
  change Integrable ((Ioi d).indicator (rieszDistanceWeight N alpha))
    (volume.restrict (Ioi (0 : ℝ)))
  rw [integrable_indicator_iff measurableSet_Ioi]
  change Integrable (rieszDistanceWeight N alpha)
    ((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi d))
  rw [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  exact hi

theorem integral_rieszDistanceRow {N : ℕ} {alpha d : ℝ}
    (haN : alpha < (N : ℝ)) (hd : 0 < d) :
    (∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha d s) =
      rieszConstant N alpha * d ^ (alpha - (N : ℝ)) := by
  rw [rieszDistanceRow_eq_indicator, integral_indicator measurableSet_Ioi]
  change (∫ s, rieszDistanceWeight N alpha s
    ∂((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi d))) = _
  rw [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  unfold rieszDistanceWeight
  rw [integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : alpha - (N : ℝ) - 1 < -1) hd]
  rw [show alpha - (N : ℝ) - 1 + 1 = alpha - (N : ℝ) by ring]
  have hn : alpha - (N : ℝ) ≠ 0 := (sub_neg.mpr haN).ne
  field_simp [hn] <;> ring

theorem rieszKernel_eq_distance_row_integral {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N alpha x = ∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha ‖x‖ s := by
  rw [integral_rieszDistanceRow haN (norm_pos_iff.mpr hx),
    rieszKernel_eq_of_ne_zero N alpha hx]

theorem rieszKernel_eq_distance_row_integral_ae {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      rieszKernel N alpha (z.1 - z.2) =
        ∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha ‖z.1 - z.2‖ s := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hxy : ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      z.1 - z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
    exact Filter.Eventually.of_forall (fun x => by
      have h : ∀ᵐ y ∂lebesgue N, y ≠ x := by
        simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
      filter_upwards [h] with y hy
      exact fun hn => hy (sub_eq_zero.mp hn).symm)
  filter_upwards [hxy] with z hz
  exact rieszKernel_eq_distance_row_integral haN hz

end TfcTf000.P2Mass
end
end
