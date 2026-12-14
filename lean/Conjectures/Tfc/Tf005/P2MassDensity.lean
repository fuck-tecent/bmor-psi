import Conjectures.Tfc.Tf005.P2MassEnvelope
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Probability densities and the actual square-root competitor

Step 4 of the existing U-P2-MASS proof.  The density domain below is the
literal nonnegative L1/L^(q/2) probability domain.  Every such density gives
an actual original real L2/Lq profile of the derived ground mass.  Finiteness
of the original Riesz interaction is then supplied by UniversalIntegrability.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.P2Mass

def DensityDomain (params : Parameters) (sigma : Profile params.N) : Prop :=
  NonnegativeAE sigma ∧ Integrable sigma (lebesgue params.N) ∧
    (∫ x, sigma x ∂lebesgue params.N) = 1 ∧
    MemLp sigma (ENNReal.ofReal (entropyExponent params)) (lebesgue params.N)

def normalizedDensity {N : ℕ} (u : Profile N) : Profile N :=
  fun x => (massL2 u)⁻¹ * |u x| ^ 2

def liftDensity {N : ℕ} (A : ℝ) (sigma : Profile N) : Profile N :=
  fun x => Real.sqrt (A * sigma x)

theorem normalizedDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    DensityDomain params (normalizedDensity u) := by
  have hA := hu.massL2_pos hnz
  refine ⟨Filter.Eventually.of_forall (fun x =>
    mul_nonneg (inv_nonneg.mpr hA.le) (sq_nonneg |u x|)),
    hu.massL2_integrable.const_mul _, ?_, ?_⟩
  · change (∫ x, (massL2 u)⁻¹ * |u x| ^ 2 ∂lebesgue params.N) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA.ne'
  · have hexp : ENNReal.ofReal (entropyExponent params) = ENNReal.ofReal params.q / 2 := by
      unfold entropyExponent
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hpower : MemLp (fun x => |u x| ^ 2)
        (ENNReal.ofReal (entropyExponent params)) (lebesgue params.N) := by
      rw [hexp]
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two] using
        hu.2.norm_rpow_div (2 : ℝ≥0∞)
    exact hpower.const_mul _

theorem ground_normalizedDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) : DensityDomain params (normalizedDensity u) :=
  normalizedDensity_domain hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1

theorem density_entropy_integrable {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma) :
    Integrable (fun x => sigma x ^ entropyExponent params) (lebesgue params.N) := by
  have hm : 0 < entropyExponent params := by
    unfold entropyExponent
    exact div_pos hparams.q_pos two_pos
  have hint := hsigma.2.2.2.integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top
  apply hint.congr
  filter_upwards [hsigma.1] with x hx
  simp only [ENNReal.toReal_ofReal hm.le, Real.norm_eq_abs, abs_of_nonneg hx]

theorem liftDensity_nonnegative {N : ℕ} (A : ℝ) (sigma : Profile N) (x : Space N) :
    0 ≤ liftDensity A sigma x := Real.sqrt_nonneg _

theorem liftDensity_square {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    (fun x => liftDensity A sigma x ^ 2) =ᵐ[lebesgue params.N] fun x => A * sigma x := by
  filter_upwards [hsigma.1] with x hx
  exact Real.sq_sqrt (mul_nonneg hA hx)

theorem liftDensity_q_power {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    absPow params.q (liftDensity A sigma) =ᵐ[lebesgue params.N]
      fun x => A ^ entropyExponent params * sigma x ^ entropyExponent params := by
  filter_upwards [hsigma.1] with x hx
  unfold absPow liftDensity entropyExponent
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.rpow_div_two_eq_sqrt params.q (mul_nonneg hA hx), Real.mul_rpow hA hx]

/-- The full L2/Lq legality of the square-root competitor is proved. -/
theorem liftDensity_admissible {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 ≤ A) : AdmissibleFunction params (liftDensity A sigma) := by
  have hmeas : AEStronglyMeasurable (liftDensity A sigma) (lebesgue params.N) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hsigma.2.1.1.const_mul A)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr ?_, ?_⟩
  · exact (hsigma.2.1.const_mul A).congr (liftDensity_square hsigma hA).symm
  · apply (integrable_norm_rpow_iff hmeas
      (ENNReal.ofReal_ne_zero_iff.mpr hparams.q_pos) ENNReal.ofReal_ne_top).mp
    have hint := (density_entropy_integrable hparams hsigma).const_mul
      (A ^ entropyExponent params)
    apply hint.congr
    have heq := liftDensity_q_power hsigma hA
    filter_upwards [heq] with x hx
    simpa only [ENNReal.toReal_ofReal hparams.q_pos.le, Real.norm_eq_abs, absPow] using hx.symm

theorem liftDensity_massL2 {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    massL2 (liftDensity A sigma) = A := by
  unfold massL2
  have heq := liftDensity_square hsigma hA
  have habs : (fun x => |liftDensity A sigma x| ^ 2) =ᵐ[lebesgue params.N]
      fun x => A * sigma x := by
    filter_upwards [heq] with x hx
    simpa only [sq_abs] using hx
  rw [integral_congr_ae habs, integral_const_mul, hsigma.2.2.1, mul_one]

theorem liftDensity_localLq {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    localLq params.q (liftDensity A sigma) = A ^ entropyExponent params *
      ∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N := by
  unfold localLq
  rw [integral_congr_ae (liftDensity_q_power hsigma hA), integral_const_mul]

theorem liftDensity_nonzero {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 < A) : NonzeroAE (liftDensity A sigma) := by
  intro hzero
  have hz := (liftDensity_admissible hparams hsigma hA.le).massL2_eq_zero_iff.mpr hzero
  rw [liftDensity_massL2 hsigma hA.le] at hz
  exact hA.ne' hz

theorem normalizedDensity_liftDensity {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    normalizedDensity (liftDensity A sigma) =ᵐ[lebesgue params.N] sigma := by
  have hsq := liftDensity_square hsigma hA.le
  filter_upwards [hsq] with x hx
  unfold normalizedDensity
  rw [liftDensity_massL2 hsigma hA.le, sq_abs, hx]
  field_simp [hA.ne']

theorem liftDensity_normalizedDensity {N : ℕ} {u : Profile N}
    (hu : NonnegativeAE u) (hA : 0 < massL2 u) :
    liftDensity (massL2 u) (normalizedDensity u) =ᵐ[lebesgue N] u := by
  filter_upwards [hu] with x hx
  unfold liftDensity normalizedDensity
  have hcancel : massL2 u * ((massL2 u)⁻¹ * |u x| ^ 2) = |u x| ^ 2 := by
    field_simp [hA.ne']
  rw [hcancel, Real.sqrt_sq_eq_abs, abs_abs, abs_of_nonneg hx]

end TfcTf000.P2Mass
