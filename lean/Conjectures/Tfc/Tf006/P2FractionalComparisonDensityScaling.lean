import Conjectures.Tfc.Tf006.P2FractionalComparisonStrictSource
import Conjectures.Tfc.Tf000.Covariance
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original normalized density convolution scaling

F044 / TF006, consumer-proof Section6 lines172-180. The true finite
original Riesz density rows are scaled through the canonical Haar measure,
with unchanged Gamma kernel and every real exponent. Actual nonlinear
source equality gives lambda*V1(mu*x)=V2(x), not merely scale equivalence.
The scalar cancellation below is attributed verbatim private-access reuse
from frozen TfcTf000.Covariance, preserving its generic assumptions and body.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

/-- Verbatim access adaptation of the frozen private TfcTf000.Covariance scalar cancellation. -/
private theorem rpow_sub_nat_mul_pow {t : ℝ} (ht : 0 < t) (alpha : ℝ) (N : ℕ) :
    t ^ (alpha - (N : ℝ)) * t ^ N = t ^ alpha := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  congr 1
  ring

/-- True positive dilation of a finite original-normalized kernel-density row remains L1. -/
theorem normalizedRiesz_density_row_scaled_integrable {N : ℕ} (alpha : ℝ) (rho : Profile N)
    {mu : ℝ} (hmu : 0 < mu) (x : Space N)
    (hrow : Integrable (fun y : Space N => rieszKernel N alpha (mu • x - y) * rho y) (lebesgue N)) :
    Integrable (fun y : Space N => rieszKernel N alpha (x - y) * rho (mu • y)) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let B : Space N → ℝ := fun y => rieszKernel N alpha (x - y) * rho (mu • y)
  have hscaled : Integrable (fun y : Space N =>
      rieszKernel N alpha (mu • x - mu • y) * rho (mu • y)) (lebesgue N) := hrow.comp_smul hmu.ne'
  have hprod : Integrable (fun y : Space N => mu ^ (alpha - (N : ℝ)) * B y) (lebesgue N) := by
    apply hscaled.congr
    filter_upwards [] with y
    change rieszKernel N alpha (mu • x - mu • y) * rho (mu • y) =
      mu ^ (alpha - (N : ℝ)) * (rieszKernel N alpha (x - y) * rho (mu • y))
    rw [← smul_sub, rieszKernel_smul alpha hmu]
    ring
  exact (integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hmu (alpha - (N : ℝ))).ne') B).mp hprod

/-- The exact fixed-Gamma kernel and actual inverse Haar dilation give the normalized convolution identity. -/
theorem normalizedRiesz_density_convolution_dilate_smul {N : ℕ} (alpha : ℝ) (rho : Profile N)
    {mu : ℝ} (hmu : 0 < mu) (x : Space N) :
    (∫ y : Space N, rieszKernel N alpha (mu • x - y) * rho y ∂lebesgue N) =
      mu ^ alpha * ∫ y : Space N, rieszKernel N alpha (x - y) * rho (mu • y) ∂lebesgue N := by
  have hscale (y : Space N) : mu • x - y = mu • (x - mu⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
  calc
    _ = ∫ y : Space N, mu ^ (alpha - (N : ℝ)) *
      (rieszKernel N alpha (x - mu⁻¹ • y) * rho y) ∂lebesgue N := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hscale, rieszKernel_smul alpha hmu]
        ring
    _ = mu ^ (alpha - (N : ℝ)) * ∫ y : Space N,
      (fun t : Space N => rieszKernel N alpha (x - t) * rho (mu • t)) (mu⁻¹ • y) ∂lebesgue N := by
        rw [integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
    _ = mu ^ (alpha - (N : ℝ)) * (mu ^ N *
      ∫ y : Space N, rieszKernel N alpha (x - y) * rho (mu • y) ∂lebesgue N) := by
        congr 1
        simpa [lebesgue, smul_eq_mul] using
          (MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
            (fun t : Space N => rieszKernel N alpha (x - t) * rho (mu • t)) hmu.le)
    _ = _ := by rw [← mul_assoc, rpow_sub_nat_mul_pow hmu]

/-- The actual original solution supplies finite scaled rows before any normalized source-convolution inference. -/
theorem ground_centerMatching_scaled_plasmaDensity_row_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    Integrable (fun y : Space params.N => rieszKernel params.N params.alpha (x - y) *
      plasmaDensity (params := params) w (centerMatchingDilation params u v • y)) (lebesgue params.N) := by
  exact normalizedRiesz_density_row_scaled_integrable params.alpha (plasmaDensity (params := params) w)
    (centerMatchingDilation_pos hp w z hu hv) x
    (ground_potential_row_plasmaDensity w hu hp.p_eq_two (centerMatchingDilation params u v • x))

/-- Actual finite compact source equality fixes the rescaled potentials with the original coefficient. -/
theorem ground_centerMatching_scaled_potentials_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    centerMatchingAmplitude params u v *
      potential params u (centerMatchingDilation params u v • x) = potential params v x := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  let I : ℝ := ∫ y : Space params.N, rieszKernel params.N params.alpha (x - y) *
    plasmaDensity (params := params) w (mu • y) ∂lebesgue params.N
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hfinite : Integrable (fun y : Space params.N => rieszKernel params.N params.alpha (x - y) *
      plasmaDensity (params := params) w (mu • y)) (lebesgue params.N) :=
    ground_centerMatching_scaled_plasmaDensity_row_integrable hp w z hu hv x
  have hU : potential params u (mu • x) = mu ^ params.alpha * I := by
    rw [ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two (mu • x)]
    exact normalizedRiesz_density_convolution_dilate_smul params.alpha
      (plasmaDensity (params := params) w) hmu x
  have hsource : ∀ y : Space params.N,
      (lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • y) =
        plasmaDensity (params := params) z y := by
    intro y
    have h := centerMatching_scaled_density_eq_source hp w z hu hv y
    rw [ground_plasmaComparisonSource_eq_zero hp w z hu hv y] at h
    exact sub_eq_zero.mp h
  calc
    lambda * potential params u (mu • x) = (lambda * mu ^ params.alpha) * I := by rw [hU]; ring
    _ = ∫ y : Space params.N, (lambda * mu ^ params.alpha) *
      (rieszKernel params.N params.alpha (x - y) * plasmaDensity (params := params) w (mu • y))
      ∂lebesgue params.N := (integral_const_mul _ _).symm
    _ = ∫ y : Space params.N, rieszKernel params.N params.alpha (x - y) *
      ((lambda * mu ^ params.alpha) * plasmaDensity (params := params) w (mu • y)) ∂lebesgue params.N := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
    _ = ∫ y : Space params.N, rieszKernel params.N params.alpha (x - y) *
      plasmaDensity (params := params) z y ∂lebesgue params.N := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hsource]
    _ = potential params v x := (ground_potential_eq_plasmaDensity_convolution z hv hp.p_eq_two x).symm

end TfcTf000.P2Fractional
