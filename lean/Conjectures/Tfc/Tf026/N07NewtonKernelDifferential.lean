import Conjectures.Tfc.Tf026.N07NewtonKernelCenter
import Conjectures.Tfc.Tf026.N07NewtonKernelObstruction
import Conjectures.Tfc.Tf026.N07NewtonKernelSign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original radial Newton differential kernel exclusion

F041 / TF007, D0-D6. Center normalization, the actual sign comparison and
both actual integral obstructions are already proved independently of this
consumer. Positive X contradicts its literal zero value. No full kernel or
nonlinear uniqueness conclusion is inserted as an input.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelDifferential

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelCenter TfcTf000.NewtonKernelSign
open TfcTf000.NewtonKernelObstruction

private theorem normalized_X_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    0 < ∫ r in Ioi (0 : ℝ), jacobiXIntegrand params u theta z r := by
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < jacobiXIntegrand params u theta z r := by
    intro r hr
    have hr0 := mem_Ioi.mp hr
    have hV : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
    have hsl : sourceLevel params < rayPotential params u theta r := by
      simpa only [sourceLevel, if_pos hp2] using hV
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr0 _)
      (sourceReaction_pos hu.isAdmissible hsl))
      (ground_normalized_jacobi_pos hu hN ha w hp2 theta hz hODE hcenter hr0.le)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] jacobiXIntegrand params u theta z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hpos r hr).le
  have hsupp : Function.support (jacobiXIntegrand params u theta z) ∩ Ioi (0 : ℝ) = Ioi 0 := by
    ext r
    constructor
    · exact fun hr => hr.2
    · exact fun hr => ⟨(hpos r hr).ne', hr⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (ground_jacobi_moment_integrability hu hN ha w hp2 theta hz).1).mpr
  rw [hsupp]
  simp

/-- The physical weighted C2 Jacobi kernel is trivial in every unchanged
strict original low-p Newton regime. -/
theorem ground_weighted_jacobi_kernel_trivial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ∀ r ≥ 0, z r = 0 := by
  intro r hr
  by_contra hzr
  obtain ⟨c, _hc, hcz, hcODE, hcenter⟩ := ground_jacobi_exists_normalized hu hN hp2 theta hz hODE ⟨r, hr, hzr⟩
  have hpositive := normalized_X_pos hu hN ha w hp2 theta hcz hcODE hcenter
  have hzero := (ground_jacobi_integral_obstructions hu hN ha w hp2 theta hcz hcODE).1
  rw [hzero] at hpositive
  exact (lt_irrefl (0 : ℝ)) hpositive

/-- Literal TF007 differential conclusion for the original radial ambient
C2 variation class and its regular even physical profile. -/
theorem ground_original_radial_jacobi_kernel_trivial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {Z : ℝ → ℝ}
    (hZ : OriginalRadialVariation params.N ((params.N : ℝ) - 2) Z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (evenProfile Z)) :
    ∀ r ≥ 0, Z r = 0 := by
  have heven := ground_weighted_jacobi_kernel_trivial hu hN ha w hp2 theta (hZ.toWeighted theta) hODE
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using heven r hr

/-- The same original differential conclusion as equality of the actual
radial functions on the unchanged full Euclidean space. -/
theorem ground_original_radial_jacobi_eq_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {Z : ℝ → ℝ}
    (hZ : OriginalRadialVariation params.N ((params.N : ℝ) - 2) Z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (evenProfile Z)) :
    (fun x : Space params.N => Z ‖x‖) = (fun _ => 0) := by
  funext x
  exact ground_original_radial_jacobi_kernel_trivial hu hN ha w hp2 theta hZ hODE ‖x‖ (norm_nonneg x)

end TfcTf000.NewtonKernelDifferential
