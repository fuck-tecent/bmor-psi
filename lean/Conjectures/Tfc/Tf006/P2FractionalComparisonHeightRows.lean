import Conjectures.Tfc.Tf006.P2FractionalComparisonRadialPDE
import Conjectures.Tfc.Tf006.P2FractionalHamiltonianHeightRows
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual two-ground fixed-ray weighted height L1

F044 / TF006, original Section6. Positive height dilation transports
already proved actual original fixed-ray L1. Pointwise true derivative
identities and continuity pay every comparison row input. The constant
tail is retained in the comparison extension. No product-AE slice
inference or comparison energy assumption is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def comparisonRaySpatialDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu (t • theta) y) r

def comparisonRayHeightDerivative {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => plasmaComparisonExtension alpha rho sigma lambda mu (r • theta) t) y

def comparisonRayEnergyHeightIntegrand {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    ((comparisonRaySpatialDerivative alpha rho sigma lambda mu theta r y) ^ 2 -
      (comparisonRayHeightDerivative alpha rho sigma lambda mu theta r y) ^ 2)

/-- Exact positive real Haar dilation of an already finite weighted square row. -/
private theorem weighted_square_positive_dilation_integrable {f : ℝ → ℝ} {a mu : ℝ}
    (hmu : 0 < mu) (hf : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => y ^ a * (f (mu * y)) ^ 2) (Ioi 0) := by
  have hcomp : IntegrableOn (fun y : ℝ => (mu * y) ^ a * (f (mu * y)) ^ 2) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => y ^ a * (f y) ^ 2) 0 hmu).mpr
    simpa only [mul_zero] using hf
  apply IntegrableOn.congr_fun (hcomp.const_mul (mu ^ (-a))) _ measurableSet_Ioi
  intro y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hweight : mu ^ (-a) * (mu * y) ^ a = y ^ a := by
    rw [Real.mul_rpow hmu.le hy0.le, ← mul_assoc, ← Real.rpow_add hmu]
    rw [show -a + a = 0 by ring, Real.rpow_zero, one_mul]
  change mu ^ (-a) * ((mu * y) ^ a * (f (mu * y)) ^ 2) =
    y ^ a * (f (mu * y)) ^ 2
  rw [← mul_assoc, hweight]

/-- Scalar domination tool; actual original consumers supply both finite rows and continuity. -/
private theorem weighted_difference_square_integrable {f g h : ℝ → ℝ} {a lambda : ℝ}
    (hc : ContinuousOn h (Ioi 0))
    (hh : ∀ y : ℝ, 0 < y → h y = lambda * f y - g y)
    (hf : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0))
    (hg : IntegrableOn (fun y : ℝ => y ^ a * (g y) ^ 2) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => y ^ a * (h y) ^ 2) (Ioi 0) := by
  have hp : ContinuousOn (fun y : ℝ => y ^ a) (Ioi 0) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (mem_Ioi.mp hy).ne')
  have hmeas : AEStronglyMeasurable (fun y : ℝ => y ^ a * (h y) ^ 2)
      (volume.restrict (Ioi 0)) :=
    (hp.mul (hc.pow 2)).aestronglyMeasurable measurableSet_Ioi
  apply ((hf.const_mul (2 * lambda ^ 2)).add (hg.const_mul 2)).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hsq : (lambda * f y - g y) ^ 2 ≤
      2 * lambda ^ 2 * (f y) ^ 2 + 2 * (g y) ^ 2 := by
    nlinarith [sq_nonneg (lambda * f y + g y)]
  change ‖y ^ a * (h y) ^ 2‖ ≤
    2 * lambda ^ 2 * (y ^ a * (f y) ^ 2) + 2 * (y ^ a * (g y) ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le a) (sq_nonneg _)), hh y hy0]
  calc
    _ ≤ y ^ a * (2 * lambda ^ 2 * (f y) ^ 2 + 2 * (g y) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hy0.le a)
    _ = _ := by ring

/-- The literal radial comparison derivative is the exact scaled original derivative difference. -/
theorem ground_comparisonRaySpatialDerivative_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v) *
        raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          theta (centerMatchingDilation params u v * r) (centerMatchingDilation params u v * y) -
        raySpatialDerivative params.alpha (plasmaDensity (params := params) z) theta r y := by
  exact ground_centerMatchingComparison_deriv_ray hp w z hu hv theta r hy

/-- The literal height comparison derivative retains both true scale factors. -/
theorem ground_comparisonRayHeightDerivative_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v) *
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
          theta (centerMatchingDilation params u v * r) (centerMatchingDilation params u v * y) -
        rayHeightDerivative params.alpha (plasmaDensity (params := params) z) theta r y := by
  have hmu := centerMatchingDilation_pos hp w z hu hv
  simpa only [comparisonRayHeightDerivative, rayHeightDerivative, smul_smul] using
    plasmaComparisonExtension_deriv_height hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
      (centerMatchingAmplitude params u v) hmu (r • theta) hy

/-- Every actual comparison radial derivative has true continuity in positive height. -/
theorem ground_comparisonRaySpatialDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) :
    ContinuousOn (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hscale : ContinuousOn (fun y : ℝ => mu * y) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmap : MapsTo (fun y : ℝ => mu * y) (Ioi 0) (Ioi 0) :=
    fun y hy => mul_pos hmu (mem_Ioi.mp hy)
  have h1 := (ground_raySpatialDerivative_continuousOn_height hp w hu theta (mu * r)).comp hscale hmap
  have h2 := ground_raySpatialDerivative_continuousOn_height hp z hv theta r
  apply (continuousOn_const.mul h1 |>.sub h2).congr
  intro y hy
  exact ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r (mem_Ioi.mp hy)

/-- Every actual comparison height derivative has true continuity in positive height. -/
theorem ground_comparisonRayHeightDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) :
    ContinuousOn (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hscale : ContinuousOn (fun y : ℝ => mu * y) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmap : MapsTo (fun y : ℝ => mu * y) (Ioi 0) (Ioi 0) :=
    fun y hy => mul_pos hmu (mem_Ioi.mp hy)
  have h1 := (ground_rayHeightDerivative_continuousOn_height hp w hu theta (mu * r)).comp hscale hmap
  have h2 := ground_rayHeightDerivative_continuousOn_height hp z hv theta r
  apply (continuousOn_const.mul h1 |>.sub h2).congr
  intro y hy
  exact ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r (mem_Ioi.mp hy)

/-- Every original comparison pays genuine fixed-ray weighted-square and signed-row height L1. -/
theorem ground_comparisonRayEnergy_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) ^ 2) (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y) ^ 2) (Ioi 0) ∧
    IntegrableOn (comparisonRayEnergyHeightIntegrand params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rayEnergy_height_integrable hp w hu htheta (mu * r)
  have h2 := ground_rayEnergy_height_integrable hp z hv htheta r
  have hR := weighted_difference_square_integrable
    (ground_comparisonRaySpatialDerivative_continuousOn_height hp w z hu hv theta r)
    (fun y hy => ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r hy)
    (weighted_square_positive_dilation_integrable hmu h1.1) h2.1
  have hY := weighted_difference_square_integrable
    (ground_comparisonRayHeightDerivative_continuousOn_height hp w z hu hv theta r)
    (fun y hy => ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r hy)
    (weighted_square_positive_dilation_integrable hmu h1.2.1) h2.2.1
  refine ⟨hR, hY, ?_⟩
  apply (hR.sub hY).congr_fun _ measurableSet_Ioi
  intro y hy
  dsimp only [Pi.sub_apply, comparisonRayEnergyHeightIntegrand]
  ring

end TfcTf000.P2Fractional
