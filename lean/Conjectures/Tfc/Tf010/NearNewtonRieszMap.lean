import Conjectures.Tfc.Tf010.NearNewtonRieszDecay
import Conjectures.Tfc.Tf010.NearNewtonSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The literal bounded weighted radial Riesz operator

F043 / TF008, weighted-map Section 2, the fixed-alpha part of (2.3).
The operator is the original signed Gamma convolution, not a proposed
bounded operator supplied as input. Its physical continuity, radiality,
finite weighted norm, linearity and operator bound are proved. Input d>N
and sigma+alpha<=N are the fixed source weight conditions. No parameter
continuity, compactness, inverse or ground-state capture is asserted here.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Pointwise

namespace TfcTf000.NearNewtonRieszMap

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonRieszDecay TfcTf000.SmallSetInteraction

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Orthogonal invariance includes the unchanged zero-origin representative. -/
theorem kernel_isometry {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (e : Space N ≃ₗᵢ[ℝ] Space N) (x : Space N) :
    rieszKernel N alpha (e x) = rieszKernel N alpha x := by
  rw [rieszKernel_eq_norm_rpow haN]
  simp only [e.norm_map]

/-- Radiality follows from the actual orthogonal change of Lebesgue variables. -/
theorem densityPotential_isometry {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → rho x = rho y)
    (e : Space N ≃ₗᵢ[ℝ] Space N) (x : Space N) :
    densityPotential N alpha rho (e x) = densityPotential N alpha rho x := by
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  unfold densityPotential
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel N alpha (e x - y) * rho y)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change rieszKernel N alpha (e x - e y) * rho (e y) =
      rieszKernel N alpha (x - y) * rho y
    rw [← e.map_sub, kernel_isometry haN e, hr (e y) y (e.norm_map y)])

theorem densityPotential_radial {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → rho x = rho y)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) :
    densityPotential N alpha rho x = densityPotential N alpha rho y := by
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have he : e x = y := Submodule.reflection_sub hxy
  calc
    _ = densityPotential N alpha rho (e x) := (densityPotential_isometry haN rho hr e x).symm
    _ = _ := by rw [he]

private theorem physical_envelope {N : ℕ} {d : ℝ} (H : WeightedRadial N d) :
    ∀ y, ‖physical d H y‖ ≤ ‖H‖ * decay d y := by
  intro y
  simpa only [Real.norm_eq_abs, decay] using physical_abs_le_rpow d H y

/-- All rows are integrable for every actual weighted input. -/
theorem row_integrable {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * physical d H y) (lebesgue N) :=
  (densityPotential_decay hN ha haN hd (norm_nonneg H)
    (physical_continuous d H).aestronglyMeasurable (physical_envelope H) x).1

/-- The existing local-bound continuity theorem applies with a bound derived
from the actual weighted norm, not a separate density regularity premise. -/
theorem potential_continuous {N : ℕ} (hN : 1 ≤ N) {alpha d : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (H : WeightedRadial N d) : Continuous (densityPotential N alpha (physical d H)) := by
  have hd0 : 0 < d := (show (0 : ℝ) ≤ N by positivity).trans_lt hd
  have hL : Integrable (physical d H) (lebesgue N) :=
    density_integrable hN hd (physical_continuous d H).aestronglyMeasurable (physical_envelope H)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply TfcTf000.PotentialRegularity.densityPotential_continuousAt hN ha haN hL
  refine ⟨1, zero_lt_one, ‖H‖, norm_nonneg H, Eventually.of_forall (fun y _ => ?_)⟩
  exact (physical_envelope H y).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (decay_le_one hd0.le y) (norm_nonneg H))

/-- The sharp source decay pays the finite sigma-weight norm directly. -/
theorem potential_weighted_bound {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) (x : Space N) :
    weight sigma x * |densityPotential N alpha (physical d H) x| ≤
      decayConstant N alpha d * ‖H‖ := by
  have hdecay := (densityPotential_decay hN ha haN hd (norm_nonneg H)
    (physical_continuous d H).aestronglyMeasurable (physical_envelope H) x).2
  rw [Real.norm_eq_abs] at hdecay
  have hscale : weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ)) ≤ 1 := by
    unfold weight
    rw [← Real.rpow_add (by positivity : 0 < (1 : ℝ) + ‖x‖)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  calc
    _ ≤ weight sigma x * (‖H‖ * decayConstant N alpha d *
        (1 + ‖x‖) ^ (alpha - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdecay (weight_pos sigma x).le
    _ = (decayConstant N alpha d * ‖H‖) *
        (weight sigma x * (1 + ‖x‖) ^ (alpha - (N : ℝ))) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (decayConstant_nonneg ha haN) (norm_nonneg H))

/-- Encode the original Gamma convolution after paying all source-class inputs. -/
def rieszOutput {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) : WeightedRadial N sigma :=
  ofPhysical sigma (densityPotential N alpha (physical d H))
    (potential_continuous hN ha haN hd H)
    (fun x y hxy => densityPotential_radial haN (physical d H)
      (fun x y h => physical_radial d H h) hxy)
    (decayConstant N alpha d * ‖H‖) (potential_weighted_bound hN ha haN hd hσ H)

theorem physical_rieszOutput {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    physical sigma (rieszOutput hN ha haN hd hσ H) = densityPotential N alpha (physical d H) :=
  physical_ofPhysical _ _ _ _ _ _

theorem rieszOutput_norm_le {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    ‖rieszOutput hN ha haN hd hσ H‖ ≤ decayConstant N alpha d * ‖H‖ := by
  apply (norm_le_iff_weighted sigma _
    (mul_nonneg (decayConstant_nonneg ha haN) (norm_nonneg H))).mpr
  intro x
  rw [physical_rieszOutput]
  exact potential_weighted_bound hN ha haN hd hσ H x

private def rieszLinearMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : WeightedRadial N d →ₗ[ℝ] WeightedRadial N sigma where
  toFun := rieszOutput hN ha haN hd hσ
  map_add' H J := by
    apply physical_injective sigma
    rw [physical_add sigma (rieszOutput hN ha haN hd hσ H) (rieszOutput hN ha haN hd hσ J),
      physical_rieszOutput hN ha haN hd hσ (H + J),
      physical_rieszOutput hN ha haN hd hσ H, physical_rieszOutput hN ha haN hd hσ J]
    funext x
    change densityPotential N alpha (physical d (H + J)) x =
      densityPotential N alpha (physical d H) x + densityPotential N alpha (physical d J) x
    unfold densityPotential
    rw [show (fun y => rieszKernel N alpha (x - y) * physical d (H + J) y) =
        (fun y => rieszKernel N alpha (x - y) * physical d H y) +
          (fun y => rieszKernel N alpha (x - y) * physical d J y) from by
      funext y
      simp only [physical_add, Pi.add_apply, mul_add]]
    exact integral_add (row_integrable hN ha haN hd H x) (row_integrable hN ha haN hd J x)
  map_smul' c H := by
    apply physical_injective sigma
    simp only [RingHom.id_apply]
    rw [physical_smul sigma c (rieszOutput hN ha haN hd hσ H),
      physical_rieszOutput hN ha haN hd hσ (c • H), physical_rieszOutput hN ha haN hd hσ H]
    funext x
    change (∫ y, rieszKernel N alpha (x - y) * physical d (c • H) y ∂lebesgue N) =
      c * (∫ y, rieszKernel N alpha (x - y) * physical d H y ∂lebesgue N)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      simp only [physical_smul, Pi.smul_apply, smul_eq_mul]
      ring)

/-- The actual bounded real linear source operator X_d -> X_sigma. -/
def rieszMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
  (rieszLinearMap hN ha haN hd hσ).mkContinuous (decayConstant N alpha d)
    (rieszOutput_norm_le hN ha haN hd hσ)

theorem physical_rieszMap {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) (H : WeightedRadial N d) :
    physical sigma (rieszMap hN ha haN hd hσ H) = densityPotential N alpha (physical d H) :=
  physical_rieszOutput hN ha haN hd hσ H

theorem rieszMap_norm_le {N : ℕ} (hN : 1 ≤ N) {alpha d sigma : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hd : (N : ℝ) < d)
    (hσ : sigma + alpha ≤ (N : ℝ)) : ‖rieszMap hN ha haN hd hσ‖ ≤ decayConstant N alpha d :=
  (rieszLinearMap hN ha haN hd hσ).mkContinuous_norm_le
    (decayConstant_nonneg ha haN) (rieszOutput_norm_le hN ha haN hd hσ)

end TfcTf000.NearNewtonRieszMap
