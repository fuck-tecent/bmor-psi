import Conjectures.Tfc.Tf006.P2FractionalEnergyGradient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual joint gradient energy near the boundary on bounded spatial sets

F044 / TF006. The explicit kernel rows are jointly measurable. Their
already proved finite positive-height rows identify the literal spatial
and height derivatives. The actual original-ground height majorant then
pays the joint integral on every closed spatial ball and 0 < y <= 1.
Spatial infinity, large heights and full weighted energy are separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- The actual squared derivatives, with the source extension weight. -/
def weightedGradientEnergyDensity {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => rieszExtension alpha rho x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => rieszExtension alpha rho p.1 y) p.2‖ ^ 2)

theorem weightedGradientEnergyDensity_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 ≤ weightedGradientEnergyDensity alpha rho (x, y) := by
  exact mul_nonneg (Real.rpow_nonneg hy.le _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem joint_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

/-- Joint measurability of the literal derivatives on any positive-height measurable set.
The explicit row integrals are finite before they are substituted for derivatives. -/
theorem weightedGradientEnergyDensity_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho)
    (mu : Measure (Space N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable (weightedGradientEnergyDensity alpha rho)
      (mu.prod (volume.restrict T)) := by
  obtain ⟨hG, hD⟩ := joint_gradient_rows_stronglyMeasurable alpha hrhoC
  have hJ : Measurable (fun p : Space N × ℝ =>
      p.2 ^ (1 - alpha) *
        (‖∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N‖ ^ 2 +
          ‖∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N‖ ^ 2)) :=
    (measurable_snd.pow_const (1 - alpha)).mul
      ((hG.norm.measurable.pow_const (2 : ℕ)).add
        (hD.norm.measurable.pow_const (2 : ℕ)))
  have hAE : ∀ᵐ p : Space N × ℝ ∂mu.prod (volume.restrict T), p.2 ∈ T :=
    (Measure.ae_prod_iff_ae_ae (hT.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem hT)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedGradientEnergyDensity,
    rieszExtension_fderiv_spatial ha haN hrho p.1 (hTpos p.2 hp),
    rieszExtension_deriv_height ha haN hrho p.1 (hTpos p.2 hp)]

theorem ground_weightedGradientEnergyDensity_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (mu : Measure (Space params.N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (mu.prod (volume.restrict T)) :=
  weightedGradientEnergyDensity_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) mu hT hTpos

/-- Every original ground has finite joint near-boundary gradient energy on each spatial ball. -/
theorem ground_weightedGradientEnergy_near_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (R : ℝ) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨b, hbI, hb0, hb⟩ := ground_weighted_gradient_near_majorant hp w hu
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu (T := Ioc (0 : ℝ) 1)
    measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  apply (hbI.comp_snd mu).mono' hM
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha
      (plasmaDensity (params := params) w) p.1 (mem_Ioc.mp hp).1)]
  exact hb p.1 p.2 hp

end TfcTf000.P2Fractional
