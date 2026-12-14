import Conjectures.Tfc.Tf006.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf006.P2FractionalRadialExtension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine positive-height C2 regularity needed by the radial PDE

F044 / TF006. Continuity of the actual Hessian convolution is proved by
signed L1 domination with the paid uniform operator bound. The already
identified genuine first and second Frechet derivatives then give C2.
No trace regularity or prescribed Hessian is an input. The original-ground
and ray consumers retain all original hypotheses and impose no H1 condition.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

private theorem density_convolution_continuous {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Continuous (fun x : Space N => ∫ z, rho z • g (x - z) ∂lebesgue N) := by
  have hm (x : Space N) :
      AEStronglyMeasurable (fun z : Space N => rho z • g (x - z)) (lebesgue N) := by
    have hshift : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
    exact hrho.aestronglyMeasurable.smul (hg.comp hshift).aestronglyMeasurable
  have hb (x : Space N) : ∀ᵐ z ∂lebesgue N,
      ‖rho z • g (x - z)‖ ≤ C * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC (x - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hc : ∀ᵐ z ∂lebesgue N, Continuous (fun x : Space N => rho z • g (x - z)) := by
    apply Eventually.of_forall
    intro z
    exact continuous_const.smul (hg.comp (continuous_id.sub continuous_const))
  exact continuous_of_dominated hm hb (hrho.norm.const_mul C) hc

/-- Actual signed-density spatial C2, with no assumed differentiability. -/
theorem rieszExtension_contDiff_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun x : Space N => rieszExtension alpha rho x y) := by
  -- These are the same standard operator norm and bounded-convergence
  -- topology already used by the paid spatial Hessian consumer.
  -- No instance on Space N or its scalar action is changed.
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  let H : Space N → (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) := fun x =>
    ∫ z, rho z • extendedRieszSpatialHessian N alpha (x - z) y ∂lebesgue N
  have hH : Continuous H := density_convolution_continuous
    (F := Space N →L[ℝ] (Space N →L[ℝ] ℝ))
    (g := fun z : Space N => extendedRieszSpatialHessian N alpha z y) hrho
    (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy)
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y)) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨H, hH, ?_⟩
    intro x
    exact rieszExtension_fderiv_hasFDerivAt_spatial ha haN hrho x hy
  apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y), hC1, ?_⟩
  intro x
  exact (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).differentiableAt.hasFDerivAt

/-- A true scalar C2 restriction along any direction, including the origin. -/
theorem rieszExtension_contDiff_ray {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (theta : Space N) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun r : ℝ => rieszExtension alpha rho (r • theta) y) := by
  have hline : ContDiff ℝ 2 (fun r : ℝ => r • theta) := contDiff_id.smul_const theta
  exact (rieszExtension_contDiff_spatial ha haN hrho hy).comp hline

/-- The C2 producer consumes an arbitrary original ground and its actual density. -/
theorem ground_rieszExtension_contDiff_spatial {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun x : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) x y) :=
  rieszExtension_contDiff_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) hy

theorem ground_rieszExtension_contDiff_ray {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    (theta : Space params.N) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun r : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta) y) :=
  rieszExtension_contDiff_ray hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two) theta hy

end TfcTf000.P2Fractional
