import Conjectures.Tfc.Tf010.P2FractionalKernelBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine spatial derivatives and Laplacian of the original extension

F044 / TF006. Actual positive-height kernel bounds pay every Bochner
integrability and differentiation premise for signed L1 densities. The
literal fderiv is differentiated again; finite Hessian rows pay both
continuous-linear-map evaluation and finite orthonormal trace exchange.
No differentiability or PDE of the convolution is an input.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

/-- The same real operator enorm and its existing bounded-convergence topology.
Only its missing continuity instance is exposed before the Hessian L1 header;
no new norm, spatial topology, scalar action or integrability premise is chosen. -/
local instance (N : ℕ) : ContinuousENorm (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  infer_instance

private theorem density_smul_row_integrable {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (x : Space N) :
    Integrable (fun z => rho z • g (x - z)) (lebesgue N) := by
  have hshift : Continuous (fun z : Space N => x - z) := continuous_const.sub continuous_id
  have hm : AEStronglyMeasurable (fun z : Space N => rho z • g (x - z)) (lebesgue N) :=
    hrho.aestronglyMeasurable.smul (hg.comp hshift).aestronglyMeasurable
  apply (hrho.norm.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  change ‖rho z • g (x - z)‖ ≤ C * ‖rho z‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
/-- Used twice below, always with the actual paid fundamental-kernel derivatives. -/
private theorem density_convolution_hasFDerivAt {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) {g : Space N → F}
    {g' : Space N → (Space N →L[ℝ] F)} (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ z, HasFDerivAt g (g' z) z) {C D : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) (hD : ∀ z, ‖g' z‖ ≤ D) (x : Space N) :
    HasFDerivAt (fun x : Space N => ∫ z, rho z • g (x - z) ∂lebesgue N)
      (∫ z, rho z • g' (x - z) ∂lebesgue N) x := by
  let A : Space N → Space N → F := fun x z => rho z • g (x - z)
  let A' : Space N → Space N → (Space N →L[ℝ] F) := fun x z => rho z • g' (x - z)
  have hm : ∀ᶠ x : Space N in 𝓝 x, AEStronglyMeasurable (A x) (lebesgue N) :=
    Eventually.of_forall fun x => (density_smul_row_integrable hrho hg hC x).aestronglyMeasurable
  have hI : Integrable (A x) (lebesgue N) := density_smul_row_integrable hrho hg hC x
  have hDmeas : AEStronglyMeasurable (A' x) (lebesgue N) :=
    (density_smul_row_integrable hrho hg' hD x).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      ‖A' w z‖ ≤ D * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z w hw
    change ‖rho z • g' (w - z)‖ ≤ D * ‖rho z‖
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hD (w - z)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff : ∀ᵐ z ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      HasFDerivAt (fun v : Space N => A v z) (A' w z) w := by
    apply Eventually.of_forall
    intro z w hw
    apply HasFDerivAt.of_isLittleOTVS
    have hshift : Tendsto (fun v : Space N => v - z) (𝓝 w) (𝓝 (w - z)) :=
      (continuous_id.sub continuous_const).tendsto w
    have hrem := (hd (w - z)).isLittleOTVS.comp_tendsto hshift
    have hrem' : (fun v : Space N =>
        g (v - z) - g (w - z) - g' (w - z) (v - w)) =o[ℝ; 𝓝 w]
          (fun v : Space N => v - w) := by
      refine hrem.congr (fun v => ?_) (fun v => ?_)
      · dsimp only [Function.comp_def]
        rw [show (v - z) - (w - z) = v - w by abel]
      · dsimp only [Function.comp_def]
        abel
    have hmap := (rho z • ContinuousLinearMap.id ℝ F).isBigOTVS_comp
      (f := fun v : Space N => g (v - z) - g (w - z) - g' (w - z) (v - w)) (l := 𝓝 w)
    exact (hmap.trans_isLittleOTVS hrem').congr_left fun v => by
      simp only [Function.comp_def, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_sub, A, A']
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := A') (μ := lebesgue N) (s := univ)
    (bound := fun z => D * ‖rho z‖) (by simp) hm hI hDmeas hbound (hrho.norm.const_mul D) hdiff

theorem extendedRieszSpatialGradient_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
      (lebesgue N) :=
  density_smul_row_integrable hrho (extendedRieszSpatialGradient_continuous N alpha hy)
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy) x

theorem extendedRieszSpatialHessian_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z • extendedRieszSpatialHessian N alpha (x - z) y)
      (lebesgue N) := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  exact density_smul_row_integrable (F := Space N →L[ℝ] (Space N →L[ℝ] ℝ))
    (g := fun z : Space N => extendedRieszSpatialHessian N alpha z y)
    hrho (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy) x

/-- First Frechet derivative of the actual original Riesz convolution. -/
theorem rieszExtension_hasFDerivAt_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun w : Space N => rieszExtension alpha rho w y)
      (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) x := by
  have hg : Continuous (fun w : Space N => extendedRieszKernel N alpha w y) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (extendedRieszKernel_hasFDerivAt_spatial N alpha w hy).continuousAt
  have hC : ∀ z : Space N, ‖extendedRieszKernel N alpha z y‖ ≤
      rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2) := by
    intro z
    rw [Real.norm_of_nonneg (extendedRieszKernel_pos ha haN z hy).le]
    exact extendedRieszKernel_uniform_bound ha haN z hy
  have h := density_convolution_hasFDerivAt hrho hg
    (extendedRieszSpatialGradient_continuous N alpha hy)
    (fun z => extendedRieszKernel_hasFDerivAt_spatial N alpha z hy) hC
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy) x
  have he : (fun w : Space N => ∫ z, rho z • extendedRieszKernel N alpha (w - z) y ∂lebesgue N) =
      fun w : Space N => rieszExtension alpha rho w y := by
    funext w
    unfold rieszExtension
    simp only [smul_eq_mul, mul_comm]
  rwa [he] at h

theorem rieszExtension_fderiv_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x =
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N :=
  (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).fderiv

/-- Actual second Frechet derivative, after first derivative identification. -/
theorem rieszExtension_fderiv_hasFDerivAt_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y))
      (∫ z, rho z • extendedRieszSpatialHessian N alpha (x - z) y ∂lebesgue N) x := by
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  have h := density_convolution_hasFDerivAt (F := Space N →L[ℝ] ℝ) hrho
    (extendedRieszSpatialGradient_continuous N alpha hy)
    (extendedRieszSpatialHessian_continuous N alpha hy)
    (fun z => extendedRieszSpatialGradient_hasFDerivAt N alpha z hy)
    (fun z => extendedRieszSpatialGradient_uniform_norm_bound ha haN z hy)
    (fun z => extendedRieszSpatialHessian_uniform_norm_bound ha haN z hy) x
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun w => rieszExtension_fderiv_spatial ha haN hrho w hy

private theorem spatialHessian_trace (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y)
    (b : OrthonormalBasis (Fin N) ℝ (Space N)) :
    (∑ i : Fin N, extendedRieszSpatialHessian N alpha x y (b i) (b i)) =
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (extendedRieszKernel_fderiv_hasFDerivAt N alpha x hy).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Genuine finite Laplacian row and legitimate Hessian trace exchange. -/
theorem rieszExtension_laplacian_spatial {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z)
      (lebesgue N) ∧
    Δ (fun w : Space N => rieszExtension alpha rho w y) x =
      ∫ z, Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z ∂lebesgue N := by
  classical
  letI : NormedAddCommGroup (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : TopologicalSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : PseudoMetricSpace (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toUniformSpace.toTopologicalSpace
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  let H : Space N → (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    fun z => rho z • extendedRieszSpatialHessian N alpha (x - z) y
  have hint : Integrable H (lebesgue N) := extendedRieszSpatialHessian_row_integrable ha haN hrho x hy
  have hint1 : ∀ i : Fin N, Integrable (fun z => H z (b i)) (lebesgue N) := fun i =>
    (ContinuousLinearMap.apply ℝ (Space N →L[ℝ] ℝ) (b i)).integrable_comp hint
  have hint2 : ∀ i : Fin N, Integrable (fun z => H z (b i) (b i)) (lebesgue N) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hint1 i)
  have htrace : ∀ z : Space N, (∑ i : Fin N, H z (b i) (b i)) =
      Δ (fun w : Space N => extendedRieszKernel N alpha w y) (x - z) * rho z := by
    intro z
    simp only [H, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, spatialHessian_trace N alpha (x - z) hy b]
    ring
  have hI : Integrable (fun z => ∑ i : Fin N, H z (b i) (b i)) (lebesgue N) :=
    integrable_finsetSum Finset.univ (fun i _ => hint2 i)
  refine ⟨hI.congr (Eventually.of_forall htrace), ?_⟩
  have hsecond := rieszExtension_fderiv_hasFDerivAt_spatial ha haN hrho x hy
  have happly : ∀ i : Fin N, (∫ z, H z ∂lebesgue N) (b i) (b i) =
      ∫ z, H z (b i) (b i) ∂lebesgue N := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i),
      ContinuousLinearMap.integral_apply (hint1 i) (b i)]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, hsecond.fderiv, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ i : Fin N, (∫ z, H z ∂lebesgue N) (b i) (b i)) = _
  simp only [happly]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  exact integral_congr_ae (Eventually.of_forall htrace)

end TfcTf000.P2Fractional
