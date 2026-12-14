import Conjectures.Tfc.Tf006.P2FractionalComparisonEnergy
import Conjectures.Tfc.Tf006.P2MassGroundHeight
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual radial extension and origin derivatives of original grounds

F044 / TF006, original consumer Sections 5-6 and CGHMV Section 3.
The density's symmetry comes from the fixed original canonical representative.
The true finite kernel row is transported by the actual Euclidean reflection.
The spatial derivative at positive height is zero by a finite odd-gradient
integral, and genuine ray derivatives precede the comparison's origin result.
No radiality, origin derivative, trace regularity or Hamiltonian is an input.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary HalfspacePolarization

theorem plasmaDensity_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x z : Space params.N} (hxz : ‖x‖ = ‖z‖) :
    plasmaDensity (params := params) w x = plasmaDensity (params := params) w z := by
  change (OriginalPositiveInverse.quadraticGroundRepresentative (params := params) w x) ^ 2 =
    (OriginalPositiveInverse.quadraticGroundRepresentative (params := params) w z) ^ 2
  rw [TfcTf000.P2Mass.quadraticGroundRepresentative_same_norm hu hp2 w hxz]

theorem plasmaDensity_neg {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    plasmaDensity (params := params) w (-x) = plasmaDensity (params := params) w x :=
  plasmaDensity_same_norm w hu hp2 (norm_neg x)

private theorem extendedRieszKernel_reflection_left {N : ℕ} (alpha : ℝ)
    (n : Space N) (t : ℝ) (x z : Space N) (y : ℝ) :
    extendedRieszKernel N alpha (reflection n t x - z) y =
      extendedRieszKernel N alpha (x - reflection n t z) y := by
  have h := reflection_sub_norm n t x (reflection n t z)
  rw [reflection_involutive n t z] at h
  unfold extendedRieszKernel
  rw [h]

private theorem rieszExtension_reflection_finite {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (n : Space N)
    (hsym : ∀ z, rho (reflection n 0 z) = rho z) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y * rho z) (lebesgue N) ∧
      rieszExtension alpha rho x y = rieszExtension alpha rho (reflection n 0 x) y := by
  refine ⟨rieszExtension_row_integrable ha haN hrho x hy, ?_⟩
  let f : Profile N := fun z => extendedRieszKernel N alpha (x - z) y * rho z
  calc
    rieszExtension alpha rho x y = ∫ z, f (reflection n 0 z) ∂lebesgue N :=
      ((reflection_measurePreserving n 0).integral_comp
        (reflection_measurableEmbedding n 0) f).symm
    _ = ∫ z, extendedRieszKernel N alpha (reflection n 0 x - z) y * rho z ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [f]
        rw [← extendedRieszKernel_reflection_left, hsym z]
    _ = rieszExtension alpha rho (reflection n 0 x) y := rfl

/-- Genuine cylindrical symmetry of the original fundamental extension. -/
theorem ground_rieszExtension_same_norm {params : Parameters} (hp : OriginalSlice params)
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {x z : Space params.N} (hxz : ‖x‖ = ‖z‖) {y : ℝ} (hy : 0 < y) :
    rieszExtension params.alpha (plasmaDensity (params := params) w) x y =
      rieszExtension params.alpha (plasmaDensity (params := params) w) z y := by
  by_cases heq : x = z
  · rw [heq]
  obtain ⟨n, _, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space params.N)) heq (by simpa only [sub_zero] using hxz)
  simp only [inner_zero_right] at hswap
  have hsym (v : Space params.N) :
      plasmaDensity (params := params) w (reflection n 0 v) = plasmaDensity (params := params) w v := by
    apply plasmaDensity_same_norm w hu hp.p_eq_two
    simpa only [reflection, zero_smul, sub_zero, add_zero] using (linearReflection n).norm_map v
  have h := (rieszExtension_reflection_finite hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two) n hsym x hy).2
  rwa [hswap] at h

private theorem extendedRieszSpatialGradient_neg (N : ℕ) (alpha : ℝ)
    (x : Space N) (y : ℝ) :
    extendedRieszSpatialGradient N alpha (-x) y = -extendedRieszSpatialGradient N alpha x y := by
  ext v
  simp only [extendedRieszSpatialGradient, norm_neg, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, innerSL_apply_apply, inner_neg_left, smul_eq_mul]
  ring

private theorem rieszExtension_fderiv_origin_of_even {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (heven : ∀ z, rho (-z) = rho z)
    {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y) 0 = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let Q : Space N → (Space N →L[ℝ] ℝ) :=
    fun z => rho z • extendedRieszSpatialGradient N alpha (-z) y
  have hQI : Integrable Q (lebesgue N) := by
    simpa only [Q, zero_sub] using
      extendedRieszSpatialGradient_row_integrable ha haN hrho (0 : Space N) hy
  have hneg (z : Space N) : Q (-z) = -Q z := by
    dsimp only [Q]
    rw [heven z, neg_neg, extendedRieszSpatialGradient_neg, smul_neg, neg_neg]
  have hsum : (fun z : Space N => Q z + Q (-z)) = fun _ : Space N => 0 := by
    funext z
    rw [hneg z, add_neg_cancel]
  have hcancel : (∫ z, Q z ∂lebesgue N) + (∫ z, Q (-z) ∂lebesgue N) = 0 := by
    rw [← integral_add hQI hQI.comp_neg, hsum, integral_zero]
  rw [integral_neg_eq_self Q (lebesgue N)] at hcancel
  have htwice : (2 : ℝ) • (∫ z, Q z ∂lebesgue N) = 0 := by
    simpa only [two_smul ℝ] using hcancel
  have hzero : (∫ z, Q z ∂lebesgue N) = 0 :=
    (eq_zero_or_eq_zero_of_smul_eq_zero htwice).resolve_left (by norm_num)
  calc
    fderiv ℝ (fun x : Space N => rieszExtension alpha rho x y) 0 = ∫ z, Q z ∂lebesgue N := by
      rw [rieszExtension_fderiv_spatial ha haN hrho (0 : Space N) hy]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [Q, zero_sub]
    _ = 0 := hzero

/-- The genuine spatial derivative is zero at every positive height. -/
theorem ground_rieszExtension_hasFDerivAt_origin {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) {y : ℝ} (hy : 0 < y) :
    HasFDerivAt (fun x : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) x y)
      (0 : Space params.N →L[ℝ] ℝ) 0 := by
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  have h := rieszExtension_hasFDerivAt_spatial hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hrho (0 : Space params.N) hy
  have hzero := rieszExtension_fderiv_origin_of_even hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hrho (plasmaDensity_neg w hu hp.p_eq_two) hy
  exact h.congr_fderiv (h.fderiv.symm.trans hzero)

theorem ground_rieszExtension_hasDerivAt_ray_origin {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (theta : Space params.N)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun r : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta) y) 0 0 := by
  have hline : HasDerivAt (fun r : ℝ => r • theta) theta 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const theta
    simpa only [one_smul] using h
  have h := (ground_rieszExtension_hasFDerivAt_origin hp w hu hy).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp only [zero_smul])
  simpa only [Function.comp_def, ContinuousLinearMap.zero_apply] using h

theorem ground_centerMatchingComparison_same_norm {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {x t : Space params.N} (hxt : ‖x‖ = ‖t‖) {y : ℝ} (hy : 0 < y) :
    plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) x y =
    plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) t y := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hscaled : ‖mu • x‖ = ‖mu • t‖ := by rw [norm_smul, norm_smul, hxt]
  have h1 := ground_rieszExtension_same_norm hp w hu hscaled (mul_pos hmu hy)
  have h2 := ground_rieszExtension_same_norm hp z hv hxt hy
  unfold plasmaComparisonExtension
  rw [h1, h2]

theorem ground_centerMatchingComparison_fderiv_origin {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) {y : ℝ} (hy : 0 < y) :
    fderiv ℝ (fun x : Space params.N =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) x y) 0 = 0 := by
  have hmu := centerMatchingDilation_pos hp w z hu hv
  rw [plasmaComparisonExtension_fderiv_spatial hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_integrable z hv hp.p_eq_two) (centerMatchingAmplitude params u v) hmu
      (0 : Space params.N) hy,
    smul_zero, (ground_rieszExtension_hasFDerivAt_origin hp w hu (mul_pos hmu hy)).fderiv,
    (ground_rieszExtension_hasFDerivAt_origin hp z hv hy).fderiv, smul_zero, sub_zero]

theorem ground_centerMatchingComparison_deriv_ray_origin {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun r : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (r • theta) y) 0 = 0 := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_hasDerivAt_ray_origin hp w hu (mu • theta) (mul_pos hmu hy)
  have h2 := ground_rieszExtension_hasDerivAt_ray_origin hp z hv theta hy
  have h := ((h1.const_mul lambda).sub h2).add_const (1 - lambda)
  have heq : (fun r : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) lambda mu (r • theta) y) =
      (fun r : ℝ => lambda *
        rieszExtension params.alpha (plasmaDensity (params := params) w) (r • (mu • theta)) (mu * y) -
        rieszExtension params.alpha (plasmaDensity (params := params) z) (r • theta) y + (1 - lambda)) := by
    funext r
    unfold plasmaComparisonExtension
    rw [smul_comm mu r theta]
  rw [heq]
  calc
    _ = lambda * 0 - 0 := by convert h.deriv using 1 <;> rfl
    _ = 0 := by ring

end TfcTf000.P2Fractional
