import Conjectures.Tfc.Tf006.P2FractionalHamiltonianHeightRows
import Conjectures.Tfc.Tf006.P2FractionalMixedDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual radial derivative of the Hamiltonian height row

F044 / TF006, original consumer Section 6. Genuine second ray and mixed
derivatives pay the product rule. Countable positive-radius difference
quotients then pay fixed-row height measurability; no joint C2 hypothesis
or almost-everywhere slice conclusion is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def rayEnergyRadialDerivative {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  2 * y ^ (1 - alpha) *
    (raySpatialDerivative alpha rho theta r y *
        deriv (fun t : ℝ => raySpatialDerivative alpha rho theta t y) r -
      rayHeightDerivative alpha rho theta r y *
        deriv (fun t : ℝ => rayHeightDerivative alpha rho theta t y) r)

/-- A countable true derivative limit pays fixed-row measurability from fixed-row continuity. -/
private theorem partial_derivative_height_aestronglyMeasurable
    {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {r : ℝ}
    (hc : ∀ t : ℝ, ContinuousOn (F t) (Ioi 0))
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => F t y) (D y) r) :
    AEStronglyMeasurable D (volume.restrict (Ioi 0)) := by
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let Q : ℕ → ℝ → ℝ := fun n y => (delta n)⁻¹ * (F (r + delta n) y - F r y)
  have hdelta : Tendsto delta atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      change 0 < 1 / ((n : ℝ) + 1)
      positivity
  have hm (n : ℕ) : AEStronglyMeasurable (Q n) (volume.restrict (Ioi 0)) := by
    have hn : ContinuousOn (Q n) (Ioi 0) := by
      exact continuousOn_const.mul ((hc (r + delta n)).sub (hc r))
    exact hn.aestronglyMeasurable measurableSet_Ioi
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hraw := HasDerivAt.tendsto_slope_zero_right
    (f := fun t : ℝ => F t y) (f' := D y) (x := r) (by
      rw [hasDerivAt_iff_hasFDerivAt]
      apply HasFDerivAt.of_isLittleOTVS
      have hrem := (hd y (mem_Ioi.mp hy)).hasFDerivAt.isLittleOTVS
      exact hrem.congr_left fun t => by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul])
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (F (r + t) y - F r y))
      (𝓝[>] (0 : ℝ)) (𝓝 (D y)) := by
    apply Filter.Tendsto.congr' _ hraw
    exact Eventually.of_forall fun t => by simp only [smul_eq_mul]
  apply Filter.Tendsto.congr' _ (hslope.comp hdelta)
  exact Eventually.of_forall fun n => by rfl

/-- Every original ground pays the genuine radial derivative of its actual height derivative. -/
theorem ground_rayHeightDerivative_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ =>
      rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y)
      (deriv (fun t : ℝ =>
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y) r) r := by
  obtain ⟨C, hC, hbound⟩ := ground_rieszExtension_heightGradient_spatial_bound hp w hu
  have hF := (hbound (r • theta) y hy).1.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • theta) theta r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const theta
  have hd : HasDerivAt (fun t : ℝ =>
      rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y)
      ((fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)) theta) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (hF.comp_hasDerivAt r hline).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun t => by
      simp only [rayHeightDerivative, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact hd.congr_deriv hd.deriv.symm

/-- The actual signed row has its true radial product-rule derivative at every positive height. -/
theorem ground_rayEnergy_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ =>
      rayEnergyHeightIntegrand params.alpha (plasmaDensity (params := params) w) theta t y)
      (rayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w) theta r y) r := by
  have hR : HasDerivAt (fun t : ℝ =>
      raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta t y)
      (deriv (fun t : ℝ =>
        raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta t y) r) r := by
    have hd := rieszExtension_ray_deriv_hasDerivAt_source hp.isAdmissible.alpha_pos
      hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
      (ground_plasmaDensity_contDiff_one hp w hu)
      (plasmaDensity_hasCompactSupport (params := params) w) theta r hy
    exact hd.congr_deriv hd.deriv.symm
  have hY := ground_rayHeightDerivative_hasDerivAt_radius hp w hu theta r hy
  have he := ((hR.pow 2).sub (hY.pow 2)).const_mul (y ^ (1 - params.alpha))
  have hv : y ^ (1 - params.alpha) *
      ((2 : ℝ) *
        raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta r y ^ (2 - 1) *
          deriv (fun t : ℝ =>
            raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta t y) r -
        (2 : ℝ) *
        rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta r y ^ (2 - 1) *
          deriv (fun t : ℝ =>
            rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta t y) r) =
      rayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w) theta r y := by
    simp only [rayEnergyRadialDerivative, Nat.reduceSub, pow_one]
    ring
  have he' := he.congr_deriv hv
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact he'.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [rayEnergyHeightIntegrand, Pi.pow_apply, Pi.sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- Genuine countable radial difference quotients pay the fixed height row's AE measurability. -/
theorem ground_rayEnergy_radialDerivative_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    AEStronglyMeasurable
      (rayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w) theta r)
      (volume.restrict (Ioi 0)) := by
  apply partial_derivative_height_aestronglyMeasurable
    (F := fun t y => rayEnergyHeightIntegrand params.alpha
      (plasmaDensity (params := params) w) theta t y)
  · intro t
    have hw : ContinuousOn (fun y : ℝ => y ^ (1 - params.alpha)) (Ioi 0) :=
      continuousOn_id.rpow_const (fun y hy => Or.inl (mem_Ioi.mp hy).ne')
    exact hw.mul
      (((ground_raySpatialDerivative_continuousOn_height hp w hu theta t).pow 2).sub
        ((ground_rayHeightDerivative_continuousOn_height hp w hu theta t).pow 2))
  · intro y hy
    exact ground_rayEnergy_hasDerivAt_radius hp w hu theta r hy

end TfcTf000.P2Fractional
