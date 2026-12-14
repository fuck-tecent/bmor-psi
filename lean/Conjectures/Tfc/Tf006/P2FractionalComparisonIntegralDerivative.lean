import Conjectures.Tfc.Tf006.P2FractionalComparisonRadialMajorant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine differentiation of the actual two-ground kinetic integral

F044 / TF006, original Section6. Actual comparison row L1, true radial
derivatives, AE measurability and common local height domination are
derived inputs. The fixed physical Gamma ds/2 is preserved. The true
constant comparison tail is retained in the underlying extension.
No Hamiltonian identity or original uniqueness is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def comparisonRayHeightEnergyIntegral {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r : ℝ) : ℝ :=
  ∫ y : ℝ in Ioi 0, comparisonRayEnergyHeightIntegrand alpha rho sigma lambda mu theta r y

def comparisonRayKineticHamiltonian {N : ℕ} (alpha : ℝ) (rho sigma : Profile N)
    (lambda mu : ℝ) (theta : Space N) (r : ℝ) : ℝ :=
  (extensionConstant (fractionalOrder alpha) / 2) *
    comparisonRayHeightEnergyIntegral alpha rho sigma lambda mu theta r

/-- Actual original-pair inputs justify the true improper-height integral derivative at every real radius. -/
theorem ground_comparisonRayHeightEnergyIntegral_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    HasDerivAt (comparisonRayHeightEnergyIntegral params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta)
      (∫ y : ℝ in Ioi 0, comparisonRayEnergyRadialDerivative params.alpha
        (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
        (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y) r := by
  let F : ℝ → ℝ → ℝ := fun t y => comparisonRayEnergyHeightIntegrand params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y
  let F' : ℝ → ℝ → ℝ := fun t y => comparisonRayEnergyRadialDerivative params.alpha
    (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
    (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta t y
  obtain ⟨M, hM, hbound⟩ := ground_comparisonRayEnergy_radialDerivative_local_majorant
    hp w z hu hv (show 0 ≤ |r| + 1 by linarith [abs_nonneg r])
  have hs : Ioo (r - 1) (r + 1) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hFmeas : ∀ᶠ t : ℝ in 𝓝 r,
      AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun t =>
      (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta t).2.2.aestronglyMeasurable
  have hFI : Integrable (F r) (volume.restrict (Ioi 0)) :=
    (ground_comparisonRayEnergy_height_integrable hp w z hu hv htheta r).2.2
  have hF'meas : AEStronglyMeasurable (F' r) (volume.restrict (Ioi 0)) :=
    ground_comparisonRayEnergy_radialDerivative_aestronglyMeasurable hp w z hu hv theta r
  have hB : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0),
      ∀ t ∈ Ioo (r - 1) (r + 1), ‖F' t y‖ ≤ M y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro t ht
    have htL : |t| ≤ |r| + 1 := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le r, ht.1]
      · linarith [le_abs_self r, ht.2]
    exact hbound theta htheta t htL y (mem_Ioi.mp hy)
  have hdiff : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0),
      ∀ t ∈ Ioo (r - 1) (r + 1), HasDerivAt (fun v : ℝ => F v y) (F' t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro t ht
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    have hrem := (ground_comparisonRayEnergy_hasDerivAt_radius hp w z hu hv theta t
      (mem_Ioi.mp hy)).hasFDerivAt.isLittleOTVS
    exact hrem.congr_left fun v => by
      simp only [F, F', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFmeas hFI hF'meas hB hM hdiff
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.2.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayHeightEnergyIntegral, F, F',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The exact physical Gamma ds/2 coefficient is retained in the genuine kinetic derivative. -/
theorem ground_comparisonRayKineticHamiltonian_hasDerivAt_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    HasDerivAt (comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta)
      ((extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, comparisonRayEnergyRadialDerivative params.alpha
          (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
          (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y) r := by
  have hd := (ground_comparisonRayHeightEnergyIntegral_hasDerivAt_radius hp w z hu hv htheta r).const_mul
    (extensionConstant (fractionalOrder params.alpha) / 2)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hd.hasFDerivAt.isLittleOTVS.congr_left fun t => by
    simp only [comparisonRayKineticHamiltonian, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- Literal derivative equality is a consequence of the actual integral derivative producer. -/
theorem ground_comparisonRayKineticHamiltonian_deriv_radius {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    deriv (comparisonRayKineticHamiltonian params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta) r =
      (extensionConstant (fractionalOrder params.alpha) / 2) *
        ∫ y : ℝ in Ioi 0, comparisonRayEnergyRadialDerivative params.alpha
          (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
          (centerMatchingAmplitude params u v) (centerMatchingDilation params u v) theta r y :=
  (ground_comparisonRayKineticHamiltonian_hasDerivAt_radius hp w z hu hv htheta r).deriv

end TfcTf000.P2Fractional
