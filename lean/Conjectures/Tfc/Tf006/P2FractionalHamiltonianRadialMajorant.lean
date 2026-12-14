import Conjectures.Tfc.Tf006.P2FractionalHamiltonianRadialDerivative
import Conjectures.Tfc.Tf006.P2FractionalBoundarySpatialBounds
import Conjectures.Tfc.Tf006.P2FractionalFarHeightSpatialBounds
import Conjectures.Tfc.Tf006.P2FractionalMixedDerivative
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual differentiated Hamiltonian row: height L1 and local radius domination

F044 / TF006, original consumer Section 6. Derived near powers -alpha/2
and alpha-1 and far powers alpha-2*N-1 and alpha-N-1 are integrable in
the complete original slice. Every derivative and bound is an actual
original-ground consumer. Improper integral differentiation is separate.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem weighted_product_power_bound {a b c C D v w y : ℝ}
    (hy : 0 < y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hv : |v| ≤ C * y ^ b) (hw : |w| ≤ D * y ^ c) :
    ‖y ^ a * (v * w)‖ ≤ C * D * y ^ (a + b + c) := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le a),
    Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ y ^ a * ((C * y ^ b) * (D * y ^ c)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hv hw (abs_nonneg w) (mul_nonneg hC (Real.rpow_nonneg hy.le b)))
        (Real.rpow_nonneg hy.le a)
    _ = C * D * ((y ^ a * y ^ b) * y ^ c) := by ring
    _ = _ := by rw [← Real.rpow_add hy, ← Real.rpow_add hy]

private theorem weighted_product_difference_bound
    {a b c d e C D B H v w z t y : ℝ}
    (hy : 0 < y) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hv : |v| ≤ C * y ^ b) (hw : |w| ≤ D * y ^ c)
    (hz : |z| ≤ B * y ^ d) (ht : |t| ≤ H * y ^ e) :
    ‖2 * y ^ a * (v * w - z * t)‖ ≤
      2 * C * D * y ^ (a + b + c) + 2 * B * H * y ^ (a + d + e) := by
  have h1 := weighted_product_power_bound (a := a) hy hC hD hv hw
  have h2 := weighted_product_power_bound (a := a) hy hB hH hz ht
  calc
    _ = 2 * ‖y ^ a * (v * w) - y ^ a * (z * t)‖ := by
      rw [show 2 * y ^ a * (v * w - z * t) =
        2 * (y ^ a * (v * w) - y ^ a * (z * t)) by ring, norm_mul]
      norm_num
    _ ≤ 2 * (‖y ^ a * (v * w)‖ + ‖y ^ a * (z * t)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 2 * (C * D * y ^ (a + b + c) + B * H * y ^ (a + d + e)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = _ := by ring

/-- A true original mixed derivative supplies the global power bound for the literal ray derivative. -/
theorem ground_rayHeightDerivative_radius_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ theta : Space params.N, ‖theta‖ = 1 →
      ∀ r y : ℝ, 0 < y →
        |deriv (fun t : ℝ => rayHeightDerivative params.alpha
          (plasmaDensity (params := params) w) theta t y) r| ≤
          H * y ^ (params.alpha - 1) := by
  obtain ⟨H, hH, hbound⟩ := ground_rieszExtension_heightGradient_spatial_bound hp w hu
  refine ⟨H, hH, ?_⟩
  intro theta htheta r y hy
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
  rw [hd.deriv]
  change ‖(fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
    rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
      (r • theta)) theta‖ ≤ H * y ^ (params.alpha - 1)
  calc
    _ ≤ ‖fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)‖ * ‖theta‖ :=
      (fderiv ℝ (fun v : Space params.N => deriv (fun a : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v a) y)
          (r • theta)).le_opNorm theta
    _ ≤ (H * y ^ (params.alpha - 1)) * ‖theta‖ :=
      mul_le_mul_of_nonneg_right (hbound (r • theta) y hy).2 (norm_nonneg theta)
    _ = _ := by rw [htheta, mul_one]

/-- An actual height-L1 majorant is uniform on every bounded radial interval and every unit ray. -/
theorem ground_rayEnergy_radialDerivative_local_majorant {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {L : ℝ} (hL : 0 ≤ L) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioi 0) ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L →
        ∀ y : ℝ, 0 < y →
          ‖rayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
            theta r y‖ ≤ M y := by
  obtain ⟨C, D, hC, hD, hnear⟩ := ground_rieszExtension_ray_boundary_spatial_bounds hp w hu hL
  obtain ⟨B, hB, hheight⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  obtain ⟨H, hH, hmix⟩ := ground_rayHeightDerivative_radius_bound hp w hu
  obtain ⟨K, hK, hfar⟩ := ground_rieszExtension_ray_far_height_bounds hp w hu
  let M : ℝ → ℝ := fun y => if y ≤ 1 then
      (2 * C * D) * y ^ (-params.alpha / 2) + (2 * B * H) * y ^ (params.alpha - 1)
    else (2 * K * K) * y ^ (params.alpha - 2 * (params.N : ℝ) - 1) +
      (2 * K * H) * y ^ (params.alpha - (params.N : ℝ) - 1)
  have hN : 0 < (params.N : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have h0R : IntegrableOn (fun y : ℝ => y ^ (-params.alpha / 2)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hp.2.2.1]))
  have h0Y : IntegrableOn (fun y : ℝ => y ^ (params.alpha - 1)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith [hp.isAdmissible.alpha_pos]))
  have hInfR : IntegrableOn (fun y : ℝ =>
      y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hp.isAdmissible.alpha_lt_N]) zero_lt_one
  have hInfY : IntegrableOn (fun y : ℝ =>
      y ^ (params.alpha - (params.N : ℝ) - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hp.isAdmissible.alpha_lt_N]) zero_lt_one
  have h0 : IntegrableOn M (Ioc 0 1) := by
    apply IntegrableOn.congr_fun ((h0R.const_mul (2 * C * D)).add (h0Y.const_mul (2 * B * H)))
      _ measurableSet_Ioc
    intro y hy
    simp only [M, if_pos hy.2, Pi.add_apply]
  have hInf : IntegrableOn M (Ioi 1) := by
    apply IntegrableOn.congr_fun ((hInfR.const_mul (2 * K * K)).add (hInfY.const_mul (2 * K * H)))
      _ measurableSet_Ioi
    intro y hy
    simp only [M, if_neg (not_le.mpr (mem_Ioi.mp hy)), Pi.add_apply]
  refine ⟨M, ?_, ?_⟩
  · simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using h0.union hInf
  intro theta htheta r hr y hy
  have hZ := hmix theta htheta r y hy
  by_cases hy1 : y ≤ 1
  · have hR : |raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        theta r y| ≤ C * y ^ (0 : ℝ) := by
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using
        (hnear theta htheta r hr y hy).1
    have hS : |deriv (fun t : ℝ => raySpatialDerivative params.alpha
        (plasmaDensity (params := params) w) theta t y) r| ≤
        D * y ^ (fractionalOrder params.alpha - 1) := by
      simpa only [raySpatialDerivative] using (hnear theta htheta r hr y hy).2
    have hY : |rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta r y| ≤ B * y ^ (params.alpha - 1) := by
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hheight (r • theta) y hy
    have h1 : 1 - params.alpha + 0 + (fractionalOrder params.alpha - 1) =
        -params.alpha / 2 := by unfold fractionalOrder; ring
    have h2 : 1 - params.alpha + (params.alpha - 1) + (params.alpha - 1) =
        params.alpha - 1 := by ring
    have hb := weighted_product_difference_bound (a := 1 - params.alpha)
      hy hC hD hB hH hR hS hY hZ
    simpa only [rayEnergyRadialDerivative, M, if_pos hy1, h1, h2] using hb
  · have hR : |raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        theta r y| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) := by
      simpa only [raySpatialDerivative] using (hfar theta htheta r y hy).1
    have hS : |deriv (fun t : ℝ => raySpatialDerivative params.alpha
        (plasmaDensity (params := params) w) theta t y) r| ≤
        K * y ^ (params.alpha - (params.N : ℝ) - 1) := by
      simpa only [raySpatialDerivative] using (hfar theta htheta r y hy).2.1
    have hY : |rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta r y| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) := by
      simpa only [rayHeightDerivative] using (hfar theta htheta r y hy).2.2
    have h1 : 1 - params.alpha + (params.alpha - (params.N : ℝ) - 1) +
        (params.alpha - (params.N : ℝ) - 1) = params.alpha - 2 * (params.N : ℝ) - 1 := by ring
    have h2 : 1 - params.alpha + (params.alpha - (params.N : ℝ) - 1) +
        (params.alpha - 1) = params.alpha - (params.N : ℝ) - 1 := by ring
    have hb := weighted_product_difference_bound (a := 1 - params.alpha)
      hy hK hK hK hH hR hS hY hZ
    simpa only [rayEnergyRadialDerivative, M, if_neg hy1, h1, h2] using hb

/-- The literal differentiated row is genuinely height integrable at every fixed unit ray and radius. -/
theorem ground_rayEnergy_radialDerivative_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn
      (rayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w) theta r)
      (Ioi 0) := by
  obtain ⟨M, hM, hbound⟩ := ground_rayEnergy_radialDerivative_local_majorant hp w hu (abs_nonneg r)
  apply hM.mono' (ground_rayEnergy_radialDerivative_aestronglyMeasurable hp w hu theta r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hbound theta htheta r le_rfl y (mem_Ioi.mp hy)

end TfcTf000.P2Fractional
