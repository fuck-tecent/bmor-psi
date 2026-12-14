import Conjectures.Tfc.Tf006.P2FractionalComparisonRadialDerivative
import Conjectures.Tfc.Tf006.P2FractionalHamiltonianRadialMajorant
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual two-ground common height majorant for kinetic differentiation

F044 / TF006, original Section6. Frozen original field bounds are used
at the true positive scales (mu*r,mu*y), without repeating their proofs.
All comparison derivative values remain literal actual derivatives.
Two generic scalar weighted-product declarations are verbatim private-
access reuse, bound before code in comparison-radial-majorant-reuse-v1.json.
No fixed-slice or majorant hypothesis is added to the original inputs.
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

private theorem scaled_difference_power_bound {mu y lambda C D b v w : ℝ}
    (hmu : 0 < mu) (hy : 0 < y) (hl : 0 ≤ lambda)
    (hv : |v| ≤ C * (mu * y) ^ b) (hw : |w| ≤ D * y ^ b) :
    |lambda * v - w| ≤ (lambda * C * mu ^ b + D) * y ^ b := by
  have hm : |lambda * v| ≤ lambda * (C * (mu * y) ^ b) := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hv hl
  calc
    _ ≤ |lambda * v| + |w| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (lambda * v) w
    _ ≤ lambda * (C * (mu * y) ^ b) + D * y ^ b := add_le_add hm hw
    _ = _ := by rw [Real.mul_rpow hmu.le hy.le]; ring

/-- The actual original pair derives all near/far comparison fields with exact positive scale powers. -/
theorem ground_comparisonRay_fields_bounds {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C D B H K : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 ≤ K ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L →
        ∀ y : ℝ, 0 < y →
          |comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ C ∧
          |deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta t y) r| ≤ D * y ^ (fractionalOrder params.alpha - 1) ∧
          |comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ B * y ^ (params.alpha - 1) ∧
          |deriv (fun t : ℝ => comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta t y) r| ≤ H * y ^ (params.alpha - 1) ∧
          |comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) ∧
          |deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta t y) r| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) ∧
          |comparisonRayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r y| ≤ K * y ^ (params.alpha - (params.N : ℝ) - 1) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hlambda : 0 < lambda := centerMatchingAmplitude_pos hp w z hu hv
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have hl1 : 0 ≤ lambda * mu := mul_nonneg hlambda.le hmu.le
  have hl2 : 0 ≤ lambda * mu ^ 2 := mul_nonneg hlambda.le (sq_nonneg mu)
  obtain ⟨C1, D1, hC1, hD1, hnear1⟩ :=
    ground_rieszExtension_ray_boundary_spatial_bounds hp w hu (mul_nonneg hmu.le hL)
  obtain ⟨C2, D2, hC2, hD2, hnear2⟩ := ground_rieszExtension_ray_boundary_spatial_bounds hp z hv hL
  obtain ⟨B1, hB1, hY1⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  obtain ⟨B2, hB2, hY2⟩ := ground_rieszExtension_height_gradient_bound hp z hv
  obtain ⟨H1, hH1, hDmix1⟩ := ground_rayHeightDerivative_radius_bound hp w hu
  obtain ⟨H2, hH2, hDmix2⟩ := ground_rayHeightDerivative_radius_bound hp z hv
  obtain ⟨K1, hK1, hfar1⟩ := ground_rieszExtension_ray_far_height_bounds hp w hu
  obtain ⟨K2, hK2, hfar2⟩ := ground_rieszExtension_ray_far_height_bounds hp z hv
  let C := (lambda * mu) * C1 + C2
  let D := (lambda * mu ^ 2) * D1 * mu ^ (fractionalOrder params.alpha - 1) + D2
  let B := (lambda * mu) * B1 * mu ^ (params.alpha - 1) + B2
  let H := (lambda * mu ^ 2) * H1 * mu ^ (params.alpha - 1) + H2
  let K := max ((lambda * mu) * K1 * mu ^ (params.alpha - (params.N : ℝ) - 1) + K2)
    ((lambda * mu ^ 2) * K1 * mu ^ (params.alpha - (params.N : ℝ) - 1) + K2)
  refine ⟨C, D, B, H, K, by dsimp [C]; positivity, by dsimp [D]; positivity,
    by dsimp [B]; positivity, by dsimp [H]; positivity, by dsimp [K]; positivity, ?_⟩
  intro theta htheta r hr y hy
  have hr1 : |mu * r| ≤ mu * L := by
    rw [abs_mul, abs_of_pos hmu]
    exact mul_le_mul_of_nonneg_left hr hmu.le
  have hn1 := hnear1 theta htheta (mu * r) hr1 (mu * y) (mul_pos hmu hy)
  have hn2 := hnear2 theta htheta r hr y hy
  have hf1 := hfar1 theta htheta (mu * r) (mu * y) (mul_pos hmu hy)
  have hf2 := hfar2 theta htheta r y hy
  have hRi := ground_comparisonRaySpatialDerivative_eq hp w z hu hv theta r hy
  have hYi := ground_comparisonRayHeightDerivative_eq hp w z hu hv theta r hy
  have hSi : deriv (fun t : ℝ => comparisonRaySpatialDerivative params.alpha
      (plasmaDensity (params := params) w) (plasmaDensity (params := params) z)
      lambda mu theta t y) r =
      (lambda * mu ^ 2) *
        deriv (fun t : ℝ => raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          theta t (mu * y)) (mu * r) -
        deriv (fun t : ℝ => raySpatialDerivative params.alpha (plasmaDensity (params := params) z)
          theta t y) r :=
    ground_centerMatchingComparison_second_deriv_ray hp w z hu hv theta r hy
  have hDi := ground_comparisonRayHeightDerivative_deriv_scaled_radius hp w z hu hv theta r hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRi]
    have h1 : |raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        theta (mu * r) (mu * y)| ≤ C1 * (mu * y) ^ (0 : ℝ) := by
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using hn1.1
    have h2 : |raySpatialDerivative params.alpha (plasmaDensity (params := params) z)
        theta r y| ≤ C2 * y ^ (0 : ℝ) := by
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using hn2.1
    simpa only [C, lambda, mu, Real.rpow_zero, mul_one] using
      scaled_difference_power_bound hmu hy hl1 h1 h2
  · rw [hSi]
    have h1 : |deriv (fun t : ℝ => raySpatialDerivative params.alpha
        (plasmaDensity (params := params) w) theta t (mu * y)) (mu * r)| ≤
          D1 * (mu * y) ^ (fractionalOrder params.alpha - 1) := hn1.2
    have h2 : |deriv (fun t : ℝ => raySpatialDerivative params.alpha
        (plasmaDensity (params := params) z) theta t y) r| ≤
          D2 * y ^ (fractionalOrder params.alpha - 1) := hn2.2
    exact scaled_difference_power_bound hmu hy hl2 h1 h2
  · rw [hYi]
    have h1 : |rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
        theta (mu * r) (mu * y)| ≤ B1 * (mu * y) ^ (params.alpha - 1) := by
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hY1 ((mu * r) • theta) (mu * y) (mul_pos hmu hy)
    have h2 : |rayHeightDerivative params.alpha (plasmaDensity (params := params) z)
        theta r y| ≤ B2 * y ^ (params.alpha - 1) := by
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hY2 (r • theta) y hy
    exact scaled_difference_power_bound hmu hy hl1 h1 h2
  · rw [hDi]
    exact scaled_difference_power_bound hmu hy hl2
      (hDmix1 theta htheta (mu * r) (mu * y) (mul_pos hmu hy)) (hDmix2 theta htheta r y hy)
  · rw [hRi]
    have hb := scaled_difference_power_bound hmu hy hl1 hf1.1 hf2.1
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hy.le (params.alpha - (params.N : ℝ) - 1)))
  · rw [hSi]
    have hb := scaled_difference_power_bound hmu hy hl2 hf1.2.1 hf2.2.1
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hy.le (params.alpha - (params.N : ℝ) - 1)))
  · rw [hYi]
    have hb := scaled_difference_power_bound hmu hy hl1 hf1.2.2 hf2.2.2
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hy.le (params.alpha - (params.N : ℝ) - 1)))

/-- The genuine comparison derivative has a true L1 height majorant uniform on every bounded radial interval. -/
theorem ground_comparisonRayEnergy_radialDerivative_local_majorant {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) {L : ℝ} (hL : 0 ≤ L) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioi 0) ∧
      ∀ theta : Space params.N, ‖theta‖ = 1 → ∀ r : ℝ, |r| ≤ L →
        ∀ y : ℝ, 0 < y →
          ‖comparisonRayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
            (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
            (centerMatchingDilation params u v) theta r y‖ ≤ M y := by
  obtain ⟨C, D, B, H, K, hC, hD, hB, hH, hK, hbound⟩ :=
    ground_comparisonRay_fields_bounds hp w z hu hv hL
  let M : ℝ → ℝ := fun y => if y ≤ 1 then
      (2 * C * D) * y ^ (-params.alpha / 2) + (2 * B * H) * y ^ (params.alpha - 1)
    else (2 * K * K) * y ^ (params.alpha - 2 * (params.N : ℝ) - 1) +
      (2 * K * H) * y ^ (params.alpha - (params.N : ℝ) - 1)
  have hN : 0 < (params.N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have h0R : IntegrableOn (fun y : ℝ => y ^ (-params.alpha / 2)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hp.2.2.1]))
  have h0Y : IntegrableOn (fun y : ℝ => y ^ (params.alpha - 1)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith [hp.isAdmissible.alpha_pos]))
  have hInfR : IntegrableOn (fun y : ℝ => y ^ (params.alpha - 2 * (params.N : ℝ) - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hp.isAdmissible.alpha_lt_N]) zero_lt_one
  have hInfY : IntegrableOn (fun y : ℝ => y ^ (params.alpha - (params.N : ℝ) - 1)) (Ioi 1) :=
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
  obtain ⟨hRn, hSn, hYn, hDn, hRf, hSf, hYf⟩ := hbound theta htheta r hr y hy
  by_cases hy1 : y ≤ 1
  · have hR0 : |comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta r y| ≤ C * y ^ (0 : ℝ) := by
      simpa only [Real.rpow_zero, mul_one] using hRn
    have h1 : 1 - params.alpha + 0 + (fractionalOrder params.alpha - 1) = -params.alpha / 2 := by
      unfold fractionalOrder; ring
    have h2 : 1 - params.alpha + (params.alpha - 1) + (params.alpha - 1) = params.alpha - 1 := by ring
    have hb := weighted_product_difference_bound (a := 1 - params.alpha)
      hy hC hD hB hH hR0 hSn hYn hDn
    simpa only [comparisonRayEnergyRadialDerivative, M, if_pos hy1, h1, h2] using hb
  · have h1 : 1 - params.alpha + (params.alpha - (params.N : ℝ) - 1) +
        (params.alpha - (params.N : ℝ) - 1) = params.alpha - 2 * (params.N : ℝ) - 1 := by ring
    have h2 : 1 - params.alpha + (params.alpha - (params.N : ℝ) - 1) +
        (params.alpha - 1) = params.alpha - (params.N : ℝ) - 1 := by ring
    have hb := weighted_product_difference_bound (a := 1 - params.alpha)
      hy hK hK hK hH hRf hSf hYf hDn
    simpa only [comparisonRayEnergyRadialDerivative, M, if_neg hy1, h1, h2] using hb

/-- Genuine fixed-height AE measurability and the paid common majorant give every comparison derivative row L1. -/
theorem ground_comparisonRayEnergy_radialDerivative_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (comparisonRayEnergyRadialDerivative params.alpha (plasmaDensity (params := params) w)
      (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
      (centerMatchingDilation params u v) theta r) (Ioi 0) := by
  obtain ⟨M, hM, hbound⟩ := ground_comparisonRayEnergy_radialDerivative_local_majorant
    hp w z hu hv (abs_nonneg r)
  apply hM.mono' (ground_comparisonRayEnergy_radialDerivative_aestronglyMeasurable hp w z hu hv theta r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact hbound theta htheta r le_rfl y (mem_Ioi.mp hy)

end TfcTf000.P2Fractional
