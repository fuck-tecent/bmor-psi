import Conjectures.Tfc.Tf006.P2FractionalMixedCommutation
import Conjectures.Tfc.Tf006.P2FractionalBoundarySpatialBounds
import Conjectures.Tfc.Tf006.P2FractionalFarHeightSpatialBounds
import Conjectures.Tfc.Tf006.P2FractionalSecondHeight
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual fixed-ray height integrability for the Hamiltonian

F044 / TF006, original consumer Section 6. Actual positive-height
continuity supplies fixed-ray measurability, independent of any product
AE statement. Derived near/far powers pay true height L1 of both square
terms and their signed difference. Joint energy alone is not used to
infer a slice result. No Hamiltonian differentiation is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def raySpatialDerivative {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => rieszExtension alpha rho (t • theta) y) r

def rayHeightDerivative {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  deriv (fun t : ℝ => rieszExtension alpha rho (r • theta) t) y

def rayEnergyHeightIntegrand {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (theta : Space N) (r y : ℝ) : ℝ :=
  y ^ (1 - alpha) *
    ((raySpatialDerivative alpha rho theta r y) ^ 2 -
      (rayHeightDerivative alpha rho theta r y) ^ 2)

private theorem weighted_square_power_bound {a b C v y : ℝ}
    (hy : 0 < y) (hC : 0 ≤ C) (hv : |v| ≤ C * y ^ b) :
    ‖y ^ a * v ^ 2‖ ≤ C ^ 2 * y ^ (a + 2 * b) := by
  have hp : 0 ≤ y ^ b := Real.rpow_nonneg hy.le _
  have hs : |v| ^ 2 ≤ (C * y ^ b) ^ 2 := by
    nlinarith [abs_nonneg v, mul_nonneg hC hp]
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hy.le a), Real.norm_eq_abs]
  calc
    _ ≤ y ^ a * (C * y ^ b) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hy.le _)
    _ = C ^ 2 * y ^ (a + 2 * b) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hy.le b 2]
      norm_num only [Nat.cast_ofNat]
      rw [show b * 2 = 2 * b by ring,
        show y ^ a * (C ^ 2 * y ^ (2 * b)) =
        C ^ 2 * (y ^ a * y ^ (2 * b)) by ring, ← Real.rpow_add hy]

/-- Conditional scalar tool; the original consumer below pays every bound and continuity input. -/
private theorem weighted_square_integrableOn_Ioi {f : ℝ → ℝ} {a b c C K : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hnear : ∀ y : ℝ, 0 < y → y ≤ 1 → |f y| ≤ C * y ^ b)
    (hfar : ∀ y : ℝ, 1 < y → |f y| ≤ K * y ^ c)
    (hb : -1 < a + 2 * b) (hcFar : a + 2 * c < -1) :
    IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0) := by
  have hp : ContinuousOn (fun y : ℝ => y ^ a) (Ioi 0) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (mem_Ioi.mp hy).ne')
  have hm : ContinuousOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 0) := hp.mul (hc.pow 2)
  have h0pow : IntegrableOn (fun y : ℝ => y ^ (a + 2 * b)) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hb)
  have hinfpow : IntegrableOn (fun y : ℝ => y ^ (a + 2 * c)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hcFar zero_lt_one
  have h0 : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioc 0 1) := by
    apply (h0pow.const_mul (C ^ 2)).mono'
      ((hm.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact weighted_square_power_bound hy.1 hC (hnear y hy.1 hy.2)
  have hinf : IntegrableOn (fun y : ℝ => y ^ a * (f y) ^ 2) (Ioi 1) := by
    apply (hinfpow.const_mul (K ^ 2)).mono'
      ((hm.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact weighted_square_power_bound (zero_lt_one.trans hy) hK (hfar y hy)
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using h0.union hinf

/-- The genuine mixed derivative gives continuity for EVERY fixed ray through positive heights. -/
theorem ground_raySpatialDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    ContinuousOn (raySpatialDerivative params.alpha (plasmaDensity (params := params) w)
      theta r) (Ioi 0) := by
  intro y hy
  exact (ground_rieszExtension_ray_mixed_hasDerivAt_height hp w hu theta r
    (mem_Ioi.mp hy)).continuousAt.continuousWithinAt

/-- The actual second height derivative gives continuity for EVERY fixed-ray height derivative. -/
theorem ground_rayHeightDerivative_continuousOn_height {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (theta : Space params.N) (r : ℝ) :
    ContinuousOn (rayHeightDerivative params.alpha (plasmaDensity (params := params) w)
      theta r) (Ioi 0) := by
  intro y hy
  exact (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
      (r • theta) (mem_Ioi.mp hy)).2.continuousAt.continuousWithinAt

/-- Actual original fixed-ray L1 of both weighted squares and the signed Hamiltonian row. -/
theorem ground_rayEnergy_height_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {theta : Space params.N} (htheta : ‖theta‖ = 1) (r : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) ∧
    IntegrableOn (rayEnergyHeightIntegrand params.alpha (plasmaDensity (params := params) w)
      theta r) (Ioi 0) := by
  obtain ⟨C, D, hC, hD, hnear⟩ :=
    ground_rieszExtension_ray_boundary_spatial_bounds hp w hu (abs_nonneg r)
  obtain ⟨B, hB, hheight⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  obtain ⟨K, hK, hfar⟩ := ground_rieszExtension_ray_far_height_bounds hp w hu
  have hN : 0 < (params.N : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have hInf : 1 - params.alpha + 2 * (params.alpha - (params.N : ℝ) - 1) < -1 := by
    linarith [hp.isAdmissible.alpha_lt_N]
  have hR : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (raySpatialDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) := by
    apply weighted_square_integrableOn_Ioi
      (ground_raySpatialDerivative_continuousOn_height hp w hu theta r) hC hK
      (b := 0) (c := params.alpha - (params.N : ℝ) - 1)
    · intro y hy hy1
      simpa only [raySpatialDerivative, Real.rpow_zero, mul_one] using
        (hnear theta htheta r le_rfl y hy).1
    · intro y hy
      exact (hfar theta htheta r y (zero_lt_one.trans hy)).1
    · linarith [hp.2.2.1]
    · exact hInf
  have hY : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha) *
      (rayHeightDerivative params.alpha (plasmaDensity (params := params) w) theta r y) ^ 2)
        (Ioi 0) := by
    apply weighted_square_integrableOn_Ioi
      (ground_rayHeightDerivative_continuousOn_height hp w hu theta r) hB hK
      (b := params.alpha - 1) (c := params.alpha - (params.N : ℝ) - 1)
    · intro y hy hy1
      simpa only [rayHeightDerivative, Real.norm_eq_abs] using hheight (r • theta) y hy
    · intro y hy
      exact (hfar theta htheta r y (zero_lt_one.trans hy)).2.2
    · linarith [hp.isAdmissible.alpha_pos]
    · exact hInf
  refine ⟨hR, hY, ?_⟩
  apply (hR.sub hY).congr_fun _ measurableSet_Ioi
  intro y hy
  dsimp only [Pi.sub_apply, rayEnergyHeightIntegrand]
  ring

end TfcTf000.P2Fractional
