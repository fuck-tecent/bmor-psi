import Conjectures.Tfc.Tf010.NewtonInteriorIdentity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual original Newton profiles with equal center heights

F027 / G5 first paragraph. The literal radial mass identity and actual
local reaction Lipschitz regularity give the singular-center contraction
L R^2/(2N). The actual interior inverse IVP then returns local identity to
original profile equality a.e. No Volterra equation, density-center input,
or center uniqueness is assumed in an original consumer.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace TfcTf000.NewtonCenterUniqueness

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIdentity

private theorem radial_integral_contraction {N : ℕ} (hN : 1 ≤ N)
    {F V1 V2 D1 D2 : ℝ → ℝ} {S : Set ℝ} {K : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hF : LipschitzOnWith K F S)
    (hc1 : ContinuousOn V1 (Icc 0 R)) (hc2 : ContinuousOn V2 (Icc 0 R))
    (hD1 : ContinuousOn D1 (Icc 0 R)) (hD2 : ContinuousOn D2 (Icc 0 R))
    (hm1 : MapsTo V1 (Icc 0 R) S) (hm2 : MapsTo V2 (Icc 0 R) S)
    (hd1 : ∀ r ∈ Ioo 0 R, HasDerivAt V1 (D1 r) r)
    (hd2 : ∀ r ∈ Ioo 0 R, HasDerivAt V2 (D2 r) r)
    (hi1 : ∀ r ∈ Ioc 0 R,
      D1 r = -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V1 s)) / r ^ (N - 1))
    (hi2 : ∀ r ∈ Ioc 0 R,
      D2 r = -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V2 s)) / r ^ (N - 1))
    (hcenter : V1 0 = V2 0) (hcon : (K : ℝ) * R ^ 2 / (2 * (N : ℝ)) < 1) :
    EqOn V1 V2 (Icc 0 R) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
  have hpow (r : ℝ) : (∫ s in (0 : ℝ)..r, s ^ (N - 1)) = r ^ N / (N : ℝ) := by
    simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  obtain ⟨rMax, hrMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR.le) (hc1.sub hc2).norm
  let M : ℝ := ‖V1 rMax - V2 rMax‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ r ∈ Icc 0 R, ‖V1 r - V2 r‖ ≤ M := fun _ hr => hMax hr
  have hFc1 : ContinuousOn (fun r => F (V1 r)) (Icc 0 R) := hF.continuousOn.comp hc1 hm1
  have hFc2 : ContinuousOn (fun r => F (V2 r)) (Icc 0 R) := hF.continuousOn.comp hc2 hm2
  have hweight : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
  have hdbound : ∀ r ∈ Ioc 0 R, ‖D1 r - D2 r‖ ≤ (K : ℝ) * M * r / (N : ℝ) := by
    intro r hr
    have hw := pow_pos hr.1 (N - 1)
    have hiF1 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1) * F (V1 s)) volume 0 r :=
      ((hweight.continuousOn.mul hFc1).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1.le
    have hiF2 : IntervalIntegrable (fun s : ℝ => s ^ (N - 1) * F (V2 s)) volume 0 r :=
      ((hweight.continuousOn.mul hFc2).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1.le
    have hsubtract : (∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s))) =
        (∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V1 s)) -
        (∫ s in (0 : ℝ)..r, s ^ (N - 1) * F (V2 s)) := by
      simp only [mul_sub]
      exact intervalIntegral.integral_sub hiF1 hiF2
    have heq : D1 r - D2 r =
        -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s))) / r ^ (N - 1) := by
      rw [hi1 r hr, hi2 r hr, hsubtract]
      ring
    have hJ : ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s)))‖ ≤
        (K : ℝ) * M * (r ^ N / (N : ℝ)) := by
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc 0 r →
          ‖s ^ (N - 1) * (F (V1 s) - F (V2 s))‖ ≤ (K : ℝ) * M * s ^ (N - 1) := by
        apply Eventually.of_forall
        intro s hs
        have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hLip : ‖F (V1 s) - F (V2 s)‖ ≤ (K : ℝ) * ‖V1 s - V2 s‖ := by
          simpa only [dist_eq_norm] using hF.dist_le_mul _ (hm1 hsR) _ (hm2 hsR)
        have hLs := hLip.trans (mul_le_mul_of_nonneg_left (hbound s hsR) K.coe_nonneg)
        calc
          _ = s ^ (N - 1) * ‖F (V1 s) - F (V2 s)‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
          _ ≤ s ^ (N - 1) * ((K : ℝ) * M) := mul_le_mul_of_nonneg_left hLs (pow_nonneg hs.1.le _)
          _ = _ := by ring
      have hib : IntervalIntegrable (fun s : ℝ => (K : ℝ) * M * s ^ (N - 1)) volume 0 r :=
        (continuous_const.mul hweight).intervalIntegrable 0 r
      have h := intervalIntegral.norm_integral_le_of_norm_le hr.1.le hb hib
      rwa [intervalIntegral.integral_const_mul, hpow r] at h
    have hp : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun n : ℕ => r ^ n) hsucc).symm.trans (pow_succ r (N - 1))
    calc
      _ = ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (F (V1 s) - F (V2 s)))‖ / r ^ (N - 1) := by
        simp only [heq, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hw]
      _ ≤ ((K : ℝ) * M * (r ^ N / (N : ℝ))) / r ^ (N - 1) :=
        div_le_div_of_nonneg_right hJ hw.le
      _ = _ := by rw [hp]; field_simp [hw.ne', hn.ne'] <;> ring
  have hVbound : ∀ r ∈ Icc 0 R, ‖V1 r - V2 r‖ ≤ (K : ℝ) * M * r ^ 2 / (2 * (N : ℝ)) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      simp only [hcenter, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, le_refl]
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
      have hiD : IntervalIntegrable (fun s => D1 s - D2 s) volume 0 r :=
        ((hD1.sub hD2).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
      have hFTC : (∫ s in (0 : ℝ)..r, D1 s - D2 s) = V1 r - V2 r := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
          ((hc1.sub hc2).mono (Icc_subset_Icc le_rfl hr.2))
          (fun s hs => (hd1 s ⟨hs.1, hs.2.trans_le hr.2⟩).sub (hd2 s ⟨hs.1, hs.2.trans_le hr.2⟩)) hiD
        dsimp only [Pi.sub_apply] at h
        rw [hcenter, sub_self, sub_zero] at h
        exact h
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc 0 r →
          ‖D1 s - D2 s‖ ≤ ((K : ℝ) * M / (N : ℝ)) * s :=
        Eventually.of_forall (fun s hs => by
          have h := hdbound s ⟨hs.1, hs.2.trans hr.2⟩
          convert h using 1 <;> ring)
      have hib : IntervalIntegrable (fun s : ℝ => ((K : ℝ) * M / (N : ℝ)) * s) volume 0 r :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 r
      calc
        _ = ‖(∫ s in (0 : ℝ)..r, D1 s - D2 s)‖ := congrArg norm hFTC.symm
        _ ≤ ∫ s in (0 : ℝ)..r, ((K : ℝ) * M / (N : ℝ)) * s :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hb hib
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          field_simp [hn.ne'] <;> ring
  have hsquare : rMax ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hrMax.1 hR.le).mpr hrMax.2
  have hmcon : M ≤ ((K : ℝ) * R ^ 2 / (2 * (N : ℝ))) * M := by
    calc
      _ ≤ (K : ℝ) * M * rMax ^ 2 / (2 * (N : ℝ)) := hVbound rMax hrMax
      _ ≤ (K : ℝ) * M * R ^ 2 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (mul_nonneg K.coe_nonneg hM))
          (mul_nonneg (by norm_num) hn.le)
      _ = _ := by ring
  have hMzero : M = 0 := by
    by_contra hz
    have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
    have hlt := mul_lt_mul_of_pos_right hcon hp
    rw [one_mul] at hlt
    exact (hmcon.trans_lt hlt).false
  intro r hr
  have hnorm : ‖V1 r - V2 r‖ = 0 := le_antisymm
    (by simpa only [hMzero] using hbound r hr) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem ground_ray_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (theta : UnitSphere params.N) :
    Continuous (rayPotential params u theta) := by
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  change Continuous (fun r : ℝ => potential params u (r • theta.1))
  exact (hu.isSolution.potential_continuous hu.isAdmissible).comp hray

private theorem ground_ray_deriv_continuousOn_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ContinuousOn (deriv (rayPotential params u theta)) (Ici (0 : ℝ)) := by
  intro r hr
  change ContinuousWithinAt (deriv (fun s : ℝ => potential params u (s • theta.1))) (Ici (0 : ℝ)) r
  by_cases hz : r = 0
  · subst r
    exact (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt.continuousWithinAt
  · exact (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta
      (lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hz))).continuousWithinAt

private theorem ground_ray_deriv_eq_source_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hi : ∀ s ∈ Ioc 0 r, params.p < 2 ∨ s < w.supportRadius) :
    deriv (rayPotential params u theta) r =
      -(∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * sourceReaction params (rayPotential params u theta s)) /
        r ^ (params.N - 1) := by
  have hcast : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
  change deriv (fun s : ℝ => potential params u (s • theta.1)) r = _
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr, radialMass]
  simp only [← hcast, Real.rpow_natCast]
  have heq : (∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * (|w.radial s| ^ params.p)) =
      (∫ s in (0 : ℝ)..r, s ^ (params.N - 1) * sourceReaction params (rayPotential params u theta s)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro s hs
    change s ^ (params.N - 1) * (|w.radial s| ^ params.p) =
      s ^ (params.N - 1) * sourceReaction params (potential params u (s • theta.1))
    rw [ground_density_eq_reaction hu w theta hs.1 (hi s ⟨hs.1, hs.2.le⟩)]
  rw [heq]

/-- The actual radial mass formula and local smooth inverse reaction give
identity near the singular center when the actual center heights coincide. -/
theorem ground_ray_eqOn_near_center_of_center_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (heq : potential params u1 0 = potential params u2 0) :
    ∃ R : ℝ, 0 < R ∧ EqOn (rayPotential params u1 theta1) (rayPotential params u2 theta2) (Icc 0 R) := by
  have hA := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have hF : ContDiffAt ℝ 1 (sourceReaction params) (potential params u1 0) :=
    (sourceReaction_contDiffAt hu1.isAdmissible hA).of_le (by simp)
  obtain ⟨K, S, hS, hLip⟩ := hF.exists_lipschitzOnWith
  have hc1 := ground_ray_continuous hu1 theta1
  have hc2 := ground_ray_continuous hu2 theta2
  have ht1 : Tendsto (rayPotential params u1 theta1) (𝓝 (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul] using hc1.tendsto 0
  have ht2 : Tendsto (rayPotential params u2 theta2) (𝓝 (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul, ← heq] using hc2.tendsto 0
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u1 theta1 r ∈ S := ht1.eventually hS
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u2 theta2 r ∈ S := ht2.eventually hS
  have hc : Continuous (fun r : ℝ => (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ))) := by fun_prop
  have htC : Tendsto (fun r : ℝ => (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] using hc.tendsto 0
  have hcon : ∀ᶠ r in 𝓝 (0 : ℝ), (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 :=
    htC.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hs1 : ∀ᶠ r in 𝓝 (0 : ℝ), params.p < 2 ∨ r < w1.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · exact (eventually_lt_nhds (ground_compact_boundary hu1 w1 (le_of_not_gt hp2) theta1).1).mono
        (fun _ hr => Or.inr hr)
  have hs2 : ∀ᶠ r in 𝓝 (0 : ℝ), params.p < 2 ∨ r < w2.supportRadius := by
    by_cases hp2 : params.p < 2
    · exact Eventually.of_forall (fun _ => Or.inl hp2)
    · exact (eventually_lt_nhds (ground_compact_boundary hu2 w2 (le_of_not_gt hp2) theta2).1).mono
        (fun _ hr => Or.inr hr)
  have hpack : ∀ᶠ r in 𝓝 (0 : ℝ), rayPotential params u1 theta1 r ∈ S ∧
      rayPotential params u2 theta2 r ∈ S ∧ (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 ∧
      (params.p < 2 ∨ r < w1.supportRadius) ∧ (params.p < 2 ∨ r < w2.supportRadius) := by
    filter_upwards [h1, h2, hcon, hs1, hs2] with r hr1 hr2 hc hr3 hr4
    exact ⟨hr1, hr2, hc, hr3, hr4⟩
  obtain ⟨eps, heps, hball⟩ := Metric.eventually_nhds_iff.mp hpack
  let R : ℝ := eps / 2
  have hR : 0 < R := half_pos heps
  have hhalf : R < eps := half_lt_self heps
  have hgood : ∀ r ∈ Icc 0 R, rayPotential params u1 theta1 r ∈ S ∧
      rayPotential params u2 theta2 r ∈ S ∧ (K : ℝ) * r ^ 2 / (2 * (params.N : ℝ)) < 1 ∧
      (params.p < 2 ∨ r < w1.supportRadius) ∧ (params.p < 2 ∨ r < w2.supportRadius) := by
    intro r hr
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt hhalf
  refine ⟨R, hR, radial_integral_contraction (by omega : 1 ≤ params.N) hR hLip
    hc1.continuousOn hc2.continuousOn
    ((ground_ray_deriv_continuousOn_nonneg hu1 hN ha w1 theta1).mono (fun _ ht => ht.1))
    ((ground_ray_deriv_continuousOn_nonneg hu2 hN ha w2 theta2).mono (fun _ ht => ht.1))
    (fun _ ht => (hgood _ ht).1) (fun _ ht => (hgood _ ht).2.1) ?_ ?_ ?_ ?_ ?_
    (hgood R ⟨hR.le, le_rfl⟩).2.2.1⟩
  · intro r hr
    change HasDerivAt (fun s : ℝ => potential params u1 (s • theta1.1))
      (deriv (fun s : ℝ => potential params u1 (s • theta1.1)) r) r
    exact (solution_potential_hasDerivAt hu1.isSolution hu1.isAdmissible hN ha w1 theta1 hr.1).differentiableAt.hasDerivAt
  · intro r hr
    change HasDerivAt (fun s : ℝ => potential params u2 (s • theta2.1))
      (deriv (fun s : ℝ => potential params u2 (s • theta2.1)) r) r
    exact (solution_potential_hasDerivAt hu2.isSolution hu2.isAdmissible hN ha w2 theta2 hr.1).differentiableAt.hasDerivAt
  · intro r hr
    exact ground_ray_deriv_eq_source_mass hu1 hN ha w1 theta1 hr.1
      (fun s hs => (hgood s ⟨hs.1.le, hs.2.trans hr.2⟩).2.2.2.1)
  · intro r hr
    exact ground_ray_deriv_eq_source_mass hu2 hN ha w2 theta2 hr.1
      (fun s hs => (hgood s ⟨hs.1.le, hs.2.trans hr.2⟩).2.2.2.2)
  · simpa only [rayPotential, zero_smul] using heq

/-- Equal actual center heights determine the original ground function a.e.
This uses the proved singular-center contraction and the proved interior IVP,
not boundary-value uniqueness for the radial ODE. -/
theorem ground_eq_ae_of_center_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (heq : potential params u1 0 = potential params u2 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  obtain ⟨R, hR, hlocal⟩ := ground_ray_eqOn_near_center_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  have hA := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht : Tendsto (rayPotential params u1 theta1) (𝓝[>] (0 : ℝ)) (𝓝 (potential params u1 0)) := by
    simpa only [rayPotential, zero_smul] using
      ((ground_ray_continuous hu1 theta1).tendsto 0).mono_left nhdsWithin_le_nhds
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R ∧ sourceLevel params < rayPotential params u1 theta1 r := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_gt_nhds hA)] with r hr0 hrR hrV
    exact ⟨mem_Ioi.mp hr0, hrR, hrV⟩
  obtain ⟨r, hr0, hrR, hrV⟩ := hg.exists
  have hval : rayPotential params u1 theta1 r = rayPotential params u2 theta2 r := hlocal ⟨hr0.le, hrR.le⟩
  have hevent : rayPotential params u1 theta1 =ᶠ[𝓝 r] rayPotential params u2 theta2 := by
    filter_upwards [Icc_mem_nhds hr0 hrR] with s hs
    exact hlocal hs
  have hd : deriv (rayPotential params u1 theta1) r = deriv (rayPotential params u2 theta2) r := hevent.deriv_eq
  have ht0 : 0 < rayPotential params u1 theta1 r := hu1.isSolution.potential_pos hu1.isAdmissible _
  have ht1 : rayPotential params u1 theta1 r < potential params u1 0 := ground_potential_center_gt hu1 hN ha w1 theta1 hr0
  have ht2 : rayPotential params u1 theta1 r < potential params u2 0 := by
    rw [hval]
    exact ground_potential_center_gt hu2 hN ha w2 theta2 hr0
  have hleft1 := ground_inverseRadius_left hu1 hN ha w1 theta1 hr0.le
  have hleft2 : inverseRadius params u2 theta2 (rayPotential params u1 theta1 r) = r := by
    rw [hval]
    exact ground_inverseRadius_left hu2 hN ha w2 theta2 hr0.le
  have hspeed : inverseSpeed params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseSpeed params u2 theta2 (rayPotential params u1 theta1 r) := by
    change -deriv (rayPotential params u1 theta1) (inverseRadius params u1 theta1 (rayPotential params u1 theta1 r)) =
      -deriv (rayPotential params u2 theta2) (inverseRadius params u2 theta2 (rayPotential params u1 theta1 r))
    rw [hleft1, hleft2, hd]
  have hstate : inverseState params u1 theta1 (rayPotential params u1 theta1 r) =
      inverseState params u2 theta2 (rayPotential params u1 theta1 r) := by
    apply Prod.ext
    · change inverseRadius params u1 theta1 (rayPotential params u1 theta1 r) =
        inverseRadius params u2 theta2 (rayPotential params u1 theta1 r)
      rw [hleft1, hleft2]
    · change deriv (inverseRadius params u1 theta1) (rayPotential params u1 theta1 r) =
        deriv (inverseRadius params u2 theta2) (rayPotential params u1 theta1 r)
      rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
        (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv, hspeed]
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 hrV ht1 ht2 hstate

/-- Thus distinct original grounds have distinct actual center heights;
G5 may label their center heights without imposing an extra premise. -/
theorem ground_center_ne_of_not_ae {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    potential params u1 0 ≠ potential params u2 0 :=
  fun heq => hne (ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq)

end TfcTf000.NewtonCenterUniqueness
