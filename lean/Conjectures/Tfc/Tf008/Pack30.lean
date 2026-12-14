import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack06
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack13
import Conjectures.Tfc.Tf008.Pack24
import Conjectures.Tfc.Tf008.Pack25
import Conjectures.Tfc.Tf008.Pack27
import Conjectures.Tfc.Tf008.Pack28

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual original Newton profiles with equal center heights

F027 / G5 first paragraph. The literal radial mass identity and actual
local reaction Lipschitz regularity give the singular-center contraction
L R^2/(2N). The actual interior inverse IVP then returns local identity to
original profile equality a.e. No Volterra equation, density-center input,
or center uniqueness is assumed in an original consumer.
-/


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
end S01

section S02
/-!
# Positive forcing and the actual smaller-center obstruction in G5

F027 / G5. The actual original J/Y positivity and actual speed/radius
limits pay the forcing sign and the smaller-center signs. No assumed
positive Y, comparison ODE, or noncrossing configuration is used.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonComparisonForcing

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonComparisonEquations

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

/-- The actual homogeneous comparison coefficient is positive inside. -/
theorem ground_comparison_coefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have ht0 := ground_level_pos hu w theta ht
  exact div_pos (sourceReaction_pos hu.isAdmissible ht)
    (pow_pos (ground_inverseSpeed_pos hu hN ha w theta ht0 htA) 2)

/-- Actual Y2 positivity and actual speed ordering pay B>0 in G5.3. -/
theorem ground_comparison_forcing_pos_of_radiusDifference_deriv_neg {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hd : deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    0 < sourceReaction params t * actualInverseY params u2 theta2 t *
      (1 / (inverseSpeed params u1 theta1 t) ^ 2 - 1 / (inverseSpeed params u2 theta2 t) ^ 2) := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  have hlt := (ground_radiusDifference_deriv_neg_iff hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).mp hd
  have hsq := (sq_lt_sq₀ hw1.le hw2.le).mpr hlt
  have hinv := one_div_lt_one_div_of_lt (pow_pos hw1 2) hsq
  exact mul_pos (mul_pos (sourceReaction_pos hu1.isAdmissible ht)
    (ground_inverseY_pos hu2 hN ha w2 theta2 ht ht2)) (sub_pos.mpr hinv)

/-- The actual difference is positive at a positive critical radius difference. -/
theorem ground_pohozaevDifference_pos_at_positive_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : 0 < radiusDifference params u1 u2 theta1 theta2 t) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  rw [ground_pohozaevDifference_eq_at_critical hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2 hc]
  exact mul_pos hd (add_pos (div_pos hw1 (by norm_num))
    (div_pos (sourcePrimitive_pos hu1.isAdmissible ht) hw1))

/-- The physical first center limit is zero; the second profile is smooth
and has positive Y at that interior source level. Its totalized center value
is never substituted for its physical one-sided limit. -/
theorem ground_pohozaevDifference_tendsto_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    Tendsto (pohozaevDifference params u1 u2 theta1 theta2)
      (𝓝[<] potential params u1 0) (𝓝 (-actualInverseY params u2 theta2 (potential params u1 0))) := by
  have hsource := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have h2 : Tendsto (actualInverseY params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (actualInverseY params u2 theta2 (potential params u1 0))) :=
    (ground_inverseY_hasDerivAt hu2 hN ha w2 theta2 hsource hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  change Tendsto (fun t : ℝ => actualInverseY params u1 theta1 t - actualInverseY params u2 theta2 t)
    (𝓝[<] potential params u1 0) (𝓝 (-actualInverseY params u2 theta2 (potential params u1 0)))
  simpa only [zero_sub] using (ground_inverseY_tendsto_center hu1 hN ha w1 theta1).sub h2

/-- Actual Delta is strictly negative near the smaller center. -/
theorem ground_pohozaevDifference_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
  have hpos := ground_inverseY_pos hu2 hN ha w2 theta2
    (ground_center_above_sourceLevel hu1 hN ha w1 theta1) hA
  exact (ground_pohozaevDifference_tendsto_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA).eventually
    (eventually_lt_nhds (neg_lt_zero.mpr hpos))

/-- The actual radius difference is negative near the smaller center. -/
theorem ground_radiusDifference_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, radiusDifference params u1 u2 theta1 theta2 t < 0 := by
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have h2 : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (radiusDifference params u1 u2 theta1 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (-inverseRadius params u2 theta2 (potential params u1 0))) := by
    change Tendsto (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t)
      (𝓝[<] potential params u1 0) (𝓝 (-inverseRadius params u2 theta2 (potential params u1 0)))
    simpa only [zero_sub] using (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).sub h2
  exact h.eventually (eventually_lt_nhds (neg_lt_zero.mpr
    (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA)))

/-- Actual w1 tends to zero while w2 has a strictly positive interior limit;
the proved derivative/speed ordering then gives d'<0 near the smaller center. -/
theorem ground_radiusDifference_deriv_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hsource := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 hA
  have h2 : Tendsto (inverseSpeed params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseSpeed params u2 theta2 (potential params u1 0))) :=
    (ground_inverseSpeed_hasDerivAt hu2 hN ha w2 theta2 hsource hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => inverseSpeed params u1 theta1 t - inverseSpeed params u2 theta2 t)
      (𝓝[<] potential params u1 0) (𝓝 (-inverseSpeed params u2 theta2 (potential params u1 0))) := by
    simpa only [zero_sub] using (ground_inverseSpeed_tendsto_center hu1 hN ha w1 theta1).sub h2
  have hlt := h.eventually (eventually_lt_nhds (neg_lt_zero.mpr hw2))
  filter_upwards [hlt, self_mem_nhdsWithin,
    (eventually_gt_nhds hsource).filter_mono nhdsWithin_le_nhds] with t hwt htA hst
  exact (ground_radiusDifference_deriv_neg_iff hu1 hu2 hN ha w1 w2 theta1 theta2 hst
    (mem_Iio.mp htA) ((mem_Iio.mp htA).trans hA)).mpr (sub_neg.mp hwt)

end TfcTf000.NewtonComparisonForcing
end S02

section S03
/-!
# Actual singular-center Jacobi normalization

F041 / D0. The derived regular-origin flux gives a small-ball contraction
for zero center value. Physical interior Cauchy uniqueness then gives zero
at all radii. Thus a nonzero original variation has nonzero center and can
be normalized to one inside the exact variation class. No local or global
family of nonlinear solutions is presumed.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelCenter

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelFlux TfcTf000.NewtonKernelIVP

/-- The singular radial origin is handled by its actual integrated flux.
The coefficient is merely continuous; no parameter-dependent IVP is used. -/
theorem jacobi_eqOn_zero_near_center_of_center_zero {N : ℕ} (hN : 3 ≤ N)
    {a z : ℝ → ℝ} (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z) (hcenter : z 0 = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Icc (0 : ℝ) R, z r = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.continuousOn : ContinuousOn a (Icc (0 : ℝ) 1))
  let L : ℝ := |L0| + 1
  have hL : 0 ≤ L := by dsimp only [L]; linarith [abs_nonneg L0]
  have hLp : 0 < L + 1 := by linarith
  let R : ℝ := min 1 (1 / (L + 1))
  have hR : 0 < R := lt_min zero_lt_one (one_div_pos.mpr hLp)
  have hR1 : R ≤ 1 := min_le_left _ _
  have hLR : L * R ≤ 1 := by
    have h := (le_div_iff₀ hLp).mp (min_le_right 1 (1 / (L + 1)))
    change R * (L + 1) ≤ 1 at h
    nlinarith
  have hsq : R ^ 2 ≤ R := by nlinarith
  have hsmall : L * R ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq hL).trans hLR
  have hcon : L * R ^ 2 / (2 * (N : ℝ)) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mpr
    have hn3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hcoef : ∀ r ∈ Icc (0 : ℝ) R, ‖a r‖ ≤ L := by
    intro r hr
    exact (hL0 r ⟨hr.1, hr.2.trans hR1⟩).trans
      (by dsimp only [L]; linarith [le_abs_self L0])
  have hpow (r : ℝ) : (∫ s in (0 : ℝ)..r, s ^ (N - 1)) = r ^ N / (N : ℝ) := by
    simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  obtain ⟨rMax, hrMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR.le) hz.continuous.continuousOn.norm
  let M : ℝ := ‖z rMax‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ r ∈ Icc (0 : ℝ) R, ‖z r‖ ≤ M := fun _ hr => hMax hr
  have hncast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hdbound : ∀ r ∈ Ioc (0 : ℝ) R, ‖deriv z r‖ ≤ L * M * r / (N : ℝ) := by
    intro r hr
    have hw : 0 < r ^ (N - 1) := pow_pos hr.1 _
    have hflux : deriv z r =
        -(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (a s * z s)) / r ^ (N - 1) := by
      rw [jacobi_deriv_eq_radialSlope hN hz hODE ha.continuousOn hr.1,
        radialSlope_eq_quotient hr.1, radialMass, ← hncast]
      simp_rw [Real.rpow_natCast]
    have hJ : ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (a s * z s))‖ ≤
        L * M * (r ^ N / (N : ℝ)) := by
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (0 : ℝ) r →
          ‖s ^ (N - 1) * (a s * z s)‖ ≤ L * M * s ^ (N - 1) := by
        apply Eventually.of_forall
        intro s hs
        have hsR : s ∈ Icc (0 : ℝ) R := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hsrc : ‖a s * z s‖ ≤ L * M := by
          rw [norm_mul]
          exact mul_le_mul (hcoef s hsR) (hbound s hsR) (norm_nonneg _) hL
        calc
          _ = s ^ (N - 1) * ‖a s * z s‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le _)]
          _ ≤ s ^ (N - 1) * (L * M) := mul_le_mul_of_nonneg_left hsrc (pow_nonneg hs.1.le _)
          _ = _ := by ring
      have hib : IntervalIntegrable (fun s : ℝ => L * M * s ^ (N - 1)) volume 0 r := by
        apply Continuous.intervalIntegrable
        fun_prop
      have h := intervalIntegral.norm_integral_le_of_norm_le hr.1.le hb hib
      rwa [intervalIntegral.integral_const_mul, hpow r] at h
    have hp : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun n : ℕ => r ^ n) hsucc).symm.trans (pow_succ r (N - 1))
    calc
      _ = ‖(∫ s in (0 : ℝ)..r, s ^ (N - 1) * (a s * z s))‖ / r ^ (N - 1) := by
        simp only [hflux, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hw]
      _ ≤ (L * M * (r ^ N / (N : ℝ))) / r ^ (N - 1) :=
        div_le_div_of_nonneg_right hJ hw.le
      _ = _ := by rw [hp]; field_simp [hw.ne', hn.ne'] <;> ring
  have hvbound : ∀ r ∈ Icc (0 : ℝ) R, ‖z r‖ ≤ L * M * r ^ 2 / (2 * (N : ℝ)) := by
    intro r hr
    by_cases hrz : r = 0
    · subst r
      simp only [hcenter, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        zero_div, le_refl]
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrz)
      have hFTC : (∫ s in (0 : ℝ)..r, deriv z s) = z r := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
          hz.continuous.continuousOn
          (fun s hs => (hz.differentiable (by norm_num) s).hasDerivAt)
          ((hz.continuous_deriv (by norm_num)).intervalIntegrable 0 r)
        simpa only [hcenter, sub_zero] using h
      have hb : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (0 : ℝ) r →
          ‖deriv z s‖ ≤ (L * M / (N : ℝ)) * s :=
        Eventually.of_forall (fun s hs => by
          have h := hdbound s ⟨hs.1, hs.2.trans hr.2⟩
          convert h using 1 <;> ring)
      have hib : IntervalIntegrable (fun s : ℝ => (L * M / (N : ℝ)) * s) volume 0 r :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 r
      calc
        _ = ‖(∫ s in (0 : ℝ)..r, deriv z s)‖ := congrArg norm hFTC.symm
        _ ≤ ∫ s in (0 : ℝ)..r, (L * M / (N : ℝ)) * s :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hb hib
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          field_simp [hn.ne'] <;> ring
  have hsquare : rMax ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hrMax.1 hR.le).mpr hrMax.2
  have hMc : M ≤ (L * R ^ 2 / (2 * (N : ℝ))) * M := by
    calc
      _ ≤ L * M * rMax ^ 2 / (2 * (N : ℝ)) := hvbound rMax hrMax
      _ ≤ L * M * R ^ 2 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (mul_nonneg hL hM))
          (by positivity)
      _ = _ := by ring
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [hMz] using hbound r hr) (norm_nonneg _)

/-- Zero center value is impossible for a nonzero regular Jacobi variation. -/
theorem jacobi_eq_zero_of_center_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z) (hcenter : z 0 = 0) : ∀ r ≥ 0, z r = 0 := by
  obtain ⟨R, hR, hzero⟩ := jacobi_eqOn_zero_near_center_of_center_zero hN ha hz hODE hcenter
  have hevent : z =ᶠ[𝓝 (R / 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (half_pos hR) (by linarith : R / 2 < R)] with r hr
    exact hzero r ⟨hr.1.le, hr.2.le⟩
  have hd : deriv z (R / 2) = 0 := by simpa only [deriv_const] using hevent.deriv_eq
  exact jacobi_eq_zero_of_cauchy_zero hN ha hz hODE (half_pos hR)
    (hzero (R / 2) ⟨(half_pos hR).le, by linarith⟩) hd

/-- D0's genuine center nonvanishing, from actual original Jacobi inputs. -/
theorem ground_jacobi_center_ne_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hnonzero : ∃ r ≥ 0, z r ≠ 0) : z 0 ≠ 0 := by
  intro hcenter
  obtain ⟨r, hr, hzr⟩ := hnonzero
  exact hzr (jacobi_eq_zero_of_center_zero hN (radialJacobiCoefficient_continuous hu hp2 theta)
    hz.regular hODE hcenter r hr)

/-- Normalization preserves the actual variation weights and operator equation. -/
theorem ground_jacobi_exists_normalized {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hnonzero : ∃ r ≥ 0, z r ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ WeightedC2Variation ((params.N : ℝ) - 2) (fun r => c * z r) ∧
      JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (fun r => c * z r) ∧
      c * z 0 = 1 := by
  have hc := ground_jacobi_center_ne_zero hu hN hp2 theta hz hODE hnonzero
  refine ⟨(z 0)⁻¹, inv_ne_zero hc, hz.const_mul _, hODE.const_mul _, ?_⟩
  exact inv_mul_cancel₀ hc

end TfcTf000.NewtonKernelCenter
end S03

section S04
/-!
# Signed Newton representation of the weaker integral Jacobi class

F041 / original final corollary. The input has only continuity, the original
zeroth-order weight and the literal Gamma-kernel integral equation. Its
positive-radius derivatives are derived from the all-radius shell formula.
No C2 regularity or derivative weights are assumed.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelIntegralRepresentation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonConvolution
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelDensity
open TfcTf000.SmallSetInteraction

/-- A measurable continuous even extension of the actual signed radial
density. Values on negative radii are auxiliary and change no spatial row. -/
def signedEvenDensity (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (Z : ℝ → ℝ) (r : ℝ) : ℝ :=
  signedRadialDensity params u theta Z |r|

theorem signedEvenDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {sigma : ℝ} {Z : ℝ → ℝ} (hZ : WeightedContinuousVariation sigma Z) :
    Continuous (signedEvenDensity params u theta Z) :=
  (signedRadialDensity_continuousOn hu hp2 theta hZ).comp_continuous continuous_abs
    (fun r => mem_Ici.mpr (abs_nonneg r))

theorem signedEvenDensity_moments_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * signedEvenDensity params u theta Z s) (Ioi 0) ∧
      IntegrableOn (fun s : ℝ => s * signedEvenDensity params u theta Z s) (Ioi 0) := by
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hm := signedRadialDensity_moment_integrable hu hN ha w hp2 theta hZ hsigma
    (by linarith : 0 ≤ (params.N : ℝ) - 1)
    (by linarith : ((params.N : ℝ) - 1) + 1 <
      sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
  have ht := signedRadialDensity_moment_integrable hu hN ha w hp2 theta hZ hsigma
    (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith : (1 : ℝ) + 1 < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
  constructor
  · apply hm.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [signedEvenDensity, abs_of_pos (mem_Ioi.mp hs)]
  · apply ht.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [Real.rpow_one, signedEvenDensity, abs_of_pos (mem_Ioi.mp hs)]

/-- The original weak integral equation has the literal radial Newton
formula at every positive radius, with its actual Gamma coefficient. -/
theorem ground_integral_variation_eq_radialPotential {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x)
    {r : ℝ} (hr : 0 < r) :
    Z r = radialPotential params.N (signedEvenDensity params u theta Z) r := by
  have heq : signedSpatialDensity params u Z =
      fun y : Space params.N => signedEvenDensity params u theta Z ‖y‖ := by
    rw [signedSpatialDensity_eq_radial hu hN ha w theta Z]
    funext y
    simp only [signedEvenDensity, abs_of_nonneg (norm_nonneg y)]
  have hspace : Integrable (fun y : Space params.N => signedEvenDensity params u theta Z ‖y‖)
      (lebesgue params.N) := by
    rw [← heq]
    exact signedSpatialDensity_integrable hu hN ha w hp2 theta hZ hsigma hgamma
  have hlocal := signedSpatialDensity_locally_bounded hu hN ha w hp2 theta hZ (r • theta.1)
  rw [heq] at hlocal
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
    simpa only [norm_positive_smul_sphere theta hr] using hr)
  have hrow := densityPotential_eq_radialPotential hN hspace hx hlocal
  rw [← heq, norm_positive_smul_sphere theta hr] at hrow
  have hZr := hIntegral (r • theta.1)
  rw [norm_positive_smul_sphere theta hr] at hZr
  exact hZr.trans hrow

/-- Genuine first derivative of the weak integral input at positive radii.
It is the signed integrated flux, not an extra regularity premise. -/
theorem ground_integral_variation_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (evenProfile Z) (radialSlope params.N (signedEvenDensity params u theta Z) r) r := by
  have hc := signedEvenDensity_continuous hu hp2 theta hZ
  obtain ⟨hm, ht⟩ := signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma
  apply (radialPotential_hasDerivAt hN hc.measurable hm ht hr hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  rw [evenProfile_of_nonneg Z hs0.le]
  exact ground_integral_variation_eq_radialPotential hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hs0

/-- Genuine second derivative at positive radii, still with no C2 or
derivative-weight input. Its coefficient is the original Jacobi density. -/
theorem ground_integral_variation_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (evenProfile Z))
      (-((params.N : ℝ) - 1) / r * radialSlope params.N (signedEvenDensity params u theta Z) r -
        signedEvenDensity params u theta Z r) r := by
  have hc := signedEvenDensity_continuous hu hp2 theta hZ
  have hm := (signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma).1
  apply (radialSlope_hasDerivAt hc.measurable hm hr hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hs).deriv

end TfcTf000.NewtonKernelIntegralRepresentation
end S04

section S05
/-!
# The literal fixed-level Jacobi Pohozaev variation

F041 / D2.2-D2.3. The actual variation is differentiated using the paid
inverse Jacobi equation and the actual primitive H'=F, H=FK. The source
nonlinearity and its primitive are fixed functions of the potential level.
No differentiable family, sign premise, or Pohozaev variation equation is
assumed by the original-ground consumers.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPohozaev
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelInverse

/-- The source's literal fixed-level variation formula D2.2. -/
def levelJacobiPohozaev (R W H h S : ℝ → ℝ) (t : ℝ) : ℝ :=
  h t * (W t / 2 + H t / W t) + R t * ((W t) ^ 2 / 2 - H t) * S t

/-- Exact D2.3, including the negative sign and the factor two. Its input
is the differentiated physical Jacobi state, not the desired T identity. -/
theorem levelJacobiPohozaev_hasDerivAt {n t : ℝ} {R W F H K h S : ℝ → ℝ}
    (hR0 : R t ≠ 0) (hW0 : W t ≠ 0)
    (hR : HasDerivAt R (-1 / W t) t)
    (hW : HasDerivAt W ((n - 1) / R t - F t / W t) t)
    (hH : HasDerivAt H (F t) t)
    (hh : HasDerivAt h (S t) t)
    (hS : HasDerivAt S
      ((-2 * (n - 1) / (R t * W t) + 3 * F t / (W t) ^ 2) * S t -
        (n - 1) * h t / ((R t) ^ 2 * (W t) ^ 2)) t)
    (hHK : H t = F t * K t) :
    HasDerivAt (levelJacobiPohozaev R W H h S)
      (F t / (W t) ^ 2 * levelJacobiPohozaev R W H h S t -
        2 * F t * levelY n R W H K t / W t * S t) t := by
  have hfirst := (hW.div_const 2).add (hH.div hW hW0)
  have hsecond := ((hW.pow 2).div_const 2).sub hH
  have hd := (hh.mul hfirst).add ((hR.mul hsecond).mul hS)
  change HasDerivAt (levelJacobiPohozaev R W H h S) _ t at hd
  apply hd.congr_deriv
  dsimp only [levelJacobiPohozaev, levelY, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [hHK]
  field_simp [hR0, hW0] <;> ring

/-- The actual original ground's fixed-level Jacobi Pohozaev variation. -/
def inverseVariationPohozaev (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (z : ℝ → ℝ) : ℝ → ℝ :=
  levelJacobiPohozaev (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (inverseVariation params u theta z)
    (inverseVariationSlope params u theta z)

/-- Actual D2.3. The exact original Jacobi and ground admission pay every
radius, speed and variation derivative appearing in this identity. -/
theorem ground_inverseVariationPohozaev_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationPohozaev params u theta z)
      (sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
          inverseVariationPohozaev params u theta z t -
        2 * sourceReaction params t * actualInverseY params u theta t /
          inverseSpeed params u theta t * deriv (inverseVariation params u theta z) t) t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hR := ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA
  have hW := ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl htA
  have hh := ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  have hS := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  have hHK : sourcePrimitive params t = sourceReaction params t * sourceRatio params t := by
    simp only [sourceRatio]
    field_simp [(sourceReaction_pos hu.isAdmissible hsl).ne'] <;> ring
  have hd := levelJacobiPohozaev_hasDerivAt
    (ground_inverseRadius_pos hu w theta ht htA).ne'
    (ground_inverseSpeed_pos hu hN ha w theta ht htA).ne'
    hR hW (sourcePrimitive_hasDerivAt hu.isAdmissible hsl) hh hS hHK
  simpa only [inverseVariationPohozaev, actualInverseY, hh.deriv] using hd

/-- At a genuine critical point, the actual T value is the actual h value
multiplied by the strictly positive source factor. -/
theorem ground_inverseVariationPohozaev_at_critical {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0)
    (hc : deriv (inverseVariation params u theta z) t = 0) :
    inverseVariationPohozaev params u theta z t = inverseVariation params u theta z t *
        (inverseSpeed params u theta t / 2 + sourcePrimitive params t / inverseSpeed params u theta t) ∧
      0 < inverseSpeed params u theta t / 2 + sourcePrimitive params t / inverseSpeed params u theta t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
  have hs : inverseVariationSlope params u theta z t = 0 :=
    (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv.symm.trans hc
  constructor
  · simp only [inverseVariationPohozaev, levelJacobiPohozaev, hs, mul_zero, add_zero]
  · exact add_pos (div_pos hw (by norm_num))
      (div_pos (sourcePrimitive_pos hu.isAdmissible hsl) hw)

end TfcTf000.NewtonKernelPohozaev
end S05
