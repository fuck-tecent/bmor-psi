import Conjectures.Tfc.Tf010.NewtonSubcriticalTailInputs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual low-p Newton Jacobi coefficient

F041 / D0-D1 and D4 of the original reviewed radial kernel proof. The
coefficient is the derivative of the already defined literal positive-branch
sourceReaction at the actual Gamma potential. Its exact endpoint coefficient
is proved by the actual inverse amplitude; no linearized tail is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelCoefficient

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail

def radialJacobiCoefficient (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  deriv (sourceReaction params) (rayPotential params u theta r)

/-- Exact derivative endpoint factorization, including the branch denominator. -/
theorem sourceReaction_deriv_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    deriv (sourceReaction params) t / t ^ (sourceDensityExponent params - 1) =
      params.p / (((2 - params.p) + (params.q - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2)) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1)) := by
  have hsl : sourceLevel params < t := by
    simpa only [sourceLevel, if_pos hp2] using ht
  have hs := sourceAmplitude_branch_properties hp hsl
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hs.1.le _)
  have hfac : 0 < (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg ha0
      (mul_nonneg (sub_pos.mpr hp.q_gt_p).le (Real.rpow_nonneg hs.1.le _))
  have hpow : (sourceAmplitude params t) ^ (1 - params.p) *
      (sourceAmplitude params t) ^ (2 * params.p - 2) =
      (sourceAmplitude params t) ^ (params.p - 1) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hd : deriv (sourceReaction params) t =
      params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) *
          (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [(sourceReaction_hasDerivAt hp hsl).deriv,
      (hasDerivAt_boundaryNonlinearity hs.1).deriv,
      show -(params.p - 2) = 2 - params.p by ring]
    apply (div_eq_div_iff
      (mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne' hfac.ne') hfac.ne').mpr
    rw [← hpow]
    ring
  have hvalue : t = (sourceAmplitude params t) ^ (2 - params.p) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
    have he : (sourceAmplitude params t) ^ (2 - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2) =
        (sourceAmplitude params t) ^ (params.q - params.p) := by
      rw [← Real.rpow_add hs.1]
      congr 1
      ring
    calc
      t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
      _ = _ := by rw [boundaryNonlinearity, ← he]; ring
  have he : (2 - params.p) * (sourceDensityExponent params - 1) =
      2 * params.p - 2 := by
    unfold sourceDensityExponent
    field_simp [ha0.ne'] <;> ring
  have hden : t ^ (sourceDensityExponent params - 1) =
      (sourceAmplitude params t) ^ (2 * params.p - 2) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1) := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^
            (sourceDensityExponent params - 1) := congrArg
              (fun z : ℝ => z ^ (sourceDensityExponent params - 1)) hvalue
      _ = _ := by
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
          ← Real.rpow_mul hs.1.le, he]
  rw [hd, hden]
  calc
    _ = (params.p / (((2 - params.p) + (params.q - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2)) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1))) *
        ((sourceAmplitude params t) ^ (2 * params.p - 2) /
          (sourceAmplitude params t) ^ (2 * params.p - 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [div_self (Real.rpow_pos_of_pos hs.1 (2 * params.p - 2)).ne', mul_one]

/-- The source-derived coefficient F'(t)~k*t^(k-1), with literal k=p/(2-p). -/
theorem sourceReaction_deriv_scaled_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => deriv (sourceReaction params) t /
      t ^ (sourceDensityExponent params - 1)) (𝓝[>] 0)
      (𝓝 (sourceDensityExponent params)) := by
  have hx : Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 0) :=
    (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)
  have hfac : Tendsto (fun t : ℝ => (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 (2 - params.p)) := by
    simpa only [mul_zero, add_zero] using
      (hx.const_mul (params.q - params.p)).const_add (2 - params.p)
  have hbase : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have hden := hfac.mul
    (hbase.rpow_const (p := sourceDensityExponent params - 1) (Or.inl one_ne_zero))
  simp only [Real.one_rpow, mul_one] at hden
  have h := (tendsto_const_nhds (x := params.p)).div hden (sub_pos.mpr hp2).ne'
  change Tendsto (fun t : ℝ => params.p /
    (((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ (sourceDensityExponent params - 1)))
    (𝓝[>] 0) (𝓝 (sourceDensityExponent params)) at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_deriv_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- The actual coefficient is continuous at the center and every finite radius. -/
theorem radialJacobiCoefficient_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Continuous (radialJacobiCoefficient params u theta) := by
  have hray : Continuous (rayPotential params u theta) :=
    (hu.isSolution.potential_continuous hu.isAdmissible).comp
      (show Continuous (fun r : ℝ => r • theta.1) by fun_prop)
  apply continuous_iff_continuousAt.mpr
  intro r
  have ht : sourceLevel params < rayPotential params u theta r := by
    simpa only [sourceLevel, if_pos hp2, rayPotential] using
      hu.isSolution.potential_pos hu.isAdmissible (r • theta.1)
  have hc : ContinuousAt (deriv (sourceReaction params)) (rayPotential params u theta r) :=
    ((sourceReaction_contDiffAt hu.isAdmissible ht).derivWithin
      (m := 0) (by simp)).continuousAt
  change ContinuousAt (deriv (sourceReaction params) ∘ rayPotential params u theta) r
  exact hc.comp hray.continuousAt

/-- Positivity follows from the fixed inverse branch, not from a Jacobi sign premise. -/
theorem radialJacobiCoefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N) (r : ℝ) :
    0 < radialJacobiCoefficient params u theta r :=
  (sourceReaction_deriv_power_bounds hu.isAdmissible hp2
    (hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))).1

/-- The actual first Newton tail pays the coefficient power rate used in D1 and D4. -/
theorem ground_radialJacobiCoefficient_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
      radialJacobiCoefficient params u theta r) atTop
      (𝓝 (sourceDensityExponent params *
        (tailCoefficient params u) ^ (sourceDensityExponent params - 1))) := by
  have hright : Tendsto (rayPotential params u theta) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨ground_ray_tendsto_zero hu w theta,
      Eventually.of_forall (fun r => hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))⟩
  have hF := (sourceReaction_deriv_scaled_tendsto_zero hu.isAdmissible hp2).comp hright
  have hV := (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).rpow_const
    (p := sourceDensityExponent params - 1)
    (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  have h := hF.mul hV
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
  dsimp only [Function.comp_def, radialJacobiCoefficient]
  change deriv (sourceReaction params) (rayPotential params u theta r) /
      (rayPotential params u theta r) ^ (sourceDensityExponent params - 1) *
      (r ^ ((params.N : ℝ) - 2) * rayPotential params u theta r) ^
        (sourceDensityExponent params - 1) =
    r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
      deriv (sourceReaction params) (rayPotential params u theta r)
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hv.le, ← Real.rpow_mul hr.le]
  field_simp [(Real.rpow_pos_of_pos hv (sourceDensityExponent params - 1)).ne'] <;> ring

/-- A genuine eventual power bound, with constants extracted from the actual limit. -/
theorem ground_radialJacobiCoefficient_tail_bound {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R,
      ‖radialJacobiCoefficient params u theta r‖ ≤
        C * r ^ (-(((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))) := by
  let L : ℝ := sourceDensityExponent params *
    (tailCoefficient params u) ^ (sourceDensityExponent params - 1)
  have hL : 0 < L := mul_pos (zero_lt_one.trans
    (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1)
    (Real.rpow_pos_of_pos (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN) _)
  have he : ∀ᶠ r : ℝ in atTop,
      r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
        radialJacobiCoefficient params u theta r < L + 1 :=
    (ground_radialJacobiCoefficient_scaled_tendsto hu hN ha w hp2 theta).eventually
      (eventually_lt_nhds (lt_add_one L))
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  refine ⟨L + 1, max R 1, by linarith, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  have hb := hR r ((le_max_left R 1).trans hr)
  rw [Real.norm_eq_abs, abs_of_pos (radialJacobiCoefficient_pos hu hp2 theta r),
    Real.rpow_neg hr0.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr
  simpa only [mul_comm] using hb.le

end TfcTf000.NewtonKernelCoefficient
