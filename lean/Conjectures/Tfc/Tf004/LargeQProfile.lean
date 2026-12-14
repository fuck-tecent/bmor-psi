import Conjectures.Tfc.Tf004.LargeQKernel
import Conjectures.Tfc.Tf004.OriginalRepresentatives

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# K0: actual original continuous inner profiles and their kernel equation

The profile is the proved inverse branch evaluated at the original potential
on the true support-radius scale. Its value on the sphere is the common jump
divided by itself. It is continuous only as an INNER closed-ball profile;
the supported physical representative still has the original jump.

Every public ground consumer retains the original full real own-P class and
the weak radial witness. No support, center value, equation or trace is assumed.
The literal Gamma coefficient is retained in profileKernel throughout.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.LargeQ
open BoundaryScalar Endpoint RadialBoundary OriginalPositiveInverse

def innerProfile {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N := fun x =>
  branchInverse params.p params.q (jumpValue params.p params.q)
    (potential params u (w.supportRadius • x)) / jumpValue params.p params.q

def supportedInnerProfile {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  (unitBall params.N).indicator (innerProfile (params := params) w)

theorem ground_scaled_potential_ge_jump {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ∈ closedUnitBall params.N) :
    boundaryNonlinearity params.p params.q (jumpValue params.p params.q) ≤
      potential params u (w.supportRadius • x) := by
  have hp := hu.isAdmissible
  have hR : 0 < w.supportRadius := w.supportRadius_pos hp hu.isSolution hp2
  have hxn : ‖x‖ ≤ 1 := by
    simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
  have hnorm : ‖w.supportRadius • x‖ = w.supportRadius * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  rcases lt_or_eq_of_le hxn with hlt | heq
  · apply ground_potential_ge_jump_level (params := params) w hu hp2
    rw [hnorm]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hR
  · have hs : ‖w.supportRadius • x‖ = w.supportRadius := by
      rw [hnorm, heq, mul_one]
    have hj := (w.jump_law_of_groundState hu hp2).2.1
    rw [w.potential_eq_on_support_sphere hp hu.isSolution hp2 _ hs, hj]

theorem innerProfile_floor_and_equation {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ∈ closedUnitBall params.N) :
    1 ≤ innerProfile (params := params) w x ∧
      boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w x) =
          potential params u (w.supportRadius • x) := by
  have hp := hu.isAdmissible
  have hL := jumpValue_pos hp2 hp.q_gt_p
  have hm := boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
      (Ici (jumpValue params.p params.q)) := by
    intro s hs
    exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
  obtain ⟨hmem, hright⟩ := branchInverse_mem_and_right hm hc hp.q_gt_p
    (ground_scaled_potential_ge_jump w hu hp2 hx)
  have hmul : jumpValue params.p params.q * innerProfile (params := params) w x =
      branchInverse params.p params.q (jumpValue params.p params.q)
        (potential params u (w.supportRadius • x)) := by
    unfold innerProfile
    field_simp [hL.ne']
  constructor
  · apply (le_div_iff₀ hL).mpr
    simpa only [one_mul] using hmem
  · rw [hmul]
    exact hright

theorem innerProfile_continuousOn {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    ContinuousOn (innerProfile (params := params) w) (closedUnitBall params.N) := by
  have hp := hu.isAdmissible
  have hV : Continuous (fun x : Space params.N => potential params u (w.supportRadius • x)) :=
    (hu.isSolution.potential_continuous hp).comp (continuous_const_smul w.supportRadius)
  have hm : MapsTo (fun x : Space params.N => potential params u (w.supportRadius • x))
      (closedUnitBall params.N)
      (Ici (boundaryNonlinearity params.p params.q (jumpValue params.p params.q))) :=
    fun _ hx => ground_scaled_potential_ge_jump w hu hp2 hx
  exact ((jump_branch_continuousOn hp2 hp.q_gt_p).comp hV.continuousOn hm).div_const _

theorem innerProfile_eq_one_on_sphere {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ = 1) :
    innerProfile (params := params) w x = 1 := by
  have hp := hu.isAdmissible
  have hL := jumpValue_pos hp2 hp.q_gt_p
  have hR := w.supportRadius_pos hp hu.isSolution hp2
  have hs : ‖w.supportRadius • x‖ = w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hx, mul_one]
  have hj := (w.jump_law_of_groundState hu hp2).2.1
  unfold innerProfile
  rw [w.potential_eq_on_support_sphere hp hu.isSolution hp2 _ hs, hj,
    (jump_branch_at_boundary hp2 hp.q_gt_p).1]
  exact div_self hL.ne'

/-- The continuous inner profile has the exact original normalized a.e. class.
Its positive boundary values do not change the zero exterior representative. -/
theorem innerProfile_ae_original {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    radialNormalizedProfile params w =ᵐ[lebesgue params.N]
      supportedInnerProfile (params := params) w := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp2
  have hc := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space params.N)) hR.ne').ae
      (ground_canonical_p_gt_two (params := params) w hu hp2).1
  have hs := radialNormalizedProfile_ballProfile (params := params) w hu hp2
  filter_upwards [hc, hs] with x hcx hsx
  by_cases hx : x ∈ unitBall params.N
  · have hxn : ‖x‖ < 1 := by
      simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hx
    have hphys : w.supportRadius • x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hxn hR
    change u (w.supportRadius • x) / jumpValue params.p params.q =
      (unitBall params.N).indicator (innerProfile (params := params) w) x
    rw [hcx, jumpGroundRepresentative, indicator_of_mem hphys, indicator_of_mem hx]
    rfl
  · rw [supportedInnerProfile, indicator_of_notMem hx]
    exact hsx.2 hx

/-- Actual original potential normalization, with no omitted Gamma factor. -/
theorem innerProfile_potential_scale {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    (x : Space params.N) :
    potential params u (w.supportRadius • x) =
      (jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.alpha *
        profileKernel params.N params.alpha params.p (innerProfile (params := params) w) x := by
  have hp := hu.isAdmissible
  have hR := w.supportRadius_pos hp hu.isSolution hp2
  have hL := jumpValue_pos hp2 hp.q_gt_p
  have hscale := potential_normalizedProfile_smul params u hR hL x
  have hpot : potential params (normalizedProfile w.supportRadius
      (jumpValue params.p params.q) u) x =
      potential params (supportedInnerProfile (params := params) w) x :=
    TfcTf000.potential_congr_ae (innerProfile_ae_original w hu hp2) x
  have hk := profileKernel_eq_potential (by linarith : 0 < params.p)
    (innerProfile (params := params) w) x
  dsimp only [supportedInnerProfile] at hpot
  rw [hpot, ← hk] at hscale
  exact hscale

theorem innerProfile_boundary_scale {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) :
    boundaryNonlinearity params.p params.q (jumpValue params.p params.q) =
      (jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.alpha *
        profileKernel params.N params.alpha params.p (innerProfile (params := params) w) e := by
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  have h := (innerProfile_floor_and_equation w hu hp2 heB).2
  rw [innerProfile_eq_one_on_sphere w hu hp2 he, mul_one] at h
  exact h.trans (innerProfile_potential_scale w hu hp2 e)

/-- K0.3 holds at EVERY closed-ball point for the constructed original profile. -/
theorem innerProfile_normalized_equation {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {e x : Space params.N} (he : ‖e‖ = 1) (hx : x ∈ closedUnitBall params.N) :
    boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w x) /
      boundaryNonlinearity params.p params.q (jumpValue params.p params.q) =
      profileKernel params.N params.alpha params.p (innerProfile (params := params) w) x /
        profileKernel params.N params.alpha params.p (innerProfile (params := params) w) e := by
  have hp := hu.isAdmissible
  have hR := w.supportRadius_pos hp hu.isSolution hp2
  have hL := jumpValue_pos hp2 hp.q_gt_p
  have hc : (jumpValue params.p params.q) ^ params.p * w.supportRadius ^ params.alpha ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hR _)).ne'
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  have hk : profileKernel params.N params.alpha params.p (innerProfile (params := params) w) e ≠ 0 :=
    (profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N (by linarith : 0 ≤ params.p)
      (innerProfile_continuousOn w hu hp2)
      (fun y hy => (innerProfile_floor_and_equation w hu hp2 hy).1) heB).ne'
  rw [(innerProfile_floor_and_equation w hu hp2 hx).2,
    innerProfile_potential_scale w hu hp2 x, innerProfile_boundary_scale w hu hp2 he]
  field_simp [hc, hk]

end TfcTf000.LargeQ
