import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf004.LargeQProfile
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf010.NearNewtonAnchor
import Conjectures.Tfc.Tf010.Pgt2NearNewtonParameters

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual p>2 ground profiles on the closed interior unit ball

F047 / TF010, composite Section 2 and matched-map Sections 1 and 5.
The radius and positive jump are original-ground conclusions. The profile's
boundary value one is the INNER representative; the physical representative
is zero on and outside the support. No continuity of the physical jump or
smoothness of an inverse below its established source ray is asserted.
These centered auxiliaries keep the original full-real own-P IsGroundState.

The accepted generic LargeQProfile provider has no q-large premise. Its
closed-profile contracts are reused by definitional equality. The historical
unrun first candidate and the actual bounded provider-census miss remain
frozen in prebody-reuse-map-v2.json; no large-q uniqueness is imported.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.NearNewtonParameters TfcTf000.BoundaryScalar
open TfcTf000.RadialBoundary TfcTf000.OriginalPositiveInverse

def interiorProfile {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (x : Space params.N) : ℝ :=
  branchInverse params.p params.q (jumpValue params.p params.q)
    (potential params u (w.supportRadius • x)) / jumpValue params.p params.q

def physicalFromProfile (N : ℕ) (L R : ℝ) (f : Profile N) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (fun x => L * f (R⁻¹ • x))

theorem ground_potential_at_support {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ = w.supportRadius) :
    potential params u x = jumpLevel params.p params.q := by
  have hvalue := w.potential_eq_on_support_sphere hu.isAdmissible hu.isSolution hp x hx
  have htrace := (w.jump_law_of_groundState hu hp).2.1
  rw [htrace] at hvalue
  exact hvalue

theorem ground_potential_ge_level_closed {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ ≤ w.supportRadius) :
    jumpLevel params.p params.q ≤ potential params u x := by
  rcases hx.lt_or_eq with hlt | heq
  · exact ground_potential_ge_jump_level w hu hp hlt
  · exact (ground_potential_at_support w hu hp heq).ge

private theorem ground_branch_properties {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ ≤ w.supportRadius) :
    jumpValue params.p params.q ≤
      branchInverse params.p params.q (jumpValue params.p params.q) (potential params u x) ∧
    boundaryNonlinearity params.p params.q
      (branchInverse params.p params.q (jumpValue params.p params.q) (potential params u x)) =
        potential params u x := by
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
      (Ici (jumpValue params.p params.q)) := by
    intro s hs
    exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
  exact branchInverse_mem_and_right
    (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p)
    hc hu.isAdmissible.q_gt_p (ground_potential_ge_level_closed w hu hp hx)

theorem interiorProfile_continuousOn {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p) :
    ContinuousOn (interiorProfile (params := params) w)
      (Metric.closedBall (0 : Space params.N) 1) := by
  change ContinuousOn (TfcTf000.LargeQ.innerProfile (params := params) w)
    (TfcTf000.LargeQ.closedUnitBall params.N)
  exact TfcTf000.LargeQ.innerProfile_continuousOn w hu hp

theorem interiorProfile_ge_one {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ ≤ 1) :
    1 ≤ interiorProfile (params := params) w x := by
  have hxB : x ∈ TfcTf000.LargeQ.closedUnitBall params.N := by
    simpa only [TfcTf000.LargeQ.closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
  simpa only [interiorProfile, TfcTf000.LargeQ.innerProfile] using
    (TfcTf000.LargeQ.innerProfile_floor_and_equation w hu hp hxB).1

theorem interiorProfile_boundary {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ = 1) :
    interiorProfile (params := params) w x = 1 := by
  simpa only [interiorProfile, TfcTf000.LargeQ.innerProfile] using
    (TfcTf000.LargeQ.innerProfile_eq_one_on_sphere w hu hp hx)

theorem interiorProfile_radial {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    interiorProfile (params := params) w x = interiorProfile (params := params) w y := by
  have hscaled : ‖w.supportRadius • x‖ = ‖w.supportRadius • y‖ := by
    simp only [norm_smul, hxy]
  rw [interiorProfile, interiorProfile,
    TfcTf000.NearNewtonAnchor.solution_potential_radial hu.isSolution hu.isAdmissible w hscaled]

theorem interiorProfile_equation {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ ≤ 1) :
    boundaryNonlinearity params.p params.q
      (jumpValue params.p params.q * interiorProfile (params := params) w x) =
        potential params u (w.supportRadius • x) := by
  have hxB : x ∈ TfcTf000.LargeQ.closedUnitBall params.N := by
    simpa only [TfcTf000.LargeQ.closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
  simpa only [interiorProfile, TfcTf000.LargeQ.innerProfile] using
    (TfcTf000.LargeQ.innerProfile_floor_and_equation w hu hp hxB).2

theorem ground_profile_reconstruct {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p) :
    u =ᵐ[lebesgue params.N]
      physicalFromProfile params.N (jumpValue params.p params.q) w.supportRadius
        (interiorProfile (params := params) w) := by
  classical
  have hR : 0 < w.supportRadius :=
    (w.original_boundary_data hu.isAdmissible hu.isSolution hp).1
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have heq : physicalFromProfile params.N (jumpValue params.p params.q) w.supportRadius
        (interiorProfile (params := params) w) = jumpGroundRepresentative (params := params) w := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
    · rw [physicalFromProfile, Set.indicator_of_mem hx,
        jumpGroundRepresentative, Set.indicator_of_mem hx]
      unfold interiorProfile
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      exact mul_div_cancel₀ _ hL.ne'
    · simp only [physicalFromProfile, jumpGroundRepresentative, Set.indicator_of_notMem hx]
  rw [heq]
  exact (ground_canonical_p_gt_two w hu hp).1

end TfcTf000.Pgt2NearNewton
