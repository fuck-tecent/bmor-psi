import Conjectures.Tfc.Tf004.LargeQGrowth
import Conjectures.Tfc.Tf004.LargeQProfile
import Conjectures.Tfc.Tf004.LargeQAveraging

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# K3--K4: arbitrary original centered-ground uniqueness at large q

All compactness is compactness of the actual closed unit ball for a fixed
arbitrary pair. The inverse branch, continuity, jump trace, positive kernels
and normalized equations are derived from the original full-real own-P
grounds. The weak radial witness is the original positive-radius witness.

The q equality threshold is included. Strictness comes from K2, whereas
K3 uses the nonstrict logarithmic derivative floor. K4 proves equality of
the true physical radii and then of the original Lebesgue a.e. classes.
No uniqueness up to dilation, selected branch, supplied uniform estimate,
existence or all-ground symmetry assertion replaces this conclusion.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.LargeQ
open BoundaryScalar Endpoint RadialBoundary

theorem innerProfile_log_equation_difference {params : Parameters}
    {u1 u2 : Profile params.N} (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2) (hp2 : 2 < params.p)
    {e x : Space params.N} (he : ‖e‖ = 1) (hx : x ∈ closedUnitBall params.N) :
    Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w1 x)) -
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w2 x)) =
      kernelLogRatio params.N params.alpha params.p (innerProfile (params := params) w1)
        (innerProfile (params := params) w2) x -
      kernelLogRatio params.N params.alpha params.p (innerProfile (params := params) w1)
        (innerProfile (params := params) w2) e := by
  have hp := hu1.isAdmissible
  have hL := jumpValue_pos hp2 hp.q_gt_p
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  have h1 : ∀ y ∈ closedUnitBall params.N, 1 ≤ innerProfile (params := params) w1 y :=
    fun y hy => (innerProfile_floor_and_equation w1 hu1 hp2 (x := y) hy).1
  have h2 : ∀ y ∈ closedUnitBall params.N, 1 ≤ innerProfile (params := params) w2 y :=
    fun y hy => (innerProfile_floor_and_equation w2 hu2 hp2 (x := y) hy).1
  have h1C := innerProfile_continuousOn w1 hu1 hp2
  have h2C := innerProfile_continuousOn w2 hu2 hp2
  have hK1x := profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N (by linarith : 0 ≤ params.p) h1C h1 hx
  have hK2x := profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N (by linarith : 0 ≤ params.p) h2C h2 hx
  have hK1e := profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N (by linarith : 0 ≤ params.p) h1C h1 heB
  have hK2e := profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N (by linarith : 0 ≤ params.p) h2C h2 heB
  have hF := boundaryNonlinearity_pos (p := params.p) (q := params.q) hL
  have hF1 := boundaryNonlinearity_pos (p := params.p) (q := params.q)
    (mul_pos hL (zero_lt_one.trans_le (h1 x hx)))
  have hF2 := boundaryNonlinearity_pos (p := params.p) (q := params.q)
    (mul_pos hL (zero_lt_one.trans_le (h2 x hx)))
  have heq1 := congrArg Real.log (innerProfile_normalized_equation w1 hu1 hp2 he hx)
  have heq2 := congrArg Real.log (innerProfile_normalized_equation w2 hu2 hp2 he hx)
  rw [Real.log_div hF1.ne' hF.ne', Real.log_div hK1x.ne' hK1e.ne'] at heq1
  rw [Real.log_div hF2.ne' hF.ne', Real.log_div hK2x.ne' hK2e.ne'] at heq2
  dsimp [kernelLogRatio]
  linarith

theorem innerProfile_log_growth_of_nonnegative {params : Parameters}
    {u1 u2 : Profile params.N} (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2) (hp2 : 2 < params.p)
    (hq : threshold params.p ≤ params.q) {x : Space params.N} (hx : x ∈ closedUnitBall params.N)
    (hz : 0 ≤ profileLogRatio (innerProfile (params := params) w1) (innerProfile (params := params) w2) x) :
    params.p * profileLogRatio (innerProfile (params := params) w1) (innerProfile (params := params) w2) x ≤
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w1 x)) -
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w2 x)) := by
  have hL := jumpValue_pos hp2 (q_gt_p hp2 hq)
  have h1 := (innerProfile_floor_and_equation w1 hu1 hp2 hx).1
  have h2 := (innerProfile_floor_and_equation w2 hu2 hp2 hx).1
  have h1p := zero_lt_one.trans_le h1
  have h2p := zero_lt_one.trans_le h2
  have horder : innerProfile (params := params) w2 x ≤ innerProfile (params := params) w1 x :=
    (Real.log_le_log_iff h2p h1p).mp (sub_nonneg.mp hz)
  have hs : jumpValue params.p params.q ≤ jumpValue params.p params.q * innerProfile (params := params) w2 x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hL.le
  have ht : jumpValue params.p params.q ≤ jumpValue params.p params.q * innerProfile (params := params) w1 x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hL.le
  have h := branch_log_growth_p hp2 hq hs ht (mul_le_mul_of_nonneg_left horder hL.le)
  rw [Real.log_mul hL.ne' h1p.ne', Real.log_mul hL.ne' h2p.ne'] at h
  dsimp [profileLogRatio]
  linarith

theorem innerProfile_log_growth_of_nonpositive {params : Parameters}
    {u1 u2 : Profile params.N} (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2) (hp2 : 2 < params.p)
    (hq : threshold params.p ≤ params.q) {x : Space params.N} (hx : x ∈ closedUnitBall params.N)
    (hz : profileLogRatio (innerProfile (params := params) w1) (innerProfile (params := params) w2) x ≤ 0) :
    Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w1 x)) -
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w2 x)) ≤
      params.p * profileLogRatio (innerProfile (params := params) w1) (innerProfile (params := params) w2) x := by
  have hzswap : 0 ≤ profileLogRatio (innerProfile (params := params) w2) (innerProfile (params := params) w1) x := by
    dsimp [profileLogRatio] at hz ⊢
    linarith
  have h := innerProfile_log_growth_of_nonnegative w2 w1 hu2 hu1 hp2 hq hx hzswap
  dsimp [profileLogRatio] at h ⊢
  linarith

/-- K3 for an arbitrary original pair: actual common trace anchors the two
extremal signs, and strict K2 contradicts the nonstrict derivative floor. -/
theorem large_q_innerProfiles_eqOn {params : Parameters} (hp2 : 2 < params.p)
    (hq : threshold params.p ≤ params.q) {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    EqOn (innerProfile (params := params) w1) (innerProfile (params := params) w2) (closedUnitBall params.N) := by
  have hp := hu1.isAdmissible
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space params.N) (zero_le_one : (0 : ℝ) ≤ 1)
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  let v1 : Profile params.N := innerProfile (params := params) w1
  let v2 : Profile params.N := innerProfile (params := params) w2
  let z : Profile params.N := profileLogRatio v1 v2
  have h1C : ContinuousOn v1 (closedUnitBall params.N) := innerProfile_continuousOn w1 hu1 hp2
  have h2C : ContinuousOn v2 (closedUnitBall params.N) := innerProfile_continuousOn w2 hu2 hp2
  have h1 : ∀ x ∈ closedUnitBall params.N, 1 ≤ v1 x :=
    fun x hx => (innerProfile_floor_and_equation w1 hu1 hp2 hx).1
  have h2 : ∀ x ∈ closedUnitBall params.N, 1 ≤ v2 x :=
    fun x hx => (innerProfile_floor_and_equation w2 hu2 hp2 hx).1
  have hzC : ContinuousOn z (closedUnitBall params.N) := profileLogRatio_continuousOn h1C h2C h1 h2
  have hze : z e = 0 := by
    dsimp [z, profileLogRatio, v1, v2]
    rw [innerProfile_eq_one_on_sphere w1 hu1 hp2 he, innerProfile_eq_one_on_sphere w2 hu2 hp2 he, sub_self]
  have hcompact : IsCompact (closedUnitBall params.N) := isCompact_closedBall (0 : Space params.N) 1
  obtain ⟨xA, hxA, hmin⟩ := hcompact.exists_isMinOn ⟨e, heB⟩ hzC
  obtain ⟨xB, hxB, hmax⟩ := hcompact.exists_isMaxOn ⟨e, heB⟩ hzC
  let A := z xA
  let B := z xB
  have hA0 : A ≤ 0 := by
    have h : A ≤ z e := hmin heB
    rw [hze] at h
    exact h
  have hB0 : 0 ≤ B := by
    have h : z e ≤ B := hmax heB
    rw [hze] at h
    exact h
  have hABle : A ≤ B := hmin hxB
  have hAB : A = B := by
    by_contra hne
    have hlt : A < B := lt_of_le_of_ne hABle (by simpa only [ne_eq, eq_comm] using hne)
    have hkernel := kernelLogRatio_strict_oscillation hp.1 hp.alpha_pos hp.alpha_lt_N
      (by linarith : 0 < params.p) h1C h2C h1 h2 (fun x hx => hmin hx) (fun x hx => hmax hx)
      ⟨xA, hxA, rfl⟩ ⟨xB, hxB, rfl⟩ hlt hxB hxA
    have hgrowthB := innerProfile_log_growth_of_nonnegative w1 w2 hu1 hu2 hp2 hq hxB hB0
    have hgrowthA := innerProfile_log_growth_of_nonpositive w1 w2 hu1 hu2 hp2 hq hxA hA0
    have heqB := innerProfile_log_equation_difference w1 w2 hu1 hu2 hp2 he hxB
    have heqA := innerProfile_log_equation_difference w1 w2 hu1 hu2 hp2 he hxA
    change params.p * B ≤ _ at hgrowthB
    change _ ≤ params.p * A at hgrowthA
    change _ = kernelLogRatio params.N params.alpha params.p v1 v2 xB -
      kernelLogRatio params.N params.alpha params.p v1 v2 e at heqB
    change _ = kernelLogRatio params.N params.alpha params.p v1 v2 xA -
      kernelLogRatio params.N params.alpha params.p v1 v2 e at heqA
    linarith
  have hAeq : A = 0 := by linarith
  intro x hx
  have hzx : z x = 0 := by
    have hl : A ≤ z x := hmin hx
    have hu : z x ≤ B := hmax hx
    linarith
  have hlogs : Real.log (v1 x) = Real.log (v2 x) := sub_eq_zero.mp hzx
  calc
    v1 x = Real.exp (Real.log (v1 x)) := (Real.exp_log (zero_lt_one.trans_le (h1 x hx))).symm
    _ = Real.exp (Real.log (v2 x)) := congrArg Real.exp hlogs
    _ = v2 x := Real.exp_log (zero_lt_one.trans_le (h2 x hx))

theorem large_q_radialNormalizedProfiles_eq {params : Parameters} (hp2 : 2 < params.p)
    (hq : threshold params.p ≤ params.q) {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    radialNormalizedProfile params w1 =ᵐ[lebesgue params.N] radialNormalizedProfile params w2 := by
  have hinner := large_q_innerProfiles_eqOn hp2 hq hu1 hu2 w1 w2
  have hs : supportedInnerProfile (params := params) w1 = supportedInnerProfile (params := params) w2 := by
    funext x
    by_cases hx : x ∈ unitBall params.N
    · simp only [supportedInnerProfile, indicator_of_mem hx]
      exact hinner (Metric.ball_subset_closedBall hx)
    · simp only [supportedInnerProfile, indicator_of_notMem hx]
  have hsae : supportedInnerProfile (params := params) w1 =ᵐ[lebesgue params.N]
      supportedInnerProfile (params := params) w2 := Eventually.of_forall (congrFun hs)
  exact (innerProfile_ae_original w1 hu1 hp2).trans
    (hsae.trans (innerProfile_ae_original w2 hu2 hp2).symm)

/-- K4 recovers the literal physical radius at the fixed original coefficient. -/
theorem large_q_supportRadius_eq {params : Parameters} (hp2 : 2 < params.p)
    (hq : threshold params.p ≤ params.q) {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    w1.supportRadius = w2.supportRadius := by
  have hp := hu1.isAdmissible
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space params.N) (zero_le_one : (0 : ℝ) ≤ 1)
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  let L := jumpValue params.p params.q
  let K := profileKernel params.N params.alpha params.p (innerProfile (params := params) w1) e
  let c := L ^ params.p * K
  have hL : 0 < L := jumpValue_pos hp2 hp.q_gt_p
  have hR1 := w1.supportRadius_pos hu1.isAdmissible hu1.isSolution hp2
  have hR2 := w2.supportRadius_pos hu2.isAdmissible hu2.isSolution hp2
  have hK : 0 < K := profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N
    (by linarith : 0 ≤ params.p) (innerProfile_continuousOn w1 hu1 hp2)
    (fun x hx => (innerProfile_floor_and_equation w1 hu1 hp2 hx).1) heB
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos hL _) hK
  have hinner := large_q_innerProfiles_eqOn hp2 hq hu1 hu2 w1 w2
  have hKeq : K = profileKernel params.N params.alpha params.p (innerProfile (params := params) w2) e := by
    unfold K profileKernel SmallSetInteraction.densityPotential
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ unitBall params.N
    · simp only [profileDensity, indicator_of_mem hy, absPow,
        hinner (Metric.ball_subset_closedBall hy)]
    · simp only [profileDensity, indicator_of_notMem hy, mul_zero]
  have hb1 : boundaryNonlinearity params.p params.q L = c * w1.supportRadius ^ params.alpha := by
    have h := innerProfile_boundary_scale w1 hu1 hp2 he
    change boundaryNonlinearity params.p params.q L = L ^ params.p * w1.supportRadius ^ params.alpha * K at h
    exact h.trans (by dsimp [c]; ring)
  have hb2 : boundaryNonlinearity params.p params.q L = c * w2.supportRadius ^ params.alpha := by
    have h := innerProfile_boundary_scale w2 hu2 hp2 he
    rw [← hKeq] at h
    exact h.trans (by dsimp [c, L]; ring)
  have hpow : w1.supportRadius ^ params.alpha = w2.supportRadius ^ params.alpha :=
    mul_left_cancel₀ hc.ne' (hb1.symm.trans hb2)
  exact Real.rpow_left_injOn hp.alpha_pos.ne' hR1.le hR2.le hpow

/-- Actual original AE equality, not equality only after separate dilations. -/
theorem large_q_radial_ground_original_eq {params : Parameters} (hp2 : 2 < params.p)
    (hq : threshold params.p ≤ params.q) {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  let v1 : Profile params.N := radialNormalizedProfile params w1
  let v2 : Profile params.N := radialNormalizedProfile params w2
  let L := jumpValue params.p params.q
  have hL : 0 < L := jumpValue_pos hp2 hu1.isAdmissible.q_gt_p
  have hR1 := w1.supportRadius_pos hu1.isAdmissible hu1.isSolution hp2
  have hR2 := w2.supportRadius_pos hu2.isAdmissible hu2.isSolution hp2
  have hReq := large_q_supportRadius_eq hp2 hq hu1 hu2 w1 w2
  have hprofiles : v1 =ᵐ[lebesgue params.N] v2 :=
    large_q_radialNormalizedProfiles_eq hp2 hq hu1 hu2 w1 w2
  have hscaled := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space params.N))
    (inv_ne_zero hR1.ne')).ae hprofiles
  have hrec1 : u1 = fun y => L * dilate w1.supportRadius v1 y := normalizedProfile_reconstruct u1 hR1 hL
  have hrec2 : u2 = fun y => L * dilate w2.supportRadius v2 y := normalizedProfile_reconstruct u2 hR2 hL
  filter_upwards [hscaled] with y hy
  calc
    u1 y = L * v1 (w1.supportRadius⁻¹ • y) := congrArg (fun f : Profile params.N => f y) hrec1
    _ = L * v2 (w1.supportRadius⁻¹ • y) := congrArg (fun a : ℝ => L * a) hy
    _ = L * v2 (w2.supportRadius⁻¹ • y) := by rw [hReq]
    _ = u2 y := (congrArg (fun f : Profile params.N => f y) hrec2).symm

/-- Exact advertised sector, with the boundary q equality INCLUDED. -/
theorem original_large_q_centered_weak_radial_unique (params : Parameters)
    (hN : 1 ≤ params.N) (ha : 0 < params.alpha) (haN : params.alpha < (params.N : ℝ))
    (hp2 : 2 < params.p) (hq : 2 * params.p * (params.p - 1) / (params.p - 2) ≤ params.q)
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    w1.supportRadius = w2.supportRadius ∧ u1 =ᵐ[lebesgue params.N] u2 :=
  ⟨large_q_supportRadius_eq hp2 hq hu1 hu2 w1 w2,
    large_q_radial_ground_original_eq hp2 hq hu1 hu2 w1 w2⟩

end TfcTf000.LargeQ
