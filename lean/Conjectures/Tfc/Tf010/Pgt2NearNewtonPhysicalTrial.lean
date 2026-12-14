import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual original physical radius variation

F047 / TF010, matched component Section4 equation4.2. The radius is the
literal positive real power of beta/(c_alpha L^p Q), with the actual Gamma
factor retained. The original boundary row pays Q>0; the true fixed-ball
kernel jet pays Qprime. No radius jet or sphere source is assumed in the
original consumer. The Newton consequence is the source Rprime0=R*d.
The generic scalar chain uses only the public quotient and rpow APIs.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar

def profileRadius (N : ℕ) (alpha p q : ℝ) (W : Profile N) (e : Space N) : ℝ :=
  (jumpLevel p q / (rieszConstant N alpha * (jumpValue p q) ^ p *
    bareProfileKernel N alpha p W e)) ^ (1 / alpha)

theorem profileRadius_pos {N : ℕ} {alpha p q : ℝ} {W : Profile N} {e : Space N}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 2 < p) (hpq : p < q)
    (hQ : 0 < bareProfileKernel N alpha p W e) :
    0 < profileRadius N alpha p q W e := by
  have hL : 0 < jumpValue p q := TfcTf000.Endpoint.jumpValue_pos hp hpq
  have hden : 0 < rieszConstant N alpha * (jumpValue p q) ^ p *
      bareProfileKernel N alpha p W e :=
    mul_pos (mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos hL p)) hQ
  exact Real.rpow_pos_of_pos (div_pos (jumpLevel_pos hp hpq) hden) _

theorem original_profileRadius_eq {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) :
    profileRadius params.N params.alpha params.p params.q
      (interiorProfile (params := params) w) e = w.supportRadius := by
  have hR := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  unfold profileRadius
  rw [← original_profile_radius_power w hu hp he, one_div,
    Real.rpow_rpow_inv hR.le hu.isAdmissible.alpha_pos.ne']

theorem radiusPower_hasDerivAt {C alpha qdot : ℝ} {Q : ℝ → ℝ}
    (hC : 0 < C) (ha : 0 < alpha) (hQ0 : 0 < Q 0)
    (hQ : HasDerivAt Q qdot 0) :
    HasDerivAt (fun t => (C / Q t) ^ (1 / alpha))
      (-((C / Q 0) ^ (1 / alpha) / alpha) * (qdot / Q 0)) 0 := by
  have hbase : 0 < C / Q 0 := div_pos hC hQ0
  have hd : HasDerivAt (fun t : ℝ => C / Q t)
      (-C * qdot / (Q 0) ^ 2) 0 := by
    simpa only [zero_mul, zero_sub, neg_mul] using
      (hasDerivAt_const (0 : ℝ) C).fun_div hQ hQ0.ne'
  have hpow := hd.rpow_const (p := 1 / alpha) (Or.inl hbase.ne')
  have hvalue : (-C * qdot / (Q 0) ^ 2) * (1 / alpha) *
      (C / Q 0) ^ (1 / alpha - 1) =
      -((C / Q 0) ^ (1 / alpha) / alpha) * (qdot / Q 0) := by
    rw [Real.rpow_sub hbase, Real.rpow_one]
    field_simp [hC.ne', ha.ne', hQ0.ne'] <;> ring
  exact hpow.congr_deriv hvalue

theorem original_profile_radius_trial_jet {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e : Space params.N} (he : ‖e‖ = 1) :
    HasDerivAt (fun t => profileRadius params.N params.alpha params.p params.q
        (trialProfile (interiorProfile (params := params) w) eta t) e)
      (-(w.supportRadius / params.alpha) *
        (params.p * bareDirectionKernel params.N params.alpha params.p
          (interiorProfile (params := params) w) eta e /
          bareProfileKernel params.N params.alpha params.p
            (interiorProfile (params := params) w) e)) 0 := by
  let W : Profile params.N := interiorProfile (params := params) w
  let Q : ℝ → ℝ := fun t => bareProfileKernel params.N params.alpha params.p
    (trialProfile W eta t) e
  let C : ℝ := jumpLevel params.p params.q /
    (rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p)
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hC : 0 < C := div_pos (jumpLevel_pos hp hu.isAdmissible.q_gt_p)
    (mul_pos (rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N)
      (Real.rpow_pos_of_pos hL _))
  have hzero : trialProfile W eta 0 = W := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
  have hQvalue : Q 0 = bareProfileKernel params.N params.alpha params.p W e := by
    dsimp only [Q]
    rw [hzero]
  have hQ0 : 0 < Q 0 := by
    rw [hQvalue]
    exact original_profile_boundary_kernel_pos w hu hp he
  have hQ : HasDerivAt Q (params.p *
      bareDirectionKernel params.N params.alpha params.p W eta e) 0 :=
    (original_profile_kernel_trial_jet w hu hp hEta e).2
  have hjet := radiusPower_hasDerivAt hC hu.isAdmissible.alpha_pos hQ0 hQ
  have hfunction : (fun t : ℝ => profileRadius params.N params.alpha params.p params.q
      (trialProfile W eta t) e) = fun t => (C / Q t) ^ (1 / params.alpha) := by
    funext t
    dsimp only [profileRadius, C, Q]
    rw [div_div]
  have hRvalue : (C / Q 0) ^ (1 / params.alpha) = w.supportRadius := by
    calc
      _ = profileRadius params.N params.alpha params.p params.q
          (trialProfile W eta 0) e := (congrFun hfunction 0).symm
      _ = profileRadius params.N params.alpha params.p params.q W e := by rw [hzero]
      _ = w.supportRadius := original_profileRadius_eq w hu hp he
  rw [hRvalue, hQvalue, ← hfunction] at hjet
  exact hjet

theorem original_newton_profile_radius_trial_jet {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (ha : params.alpha = 2) {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e : Space params.N} (he : ‖e‖ = 1) :
    HasDerivAt (fun t => profileRadius params.N 2 params.p params.q
        (trialProfile (interiorProfile (params := params) w) eta t) e)
      (w.supportRadius * (-(params.p / 2) *
        (bareDirectionKernel params.N 2 params.p
          (interiorProfile (params := params) w) eta e /
          bareProfileKernel params.N 2 params.p
            (interiorProfile (params := params) w) e))) 0 := by
  have hjet := original_profile_radius_trial_jet w hu hp hEta he
  rw [ha] at hjet
  apply hjet.congr_deriv
  ring

end TfcTf000.Pgt2NearNewton
end
end


section

/-!
# Genuine original moving physical trial density

F047 / TF010, matched component Section4 equation4.2 and the physical
test change of variables before4.5. The trial is the actual open-ball
representative, and its density is the original absPow. The public old
amplitude/spatial covariance and compact-density row APIs are reused.
General algebraic identities retain totalized Bochner integrals; separate
test/density/every-row L1 statements pay the true finite consumer.
No trial is asserted to solve the equation, to be a ground, or to lie on
its own Pohozaev manifold. Actual radius positivity near0 is derived.
The full Euclidean moving sphere derivative remains a subsequent proof.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.Endpoint (unitBall)

def trialPhysicalProfile {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N) (e : Space params.N)
    (t : ℝ) : Profile params.N :=
  physicalFromProfile params.N (jumpValue params.p params.q)
    (profileRadius params.N params.alpha params.p params.q
      (trialProfile (interiorProfile (params := params) w) eta t) e)
    (trialProfile (interiorProfile (params := params) w) eta t)

theorem physicalFromProfile_eq_scaledDilation {N : ℕ} {L R : ℝ}
    (hR : 0 < R) (W : Profile N) :
    physicalFromProfile N L R W = fun x => L * TfcTf000.dilate R ((unitBall N).indicator W) x := by
  funext x
  have hnorm : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    ring
  have hmem : R⁻¹ • x ∈ unitBall N ↔ x ∈ Metric.ball (0 : Space N) R := by
    change R⁻¹ • x ∈ Metric.ball (0 : Space N) 1 ↔ x ∈ Metric.ball (0 : Space N) R
    simp only [Metric.mem_ball, dist_zero_right, hnorm]
    rw [div_lt_iff₀ hR, one_mul]
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · simp only [physicalFromProfile, indicator_of_mem hx, TfcTf000.dilate,
      indicator_of_mem (hmem.mpr hx)]
  · have hy : R⁻¹ • x ∉ unitBall N := fun hy => hx (hmem.mp hy)
    simp only [physicalFromProfile, indicator_of_notMem hx, TfcTf000.dilate,
      indicator_of_notMem hy, mul_zero]

theorem physicalFromProfile_absPow {N : ℕ} {p L R : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) (W : Profile N) :
    absPow p (physicalFromProfile N L R W) =
      fun x => L ^ p * TfcTf000.LargeQ.profileDensity p W (R⁻¹ • x) := by
  rw [physicalFromProfile_eq_scaledDilation hR W]
  funext x
  dsimp only [absPow, TfcTf000.dilate]
  rw [abs_mul, abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg _)]
  by_cases hy : R⁻¹ • x ∈ unitBall N
  · simp only [TfcTf000.LargeQ.profileDensity, indicator_of_mem hy, absPow]
  · simp only [TfcTf000.LargeQ.profileDensity, indicator_of_notMem hy, abs_zero,
      Real.zero_rpow hp.ne', mul_zero]

theorem physicalFromProfile_testDensity {N : ℕ} {p L R : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) (W phi : Profile N) :
    (fun x => absPow p (physicalFromProfile N L R W) x * phi x) =
      fun x => L ^ p * (unitBall N).indicator
        (fun y => absPow p W y * phi (R • y)) (R⁻¹ • x) := by
  rw [physicalFromProfile_absPow hp hL hR W]
  funext x
  change L ^ p * TfcTf000.LargeQ.profileDensity p W (R⁻¹ • x) * phi x = _
  have hRx : R • (R⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  by_cases hy : R⁻¹ • x ∈ unitBall N
  · simp only [TfcTf000.LargeQ.profileDensity, indicator_of_mem hy, hRx]
    ring
  · simp only [TfcTf000.LargeQ.profileDensity, indicator_of_notMem hy, mul_zero, zero_mul]

theorem physicalFromProfile_testIntegral {N : ℕ} {p L R : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) (W phi : Profile N) :
    (∫ x, absPow p (physicalFromProfile N L R W) x * phi x ∂lebesgue N) =
      L ^ p * R ^ N *
        ∫ y in unitBall N, absPow p W y * phi (R • y) ∂lebesgue N := by
  let f : Profile N := (unitBall N).indicator (fun y => absPow p W y * phi (R • y))
  have hscale : (∫ x, f (R⁻¹ • x) ∂lebesgue N) =
      R ^ N * ∫ y, f y ∂lebesgue N := by
    simpa only [lebesgue, smul_eq_mul, finrank_euclideanSpace_fin] using
      (MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
        (volume : Measure (Space N)) f hR.le)
  rw [physicalFromProfile_testDensity hp hL hR W phi]
  change (∫ x, L ^ p * f (R⁻¹ • x) ∂lebesgue N) = _
  rw [integral_const_mul, hscale]
  have hset : (∫ y, f y ∂lebesgue N) =
      ∫ y in unitBall N, absPow p W y * phi (R • y) ∂lebesgue N :=
    integral_indicator (show MeasurableSet (unitBall N) from measurableSet_ball)
  rw [hset]
  ring

theorem physicalFromProfile_testIntegrable {N : ℕ} {p L R : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) {W phi : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1)) (hPhi : Continuous phi) :
    Integrable (fun x => absPow p (physicalFromProfile N L R W) x * phi x) (lebesgue N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    unfold lebesgue
    infer_instance
  let f : Profile N := (unitBall N).indicator (fun y => absPow p W y * phi (R • y))
  have hc : ContinuousOn (fun y => absPow p W y * phi (R • y))
      (Metric.closedBall (0 : Space N) 1) :=
    (hW.abs.rpow_const (fun _ _ => Or.inr hp.le)).mul
      (hPhi.comp (continuous_const_smul R)).continuousOn
  have hball : IntegrableOn (fun y => absPow p W y * phi (R • y))
      (unitBall N) (lebesgue N) :=
    (hc.integrableOn_compact (μ := lebesgue N) (isCompact_closedBall (0 : Space N) 1)).mono_set
      Metric.ball_subset_closedBall
  have hfi : Integrable f (lebesgue N) := hball.integrable_indicator measurableSet_ball
  have hfv : Integrable f (volume : Measure (Space N)) := by
    simpa only [lebesgue] using hfi
  have hi : Integrable (fun x => f (R⁻¹ • x)) (lebesgue N) := by
    simpa only [lebesgue] using hfv.comp_smul (inv_ne_zero hR.ne')
  rw [physicalFromProfile_testDensity hp hL hR W phi]
  exact hi.const_mul (L ^ p)

theorem physicalFromProfile_density_integrable {N : ℕ} {p L R : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) {W : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1)) :
    Integrable (absPow p (physicalFromProfile N L R W)) (lebesgue N) := by
  simpa only [mul_one] using
    (physicalFromProfile_testIntegrable hp hL hR hW (continuous_const : Continuous (fun _ => (1 : ℝ))))

theorem physicalFromProfile_density_bound {N : ℕ} {p L R : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) {W : Profile N}
    (hW : ContinuousOn W (Metric.closedBall (0 : Space N) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖absPow p (physicalFromProfile N L R W) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := TfcTf000.LargeQ.profileDensity_bound hp.le hW
  have hLp : 0 ≤ L ^ p := (Real.rpow_pos_of_pos hL p).le
  refine ⟨L ^ p * C, mul_nonneg hLp hC, fun x => ?_⟩
  rw [physicalFromProfile_absPow hp hL hR W]
  change ‖L ^ p * TfcTf000.LargeQ.profileDensity p W (R⁻¹ • x)‖ ≤ L ^ p * C
  rw [norm_mul, Real.norm_of_nonneg hLp]
  exact mul_le_mul_of_nonneg_left (hb (R⁻¹ • x)) hLp

theorem physicalFromProfile_potential_scale {params : Parameters}
    (hN : 1 ≤ params.N) (hp : 0 < params.p) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (W : Profile params.N) (x : Space params.N) :
    potential params (physicalFromProfile params.N L R W) x =
      rieszConstant params.N params.alpha * L ^ params.p * R ^ params.alpha *
        bareProfileKernel params.N params.alpha params.p W (R⁻¹ • x) := by
  rw [physicalFromProfile_eq_scaledDilation hR W,
    TfcTf000.Endpoint.potential_const_mul params _ hL x,
    TfcTf000.potential_dilate params _ hR x,
    ← TfcTf000.LargeQ.profileKernel_eq_potential hp W (R⁻¹ • x),
    profileKernel_Gamma hN params.alpha params.p W (R⁻¹ • x)]
  ring

theorem physicalFromProfile_potential_rows {params : Parameters}
    (hN : 1 ≤ params.N) (ha : 0 < params.alpha) (haN : params.alpha < (params.N : ℝ))
    (hp : 0 < params.p) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {W : Profile params.N} (hW : ContinuousOn W (Metric.closedBall (0 : Space params.N) 1))
    (x : Space params.N) :
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
      absPow params.p (physicalFromProfile params.N L R W) y) (lebesgue params.N) := by
  have hi := physicalFromProfile_density_integrable hp hL hR hW
  obtain ⟨C, hC, hb⟩ := physicalFromProfile_density_bound hp hL hR hW
  apply TfcTf000.PotentialRegularity.densityPotential_row_integrable hN ha haN hi
  exact ⟨1, zero_lt_one, C, hC, Eventually.of_forall (fun y _ => hb y)⟩

theorem original_trialPhysicalProfile_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (eta : Profile params.N) {e : Space params.N} (he : ‖e‖ = 1) :
    u =ᵐ[lebesgue params.N] trialPhysicalProfile w eta e 0 := by
  have hzero : trialProfile (interiorProfile (params := params) w) eta 0 =
      interiorProfile (params := params) w := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
  have hvalue : trialPhysicalProfile w eta e 0 =
      physicalFromProfile params.N (jumpValue params.p params.q) w.supportRadius
        (interiorProfile (params := params) w) := by
    unfold trialPhysicalProfile
    rw [hzero, original_profileRadius_eq w hu hp he]
  rw [hvalue]
  exact ground_profile_reconstruct w hu hp

theorem original_trial_radius_pos_near_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e : Space params.N} (he : ‖e‖ = 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < profileRadius params.N params.alpha params.p params.q
      (trialProfile (interiorProfile (params := params) w) eta t) e := by
  have hzero : trialProfile (interiorProfile (params := params) w) eta 0 =
      interiorProfile (params := params) w := by
    funext y
    simp only [trialProfile, zero_mul, add_zero]
  have hpos : 0 < profileRadius params.N params.alpha params.p params.q
      (trialProfile (interiorProfile (params := params) w) eta 0) e := by
    rw [hzero, original_profileRadius_eq w hu hp he]
    exact w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  exact (original_profile_radius_trial_jet w hu hp hEta he).continuousAt.tendsto.eventually
    (eventually_gt_nhds hpos)

theorem original_trial_potential_near_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    {e : Space params.N} (he : ‖e‖ = 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      Integrable (absPow params.p (trialPhysicalProfile w eta e t)) (lebesgue params.N) ∧
        ∀ x : Space params.N,
          Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
            absPow params.p (trialPhysicalProfile w eta e t) y) (lebesgue params.N) ∧
          potential params (trialPhysicalProfile w eta e t) x =
            rieszConstant params.N params.alpha * (jumpValue params.p params.q) ^ params.p *
              (profileRadius params.N params.alpha params.p params.q
                (trialProfile (interiorProfile (params := params) w) eta t) e) ^ params.alpha *
              bareProfileKernel params.N params.alpha params.p
                (trialProfile (interiorProfile (params := params) w) eta t)
                ((profileRadius params.N params.alpha params.p params.q
                  (trialProfile (interiorProfile (params := params) w) eta t) e)⁻¹ • x) := by
  filter_upwards [original_trial_radius_pos_near_zero w hu hp hEta he] with t ht
  have hp0 : 0 < params.p := by linarith
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hu.isAdmissible.q_gt_p
  have hW : ContinuousOn (trialProfile (interiorProfile (params := params) w) eta t)
      (Metric.closedBall (0 : Space params.N) 1) := by
    change ContinuousOn (fun y => interiorProfile (params := params) w y + t * eta y) _
    exact (interiorProfile_continuousOn w hu hp).add (hEta.const_mul t)
  dsimp only [trialPhysicalProfile]
  refine ⟨physicalFromProfile_density_integrable hp0 hL ht hW, fun x => ?_⟩
  exact ⟨physicalFromProfile_potential_rows hu.isAdmissible.1 hu.isAdmissible.alpha_pos
      hu.isAdmissible.alpha_lt_N hp0 hL ht hW x,
    physicalFromProfile_potential_scale hu.isAdmissible.1 hp0 hL ht _ x⟩

end TfcTf000.Pgt2NearNewton
end
end
