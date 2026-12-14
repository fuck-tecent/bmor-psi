import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf009.P2FractionalGroundPotential
import Conjectures.Tfc.Tf009.P2MassHeightLayers
import Conjectures.Tfc.Tf009.P2MassPotentialOrder
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Original p=2 grounds supply the actual height hypotheses

Continuous compact support, full radiality, strict radial decrease and
positive-level nullness are derived for the original canonical density.
The chosen weak witness's value at radius zero remains unconstrained.
This pays the original-input side of DYY Lemma 2.1; interaction convexity
along the interpolated ball layers is a separate unproved dependency.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization PolarizationOrbit OriginalPositiveInverse RadialBoundary

theorem original_potential_same_norm {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (w : WeakRadialWitness u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y := by
  by_cases heq : x = y
  · rw [heq]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space params.N)) heq (by simpa only [sub_zero] using hxy)
  simp only [inner_zero_right] at hswap
  have hcenter := (original_density_reflection_inputs hu hp w hn zero_lt_one).1
  let f : Profile params.N := fun z =>
    rieszKernel params.N params.alpha (x - z) * absPow params.p u z
  calc
    potential params u x = ∫ z, f (reflection n 0 z) ∂lebesgue params.N :=
      ((reflection_measurePreserving n 0).integral_comp
        (reflection_measurableEmbedding n 0) f).symm
    _ = ∫ z, rieszKernel params.N params.alpha (reflection n 0 x - z) *
        absPow params.p u z ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [hcenter] with z hz
      change absPow params.p u z = absPow params.p u (reflection n 0 z) at hz
      dsimp [f]
      rw [← kernel_reflection_left, ← hz]
    _ = potential params u y := by rw [hswap]; rfl

theorem quadraticGroundRepresentative_nonnegative {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  classical
  unfold quadraticGroundRepresentative
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx]
    exact Real.rpow_nonneg (le_max_right _ _) _
  · rw [indicator_of_notMem hx]

theorem quadraticGroundRepresentative_same_norm {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    quadraticGroundRepresentative (params := params) w x =
      quadraticGroundRepresentative (params := params) w y := by
  classical
  have hpot := original_potential_same_norm hu.isSolution hu.isAdmissible w hxy
  unfold quadraticGroundRepresentative
  have hball : (x ∈ Metric.ball (0 : Space params.N) w.supportRadius) ↔
      y ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
    simp only [Metric.mem_ball, dist_zero_right, hxy]
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx, indicator_of_mem (hball.mp hx), hpot]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx (hball.mpr hy))]

def canonicalDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  normalizedDensity (quadraticGroundRepresentative (params := params) w)

def canonicalRadialDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : Space params.N) (r : ℝ) : ℝ :=
  canonicalDensity (params := params) w (r • theta)

theorem canonicalDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) := by
  have hae := (ground_canonical_p_eq_two w hu hp2).1
  exact ground_normalizedDensity_domain ((isGroundState_congr_ae hae).mp hu)

theorem canonicalDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    Continuous (canonicalDensity (params := params) w) := by
  have hc := (ground_canonical_p_eq_two w hu hp2).2.1
  unfold canonicalDensity normalizedDensity
  exact continuous_const.mul (hc.abs.pow 2)

theorem canonicalDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    (x : Space params.N) : 0 ≤ canonicalDensity (params := params) w x := by
  unfold canonicalDensity normalizedDensity
  exact mul_nonneg (inv_nonneg.mpr (massL2_nonneg _)) (sq_nonneg _)

theorem canonicalDensity_radial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (x : Space params.N) :
    canonicalDensity (params := params) w x =
      canonicalRadialDensity (params := params) w theta ‖x‖ := by
  have hnorm : ‖‖x‖ • theta‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), htheta, mul_one]
  unfold canonicalRadialDensity canonicalDensity normalizedDensity
  rw [quadraticGroundRepresentative_same_norm hu hp2 w hnorm.symm]

theorem canonicalRadialDensity_zero_outside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {r : ℝ}
    (hR : 0 < w.supportRadius) (hr : w.supportRadius ≤ r) :
    canonicalRadialDensity (params := params) w theta r = 0 := by
  have hr0 := hR.le.trans hr
  have hnorm : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, htheta, mul_one]
  have hnot : r • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using not_lt.mpr hr
  simp only [canonicalRadialDensity, canonicalDensity, normalizedDensity,
    quadraticGroundRepresentative, indicator_of_notMem hnot, abs_zero, pow_two,
    zero_mul, mul_zero]

/-- Strict decrease includes the zero-trace support boundary and the
continuous center, using the actual original potential comparison. -/
theorem canonicalRadialDensity_strictAntiOn {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (canonicalRadialDensity (params := params) w theta)
      (Icc 0 w.supportRadius) := by
  have hcanonical := ground_canonical_p_eq_two w hu hp2
  let v := quadraticGroundRepresentative (params := params) w
  have hvground : IsGroundState params v := (isGroundState_congr_ae hcanonical.1).mp hu
  have hA := hvground.isPohozaevCompetitor.1.massL2_pos hvground.isPohozaevCompetitor.2.1
  have hR := (ground_support_p_eq_two w hu hp2).1
  intro a ha b hb hab
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
  have hapos : 0 < v (a • theta) :=
    (hcanonical.2.2.1 _).mpr (by rw [hnorm a ha.1]; exact hab.trans_le hb.2)
  have hbnonneg := quadraticGroundRepresentative_nonnegative w (b • theta)
  have haltn : v (b • theta) < v (a • theta) := by
    by_cases hbR : b = w.supportRadius
    · have hnot : b • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right, hnorm b hb.1] using
          (not_lt.mpr (show w.supportRadius ≤ b from hbR.ge))
      change quadraticGroundRepresentative (params := params) w (b • theta) < _
      rw [quadraticGroundRepresentative, indicator_of_notMem hnot]
      exact hapos
    · have hbRlt : b < w.supportRadius := lt_of_le_of_ne hb.2 hbR
      have hva := hcanonical.2.2.2 (a • theta) (by rw [hnorm a ha.1]; exact hab.trans hbRlt)
      have hvb := hcanonical.2.2.2 (b • theta) (by rw [hnorm b hb.1]; exact hbRlt)
      have hpot := ground_potential_strictAntiOn_general hu w htheta ha.1 hb.1 hab
      have hmono := boundary_strictMonoOn_le_two hp2.le hu.isAdmissible.q_gt_p
      by_contra hnot
      have hbound := hmono.monotoneOn hapos.le hbnonneg (le_of_not_gt hnot)
      rw [hva, hvb] at hbound
      exact (not_le_of_gt hpot) hbound
  have hsq : |v (b • theta)| ^ 2 < |v (a • theta)| ^ 2 := by
    rw [abs_of_nonneg hbnonneg, abs_of_pos hapos]
    exact (sq_lt_sq₀ hbnonneg hapos.le).2 haltn
  exact mul_lt_mul_of_pos_left hsq (inv_pos.mpr hA)

theorem canonicalDensity_peak_and_null_levels {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  let i : Fin params.N := ⟨0, hu.isAdmissible.N_pos⟩
  let theta := ReflectionCenter.axis i
  have htheta : ‖theta‖ = 1 := ReflectionCenter.axis_norm i
  have hR := (ground_support_p_eq_two w hu hp2).1
  have hanti := canonicalRadialDensity_strictAntiOn hu hp2 w htheta
  have hrep := canonicalDensity_radial hu hp2 w htheta
  have hzero : canonicalRadialDensity (params := params) w theta 0 =
      canonicalDensity (params := params) w 0 := by simp [canonicalRadialDensity]
  refine ⟨?_, nullPositiveLevels_of_strict_radial hR hanti
    (fun r hr => canonicalRadialDensity_zero_outside w htheta hR hr) hrep⟩
  intro x
  rw [hrep x, ← hzero]
  by_cases hx : ‖x‖ ≤ w.supportRadius
  · exact hanti.antitoneOn ⟨le_rfl, hR.le⟩ ⟨norm_nonneg x, hx⟩ (norm_nonneg x)
  · rw [canonicalRadialDensity_zero_outside w htheta hR (le_of_not_ge hx)]
    rw [hzero]
    exact canonicalDensity_nonnegative hu hp2 w 0

/-- Every radial original p=2 ground supplies all analytic inputs used by
the actual clipped-mass inverse and layer reconstruction, with no profile
height or level-nullness hypothesis imposed on the original ground. -/
theorem original_ground_height_inputs {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) ∧
      Continuous (canonicalDensity (params := params) w) ∧
      (∀ x, 0 ≤ canonicalDensity (params := params) w x) ∧
      (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  obtain ⟨hpeak, hnull⟩ := canonicalDensity_peak_and_null_levels hu hp2 w
  exact ⟨canonicalDensity_domain hu hp2 w, canonicalDensity_continuous hu hp2 w,
    canonicalDensity_nonnegative hu hp2 w, hpeak, hnull⟩

end TfcTf000.P2Mass
end
end


section

/-!
# Original unnormalized compact plasma density

F044 / TF006 consumer Steps 1--3. This density is the square of the actual
continuous canonical original representative. It is NOT the mass-normalized
P2Mass density. Every norm, compactness, finite row and positive mass property
is derived from the original ground and its permitted weak radial witness.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TfcTf000.P2Fractional

open OriginalPositiveInverse RadialBoundary

def plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  fun x => (quadraticGroundRepresentative (params := params) w x) ^ 2

theorem plasmaDensity_continuous {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Continuous (plasmaDensity (params := params) w) :=
  (ground_canonical_p_eq_two w hu hp2).2.1.pow 2

theorem plasmaDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ plasmaDensity (params := params) w x := sq_nonneg _

theorem plasmaDensity_zero_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    plasmaDensity (params := params) w x = 0 := by
  have hn : x ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right] using not_lt.mpr hx
  simp only [plasmaDensity, quadraticGroundRepresentative, indicator_of_notMem hn,
    Pi.zero_apply, zero_pow two_ne_zero]

theorem plasmaDensity_hasCompactSupport {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : HasCompactSupport (plasmaDensity (params := params) w) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space params.N) w.supportRadius)
  intro x hx
  have hn : w.supportRadius < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact plasmaDensity_zero_exterior w hn.le

theorem plasmaDensity_eq_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    plasmaDensity (params := params) w x =
      max (potential params u x - 1) 0 ^ plasmaExponent params.q :=
  ground_canonical_square_eq_positivePart w hu hp2 x

theorem original_density_ae_plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N] plasmaDensity (params := params) w := by
  filter_upwards [(ground_canonical_p_eq_two w hu hp2).1] with x hx
  change |u x| ^ params.p = (quadraticGroundRepresentative (params := params) w x) ^ 2
  rw [hp2, Real.rpow_two, sq_abs, hx]

theorem plasmaDensity_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Integrable (plasmaDensity (params := params) w) (lebesgue params.N) :=
  (hu.isSolution.density_integrable hu.isAdmissible).congr
    (original_density_ae_plasmaDensity w hu hp2)

theorem plasmaDensity_pointwise_bound {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖plasmaDensity (params := params) w x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (plasmaDensity_hasCompactSupport (params := params) w).exists_bound_of_continuous
    (plasmaDensity_continuous w hu hp2)
  exact ⟨K, le_trans (norm_nonneg _) (hK 0), hK⟩

theorem plasmaDensity_memLp_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    MemLp (plasmaDensity (params := params) w) 2 (lebesgue params.N) := by
  have hc := plasmaDensity_continuous w hu hp2
  have hi := plasmaDensity_integrable w hu hp2
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp2
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply (hi.norm.const_mul K).mono' (hc.pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖plasmaDensity (params := params) w x ^ 2‖ ≤
    K * ‖plasmaDensity (params := params) w x‖
  rw [norm_pow]
  have hn := norm_nonneg (plasmaDensity (params := params) w x)
  nlinarith [hb x]

theorem plasmaDensity_integral_pos {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < ∫ x, plasmaDensity (params := params) w x ∂lebesgue params.N := by
  rw [← integral_congr_ae (original_density_ae_plasmaDensity w hu hp2)]
  exact hu.isSolution.density_integral_pos hu.isAdmissible

theorem plasmaDensity_pos_at_origin {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < plasmaDensity (params := params) w 0 := by
  have hpos : 0 < quadraticGroundRepresentative (params := params) w 0 :=
    ((ground_canonical_p_eq_two w hu hp2).2.2.1 0).mpr
      (by simpa only [norm_zero] using (ground_support_p_eq_two w hu hp2).1)
  exact sq_pos_of_pos hpos

theorem ground_potential_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y :=
  TfcTf000.P2Mass.original_potential_same_norm hu.isSolution hu.isAdmissible w hxy

theorem ground_potential_row_plasmaDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    Integrable (fun z => rieszKernel params.N params.alpha (x - z) *
      plasmaDensity (params := params) w z) (lebesgue params.N) := by
  apply (hu.isSolution.potential_row_integrable hu.isAdmissible x).congr
  filter_upwards [original_density_ae_plasmaDensity w hu hp2] with z hz
  rw [hz]

theorem ground_potential_eq_plasmaDensity_convolution {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) (x : Space params.N) :
    potential params u x =
      ∫ z, rieszKernel params.N params.alpha (x - z) *
        plasmaDensity (params := params) w z ∂lebesgue params.N := by
  apply integral_congr_ae
  filter_upwards [original_density_ae_plasmaDensity w hu hp2] with z hz
  rw [hz]

/-- Positivity and the true radial comparison produce a GLOBAL potential bound. -/
theorem ground_potential_bound_by_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    ‖potential params u x‖ ≤ potential params u 0 := by
  rw [Real.norm_eq_abs, abs_of_pos (hu.isSolution.potential_pos hu.isAdmissible x)]
  by_cases hx : x = 0
  · rw [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let theta : Space params.N := ‖x‖⁻¹ • x
    have htheta : ‖theta‖ = 1 := by
      simp only [theta, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
      exact inv_mul_cancel₀ hxpos.ne'
    have hxray : ‖x‖ • theta = x := by
      dsimp [theta]
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    have hlt := (TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta)
      (show (0 : ℝ) ∈ Ici 0 from (show (0 : ℝ) ≤ 0 from le_rfl))
      (show ‖x‖ ∈ Ici 0 from norm_nonneg x) hxpos
    simpa only [zero_smul, hxray] using hlt.le

end TfcTf000.P2Fractional
end
end
