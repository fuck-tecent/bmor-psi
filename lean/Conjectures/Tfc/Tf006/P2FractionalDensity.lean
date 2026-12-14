import Conjectures.Tfc.Tf006.P2FractionalGroundPotential
import Conjectures.Tfc.Tf006.P2MassGroundHeight
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
