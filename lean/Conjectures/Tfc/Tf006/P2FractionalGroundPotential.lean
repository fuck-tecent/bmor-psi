import Conjectures.Tfc.Tf006.P2FractionalParameters
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf006.P2MassPotentialOrder
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual exterior threshold and global plasma density

F044 / TF006, original consumer-proof Sections 1--3. The full original real
own-P IsGroundState is retained. Exterior thresholds are proved from the
already paid strict potential order and the actual support sphere value.
The representative is then identified with the GLOBAL positive-part inverse,
not only the inverse on the positive ball. No fractional inversion, Poisson
extension, Hamiltonian comparison or uniqueness is claimed here.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TfcTf000.P2Fractional

open OriginalPositiveInverse RadialBoundary

theorem ground_potential_lt_one_outside {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : w.supportRadius < ‖x‖) :
    potential params u x < 1 := by
  have hs := ground_support_p_eq_two w hu hp2
  have hR : 0 < w.supportRadius := hs.1
  have hxpos : 0 < ‖x‖ := lt_trans hR hx
  let theta : Space params.N := ‖x‖⁻¹ • x
  have htheta : ‖theta‖ = 1 := by
    simp only [theta, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos]
    exact inv_mul_cancel₀ hxpos.ne'
  have hxray : ‖x‖ • theta = x := by
    dsimp [theta]
    rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hboundary : potential params u (w.supportRadius • theta) = 1 := by
    apply hs.2.2.2.2.2
    rw [norm_smul, htheta, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hlt := (TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta)
    (show w.supportRadius ∈ Ici 0 from hR.le)
    (show ‖x‖ ∈ Ici 0 from norm_nonneg x) hx
  change potential params u (‖x‖ • theta) <
    potential params u (w.supportRadius • theta) at hlt
  rwa [hxray, hboundary] at hlt

theorem ground_potential_le_one_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    potential params u x ≤ 1 := by
  by_cases hlt : w.supportRadius < ‖x‖
  · exact (ground_potential_lt_one_outside w hu hp2 hlt).le
  · have heq : ‖x‖ = w.supportRadius := le_antisymm (le_of_not_gt hlt) hx
    exact (ground_support_p_eq_two w hu hp2).2.2.2.2.2 x heq |>.le

theorem ground_potential_gt_one_iff {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    1 < potential params u x ↔ ‖x‖ < w.supportRadius := by
  constructor
  · intro hx
    apply lt_of_not_ge
    intro hn
    exact not_le_of_gt hx (ground_potential_le_one_exterior w hu hp2 hn)
  · exact ground_potential_gt_one_p_eq_two w hu hp2

/-- The indicator in the frozen canonical representative is now removed by
the proved exterior potential inequality. -/
theorem ground_canonical_eq_global_inverse {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    quadraticGroundRepresentative (params := params) w =
      fun x => quadraticInverse params.q (potential params u x) := by
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · exact Set.indicator_of_mem hx _
  · have hn : w.supportRadius ≤ ‖x‖ := by
      have : ¬ ‖x‖ < w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt this
    have hpot := ground_potential_le_one_exterior w hu hp2 hn
    have hzero : max (potential params u x - 1) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hpot)
    have hexp : (params.q - 2)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
    simp only [quadraticGroundRepresentative, Set.indicator_of_notMem hx,
      Pi.zero_apply, quadraticInverse, hzero, Real.zero_rpow hexp]

theorem ground_ae_global_inverse {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    u =ᵐ[lebesgue params.N] fun x => quadraticInverse params.q (potential params u x) := by
  rw [← ground_canonical_eq_global_inverse w hu hp2]
  exact (ground_canonical_p_eq_two w hu hp2).1

theorem ground_canonical_nonnegative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  rw [ground_canonical_eq_global_inverse w hu hp2]
  exact Real.rpow_nonneg (le_max_right _ _) _

/-- The actual density square is the arbitrary REAL plasma power. -/
theorem ground_canonical_square_eq_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (x : Space params.N) :
    (quadraticGroundRepresentative (params := params) w x) ^ 2 =
      max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
  rw [ground_canonical_eq_global_inverse w hu hp2]
  unfold quadraticInverse
  calc
    (max (potential params u x - 1) 0 ^ (params.q - 2)⁻¹) ^ 2 =
        (max (potential params u x - 1) 0 ^ (params.q - 2)⁻¹) ^ (2 : ℝ) :=
      (Real.rpow_two _).symm
    _ = max (potential params u x - 1) 0 ^ ((params.q - 2)⁻¹ * (2 : ℝ)) :=
      (Real.rpow_mul (le_max_right _ _) _ _).symm
    _ = max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
      congr 1
      unfold plasmaExponent
      rw [div_eq_mul_inv]
      ring

theorem ground_density_ae_positivePart {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N]
      fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q := by
  filter_upwards [(ground_canonical_p_eq_two w hu hp2).1] with x hx
  change |u x| ^ params.p = _
  rw [hp2, Real.rpow_two, sq_abs, hx]
  exact ground_canonical_square_eq_positivePart w hu hp2 x

theorem ground_positivePart_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    Integrable (fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q)
      (lebesgue params.N) :=
  (hu.isSolution.density_integrable hu.isAdmissible).congr
    (ground_density_ae_positivePart w hu hp2)

theorem ground_positivePart_memLp_top {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    MemLp (fun x => max (potential params u x - 1) 0 ^ plasmaExponent params.q)
      ∞ (lebesgue params.N) :=
  (memLp_congr_ae (ground_density_ae_positivePart w hu hp2)).1
    (hu.isSolution.density_memLp_top hu.isAdmissible)

end TfcTf000.P2Fractional
