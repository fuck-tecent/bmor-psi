import Conjectures.Tfc.Tf005.P2MassBallPairTail
import Conjectures.Tfc.Tf005.P2MassCapModelCalculus

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine ambient dimension-one ball geometry

The zero-dimensional slice retains its actual indicator. Finite indicator
Fubini and the genuine volume-preserving coordinate split give the scalar
interval-intersection length. This derives c_1=2*c_0, the true cap model on
the open lens, and the actual normalized one-dimensional ball-pair function.
No zero-radius 0^0 volume formula or presumed one-dimensional interaction
is used. Global convexity and the inverse-volume time Hessian remain separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem coordinateInsert_zero_norm (s : ℝ) :
    ‖coordinateInsert 0 s (0 : Space 0)‖ = |s| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg s)).mp
  rw [sq_abs]
  simpa using coordinateInsert_norm_sq 0 s (0 : Space 0)

theorem ballCapVolume_one_eq_length {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (d : ℝ) :
    ballCapVolume 0 r R d = unitBallMass 0 *
      max 0 (min r (d + R) - max (-r) (d - R)) := by
  let S := Metric.ball (0 : Space 1) r ∩ Metric.ball (coordinateInsert 0 d 0) R
  let T := Ioo (-r) r ∩ Ioo (d - R) (d + R)
  have hSm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hTm : MeasurableSet T := measurableSet_Ioo.inter measurableSet_Ioo
  have hSf : lebesgue 1 S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) (lebesgue 1) :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSf)
  have he := coordinateSplit_measurePreserving 0
  have hprod : Integrable (fun z : ℝ × Space 0 =>
      S.indicator (fun _ => (1 : ℝ)) ((coordinateSplit 0).symm z))
      ((volume : Measure ℝ).prod (lebesgue 0)) :=
    (he.symm.integrable_comp_emb (coordinateSplit 0).symm.measurableEmbedding).mpr hi
  have hball0 : Metric.ball (0 : Space 0) 1 = univ := by
    ext y
    have hy : y = 0 := Subsingleton.elim _ _
    simp [hy]
  have hc0 : (lebesgue 0).real univ = unitBallMass 0 := by
    rw [unitBallMass, hball0]
  have hrow (s : ℝ) :
      (∫ y : Space 0, S.indicator (fun _ => (1 : ℝ)) (coordinateInsert 0 s y)
        ∂lebesgue 0) = unitBallMass 0 * T.indicator (fun _ => (1 : ℝ)) s := by
    have hconst : (fun y : Space 0 =>
        S.indicator (fun _ => (1 : ℝ)) (coordinateInsert 0 s y)) =
        (fun _ : Space 0 => S.indicator (fun _ => (1 : ℝ))
          (coordinateInsert 0 s (0 : Space 0))) := by
      funext y
      rw [show y = (0 : Space 0) from Subsingleton.elim _ _]
    rw [hconst, integral_const, hc0, smul_eq_mul]
    have hm : coordinateInsert 0 s (0 : Space 0) ∈ S ↔ s ∈ T := by
      simp only [S, T, mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
        coordinateInsert_sub_axis, coordinateInsert_zero_norm, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ <;>
        exact ⟨⟨ha, hb⟩, ⟨by linarith, by linarith⟩⟩
    by_cases hs : s ∈ T
    · rw [indicator_of_mem (hm.mpr hs), indicator_of_mem hs]
    · have hnot : coordinateInsert 0 s (0 : Space 0) ∉ S := fun h => hs (hm.mp h)
      rw [indicator_of_notMem hnot, indicator_of_notMem hs]
  calc
    ballCapVolume 0 r R d = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂lebesgue 1 :=
      (integral_indicator_one hSm).symm
    _ = ∫ z : ℝ × Space 0, S.indicator (fun _ => (1 : ℝ)) ((coordinateSplit 0).symm z)
        ∂((volume : Measure ℝ).prod (lebesgue 0)) := (he.symm.integral_comp' _).symm
    _ = ∫ s : ℝ, ∫ y : Space 0,
        S.indicator (fun _ => (1 : ℝ)) (coordinateInsert 0 s y) ∂lebesgue 0 := by
      rw [integral_prod _ hprod]
      simp only [coordinateSplit_symm_apply]
    _ = ∫ s : ℝ, unitBallMass 0 * T.indicator (fun _ => (1 : ℝ)) s :=
      integral_congr_ae (Eventually.of_forall hrow)
    _ = unitBallMass 0 * (volume : Measure ℝ).real T := by
      rw [integral_const_mul]
      change unitBallMass 0 * (∫ s : ℝ, T.indicator (1 : ℝ → ℝ) s) = _
      rw [integral_indicator_one hTm]
    _ = _ := by
      dsimp only [T]
      rw [Ioo_inter_Ioo]
      change unitBallMass 0 * (volume : Measure ℝ).real
        (Ioo (max (-r) (d - R)) (min r (d + R))) = _
      simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal']
      rw [max_comm (min r (d + R) - max (-r) (d - R)) (0 : ℝ)]

theorem unitBallMass_one_eq_two_mul_zero : unitBallMass 1 = 2 * unitBallMass 0 := by
  have haxis : coordinateInsert 0 0 (0 : Space 0) = 0 :=
    norm_eq_zero.mp (by simpa using coordinateInsert_zero_norm 0)
  have heq : ballCapVolume 0 1 1 0 = unitBallMass 1 := by
    unfold ballCapVolume unitBallMass
    rw [haxis, inter_self]
  have h := ballCapVolume_one_eq_length (r := (1 : ℝ)) (R := (1 : ℝ))
    zero_lt_one zero_lt_one 0
  rw [heq] at h
  norm_num at h
  nlinarith only [h]

theorem ballCapVolume_one_eq_lens {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hlow : |r - 1| < d) (hupp : d < r + 1) :
    ballCapVolume 0 r 1 d = unitBallMass 0 * (r + 1 - d) := by
  have h := abs_lt.mp hlow
  rw [ballCapVolume_one_eq_length hr zero_lt_one d,
    min_eq_left (show r ≤ d + 1 by linarith [h.2]),
    max_eq_right (show -r ≤ d - 1 by linarith [h.1]),
    max_eq_right (show 0 ≤ r - (d - 1) by linarith)]
  congr 1
  ring

theorem capFormula_zero_eq_linear {r d : ℝ} (hr : r ≠ 0) :
    capFormula 0 r d = unitBallMass 0 * (r + 1 - d) := by
  simp only [capFormula, capPrimitive, Nat.cast_zero, zero_div, Real.rpow_zero,
    Nat.zero_add, pow_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  field_simp [hr] <;> ring

theorem ballCapVolume_one_eq_model {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hlow : |r - 1| < d) (hupp : d < r + 1) :
    ballCapVolume 0 r 1 d = capFormula 0 r d := by
  rw [ballCapVolume_one_eq_lens hr hd hlow hupp, capFormula_zero_eq_linear hr.ne']

theorem ballCapVolume_one_hasDerivAt_radius {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hlow : |r - 1| < d) (hupp : d < r + 1) :
    HasDerivAt (fun t => ballCapVolume 0 t 1 d) (unitBallMass 0) r := by
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  have heq : (fun t => ballCapVolume 0 t 1 d) =ᶠ[𝓝 r]
      (fun t => unitBallMass 0 * (t + 1 - d)) := by
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    exact ballCapVolume_one_eq_lens ht hd htl htu
  have h := (((hasDerivAt_id r).add_const 1).sub_const d).const_mul (unitBallMass 0)
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  simp only [mul_one]

theorem ballCapVolume_one_hasDerivAt_distance {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hlow : |r - 1| < d) (hupp : d < r + 1) :
    HasDerivAt (ballCapVolume 0 r 1) (-unitBallMass 0) d := by
  have heq : ballCapVolume 0 r 1 =ᶠ[𝓝 d]
      (fun t => unitBallMass 0 * (r + 1 - t)) := by
    filter_upwards [eventually_gt_nhds hd, eventually_gt_nhds hlow,
      eventually_lt_nhds hupp] with t ht htl htu
    exact ballCapVolume_one_eq_lens hr ht htl htu
  have h := ((hasDerivAt_id d).const_sub (r + 1)).const_mul (unitBallMass 0)
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  simp only [mul_neg_one]

theorem exteriorCapPrimitive_zero_eq_lens {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    exteriorCapPrimitive 0 r R = unitBallMass 0 / 2 * (r + 1 - R) ^ 2 := by
  have heq : exteriorCapPrimitive 0 r R =
      ∫ s in R..(r + 1), unitBallMass 0 * (r + 1 - s) := by
    unfold exteriorCapPrimitive
    rw [intervalIntegral.integral_of_le hupp.le, intervalIntegral.integral_of_le hupp.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp only [pow_zero, one_mul,
      ballCapVolume_one_eq_lens hr (hR.trans hs.1) (hlow.trans hs.1) hs.2]
  let F : ℝ → ℝ := fun s => -(unitBallMass 0 / 2) * (r + 1 - s) ^ 2
  have hF : ContinuousOn F (Icc R (r + 1)) := by unfold F; fun_prop
  have hD (s : ℝ) : HasDerivAt F (unitBallMass 0 * (r + 1 - s)) s := by
    have h := (((hasDerivAt_id s).const_sub (r + 1)).pow 2).const_mul (-(unitBallMass 0 / 2))
    apply h.congr_deriv
    simp only [id_eq, Nat.cast_ofNat, Nat.add_sub_cancel, pow_one]
    ring
  have hI : IntervalIntegrable (fun s : ℝ => unitBallMass 0 * (r + 1 - s))
      volume R (r + 1) := (by fun_prop : Continuous (fun s : ℝ =>
        unitBallMass 0 * (r + 1 - s))).intervalIntegrable R (r + 1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hupp.le hF
    (fun s _ => hD s) hI
  rw [heq, hFTC]
  dsimp only [F]
  ring

theorem ballPairInteraction_one_eq_lens {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ballPairInteraction 1 R r = (R + r - 1) ^ 2 / (4 * R * r) := by
  rw [ballPairInteraction_eq_exteriorCap (N := 0) hR hr hupp,
    exteriorCapPrimitive_zero_eq_lens hR hr hlow hupp, unitBallMass_one_eq_two_mul_zero]
  simp only [Nat.zero_add, Nat.cast_one, pow_one]
  field_simp [(unitBallMass_pos 0).ne', hR.ne', hr.ne'] <;> ring

end TfcTf000.P2Mass
