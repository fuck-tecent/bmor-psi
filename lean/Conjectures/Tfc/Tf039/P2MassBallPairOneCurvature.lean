import Conjectures.Tfc.Tf039.P2MassBallCurvature
import Conjectures.Tfc.Tf039.P2MassBallPairTail
import Conjectures.Tfc.Tf039.P2MassBallRadiusCalculus
import Conjectures.Tfc.Tf039.P2MassCapModelCalculus

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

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
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Literal dimension-one time Hessian on the open lens

The interaction is the actual normalized product measure. The proved scalar
interval geometry identifies it with (R+r-1)^2/(4Rr) only on a genuine lens
neighborhood. The radii are the actual affine-input ballRadius functions.
Their proved derivatives, with physical slopes c1*(a1-a0), give the literal
first time derivative and the derivative of that derivative. The resulting
physical coefficient is K=1/2, and positivity uses the already proved Heron
quadratic algebra only after that identification. No derivative/Hessian
premise, global convexity, Riesz strictness, or final uniqueness is assumed.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def oneAffineRadius (a0 a1 t : ℝ) : ℝ :=
  ballRadius 1 ((1 - t) * a0 + t * a1)

def oneAffineBallPair (a0 a1 b0 b1 t : ℝ) : ℝ :=
  ballPairInteraction 1 (oneAffineRadius a0 a1 t) (oneAffineRadius b0 b1 t)

def oneAffineBallPairFirstGradient (a0 a1 b0 b1 t : ℝ) : ℝ :=
  let R := oneAffineRadius a0 a1 t
  let r := oneAffineRadius b0 b1 t
  let alpha := unitBallMass 1 * (a1 - a0)
  let beta := unitBallMass 1 * (b1 - b0)
  (-alpha / 4) * ((R ^ 2 - (r - 1) ^ 2) / r) +
    (-beta / 4) * ((r ^ 2 - (R - 1) ^ 2) / R)

private theorem oneAffine_lens_eventually {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |oneAffineRadius b0 b1 t - 1| < oneAffineRadius a0 a1 t)
    (hupp : oneAffineRadius a0 a1 t < oneAffineRadius b0 b1 t + 1) :
    ∀ᶠ s in 𝓝 t, 0 < (1 - s) * a0 + s * a1 ∧
      0 < (1 - s) * b0 + s * b1 ∧
      |oneAffineRadius b0 b1 s - 1| < oneAffineRadius a0 a1 s ∧
      oneAffineRadius a0 a1 s < oneAffineRadius b0 b1 s + 1 := by
  have hA : ContinuousAt (fun s : ℝ => (1 - s) * a0 + s * a1) t := by fun_prop
  have hB : ContinuousAt (fun s : ℝ => (1 - s) * b0 + s * b1) t := by fun_prop
  have hR := ballRadius_affine_hasDerivAt (N := 1) (by decide) ha
  have hr := ballRadius_affine_hasDerivAt (N := 1) (by decide) hb
  let U : Set (ℝ × ℝ) := {z | |z.2 - 1| < z.1 ∧ z.1 < z.2 + 1}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_snd.add continuous_const))
  have htheta := hR.continuousAt.prodMk hr.continuousAt
  filter_upwards [hA.tendsto.eventually (eventually_gt_nhds ha),
    hB.tendsto.eventually (eventually_gt_nhds hb),
    htheta.tendsto.eventually (hU.mem_nhds ⟨hlow, hupp⟩)] with s hsA hsB hsU
  exact ⟨hsA, hsB, hsU.1, hsU.2⟩

theorem oneAffineBallPair_hasDerivAt {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |oneAffineRadius b0 b1 t - 1| < oneAffineRadius a0 a1 t)
    (hupp : oneAffineRadius a0 a1 t < oneAffineRadius b0 b1 t + 1) :
    HasDerivAt (oneAffineBallPair a0 a1 b0 b1)
      (oneAffineBallPairFirstGradient a0 a1 b0 b1 t) t := by
  let R := oneAffineRadius a0 a1
  let r := oneAffineRadius b0 b1
  let alpha := unitBallMass 1 * (a1 - a0)
  let beta := unitBallMass 1 * (b1 - b0)
  have hR0 : 0 < R t := ballRadius_pos ha
  have hr0 : 0 < r t := ballRadius_pos hb
  have hR : HasDerivAt R (-alpha * R t ^ 2) t := by
    change HasDerivAt (fun s => ballRadius 1 ((1 - s) * a0 + s * a1))
      (-(unitBallMass 1 * (a1 - a0)) * ballRadius 1 ((1 - t) * a0 + t * a1) ^ 2) t
    simpa only [Nat.cast_one, div_one, show (1 + 1 : ℕ) = 2 by decide] using
      ballRadius_affine_hasDerivAt (N := 1) (by decide) ha
  have hr : HasDerivAt r (-beta * r t ^ 2) t := by
    change HasDerivAt (fun s => ballRadius 1 ((1 - s) * b0 + s * b1))
      (-(unitBallMass 1 * (b1 - b0)) * ballRadius 1 ((1 - t) * b0 + t * b1) ^ 2) t
    simpa only [Nat.cast_one, div_one, show (1 + 1 : ℕ) = 2 by decide] using
      ballRadius_affine_hasDerivAt (N := 1) (by decide) hb
  have hmodel := (((hR.add hr).sub_const 1).pow 2).div
    ((hR.mul hr).const_mul 4) (mul_ne_zero (by norm_num) (mul_ne_zero hR0.ne' hr0.ne'))
  have heq : oneAffineBallPair a0 a1 b0 b1 =ᶠ[𝓝 t]
      (fun s => (R s + r s - 1) ^ 2 / (4 * (R s * r s))) := by
    filter_upwards [oneAffine_lens_eventually ha hb hlow hupp] with s hs
    have hRs : 0 < R s := ballRadius_pos hs.1
    have hrs : 0 < r s := ballRadius_pos hs.2.1
    change ballPairInteraction 1 (R s) (r s) = _
    simpa only [mul_assoc] using
      ballPairInteraction_one_eq_lens hRs hrs hs.2.2.1 hs.2.2.2
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply,
    Nat.cast_one, Nat.cast_ofNat, div_one, one_mul, mul_one, pow_one]
  change
    (2 * (R t + r t - 1) * (-alpha * R t ^ 2 + -beta * r t ^ 2) * (4 * (R t * r t)) -
      (R t + r t - 1) ^ 2 * (4 * (-alpha * R t ^ 2 * r t + R t * (-beta * r t ^ 2)))) /
        (4 * (R t * r t)) ^ 2 =
      (-alpha / 4) * ((R t ^ 2 - (r t - 1) ^ 2) / r t) +
        (-beta / 4) * ((r t ^ 2 - (R t - 1) ^ 2) / R t)
  field_simp [hR0.ne', hr0.ne'] <;> ring

theorem oneAffineBallPair_deriv_hasDerivAt {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |oneAffineRadius b0 b1 t - 1| < oneAffineRadius a0 a1 t)
    (hupp : oneAffineRadius a0 a1 t < oneAffineRadius b0 b1 t + 1) :
    HasDerivAt (fun s => deriv (oneAffineBallPair a0 a1 b0 b1) s)
      (ballHessianA 1 (oneAffineRadius a0 a1 t) (oneAffineRadius b0 b1 t) (1 / 2) *
          (unitBallMass 1 * (a1 - a0)) ^ 2 +
        2 * ballHessianCross 1 (oneAffineRadius a0 a1 t) (oneAffineRadius b0 b1 t) (1 / 2) *
          (unitBallMass 1 * (a1 - a0)) * (unitBallMass 1 * (b1 - b0)) +
        ballHessianB 1 (oneAffineRadius a0 a1 t) (oneAffineRadius b0 b1 t) (1 / 2) *
          (unitBallMass 1 * (b1 - b0)) ^ 2) t := by
  let R := oneAffineRadius a0 a1
  let r := oneAffineRadius b0 b1
  let alpha := unitBallMass 1 * (a1 - a0)
  let beta := unitBallMass 1 * (b1 - b0)
  have hR0 : 0 < R t := ballRadius_pos ha
  have hr0 : 0 < r t := ballRadius_pos hb
  have hR : HasDerivAt R (-alpha * R t ^ 2) t := by
    change HasDerivAt (fun s => ballRadius 1 ((1 - s) * a0 + s * a1))
      (-(unitBallMass 1 * (a1 - a0)) * ballRadius 1 ((1 - t) * a0 + t * a1) ^ 2) t
    simpa only [Nat.cast_one, div_one, show (1 + 1 : ℕ) = 2 by decide] using
      ballRadius_affine_hasDerivAt (N := 1) (by decide) ha
  have hr : HasDerivAt r (-beta * r t ^ 2) t := by
    change HasDerivAt (fun s => ballRadius 1 ((1 - s) * b0 + s * b1))
      (-(unitBallMass 1 * (b1 - b0)) * ballRadius 1 ((1 - t) * b0 + t * b1) ^ 2) t
    simpa only [Nat.cast_one, div_one, show (1 + 1 : ℕ) = 2 by decide] using
      ballRadius_affine_hasDerivAt (N := 1) (by decide) hb
  have hnumR := (hR.pow 2).sub ((hr.sub_const 1).pow 2)
  have hnumr := (hr.pow 2).sub ((hR.sub_const 1).pow 2)
  have hmodel := ((hnumR.div hr hr0.ne').const_mul (-alpha / 4)).add
    ((hnumr.div hR hR0.ne').const_mul (-beta / 4))
  have heq : (fun s => deriv (oneAffineBallPair a0 a1 b0 b1) s) =ᶠ[𝓝 t]
      (oneAffineBallPairFirstGradient a0 a1 b0 b1) := by
    filter_upwards [oneAffine_lens_eventually ha hb hlow hupp] with s hs
    exact (oneAffineBallPair_hasDerivAt hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).deriv
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply,
    Nat.cast_one, Nat.cast_ofNat, div_one, one_mul, mul_one, pow_one]
  change
    (-alpha / 4) * (((2 * R t * (-alpha * R t ^ 2) -
        2 * (r t - 1) * (-beta * r t ^ 2)) * r t -
        (R t ^ 2 - (r t - 1) ^ 2) * (-beta * r t ^ 2)) / r t ^ 2) +
      (-beta / 4) * (((2 * r t * (-beta * r t ^ 2) -
        2 * (R t - 1) * (-alpha * R t ^ 2)) * R t -
        (r t ^ 2 - (R t - 1) ^ 2) * (-alpha * R t ^ 2)) / R t ^ 2) =
      ballHessianA 1 (R t) (r t) (1 / 2) * alpha ^ 2 +
        2 * ballHessianCross 1 (R t) (r t) (1 / 2) * alpha * beta +
        ballHessianB 1 (R t) (r t) (1 / 2) * beta ^ 2
  norm_num [ballHessianA, ballHessianCross, ballHessianB, curvatureFactor,
    Real.rpow_two]
  field_simp [hR0.ne', hr0.ne'] <;> ring

theorem oneAffineBallPair_second_deriv_pos {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |oneAffineRadius b0 b1 t - 1| < oneAffineRadius a0 a1 t)
    (hupp : oneAffineRadius a0 a1 t < oneAffineRadius b0 b1 t + 1)
    (hchange : a1 ≠ a0 ∨ b1 ≠ b0) :
    0 < deriv (fun s => deriv (oneAffineBallPair a0 a1 b0 b1) s) t := by
  have hR0 : 0 < oneAffineRadius a0 a1 t := ballRadius_pos ha
  have hr0 : 0 < oneAffineRadius b0 b1 t := ballRadius_pos hb
  have hlow' := abs_lt.mp hlow
  have hdiff : |oneAffineRadius a0 a1 t - oneAffineRadius b0 b1 t| < 1 :=
    abs_lt.mpr ⟨by linarith [hlow'.2], by linarith⟩
  have hsum : 1 < oneAffineRadius a0 a1 t + oneAffineRadius b0 b1 t := by
    linarith [hlow'.1]
  have hvec : unitBallMass 1 * (a1 - a0) ≠ 0 ∨ unitBallMass 1 * (b1 - b0) ≠ 0 :=
    hchange.imp
      (fun h => mul_ne_zero (unitBallMass_pos 1).ne' (sub_ne_zero.mpr h))
      (fun h => mul_ne_zero (unitBallMass_pos 1).ne' (sub_ne_zero.mpr h))
  rw [(oneAffineBallPair_deriv_hasDerivAt ha hb hlow hupp).deriv]
  exact ballHessian_positive 1 hR0 hr0 (by norm_num) hdiff hsum hvec

end TfcTf000.P2Mass
end
end
