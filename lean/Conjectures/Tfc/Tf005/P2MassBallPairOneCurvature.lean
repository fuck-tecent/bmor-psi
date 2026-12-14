import Conjectures.Tfc.Tf005.P2MassBallPairOne
import Conjectures.Tfc.Tf005.P2MassBallRadiusCalculus
import Conjectures.Tfc.Tf005.P2MassBallCurvature

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
    ((hR.mul hr).const_mul 4) (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (mul_ne_zero hR0.ne' hr0.ne'))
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
