import Conjectures.Tfc.Tf039.P2MassBallCurvature
import Conjectures.Tfc.Tf039.P2MassBallPairContinuity
import Conjectures.Tfc.Tf039.P2MassBallPairMixed
import Conjectures.Tfc.Tf039.P2MassBallRadiusCalculus

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# The actual higher-dimensional inverse-volume time Hessian

Ambient dimension is n=N+1, with N>=1 in the actual cap derivative consumers.
The physical unscaled K=n*c_N/(2^N*c_n) is derived from the checked actual U/V
identities. For A(R,r)=R^(n+1)*literal I_R(R,r), its actual partials are U/r^(n+1)
and V/r^(n+1). Their explicit continuous coefficients give genuine joint/path
calculus. Differentiating the actual first time derivative along the actual
affine-input inverse-volume radii yields the physical quadratic divided by n^2.
Only after this identity is proved is the positive Heron algebra applied.
Dimension one has its separate actual consumer. No Hessian/derivative premise,
global convexity, singular Riesz strictness or full uniqueness is assumed.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def physicalBallPairCoefficient (N : ℕ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) * unitBallMass N /
    ((2 : ℝ) ^ N * unitBallMass (N + 1))

def physicalBallPairU (N : ℕ) (R r : ℝ) : ℝ :=
  physicalBallPairCoefficient N * R * r * ballPairHeron R r ^ ((N : ℝ) / 2)

def physicalBallPairV (N : ℕ) (R r : ℝ) : ℝ :=
  -physicalBallPairCoefficient N / 2 * (R ^ 2 + r ^ 2 - 1) *
    ballPairHeron R r ^ ((N : ℝ) / 2)

def ballPairScaledRadiusGradient (N : ℕ) (R r : ℝ) : ℝ :=
  R ^ (N + 2) * deriv (fun u => ballPairInteraction (N + 1) u r) R

theorem physicalBallPairCoefficient_pos (N : ℕ) : 0 < physicalBallPairCoefficient N := by
  unfold physicalBallPairCoefficient
  exact div_pos (mul_pos (by positivity) (unitBallMass_pos N))
    (mul_pos (by positivity) (unitBallMass_pos (N + 1)))

theorem physicalBallPairU_symm (N : ℕ) (R r : ℝ) :
    physicalBallPairU N R r = physicalBallPairU N r R := by
  have hs : ballPairHeron R r = ballPairHeron r R := by unfold ballPairHeron; ring
  unfold physicalBallPairU
  rw [hs]
  ring

theorem physicalBallPairV_symm (N : ℕ) (R r : ℝ) :
    physicalBallPairV N R r = physicalBallPairV N r R := by
  have hs : ballPairHeron R r = ballPairHeron r R := by unfold ballPairHeron; ring
  unfold physicalBallPairV
  rw [hs]
  ring

theorem ballPairMixedGradient_eq_physicalV {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ballPairMixedGradient N R r = physicalBallPairV N R r := by
  rw [ballPairMixedGradient_eq_Heron hN hR hr hlow hupp]
  unfold physicalBallPairV physicalBallPairCoefficient
  rw [pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', show (2 : ℝ) ^ N ≠ 0 by positivity]

theorem ballPairScaledRadiusGradient_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun s => ballPairScaledRadiusGradient N s r)
      (physicalBallPairU N R r / r ^ (N + 2)) R := by
  have h := (ballPairWeightedRadiusGradient_hasDerivAt_Heron hN hR hr hlow hupp).div_const
    (r ^ (N + 2))
  have heq : (fun s => ballPairScaledRadiusGradient N s r) =
      (fun s => ballPairWeightedRadiusGradient N r s / r ^ (N + 2)) := by
    funext s
    unfold ballPairScaledRadiusGradient ballPairWeightedRadiusGradient
    field_simp [pow_ne_zero (N + 2) hr.ne'] <;> ring
  apply (h.congr_of_eventuallyEq (Eventually.of_forall (congrFun heq))).congr_deriv
  rfl

theorem ballPairScaledRadiusGradient_hasDerivAt_secondRadius {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairScaledRadiusGradient N R)
      (physicalBallPairV N R r / r ^ (N + 2)) r := by
  have hm := ballPairInteraction_radius_deriv_hasDerivAt hN hR hr hlow hupp
  apply (hm.const_mul (R ^ (N + 2))).congr_deriv
  rw [← ballPairMixedGradient_eq_physicalV hN hR hr hlow hupp,
    ballPairMixedGradient, hm.deriv]
  field_simp [pow_ne_zero (N + 2) hr.ne'] <;> ring

private theorem scalar_partials_strictFDerivAt (f g₁ g₂ : ℝ → ℝ → ℝ) (x y : ℝ)
    (d₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y),
      HasDerivAt (fun t => f t z.2) (g₁ z.1 z.2) z.1)
    (d₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y), HasDerivAt (f z.1) (g₂ z.1 z.2) z.2)
    (c₁ : ContinuousAt (fun z : ℝ × ℝ => g₁ z.1 z.2) (x, y))
    (c₂ : ContinuousAt (fun z : ℝ × ℝ => g₂ z.1 z.2) (x, y)) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => f z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (g₁ x y)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (g₂ x y))) (x, y) := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y =>
    ContinuousLinearMap.toSpanSingleton ℝ (g₁ x y)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y =>
    ContinuousLinearMap.toSpanSingleton ℝ (g₂ x y)
  have df₁ : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt (fun t => f t z.2)
      (f₁ z.1 z.2) z.1 := by
    filter_upwards [d₁] with z hz
    exact hz.hasFDerivAt
  have df₂ : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt (f z.1) (f₂ z.1 z.2) z.2 := by
    filter_upwards [d₂] with z hz
    exact hz.hasFDerivAt
  have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (x, y) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp c₁
  have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (x, y) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp c₂
  have hraw := hasStrictFDerivAt_uncurry_coprod
    (u := (x, y)) (f := f) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
    Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      HasFDerivAtFilter.isLittleOTVS hraw

theorem ballPairScaledRadiusGradient_joint_hasStrictFDerivAt {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => ballPairScaledRadiusGradient N z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (physicalBallPairU N R r / r ^ (N + 2))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (physicalBallPairV N R r / r ^ (N + 2)))) (R, r) := by
  have hmem : (R, r) ∈ ballPairLensDomain := ⟨hR, hr, hlow, hupp⟩
  have d₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (R, r),
      HasDerivAt (fun t => ballPairScaledRadiusGradient N t z.2)
        (physicalBallPairU N z.1 z.2 / z.2 ^ (N + 2)) z.1 := by
    filter_upwards [ballPairLensDomain_isOpen.mem_nhds hmem] with z hz
    exact ballPairScaledRadiusGradient_hasDerivAt_radius hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have d₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (R, r),
      HasDerivAt (ballPairScaledRadiusGradient N z.1)
        (physicalBallPairV N z.1 z.2 / z.2 ^ (N + 2)) z.2 := by
    filter_upwards [ballPairLensDomain_isOpen.mem_nhds hmem] with z hz
    exact ballPairScaledRadiusGradient_hasDerivAt_secondRadius hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have hS : Continuous (fun z : ℝ × ℝ => ballPairHeron z.1 z.2) := by
    unfold ballPairHeron
    fun_prop
  have hP : Continuous (fun z : ℝ × ℝ => ballPairHeron z.1 z.2 ^ ((N : ℝ) / 2)) :=
    hS.rpow_const (fun _ => Or.inr (by positivity))
  have hU : Continuous (fun z : ℝ × ℝ => physicalBallPairU N z.1 z.2) := by
    unfold physicalBallPairU
    exact ((continuous_const.mul continuous_fst).mul continuous_snd).mul hP
  have hQ : Continuous (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2 - 1) := by fun_prop
  have hV : Continuous (fun z : ℝ × ℝ => physicalBallPairV N z.1 z.2) := by
    unfold physicalBallPairV
    exact (continuous_const.mul hQ).mul hP
  have hden : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ (N + 2)) (R, r) :=
    continuous_snd.continuousAt.pow (N + 2)
  exact scalar_partials_strictFDerivAt (ballPairScaledRadiusGradient N)
    (fun R r => physicalBallPairU N R r / r ^ (N + 2))
    (fun R r => physicalBallPairV N R r / r ^ (N + 2)) R r d₁ d₂
      (hU.continuousAt.div hden (pow_ne_zero _ hr.ne'))
      (hV.continuousAt.div hden (pow_ne_zero _ hr.ne'))

theorem ballPairScaledRadiusGradient_path_hasDerivAt {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ → ℝ} {R' r' t : ℝ} (hR : HasDerivAt R R' t) (hr : HasDerivAt r r' t)
    (hR0 : 0 < R t) (hr0 : 0 < r t)
    (hlow : |r t - 1| < R t) (hupp : R t < r t + 1) :
    HasDerivAt (fun s => ballPairScaledRadiusGradient N (R s) (r s))
      (physicalBallPairU N (R t) (r t) / r t ^ (N + 2) * R' +
        physicalBallPairV N (R t) (r t) / r t ^ (N + 2) * r') t := by
  have h := (ballPairScaledRadiusGradient_joint_hasStrictFDerivAt hN hR0 hr0 hlow hupp)
    |>.hasFDerivAt |>.comp_hasDerivAt t (hR.prodMk hr)
  apply h.congr_deriv
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

theorem physicalBallPairU_eq_hessianA (N : ℕ) (R r : ℝ) :
    (R / r) ^ (N + 2) * physicalBallPairU N R r =
      ballHessianA (N + 1) R r (physicalBallPairCoefficient N) := by
  have he : (((N + 1 : ℕ) : ℝ) - 1) / 2 = (N : ℝ) / 2 := by push_cast; ring
  have he' : ((N + 1 : ℕ) : ℝ) + 1 = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
  unfold ballHessianA curvatureFactor
  rw [he, he', Real.rpow_natCast]
  unfold physicalBallPairU heron ballPairHeron
  ring

theorem physicalBallPairV_eq_hessianCross (N : ℕ) (R r : ℝ) :
    physicalBallPairV N R r =
      ballHessianCross (N + 1) R r (physicalBallPairCoefficient N) := by
  have he : (((N + 1 : ℕ) : ℝ) - 1) / 2 = (N : ℝ) / 2 := by push_cast; ring
  unfold ballHessianCross curvatureFactor
  rw [he]
  rfl

theorem physicalBallPairU_eq_hessianB (N : ℕ) (R r : ℝ) :
    (r / R) ^ (N + 2) * physicalBallPairU N R r =
      ballHessianB (N + 1) R r (physicalBallPairCoefficient N) := by
  have he : (((N + 1 : ℕ) : ℝ) - 1) / 2 = (N : ℝ) / 2 := by push_cast; ring
  have he' : ((N + 1 : ℕ) : ℝ) + 1 = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
  unfold ballHessianB curvatureFactor
  rw [he, he', Real.rpow_natCast]
  unfold physicalBallPairU heron ballPairHeron
  ring

def affineBallRadius (n : ℕ) (a0 a1 t : ℝ) : ℝ :=
  ballRadius n ((1 - t) * a0 + t * a1)

def affineBallPair (n : ℕ) (a0 a1 b0 b1 t : ℝ) : ℝ :=
  ballPairInteraction n (affineBallRadius n a0 a1 t) (affineBallRadius n b0 b1 t)

def affineBallPairFirstGradient (N : ℕ) (a0 a1 b0 b1 t : ℝ) : ℝ :=
  let n := N + 1
  let R := affineBallRadius n a0 a1 t
  let r := affineBallRadius n b0 b1 t
  let alpha := unitBallMass n * (a1 - a0)
  let beta := unitBallMass n * (b1 - b0);
  -(alpha / (n : ℝ)) * ballPairScaledRadiusGradient N R r -
    (beta / (n : ℝ)) * ballPairScaledRadiusGradient N r R

private theorem affineBallPair_lens_eventually {N : ℕ} {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |affineBallRadius (N + 1) b0 b1 t - 1| < affineBallRadius (N + 1) a0 a1 t)
    (hupp : affineBallRadius (N + 1) a0 a1 t < affineBallRadius (N + 1) b0 b1 t + 1) :
    ∀ᶠ s in 𝓝 t, 0 < (1 - s) * a0 + s * a1 ∧
      0 < (1 - s) * b0 + s * b1 ∧
      |affineBallRadius (N + 1) b0 b1 s - 1| < affineBallRadius (N + 1) a0 a1 s ∧
      affineBallRadius (N + 1) a0 a1 s < affineBallRadius (N + 1) b0 b1 s + 1 := by
  have hA : ContinuousAt (fun s : ℝ => (1 - s) * a0 + s * a1) t := by fun_prop
  have hB : ContinuousAt (fun s : ℝ => (1 - s) * b0 + s * b1) t := by fun_prop
  have hR := ballRadius_affine_hasDerivAt (N := N + 1) (by omega) ha
  have hr := ballRadius_affine_hasDerivAt (N := N + 1) (by omega) hb
  have hmem : (affineBallRadius (N + 1) a0 a1 t,
      affineBallRadius (N + 1) b0 b1 t) ∈ ballPairLensDomain :=
    ⟨ballRadius_pos ha, ballRadius_pos hb, hlow, hupp⟩
  filter_upwards [hA.tendsto.eventually (eventually_gt_nhds ha),
    hB.tendsto.eventually (eventually_gt_nhds hb),
    (hR.continuousAt.prodMk hr.continuousAt).tendsto.eventually
      (ballPairLensDomain_isOpen.mem_nhds hmem)] with s hsA hsB hsU
  exact ⟨hsA, hsB, hsU.2.2.1, hsU.2.2.2⟩

theorem affineBallPair_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |affineBallRadius (N + 1) b0 b1 t - 1| < affineBallRadius (N + 1) a0 a1 t)
    (hupp : affineBallRadius (N + 1) a0 a1 t < affineBallRadius (N + 1) b0 b1 t + 1) :
    HasDerivAt (affineBallPair (N + 1) a0 a1 b0 b1)
      (affineBallPairFirstGradient N a0 a1 b0 b1 t) t := by
  let R := affineBallRadius (N + 1) a0 a1
  let r := affineBallRadius (N + 1) b0 b1
  let n : ℝ := ((N + 1 : ℕ) : ℝ)
  let alpha := unitBallMass (N + 1) * (a1 - a0)
  let beta := unitBallMass (N + 1) * (b1 - b0)
  have hR : HasDerivAt R (-(alpha / n) * R t ^ (N + 2)) t := by
    change HasDerivAt (fun s => ballRadius (N + 1) ((1 - s) * a0 + s * a1))
      (-(unitBallMass (N + 1) * (a1 - a0) / ((N + 1 : ℕ) : ℝ)) *
        ballRadius (N + 1) ((1 - t) * a0 + t * a1) ^ (N + 2)) t
    exact ballRadius_affine_hasDerivAt (N := N + 1) (by omega) ha
  have hr : HasDerivAt r (-(beta / n) * r t ^ (N + 2)) t := by
    change HasDerivAt (fun s => ballRadius (N + 1) ((1 - s) * b0 + s * b1))
      (-(unitBallMass (N + 1) * (b1 - b0) / ((N + 1 : ℕ) : ℝ)) *
        ballRadius (N + 1) ((1 - t) * b0 + t * b1) ^ (N + 2)) t
    exact ballRadius_affine_hasDerivAt (N := N + 1) (by omega) hb
  have h := ballPairInteraction_path_hasDerivAt hN hR hr
    (ballRadius_pos ha) (ballRadius_pos hb) hlow hupp
  apply h.congr_deriv
  have hsym : deriv (ballPairInteraction (N + 1) (R t)) (r t) =
      deriv (fun s => ballPairInteraction (N + 1) s (R t)) (r t) :=
    congrArg (fun f : ℝ → ℝ => deriv f (r t))
      (funext fun s => ballPairInteraction_symm (N + 1) (R t) s)
  change deriv (fun s => ballPairInteraction (N + 1) s (r t)) (R t) *
      (-(alpha / n) * R t ^ (N + 2)) +
    deriv (ballPairInteraction (N + 1) (R t)) (r t) *
      (-(beta / n) * r t ^ (N + 2)) =
    -(alpha / n) * ballPairScaledRadiusGradient N (R t) (r t) -
      (beta / n) * ballPairScaledRadiusGradient N (r t) (R t)
  rw [hsym]
  unfold ballPairScaledRadiusGradient
  ring

theorem affineBallPair_deriv_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |affineBallRadius (N + 1) b0 b1 t - 1| < affineBallRadius (N + 1) a0 a1 t)
    (hupp : affineBallRadius (N + 1) a0 a1 t < affineBallRadius (N + 1) b0 b1 t + 1) :
    HasDerivAt (fun s => deriv (affineBallPair (N + 1) a0 a1 b0 b1) s)
      ((ballHessianA (N + 1) (affineBallRadius (N + 1) a0 a1 t)
          (affineBallRadius (N + 1) b0 b1 t) (physicalBallPairCoefficient N) *
            (unitBallMass (N + 1) * (a1 - a0)) ^ 2 +
        2 * ballHessianCross (N + 1) (affineBallRadius (N + 1) a0 a1 t)
          (affineBallRadius (N + 1) b0 b1 t) (physicalBallPairCoefficient N) *
            (unitBallMass (N + 1) * (a1 - a0)) * (unitBallMass (N + 1) * (b1 - b0)) +
        ballHessianB (N + 1) (affineBallRadius (N + 1) a0 a1 t)
          (affineBallRadius (N + 1) b0 b1 t) (physicalBallPairCoefficient N) *
            (unitBallMass (N + 1) * (b1 - b0)) ^ 2) / ((N + 1 : ℕ) : ℝ) ^ 2) t := by
  let R := affineBallRadius (N + 1) a0 a1
  let r := affineBallRadius (N + 1) b0 b1
  let n : ℝ := ((N + 1 : ℕ) : ℝ)
  let alpha := unitBallMass (N + 1) * (a1 - a0)
  let beta := unitBallMass (N + 1) * (b1 - b0)
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have hR0 : 0 < R t := ballRadius_pos ha
  have hr0 : 0 < r t := ballRadius_pos hb
  have hR : HasDerivAt R (-(alpha / n) * R t ^ (N + 2)) t := by
    change HasDerivAt (fun s => ballRadius (N + 1) ((1 - s) * a0 + s * a1))
      (-(unitBallMass (N + 1) * (a1 - a0) / ((N + 1 : ℕ) : ℝ)) *
        ballRadius (N + 1) ((1 - t) * a0 + t * a1) ^ (N + 2)) t
    exact ballRadius_affine_hasDerivAt (N := N + 1) (by omega) ha
  have hr : HasDerivAt r (-(beta / n) * r t ^ (N + 2)) t := by
    change HasDerivAt (fun s => ballRadius (N + 1) ((1 - s) * b0 + s * b1))
      (-(unitBallMass (N + 1) * (b1 - b0) / ((N + 1 : ℕ) : ℝ)) *
        ballRadius (N + 1) ((1 - t) * b0 + t * b1) ^ (N + 2)) t
    exact ballRadius_affine_hasDerivAt (N := N + 1) (by omega) hb
  have hswap := ballPairLensDomain_swap (show (R t, r t) ∈ ballPairLensDomain from
    ⟨hR0, hr0, hlow, hupp⟩)
  have hA := ballPairScaledRadiusGradient_path_hasDerivAt hN hR hr hR0 hr0 hlow hupp
  have hB := ballPairScaledRadiusGradient_path_hasDerivAt hN hr hR hr0 hR0
    hswap.2.2.1 hswap.2.2.2
  have hmodel := (hA.const_mul (-(alpha / n))).sub (hB.const_mul (beta / n))
  have heq : (fun s => deriv (affineBallPair (N + 1) a0 a1 b0 b1) s)
      =ᶠ[𝓝 t] (affineBallPairFirstGradient N a0 a1 b0 b1) := by
    filter_upwards [affineBallPair_lens_eventually ha hb hlow hupp] with s hs
    exact (affineBallPair_hasDerivAt hN hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).deriv
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  change -(alpha / n) *
      (physicalBallPairU N (R t) (r t) / r t ^ (N + 2) *
        (-(alpha / n) * R t ^ (N + 2)) +
       physicalBallPairV N (R t) (r t) / r t ^ (N + 2) *
        (-(beta / n) * r t ^ (N + 2))) -
    (beta / n) *
      (physicalBallPairU N (r t) (R t) / R t ^ (N + 2) *
        (-(beta / n) * r t ^ (N + 2)) +
       physicalBallPairV N (r t) (R t) / R t ^ (N + 2) *
        (-(alpha / n) * R t ^ (N + 2))) =
    (ballHessianA (N + 1) (R t) (r t) (physicalBallPairCoefficient N) * alpha ^ 2 +
      2 * ballHessianCross (N + 1) (R t) (r t) (physicalBallPairCoefficient N) * alpha * beta +
      ballHessianB (N + 1) (R t) (r t) (physicalBallPairCoefficient N) * beta ^ 2) / n ^ 2
  rw [physicalBallPairU_symm N (r t) (R t), physicalBallPairV_symm N (r t) (R t),
    ← physicalBallPairU_eq_hessianA, ← physicalBallPairV_eq_hessianCross,
    ← physicalBallPairU_eq_hessianB, div_pow, div_pow]
  field_simp [hn, pow_ne_zero (N + 2) hR0.ne', pow_ne_zero (N + 2) hr0.ne'] <;> ring

theorem affineBallPair_second_deriv_pos {N : ℕ} (hN : 1 ≤ N) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlow : |affineBallRadius (N + 1) b0 b1 t - 1| < affineBallRadius (N + 1) a0 a1 t)
    (hupp : affineBallRadius (N + 1) a0 a1 t < affineBallRadius (N + 1) b0 b1 t + 1)
    (hchange : a1 ≠ a0 ∨ b1 ≠ b0) :
    0 < deriv (fun s => deriv (affineBallPair (N + 1) a0 a1 b0 b1) s) t := by
  have hlow' := abs_lt.mp hlow
  have hdiff : |affineBallRadius (N + 1) a0 a1 t -
      affineBallRadius (N + 1) b0 b1 t| < 1 :=
    abs_lt.mpr ⟨by linarith [hlow'.2], by linarith⟩
  have hsum : 1 < affineBallRadius (N + 1) a0 a1 t +
      affineBallRadius (N + 1) b0 b1 t := by linarith [hlow'.1]
  have hvec : unitBallMass (N + 1) * (a1 - a0) ≠ 0 ∨
      unitBallMass (N + 1) * (b1 - b0) ≠ 0 :=
    hchange.imp (fun h => mul_ne_zero (unitBallMass_pos (N + 1)).ne' (sub_ne_zero.mpr h))
      (fun h => mul_ne_zero (unitBallMass_pos (N + 1)).ne' (sub_ne_zero.mpr h))
  rw [(affineBallPair_deriv_hasDerivAt hN ha hb hlow hupp).deriv]
  exact div_pos (ballHessian_positive (N + 1) (ballRadius_pos ha) (ballRadius_pos hb)
    (physicalBallPairCoefficient_pos N) hdiff hsum hvec) (by positivity)

end TfcTf000.P2Mass
