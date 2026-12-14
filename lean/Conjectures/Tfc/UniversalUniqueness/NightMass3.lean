import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightMass1
import Conjectures.Tfc.UniversalUniqueness.NightMass2
import Conjectures.Tfc.Tf000.Representatives

-- TF005 quadratic mass comparison, sharing the TF027 scaling definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section

namespace TfcTf000.P2Mass

def heron (R r : ℝ) : ℝ :=
  (R + r + 1) * (-R + r + 1) * (R - r + 1) * (R + r - 1)

theorem heron_identity (R r : ℝ) :
    heron R r = 4 * R ^ 2 * r ^ 2 - (R ^ 2 + r ^ 2 - 1) ^ 2 := by
  unfold heron
  ring

theorem heron_pos {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hdiff : |R - r| < 1) (hsum : 1 < R + r) : 0 < heron R r := by
  have hdiff' := abs_lt.mp hdiff
  unfold heron
  apply mul_pos
  · apply mul_pos
    · apply mul_pos <;> linarith
    · linarith
  · linarith

theorem quadratic_positive {U V W a b : ℝ} (hU : 0 < U)
    (hdet : 0 < U * W - V ^ 2) (hvec : a ≠ 0 ∨ b ≠ 0) :
    0 < U * a ^ 2 + 2 * V * a * b + W * b ^ 2 := by
  have hid : U * (U * a ^ 2 + 2 * V * a * b + W * b ^ 2) =
      (U * a + V * b) ^ 2 + (U * W - V ^ 2) * b ^ 2 := by ring
  have hpos : 0 < (U * a + V * b) ^ 2 + (U * W - V ^ 2) * b ^ 2 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hvec.resolve_right (not_not.mpr hb)
      rw [hb]
      have hUa : U * a ≠ 0 := mul_ne_zero hU.ne' ha
      simpa only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_pos_of_ne_zero hUa
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hb))
  rw [← hid] at hpos
  exact ((mul_pos_iff.mp hpos).resolve_right
    (by intro h; exact (not_lt_of_ge hU.le) h.1)).2

def curvatureFactor (N : ℕ) (R r : ℝ) : ℝ :=
  heron R r ^ (((N : ℝ) - 1) / 2)

def ballHessianA (N : ℕ) (R r K : ℝ) : ℝ :=
  (R / r) ^ ((N : ℝ) + 1) * K * R * r * curvatureFactor N R r

def ballHessianCross (N : ℕ) (R r K : ℝ) : ℝ :=
  -K / 2 * (R ^ 2 + r ^ 2 - 1) * curvatureFactor N R r

def ballHessianB (N : ℕ) (R r K : ℝ) : ℝ :=
  (r / R) ^ ((N : ℝ) + 1) * K * R * r * curvatureFactor N R r

theorem reciprocal_radius_power_product (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (R / r) ^ ((N : ℝ) + 1) * (r / R) ^ ((N : ℝ) + 1) = 1 := by
  rw [← Real.mul_rpow (div_pos hR hr).le (div_pos hr hR).le]
  have hprod : R / r * (r / R) = 1 := by field_simp [hR.ne', hr.ne']
  rw [hprod, Real.one_rpow]

theorem ballHessian_determinant (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (K : ℝ) :
    ballHessianA N R r K * ballHessianB N R r K - ballHessianCross N R r K ^ 2 =
      K ^ 2 * curvatureFactor N R r ^ 2 * heron R r / 4 := by
  unfold ballHessianA ballHessianB ballHessianCross
  calc
    _ = ((R / r) ^ ((N : ℝ) + 1) * (r / R) ^ ((N : ℝ) + 1)) *
        K ^ 2 * R ^ 2 * r ^ 2 * curvatureFactor N R r ^ 2 -
        K ^ 2 / 4 * (R ^ 2 + r ^ 2 - 1) ^ 2 * curvatureFactor N R r ^ 2 := by ring
    _ = _ := by rw [reciprocal_radius_power_product N hR hr, heron_identity]; ring

theorem ballHessian_positive (N : ℕ) {R r K a b : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hK : 0 < K) (hdiff : |R - r| < 1) (hsum : 1 < R + r) (hvec : a ≠ 0 ∨ b ≠ 0) :
    0 < ballHessianA N R r K * a ^ 2 +
      2 * ballHessianCross N R r K * a * b + ballHessianB N R r K * b ^ 2 := by
  have hS := heron_pos hR hr hdiff hsum
  have hP : 0 < curvatureFactor N R r := Real.rpow_pos_of_pos hS _
  have hA : 0 < ballHessianA N R r K := by
    unfold ballHessianA
    exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hR hr) _) hK) hR) hr) hP
  have hdet : 0 < ballHessianA N R r K * ballHessianB N R r K -
      ballHessianCross N R r K ^ 2 := by
    rw [ballHessian_determinant N hR hr]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hK) (sq_pos_of_pos hP)) hS) (by norm_num)
  exact quadratic_positive hA hdet hvec

end TfcTf000.P2Mass
end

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
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem ballPairInteraction_eq_zero_of_sum_le (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hsum : R + r ≤ 1) :
    ballPairInteraction N R r = 0 := by
  have he : ballPairClosedTailSet N R r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    change (z.1 ∈ Metric.ball (0 : Space N) R ∧
      z.2 ∈ Metric.ball (0 : Space N) r) ∧ ¬‖z.1 - z.2‖ < 1 at hz
    have hx : ‖z.1‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.1
    have hy : ‖z.2‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.2
    have hnorm : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      simpa only [norm_neg, sub_eq_add_neg] using norm_add_le z.1 (-z.2)
    exact hz.2 (by linarith)
  unfold ballPairInteraction
  rw [he]
  simp

theorem ballPairInteraction_eq_one_sub_inv_of_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : r + 1 ≤ R) :
    ballPairInteraction N R r = 1 - (R ^ N)⁻¹ := by
  have he : ballPairNearSet N R r = ballPairNearSet N (r + 1) r := by
    ext z
    constructor
    · intro hz
      change (z.1 ∈ Metric.ball (0 : Space N) R ∧
        z.2 ∈ Metric.ball (0 : Space N) r) ∧ ‖z.1 - z.2‖ < 1 at hz
      have hy : ‖z.2‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.2
      have hnorm : ‖z.1‖ ≤ ‖z.1 - z.2‖ + ‖z.2‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z.1 - z.2) z.2
      have hx : z.1 ∈ Metric.ball (0 : Space N) (r + 1) := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      exact ⟨⟨hx, hz.1.2⟩, hz.2⟩
    · intro hz
      exact ⟨⟨Metric.ball_subset_ball hcover hz.1.1, hz.1.2⟩, hz.2⟩
  rw [ballPairInteraction_eq_one_sub_near hR hr, he, ballPairNear_total hr,
    ball_real_mass hR, ball_real_mass hr]
  field_simp [(unitBallMass_pos N).ne', pow_ne_zero N hR.ne', pow_ne_zero N hr.ne'] <;> ring

theorem ballPairInteraction_eq_one_sub_inv_of_second_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : R + 1 ≤ r) :
    ballPairInteraction N R r = 1 - (r ^ N)⁻¹ := by
  rw [ballPairInteraction_symm N R r]
  exact ballPairInteraction_eq_one_sub_inv_of_contains N hr hR hcover

theorem ballPairLensDomain_compl_iff {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (R, r) ∉ ballPairLensDomain ↔ R + r ≤ 1 ∨ r + 1 ≤ R ∨ R + 1 ≤ r := by
  constructor
  · intro hn
    by_cases hs : R + r ≤ 1
    · exact Or.inl hs
    by_cases hl : r + 1 ≤ R
    · exact Or.inr (Or.inl hl)
    by_cases hh : R + 1 ≤ r
    · exact Or.inr (Or.inr hh)
    exact False.elim (hn ⟨hR, hr, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩)
  · rintro (hs | hl | hh) h
    · have ha := (abs_lt.mp h.2.2.1).1
      linarith
    · linarith [h.2.2.2]
    · have ha := (abs_lt.mp h.2.2.1).2
      linarith

theorem ballRadius_inv_pow {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (ballRadius N a ^ N)⁻¹ = unitBallMass N * a := by
  have h := ballRadius_ball_mass hN ha
  rw [ball_real_mass (ballRadius_pos ha)] at h
  have hm : unitBallMass N * ballRadius N a ^ N * a = 1 := by
    rw [mul_comm (unitBallMass N) (ballRadius N a ^ N), h, inv_mul_cancel₀ ha.ne']
  field_simp [pow_ne_zero N (ballRadius_pos ha).ne']
  nlinarith only [hm]

private theorem affine_input_hasDerivAt (a0 a1 t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) * a0 + s * a1) (a1 - a0) t := by
  have h := ((hasDerivAt_id t).const_sub 1).mul_const a0
    |>.add ((hasDerivAt_id t).mul_const a1)
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  ring

theorem affineBallPair_hasDerivAt_zero_of_sum_lt {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hsum : affineBallRadius N a0 a1 t + affineBallRadius N b0 b1 t < 1) :
    HasDerivAt (affineBallPair N a0 a1 b0 b1) 0 t := by
  have hA := affine_input_hasDerivAt a0 a1 t
  have hB := affine_input_hasDerivAt b0 b1 t
  have hR := ballRadius_affine_hasDerivAt hN ha
  have hr := ballRadius_affine_hasDerivAt hN hb
  have he : affineBallPair N a0 a1 b0 b1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hA.continuousAt.tendsto.eventually (eventually_gt_nhds ha),
      hB.continuousAt.tendsto.eventually (eventually_gt_nhds hb),
      (hR.continuousAt.add hr.continuousAt).tendsto.eventually
        (eventually_lt_nhds hsum)] with s hsA hsB hsSum
    exact ballPairInteraction_eq_zero_of_sum_le N (ballRadius_pos hsA)
      (ballRadius_pos hsB) hsSum.le
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he

theorem affineBallPair_hasDerivAt_of_contains {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius N b0 b1 t + 1 < affineBallRadius N a0 a1 t) :
    HasDerivAt (affineBallPair N a0 a1 b0 b1)
      (-unitBallMass N * (a1 - a0)) t := by
  have hA := affine_input_hasDerivAt a0 a1 t
  have hB := affine_input_hasDerivAt b0 b1 t
  have hR := ballRadius_affine_hasDerivAt hN ha
  have hr := ballRadius_affine_hasDerivAt hN hb
  let U : Set (ℝ × ℝ) := {z | z.2 + 1 < z.1}
  have hU : IsOpen U := isOpen_lt (continuous_snd.add continuous_const) continuous_fst
  have he : affineBallPair N a0 a1 b0 b1 =ᶠ[𝓝 t]
      (fun s => 1 - unitBallMass N * ((1 - s) * a0 + s * a1)) := by
    filter_upwards [hA.continuousAt.tendsto.eventually (eventually_gt_nhds ha),
      hB.continuousAt.tendsto.eventually (eventually_gt_nhds hb),
      (hR.continuousAt.prodMk hr.continuousAt).tendsto.eventually
        (hU.mem_nhds hcover)] with s hsA hsB hsCover
    change ballPairInteraction N (ballRadius N ((1 - s) * a0 + s * a1))
      (ballRadius N ((1 - s) * b0 + s * b1)) = _
    rw [ballPairInteraction_eq_one_sub_inv_of_contains N (ballRadius_pos hsA)
      (ballRadius_pos hsB) hsCover.le, ballRadius_inv_pow hN hsA]
  have hmodel := (hA.const_mul (unitBallMass N)).const_sub 1
  apply (hmodel.congr_of_eventuallyEq he).congr_deriv
  ring

theorem affineBallPair_hasDerivAt_of_second_contains {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius N a0 a1 t + 1 < affineBallRadius N b0 b1 t) :
    HasDerivAt (affineBallPair N a0 a1 b0 b1)
      (-unitBallMass N * (b1 - b0)) t := by
  have hs : affineBallPair N a0 a1 b0 b1 = affineBallPair N b0 b1 a0 a1 := by
    funext s
    exact ballPairInteraction_symm N _ _
  rw [hs]
  exact affineBallPair_hasDerivAt_of_contains hN hb ha hcover

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem globalBallPairRadiusGradient_eq_zero_of_sum_le (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hsum : R + r ≤ 1) :
    globalBallPairRadiusGradient N R r = 0 := by
  have he : (fun s => ballPairInteraction (N + 1) s r) =ᶠ[𝓝[Iic R] R]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hR),
      (show ∀ᶠ s : ℝ in 𝓝[Iic R] R, s ∈ Iic R from self_mem_nhdsWithin)] with s hs hsR
    change s ≤ R at hsR
    exact ballPairInteraction_eq_zero_of_sum_le (N + 1) hs hr (by linarith)
  have hd : HasDerivWithinAt (fun s => ballPairInteraction (N + 1) s r) 0 (Iic R) R :=
    (hasDerivAt_const R (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq he
      (ballPairInteraction_eq_zero_of_sum_le (N + 1) hR hr hsum)
  exact (uniqueDiffWithinAt_Iic R).eq_deriv (Iic R)
    (ballPairInteraction_hasDerivAt_radius_positive N hR hr).hasDerivWithinAt hd

theorem globalBallPairRadiusGradient_eq_zero_of_second_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : R + 1 ≤ r) :
    globalBallPairRadiusGradient N R r = 0 := by
  have he : (fun s => ballPairInteraction (N + 1) s r) =ᶠ[𝓝[Iic R] R]
      (fun _ => 1 - (r ^ (N + 1))⁻¹) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hR),
      (show ∀ᶠ s : ℝ in 𝓝[Iic R] R, s ∈ Iic R from self_mem_nhdsWithin)] with s hs hsR
    change s ≤ R at hsR
    exact ballPairInteraction_eq_one_sub_inv_of_second_contains (N + 1) hs hr (by linarith)
  have hd : HasDerivWithinAt (fun s => ballPairInteraction (N + 1) s r) 0 (Iic R) R :=
    (hasDerivAt_const R (1 - (r ^ (N + 1))⁻¹)).hasDerivWithinAt.congr_of_eventuallyEq he
      (ballPairInteraction_eq_one_sub_inv_of_second_contains (N + 1) hR hr hcover)
  exact (uniqueDiffWithinAt_Iic R).eq_deriv (Iic R)
    (ballPairInteraction_hasDerivAt_radius_positive N hR hr).hasDerivWithinAt hd

theorem globalBallPairRadiusGradient_eq_of_contains (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hcover : r + 1 ≤ R) :
    globalBallPairRadiusGradient N R r = ((N + 1 : ℕ) : ℝ) / R ^ (N + 2) := by
  have hp : HasDerivAt (fun s : ℝ => s ^ (N + 1))
      (((N + 1 : ℕ) : ℝ) * R ^ N) R := by
    simpa only [id_eq, Nat.add_sub_cancel, mul_one] using! (hasDerivAt_id R).fun_pow (N + 1)
  have hm : HasDerivAt (fun s : ℝ => 1 - (s ^ (N + 1))⁻¹)
      (((N + 1 : ℕ) : ℝ) / R ^ (N + 2)) R := by
    apply ((hp.inv (pow_ne_zero (N + 1) hR.ne')).const_sub 1).congr_deriv
    simp only [neg_div, neg_neg]
    simp only [pow_succ]
    field_simp [hR.ne', pow_ne_zero N hR.ne'] <;> ring
  have hd : HasDerivWithinAt (fun s => ballPairInteraction (N + 1) s r)
      (((N + 1 : ℕ) : ℝ) / R ^ (N + 2)) (Ici R) R :=
    hm.hasDerivWithinAt.congr_of_mem
      (fun s hs => ballPairInteraction_eq_one_sub_inv_of_contains (N + 1)
        (hR.trans_le hs) hr (hcover.trans hs)) self_mem_Ici
  exact (uniqueDiffWithinAt_Ici R).eq_deriv (Ici R)
    (ballPairInteraction_hasDerivAt_radius_positive N hR hr).hasDerivWithinAt hd

def affineBallPairGlobalGradient (N : ℕ) (a0 a1 b0 b1 t : ℝ) : ℝ :=
  globalBallPairRadiusGradient N (affineBallRadius (N + 1) a0 a1 t)
      (affineBallRadius (N + 1) b0 b1 t) *
    (-(unitBallMass (N + 1) * (a1 - a0) / ((N + 1 : ℕ) : ℝ)) *
      affineBallRadius (N + 1) a0 a1 t ^ (N + 2)) +
  globalBallPairRadiusGradient N (affineBallRadius (N + 1) b0 b1 t)
      (affineBallRadius (N + 1) a0 a1 t) *
    (-(unitBallMass (N + 1) * (b1 - b0) / ((N + 1 : ℕ) : ℝ)) *
      affineBallRadius (N + 1) b0 b1 t ^ (N + 2))

theorem affineBallPair_hasDerivAt_positive (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1) :
    HasDerivAt (affineBallPair (N + 1) a0 a1 b0 b1)
      (affineBallPairGlobalGradient N a0 a1 b0 b1 t) t := by
  exact ballPairInteraction_path_hasDerivAt_positive N
    (ballRadius_affine_hasDerivAt (by omega) ha)
    (ballRadius_affine_hasDerivAt (by omega) hb) (ballRadius_pos ha) (ballRadius_pos hb)

theorem affineBallPairGlobalGradient_continuousAt (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1) :
    ContinuousAt (affineBallPairGlobalGradient N a0 a1 b0 b1) t := by
  have hR : ContinuousAt (affineBallRadius (N + 1) a0 a1) t :=
    (ballRadius_affine_hasDerivAt (by omega) ha).continuousAt
  have hr : ContinuousAt (affineBallRadius (N + 1) b0 b1) t :=
    (ballRadius_affine_hasDerivAt (by omega) hb).continuousAt
  have hz : (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∈
      ballPairPositiveDomain := ⟨ballRadius_pos ha, ballRadius_pos hb⟩
  have hs : (affineBallRadius (N + 1) b0 b1 t, affineBallRadius (N + 1) a0 a1 t) ∈
      ballPairPositiveDomain := ⟨ballRadius_pos hb, ballRadius_pos ha⟩
  have hg₁ := (globalBallPairRadiusGradient_continuousOn_positive N).continuousAt
    (ballPairPositiveDomain_isOpen.mem_nhds hz)
  have hg₂ := (globalBallPairRadiusGradient_continuousOn_positive N).continuousAt
    (ballPairPositiveDomain_isOpen.mem_nhds hs)
  have hc₁ : ContinuousAt (fun s => globalBallPairRadiusGradient N
      (affineBallRadius (N + 1) a0 a1 s) (affineBallRadius (N + 1) b0 b1 s)) t :=
    ContinuousAt.comp (f := fun s : ℝ =>
      (affineBallRadius (N + 1) a0 a1 s, affineBallRadius (N + 1) b0 b1 s))
      (x := t) hg₁ (hR.prodMk hr)
  have hc₂ : ContinuousAt (fun s => globalBallPairRadiusGradient N
      (affineBallRadius (N + 1) b0 b1 s) (affineBallRadius (N + 1) a0 a1 s)) t :=
    ContinuousAt.comp (f := fun s : ℝ =>
      (affineBallRadius (N + 1) b0 b1 s, affineBallRadius (N + 1) a0 a1 s))
      (x := t) hg₂ (hr.prodMk hR)
  exact (hc₁.mul (continuousAt_const.mul (hR.pow (N + 2)))).add
    (hc₂.mul (continuousAt_const.mul (hr.pow (N + 2))))

theorem affineBallPair_deriv_continuousAt (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1) :
    ContinuousAt (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t := by
  have hcA : ContinuousAt (fun s : ℝ => (1 - s) * a0 + s * a1) t := by fun_prop
  have hcB : ContinuousAt (fun s : ℝ => (1 - s) * b0 + s * b1) t := by fun_prop
  apply (affineBallPairGlobalGradient_continuousAt N ha hb).congr_of_eventuallyEq
  filter_upwards [hcA.tendsto.eventually (eventually_gt_nhds ha),
    hcB.tendsto.eventually (eventually_gt_nhds hb)] with s hsA hsB
  exact (affineBallPair_hasDerivAt_positive N hsA hsB).deriv

theorem affineBallPair_deriv_eq_zero_of_sum_le (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hsum : affineBallRadius (N + 1) a0 a1 t + affineBallRadius (N + 1) b0 b1 t ≤ 1) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t = 0 := by
  rw [(affineBallPair_hasDerivAt_positive N ha hb).deriv]
  unfold affineBallPairGlobalGradient
  dsimp only [affineBallRadius] at hsum ⊢
  rw [globalBallPairRadiusGradient_eq_zero_of_sum_le N (ballRadius_pos ha)
    (ballRadius_pos hb) hsum,
    globalBallPairRadiusGradient_eq_zero_of_sum_le N (ballRadius_pos hb)
      (ballRadius_pos ha) (by linarith)]
  simp

theorem affineBallPair_deriv_eq_of_contains (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius (N + 1) b0 b1 t + 1 ≤ affineBallRadius (N + 1) a0 a1 t) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t = -unitBallMass (N + 1) * (a1 - a0) := by
  rw [(affineBallPair_hasDerivAt_positive N ha hb).deriv]
  unfold affineBallPairGlobalGradient
  dsimp only [affineBallRadius] at hcover ⊢
  rw [globalBallPairRadiusGradient_eq_of_contains N (ballRadius_pos ha)
    (ballRadius_pos hb) hcover,
    globalBallPairRadiusGradient_eq_zero_of_second_contains N (ballRadius_pos hb)
      (ballRadius_pos ha) hcover]
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn, pow_ne_zero (N + 2) (ballRadius_pos ha).ne'] <;> ring

theorem affineBallPair_deriv_eq_of_second_contains (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hcover : affineBallRadius (N + 1) a0 a1 t + 1 ≤ affineBallRadius (N + 1) b0 b1 t) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t = -unitBallMass (N + 1) * (b1 - b0) := by
  have hs : affineBallPair (N + 1) a0 a1 b0 b1 = affineBallPair (N + 1) b0 b1 a0 a1 := by
    funext s
    exact ballPairInteraction_symm (N + 1) _ _
  rw [hs]
  exact affineBallPair_deriv_eq_of_contains N hb ha hcover

theorem affineBallPair_deriv_mem_nonlens_levels (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hnlens : (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∉
      ballPairLensDomain) :
    deriv (affineBallPair (N + 1) a0 a1 b0 b1) t ∈
      ({0, -unitBallMass (N + 1) * (a1 - a0),
        -unitBallMass (N + 1) * (b1 - b0)} : Set ℝ) := by
  rcases (ballPairLensDomain_compl_iff (ballRadius_pos ha) (ballRadius_pos hb)).mp hnlens with
    hs | hl | hh
  · change _ = 0 ∨ _ = _ ∨ _ = _
    exact Or.inl (affineBallPair_deriv_eq_zero_of_sum_le N ha hb hs)
  · change _ = 0 ∨ _ = _ ∨ _ = _
    exact Or.inr (Or.inl (affineBallPair_deriv_eq_of_contains N ha hb hl))
  · change _ = 0 ∨ _ = _ ∨ _ = _
    exact Or.inr (Or.inr (affineBallPair_deriv_eq_of_second_contains N ha hb hh))

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

private def levelTent (c d u : ℝ) : ℝ := max 0 (min (u - c) (d - u))

private def levelRamp (c d s : ℝ) : ℝ := ∫ u in c..s, levelTent c d u

private theorem levelTent_continuous (c d : ℝ) : Continuous (levelTent c d) :=
  continuous_const.max
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))

private theorem levelTent_nonneg (c d u : ℝ) : 0 ≤ levelTent c d u := le_max_left _ _

private theorem levelTent_pos {c d u : ℝ} (hc : c < u) (hd : u < d) :
    0 < levelTent c d u :=
  (lt_min (sub_pos.mpr hc) (sub_pos.mpr hd)).trans_le (le_max_right _ _)

private theorem levelTent_eq_zero_of_le {c d u : ℝ} (hu : u ≤ c) :
    levelTent c d u = 0 :=
  max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hu))

private theorem levelTent_eq_zero_of_ge {c d u : ℝ} (hu : d ≤ u) :
    levelTent c d u = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hu))

private theorem levelRamp_hasDerivAt (c d s : ℝ) :
    HasDerivAt (levelRamp c d) (levelTent c d s) s :=
  ((levelTent_continuous c d).integral_hasStrictDerivAt c s).hasDerivAt

private theorem levelRamp_continuous (c d : ℝ) : Continuous (levelRamp c d) :=
  continuous_iff_continuousAt.mpr (fun s => (levelRamp_hasDerivAt c d s).continuousAt)

private theorem levelRamp_eq_zero_of_le {c d s : ℝ} (hs : s ≤ c) :
    levelRamp c d s = 0 := by
  have he : EqOn (levelTent c d) (fun _ : ℝ => 0) (uIcc c s) := by
    rw [uIcc_of_ge hs]
    intro u hu
    exact levelTent_eq_zero_of_le hu.2
  calc
    levelRamp c d s = ∫ u in c..s, (0 : ℝ) := intervalIntegral.integral_congr he
    _ = 0 := by simp

private theorem levelRamp_eq_right_of_ge {c d s : ℝ} (hs : d ≤ s) :
    levelRamp c d s = levelRamp c d d := by
  have he : EqOn (levelTent c d) (fun _ : ℝ => 0) (uIcc d s) := by
    rw [uIcc_of_le hs]
    intro u hu
    exact levelTent_eq_zero_of_ge hu.1
  have hz : (∫ u in d..s, levelTent c d u) = 0 := by
    calc
      (∫ u in d..s, levelTent c d u) = ∫ u in d..s, (0 : ℝ) :=
        intervalIntegral.integral_congr he
      _ = 0 := by simp
  have ha : levelRamp c d d + (∫ u in d..s, levelTent c d u) = levelRamp c d s :=
    intervalIntegral.integral_add_adjacent_intervals
      ((levelTent_continuous c d).intervalIntegrable c d)
      ((levelTent_continuous c d).intervalIntegrable d s)
  rw [hz, add_zero] at ha
  exact ha.symm

private theorem levelRamp_right_pos {c d : ℝ} (hcd : c < d) :
    0 < levelRamp c d d := by
  apply intervalIntegral.integral_pos hcd (levelTent_continuous c d).continuousOn
    (fun u _ => levelTent_nonneg c d u)
  refine ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact levelTent_pos (by linarith) (by linarith)

private theorem finite_levels_have_gap {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a < b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ ∀ u ∈ Icc c d, u ∉ S := by
  obtain ⟨v, hv⟩ := ((Ioo_infinite hab).sdiff hS).nonempty
  have hopen : IsOpen (Ioo a b ∩ Sᶜ) := isOpen_Ioo.inter hS.isClosed.isOpen_compl
  obtain ⟨l, u, hlv, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds ⟨hv.1, hv.2⟩)
  let c := (l + v) / 2
  let d := (v + u) / 2
  have hcd : c < d := by dsimp [c, d]; linarith [hlv.1, hlv.2]
  have hsmall : Icc c d ⊆ Ioo a b ∩ Sᶜ := by
    intro z hz
    apply hsub
    dsimp [c, d] at hz
    exact ⟨by linarith [hlv.1, hz.1], by linarith [hlv.2, hz.2]⟩
  exact ⟨c, d, (hsmall ⟨le_rfl, hcd.le⟩).1.1, hcd,
    (hsmall ⟨hcd.le, le_rfl⟩).1.2, fun z hz => (hsmall hz).2⟩

theorem monotoneOn_of_nonnegative_deriv_off_finite_levels {D S : Set ℝ} {g : ℝ → ℝ}
    (hD : Convex ℝ D) (hg : ContinuousOn g D) (hS : S.Finite)
    (hgd : ∀ x ∈ interior D, g x ∉ S → DifferentiableAt ℝ g x)
    (hgpos : ∀ x ∈ interior D, g x ∉ S → 0 ≤ deriv g x) :
    MonotoneOn g D := by
  intro x hx y hy hxy
  by_contra hnot
  have hfall : g y < g x := lt_of_not_ge hnot
  obtain ⟨c, d, hcy, hcd, hdx, hgap⟩ := finite_levels_have_gap hS hfall
  have hc : ContinuousOn (fun t => levelRamp c d (g t)) D :=
    (levelRamp_continuous c d).comp_continuousOn hg
  have hderiv : ∀ t ∈ interior D, ∃ z : ℝ,
      HasDerivAt (fun s => levelRamp c d (g s)) z t ∧ 0 ≤ z := by
    intro t ht
    by_cases hbad : g t ∈ S
    · have hout : g t ∉ Icc c d := fun hm => hgap (g t) hm hbad
      have hcont : ContinuousAt g t := hg.continuousAt (mem_interior_iff_mem_nhds.mp ht)
      by_cases hl : g t < c
      · refine ⟨0, ?_, le_rfl⟩
        apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [hcont.tendsto.eventually (eventually_lt_nhds hl)] with s hs
        exact levelRamp_eq_zero_of_le hs.le
      · have hr : d < g t := by
          by_contra hn
          exact hout ⟨le_of_not_gt hl, le_of_not_gt hn⟩
        refine ⟨0, ?_, le_rfl⟩
        apply (hasDerivAt_const t (levelRamp c d d)).congr_of_eventuallyEq
        filter_upwards [hcont.tendsto.eventually (eventually_gt_nhds hr)] with s hs
        exact levelRamp_eq_right_of_ge hs.le
    · refine ⟨levelTent c d (g t) * deriv g t, ?_,
        mul_nonneg (levelTent_nonneg c d (g t)) (hgpos t ht hbad)⟩
      exact (levelRamp_hasDerivAt c d (g t)).comp t (hgd t ht hbad).hasDerivAt
  have hm : MonotoneOn (fun t => levelRamp c d (g t)) D :=
    monotoneOn_of_deriv_nonneg hD hc
      (fun t ht => (hderiv t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t ht).choose_spec.1.deriv]
        exact (hderiv t ht).choose_spec.2)
  have hle := hm hx hy hxy
  change levelRamp c d (g x) ≤ levelRamp c d (g y) at hle
  rw [levelRamp_eq_right_of_ge (c := c) (d := d) hdx.le,
    levelRamp_eq_zero_of_le (c := c) (d := d) hcy.le] at hle
  exact (not_le_of_gt (levelRamp_right_pos hcd)) hle

end TfcTf000.P2Mass
end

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
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem positive_affine_input {a0 a1 t : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * a0 + t * a1 := by
  by_cases hzero : t = 0
  · simp only [hzero, sub_zero, one_mul, zero_mul, add_zero]
    exact ha0
  have hleft : 0 ≤ (1 - t) * a0 := mul_nonneg (sub_nonneg.mpr ht.2) ha0.le
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
  have hright : 0 < t * a1 := mul_pos htpos ha1
  linarith

theorem affineBallPair_second_deriv_pos_of_lens (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlens : (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∈
      ballPairLensDomain) (hchange : a1 ≠ a0 ∨ b1 ≠ b0) :
    0 < deriv (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t := by
  cases N with
  | zero =>
      exact oneAffineBallPair_second_deriv_pos ha hb hlens.2.2.1 hlens.2.2.2 hchange
  | succ N =>
      exact affineBallPair_second_deriv_pos (by omega) ha hb hlens.2.2.1 hlens.2.2.2 hchange

theorem affineBallPair_deriv_monotoneOn_Icc (N : ℕ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    MonotoneOn (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) (Icc (0 : ℝ) 1) := by
  by_cases hchange : a1 ≠ a0 ∨ b1 ≠ b0
  · let S : Set ℝ := {0, -unitBallMass (N + 1) * (a1 - a0),
      -unitBallMass (N + 1) * (b1 - b0)}
    have hgood : ∀ t ∈ interior (Icc (0 : ℝ) 1),
        deriv (affineBallPair (N + 1) a0 a1 b0 b1) t ∉ S →
        0 < deriv (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t := by
      intro t ht hnS
      have htcc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have ha := positive_affine_input ha0 ha1 htcc
      have hb := positive_affine_input hb0 hb1 htcc
      have hlens : (affineBallRadius (N + 1) a0 a1 t,
          affineBallRadius (N + 1) b0 b1 t) ∈ ballPairLensDomain := by
        by_contra hn
        exact hnS (affineBallPair_deriv_mem_nonlens_levels N ha hb hn)
      exact affineBallPair_second_deriv_pos_of_lens N ha hb hlens hchange
    apply monotoneOn_of_nonnegative_deriv_off_finite_levels (convex_Icc (0 : ℝ) 1)
      (fun t ht => (affineBallPair_deriv_continuousAt N
        (positive_affine_input ha0 ha1 ht) (positive_affine_input hb0 hb1 ht)).continuousWithinAt)
      (show S.Finite by simp [S])
    · intro t ht hnS
      exact differentiableAt_of_deriv_ne_zero (hgood t ht hnS).ne'
    · intro t ht hnS
      exact (hgood t ht hnS).le
  · push_neg at hchange
    rcases hchange with ⟨haeq, hbeq⟩
    rw [haeq, hbeq]
    have hA : ∀ s : ℝ, (1 - s) * a0 + s * a0 = a0 := fun _ => by ring
    have hB : ∀ s : ℝ, (1 - s) * b0 + s * b0 = b0 := fun _ => by ring
    have he : affineBallPair (N + 1) a0 a0 b0 b0 =
        (fun _ : ℝ => ballPairInteraction (N + 1) (ballRadius (N + 1) a0)
          (ballRadius (N + 1) b0)) := by
      funext s
      simp only [affineBallPair, affineBallRadius, hA, hB]
    rw [he]
    intro x hx y hy hxy
    simp only [deriv_const, le_refl]

theorem affineBallPair_convexOn_Icc (N : ℕ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (affineBallPair (N + 1) a0 a1 b0 b1) := by
  have hc : ContinuousOn (affineBallPair (N + 1) a0 a1 b0 b1) (Icc (0 : ℝ) 1) :=
    fun t ht => (affineBallPair_hasDerivAt_positive N
      (positive_affine_input ha0 ha1 ht) (positive_affine_input hb0 hb1 ht)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (affineBallPair (N + 1) a0 a1 b0 b1)
      (interior (Icc (0 : ℝ) 1)) := fun t ht =>
    (affineBallPair_hasDerivAt_positive N
      (positive_affine_input ha0 ha1 (interior_subset ht))
      (positive_affine_input hb0 hb1 (interior_subset ht))).differentiableAt.differentiableWithinAt
  exact ((affineBallPair_deriv_monotoneOn_Icc N ha0 ha1 hb0 hb1).mono
    interior_subset).convexOn_of_deriv (convex_Icc (0 : ℝ) 1) hc hd

theorem affineBallPair_strictConvexOn_Icc_of_lens (N : ℕ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hchange : a1 ≠ a0 ∨ b1 ≠ b0)
    (hlens : ∀ t ∈ Ioo (0 : ℝ) 1,
      (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∈
        ballPairLensDomain) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (affineBallPair (N + 1) a0 a1 b0 b1) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc (0 : ℝ) 1)
    (fun t ht => (affineBallPair_hasDerivAt_positive N
      (positive_affine_input ha0 ha1 ht) (positive_affine_input hb0 hb1 ht)).continuousAt.continuousWithinAt)
  intro t ht
  have hti : t ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
  change 0 < deriv (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t
  exact affineBallPair_second_deriv_pos_of_lens N
    (positive_affine_input ha0 ha1 (interior_subset ht))
    (positive_affine_input hb0 hb1 (interior_subset ht)) (hlens t hti) hchange

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise Topology ENNReal

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballPairClosedDistanceSet (N : ℕ) (R r d : ℝ) : Set (Space N × Space N) :=
  ballPairDomain N R r \ {z | ‖z.1 - z.2‖ < d}

def ballPairDistanceInteraction (N : ℕ) (R r d : ℝ) : ℝ :=
  ((lebesgue N).prod (lebesgue N)).real (ballPairClosedDistanceSet N R r d) /
    ((lebesgue N).real (Metric.ball (0 : Space N) R) *
      (lebesgue N).real (Metric.ball (0 : Space N) r))

theorem ballPairClosedDistanceSet_measurable (N : ℕ) (R r d : ℝ) :
    MeasurableSet (ballPairClosedDistanceSet N R r d) :=
  (measurableSet_ball.prod measurableSet_ball).diff
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

theorem ballPairClosedDistanceSet_finite (N : ℕ) (R r d : ℝ) :
    ((lebesgue N).prod (lebesgue N)) (ballPairClosedDistanceSet N R r d) ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset (ballPairDomain_finite N R r)

theorem ballPairClosedDistanceSet_smul (N : ℕ) (R r : ℝ) {d : ℝ} (hd : 0 < d) :
    ballPairClosedDistanceSet N R r d = d • ballPairClosedTailSet N (R / d) (r / d) := by
  have hnorm (x : Space N) : ‖d⁻¹ • x‖ = ‖x‖ / d := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, div_eq_mul_inv]
    ring
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hd.ne']
  simp only [ballPairClosedDistanceSet, ballPairClosedTailSet, ballPairDomain,
    mem_diff, mem_prod, mem_setOf_eq, Metric.mem_ball, dist_zero_right,
    Prod.smul_fst, Prod.smul_snd, ← smul_sub, hnorm,
    div_lt_div_iff_of_pos_right hd, div_lt_one hd]

theorem ballPairClosedDistanceSet_real_scale (N : ℕ) (R r : ℝ) {d : ℝ}
    (hd : 0 < d) :
    ((lebesgue N).prod (lebesgue N)).real (ballPairClosedDistanceSet N R r d) =
      d ^ (N + N) * ((lebesgue N).prod (lebesgue N)).real
        (ballPairClosedTailSet N (R / d) (r / d)) := by
  rw [ballPairClosedDistanceSet_smul N R r hd]
  have h := Measure.addHaar_smul_of_nonneg ((lebesgue N).prod (lebesgue N)) hd.le
    (ballPairClosedTailSet N (R / d) (r / d))
  change (((lebesgue N).prod (lebesgue N))
    (d • ballPairClosedTailSet N (R / d) (r / d))).toReal = _
  simpa only [measureReal_def, Module.finrank_prod, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hd.le _)] using congrArg ENNReal.toReal h

theorem ballPairDistanceInteraction_eq_scale (N : ℕ) {R r d : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hd : 0 < d) :
    ballPairDistanceInteraction N R r d = ballPairInteraction N (R / d) (r / d) := by
  rw [ballPairDistanceInteraction, ballPairClosedDistanceSet_real_scale N R r hd,
    ballPairInteraction, ball_real_mass hR, ball_real_mass hr,
    ball_real_mass (div_pos hR hd), ball_real_mass (div_pos hr hd), div_pow, div_pow, pow_add]
  field_simp [(unitBallMass_pos N).ne', hR.ne', hr.ne', hd.ne'] <;> ring

theorem ballRadius_scaled_input {N : ℕ} (hN : 1 ≤ N) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) :
    ballRadius N (d ^ N * a) = ballRadius N a / d := by
  apply ballRadius_eq_of_ball_mass hN (mul_pos (pow_pos hd _) ha)
    (div_pos (ballRadius_pos ha) hd)
  rw [ball_real_mass (div_pos (ballRadius_pos ha) hd), div_pow]
  have hv := ballRadius_ball_mass hN ha
  rw [ball_real_mass (ballRadius_pos ha)] at hv
  calc
    ballRadius N a ^ N / d ^ N * unitBallMass N =
        (ballRadius N a ^ N * unitBallMass N) / d ^ N := by ring
    _ = a⁻¹ / d ^ N := by rw [hv]
    _ = (d ^ N * a)⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev]

private theorem ballLayer_row_integrable (N : ℕ) (k : ℝ → ℝ) (s : ℝ) :
    Integrable (ballLayer N k s) (lebesgue N) := by
  have heq : ballLayer N k s =
      (Metric.ball (0 : Space N) (ballRadius N (k s))).indicator (fun _ => k s) := by
    funext x
    simp only [ballLayer, indicator, Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

private theorem ballLayer_pair_tail_eq_indicator (N : ℕ) (k l : ℝ → ℝ) (s t d : ℝ) :
    (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)) =
      (ballPairClosedDistanceSet N (ballRadius N (k s)) (ballRadius N (l t)) d).indicator
        (fun _ => k s * l t) := by
  funext z
  by_cases hx : ‖z.1‖ < ballRadius N (k s)
  · by_cases hy : ‖z.2‖ < ballRadius N (l t)
    · by_cases hz : ‖z.1 - z.2‖ < d
      · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
          Metric.mem_ball, dist_zero_right, hx, hy, hz]
      · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
          Metric.mem_ball, dist_zero_right, hx, hy, hz]
    · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
        Metric.mem_ball, dist_zero_right, hx, hy]
  · simp [ballLayer, indicator, ballPairClosedDistanceSet, ballPairDomain,
      Metric.mem_ball, dist_zero_right, hx]

theorem ballLayer_pair_tail_integrable (N : ℕ) (k l : ℝ → ℝ) (s t d : ℝ) :
    Integrable (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1))
      ((lebesgue N).prod (lebesgue N)) := by
  rw [ballLayer_pair_tail_eq_indicator]
  exact (integrableOn_const (ballPairClosedDistanceSet_finite N _ _ d)).integrable_indicator
    (ballPairClosedDistanceSet_measurable N _ _ d)

theorem ballLayer_pair_tail_eq_distanceInteraction {N : ℕ} (hN : 1 ≤ N)
    (k l : ℝ → ℝ) {s t : ℝ} (hs : 0 < k s) (ht : 0 < l t) (d : ℝ) :
    (∫ z : Space N × Space N,
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)
      ∂((lebesgue N).prod (lebesgue N))) =
      ballPairDistanceInteraction N (ballRadius N (k s)) (ballRadius N (l t)) d := by
  have hi := ballLayer_pair_tail_integrable N k l s t d
  rw [ballLayer_pair_tail_eq_indicator,
    integral_indicator_const _ (ballPairClosedDistanceSet_measurable N _ _ d), smul_eq_mul,
    ballPairDistanceInteraction, ballRadius_ball_mass hN hs, ballRadius_ball_mass hN ht]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

theorem ballLayer_pair_near_integrable (N : ℕ) (k l : ℝ → ℝ) (s t d : ℝ) :
    Integrable (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0))
      ((lebesgue N).prod (lebesgue N)) := by
  have hi := (ballLayer_row_integrable N k s).mul_prod (ballLayer_row_integrable N l t)
  have hj : Integrable (({z : Space N × Space N | ‖z.1 - z.2‖ < d}).indicator
      (fun z => ballLayer N k s z.1 * ballLayer N l t z.2))
      ((lebesgue N).prod (lebesgue N)) := hi.indicator
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  apply hj.congr
  exact Filter.Eventually.of_forall (fun z => by
    by_cases hz : ‖z.1 - z.2‖ < d
    · simp only [indicator, mem_setOf_eq, if_pos hz, mul_one]
    · simp only [indicator, mem_setOf_eq, if_neg hz, mul_zero])

theorem ballLayer_pair_near_eq_one_sub_scaled_interaction {N : ℕ} (hN : 1 ≤ N)
    (k l : ℝ → ℝ) {s t d : ℝ} (hs : 0 < k s) (ht : 0 < l t) (hd : 0 < d) :
    (∫ z : Space N × Space N,
      ballLayer N k s z.1 * ballLayer N l t z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
      ∂((lebesgue N).prod (lebesgue N))) =
      1 - ballPairInteraction N (ballRadius N (k s) / d) (ballRadius N (l t) / d) := by
  have hsum :
      (∫ z : Space N × Space N,
        ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
        ∂((lebesgue N).prod (lebesgue N))) +
      (∫ z : Space N × Space N,
        ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)
        ∂((lebesgue N).prod (lebesgue N))) = 1 := by
    rw [← integral_add (ballLayer_pair_near_integrable N k l s t d)
      (ballLayer_pair_tail_integrable N k l s t d)]
    calc
      _ = ∫ z : Space N × Space N, ballLayer N k s z.1 * ballLayer N l t z.2
          ∂((lebesgue N).prod (lebesgue N)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by
          by_cases hz : ‖z.1 - z.2‖ < d <;> simp [hz])
      _ = (∫ x, ballLayer N k s x ∂lebesgue N) *
          ∫ y, ballLayer N l t y ∂lebesgue N := integral_prod_mul _ _
      _ = 1 := by rw [ballLayer_row_mass hN k hs, ballLayer_row_mass hN l ht, one_mul]
  rw [ballLayer_pair_tail_eq_distanceInteraction hN k l hs ht d,
    ballPairDistanceInteraction_eq_scale N (ballRadius_pos hs) (ballRadius_pos ht) hd] at hsum
  linarith only [hsum]

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

def gamma (params : Parameters) (A : ℝ) : ℝ :=
  params.q * A ^ (2 - entropyExponent params) / (2 * (entropyExponent params - 1))

def energyFactor (params : Parameters) (A : ℝ) : ℝ :=
  params.q / (A ^ entropyExponent params * (entropyExponent params - 1))

def densityPotential (params : Parameters) (sigma : Profile params.N)
    (x : Space params.N) : ℝ :=
  ∫ y, rieszKernel params.N params.alpha (x - y) * sigma y ∂lebesgue params.N

def densityInteraction (params : Parameters) (sigma : Profile params.N) : ℝ :=
  ∫ x, sigma x * densityPotential params sigma x ∂lebesgue params.N

def attractiveKernel (params : Parameters) (A : ℝ) (x : Space params.N) : ℝ :=
  -gamma params A * rieszKernel params.N params.alpha x

def attractivePotential (params : Parameters) (A : ℝ) (sigma : Profile params.N)
    (x : Space params.N) : ℝ :=
  ∫ y, attractiveKernel params A (x - y) * sigma y ∂lebesgue params.N

def probabilityEnergy (params : Parameters) (A : ℝ) (sigma : Profile params.N) : ℝ :=
  (∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N) /
      (entropyExponent params - 1) +
    (∫ x, sigma x * attractivePotential params A sigma x ∂lebesgue params.N) / 2

theorem gamma_pos {params : Parameters} (hq : 4 ≤ params.q) {A : ℝ} (hA : 0 < A) :
    0 < gamma params A := by
  have hm := entropyExponent_ge_two hq
  unfold gamma
  exact div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hA _))
    (mul_pos two_pos (by linarith))

theorem energyFactor_pos {params : Parameters} (hq : 4 ≤ params.q)
    {A : ℝ} (hA : 0 < A) : 0 < energyFactor params A := by
  have hm := entropyExponent_ge_two hq
  unfold energyFactor
  exact div_pos (by linarith) (mul_pos (Real.rpow_pos_of_pos hA _) (by linarith))

theorem attractivePotential_eq (params : Parameters) (A : ℝ)
    (sigma : Profile params.N) (x : Space params.N) :
    attractivePotential params A sigma x = -gamma params A * densityPotential params sigma x := by
  unfold attractivePotential attractiveKernel densityPotential
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

theorem probabilityEnergy_eq (params : Parameters) (A : ℝ) (sigma : Profile params.N) :
    probabilityEnergy params A sigma =
      (∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N) /
        (entropyExponent params - 1) - gamma params A / 2 * densityInteraction params sigma := by
  unfold probabilityEnergy densityInteraction
  simp_rw [attractivePotential_eq]
  have hi : (∫ x, sigma x * (-gamma params A * densityPotential params sigma x)
        ∂lebesgue params.N) =
      -gamma params A * ∫ x, sigma x * densityPotential params sigma x ∂lebesgue params.N := by
    calc
      _ = ∫ x, -gamma params A * (sigma x * densityPotential params sigma x)
          ∂lebesgue params.N := by congr 1; funext x; ring
      _ = _ := integral_const_mul _ _
  rw [hi]
  ring

theorem liftDensity_absPow_quadratic {params : Parameters} (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    absPow params.p (liftDensity A sigma) =ᵐ[lebesgue params.N] fun x => A * sigma x := by
  have hsq := liftDensity_square hsigma hA
  filter_upwards [hsq] with x hx
  simpa only [absPow, hp, Real.rpow_two, sq_abs] using hx

theorem liftDensity_potential {params : Parameters} (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 ≤ A) (x : Space params.N) :
    potential params (liftDensity A sigma) x = A * densityPotential params sigma x := by
  unfold potential densityPotential
  calc
    _ = ∫ y, A * (rieszKernel params.N params.alpha (x - y) * sigma y)
        ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [liftDensity_absPow_quadratic hp hsigma hA] with y hy
      rw [hy]
      ring
    _ = _ := integral_const_mul _ _

theorem liftDensity_interaction {params : Parameters} (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    interaction params (liftDensity A sigma) = A ^ 2 * densityInteraction params sigma := by
  unfold interaction densityInteraction
  calc
    _ = ∫ x, A ^ 2 * (sigma x * densityPotential params sigma x) ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [liftDensity_absPow_quadratic hp hsigma hA] with x hx
      rw [liftDensity_potential hp hsigma hA, hx]
      ring
    _ = _ := integral_const_mul _ _

theorem densityPotential_integrable_ae {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    ∀ᵐ x ∂lebesgue params.N,
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) * sigma y)
        (lebesgue params.N) := by
  have hrows := (liftDensity_admissible hparams hsigma hA.le).potential_integrable_ae hparams
  filter_upwards [hrows] with x hx
  apply (hx.const_mul A⁻¹).congr
  filter_upwards [liftDensity_absPow_quadratic hp hsigma hA.le] with y hy
  rw [hy]
  field_simp [hA.ne']

theorem densityInteraction_outer_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    Integrable (fun x => sigma x * densityPotential params sigma x) (lebesgue params.N) := by
  have hi := (liftDensity_admissible hparams hsigma hA.le).outer_integrable hparams
  apply (hi.const_mul ((A ^ 2)⁻¹)).congr
  filter_upwards [liftDensity_absPow_quadratic hp hsigma hA.le] with x hx
  rw [liftDensity_potential hp hsigma hA.le, hx]
  field_simp [hA.ne']
  <;> ring

theorem densityInteraction_double_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    Integrable (fun z : Space params.N × Space params.N =>
      sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hi := (liftDensity_admissible hparams hsigma hA.le).coulomb_integrable hparams
  have hsq := liftDensity_absPow_quadratic hp hsigma hA.le
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsq
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsq
  apply (hi.const_mul ((A ^ 2)⁻¹)).congr
  filter_upwards [hfst, hsnd] with z hz₁ hz₂
  change absPow params.p (liftDensity A sigma) z.1 = A * sigma z.1 at hz₁
  change absPow params.p (liftDensity A sigma) z.2 = A * sigma z.2 at hz₂
  rw [hz₁, hz₂]
  field_simp [hA.ne']
  <;> ring

theorem densityInteraction_eq_double {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    densityInteraction params sigma =
      ∫ z : Space params.N × Space params.N,
        sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  rw [integral_prod _ (densityInteraction_double_integrable hparams hp hsigma hA)]
  unfold densityInteraction densityPotential
  congr 1
  funext x
  change sigma x * (∫ y, rieszKernel params.N params.alpha (x - y) * sigma y
      ∂lebesgue params.N) =
    ∫ y, sigma x * (rieszKernel params.N params.alpha (x - y) * sigma y)
      ∂lebesgue params.N
  exact (integral_const_mul (sigma x) _).symm

theorem gamma_eq {params : Parameters} {A : ℝ} (hA : 0 < A) :
    gamma params A = params.q * A ^ 2 /
      (2 * (A ^ entropyExponent params) * (entropyExponent params - 1)) := by
  unfold gamma
  rw [Real.rpow_sub hA, Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem probabilityEnergy_eq_fixedMassEnergy {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2) (hq : 4 ≤ params.q)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    probabilityEnergy params A sigma =
      energyFactor params A * fixedMassEnergy params (liftDensity A sigma) := by
  have hm : entropyExponent params - 1 ≠ 0 := by have := entropyExponent_ge_two hq; linarith
  have hAm := (Real.rpow_pos_of_pos hA (entropyExponent params)).ne'
  rw [probabilityEnergy_eq, gamma_eq hA]
  unfold fixedMassEnergy energyFactor
  rw [liftDensity_localLq hsigma hA.le, liftDensity_interaction hp hsigma hA.le]
  field_simp [hm, hAm, hparams.q_pos.ne']
  <;> ring

theorem ground_probabilityEnergy_eq {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q) :
    probabilityEnergy params (massL2 u) (normalizedDensity u) =
      energyFactor params (massL2 u) * fixedMassEnergy params u := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  rw [probabilityEnergy_eq_fixedMassEnergy hu.isAdmissible hp hq
    (ground_normalizedDensity_domain hu) hA]
  have hAE := liftDensity_normalizedDensity hu.isSolution.2.1 hA
  unfold fixedMassEnergy
  rw [localLq_congr_ae hAE, interaction_congr_ae hAE]

theorem ground_probabilityEnergy_minimizes {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    probabilityEnergy params (massL2 u) (normalizedDensity u) ≤
      probabilityEnergy params (massL2 u) sigma := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  rw [ground_probabilityEnergy_eq hu hp hq,
    probabilityEnergy_eq_fixedMassEnergy hu.isAdmissible hp hq hsigma hA]
  apply mul_le_mul_of_nonneg_left _ (energyFactor_pos hq hA).le
  exact ground_fixed_mass_minimizes hu hp hq
    (liftDensity_admissible hu.isAdmissible hsigma hA.le) (liftDensity_massL2 hsigma hA.le)

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def rieszDistanceWeight (N : ℕ) (alpha s : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * s ^ (alpha - (N : ℝ) - 1)

def rieszDistanceRow (N : ℕ) (alpha d s : ℝ) : ℝ :=
  if d < s then rieszDistanceWeight N alpha s else 0

theorem rieszDistanceWeight_pos {N : ℕ} {alpha s : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hs : 0 < s) :
    0 < rieszDistanceWeight N alpha s :=
  mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos hs _)

theorem rieszDistanceRow_eq_indicator (N : ℕ) (alpha d : ℝ) :
    rieszDistanceRow N alpha d = (Ioi d).indicator (rieszDistanceWeight N alpha) := rfl

theorem rieszDistanceRow_integrable {N : ℕ} {alpha d : ℝ}
    (haN : alpha < (N : ℝ)) (hd : 0 < d) :
    IntegrableOn (rieszDistanceRow N alpha d) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (rieszDistanceWeight N alpha) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : alpha - (N : ℝ) - 1 < -1) hd).const_mul
      (rieszConstant N alpha * ((N : ℝ) - alpha))
  rw [rieszDistanceRow_eq_indicator]
  change Integrable ((Ioi d).indicator (rieszDistanceWeight N alpha))
    (volume.restrict (Ioi (0 : ℝ)))
  rw [integrable_indicator_iff measurableSet_Ioi]
  change Integrable (rieszDistanceWeight N alpha)
    ((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi d))
  rw [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  exact hi

theorem integral_rieszDistanceRow {N : ℕ} {alpha d : ℝ}
    (haN : alpha < (N : ℝ)) (hd : 0 < d) :
    (∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha d s) =
      rieszConstant N alpha * d ^ (alpha - (N : ℝ)) := by
  rw [rieszDistanceRow_eq_indicator, integral_indicator measurableSet_Ioi]
  change (∫ s, rieszDistanceWeight N alpha s
    ∂((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi d))) = _
  rw [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  unfold rieszDistanceWeight
  rw [integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : alpha - (N : ℝ) - 1 < -1) hd]
  rw [show alpha - (N : ℝ) - 1 + 1 = alpha - (N : ℝ) by ring]
  have hn : alpha - (N : ℝ) ≠ 0 := (sub_neg.mpr haN).ne
  field_simp [hn] <;> ring

theorem rieszKernel_eq_distance_row_integral {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N alpha x = ∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha ‖x‖ s := by
  rw [integral_rieszDistanceRow haN (norm_pos_iff.mpr hx),
    rieszKernel_eq_of_ne_zero N alpha hx]

theorem rieszKernel_eq_distance_row_integral_ae {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      rieszKernel N alpha (z.1 - z.2) =
        ∫ s in Ioi (0 : ℝ), rieszDistanceRow N alpha ‖z.1 - z.2‖ s := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hxy : ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      z.1 - z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
    exact Filter.Eventually.of_forall (fun x => by
      have h : ∀ᵐ y ∂lebesgue N, y ≠ x := by
        simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
      filter_upwards [h] with y hy
      exact fun hn => hy (sub_eq_zero.mp hn).symm)
  filter_upwards [hxy] with z hz
  exact rieszKernel_eq_distance_row_integral haN hz

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def densityNearDistance (params : Parameters) (sigma : Profile params.N) (s : ℝ) : ℝ :=
  ∫ z : Space params.N × Space params.N,
    (if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0)
    ∂((lebesgue params.N).prod (lebesgue params.N))

def densityRieszDistanceIntegrand (params : Parameters) (sigma : Profile params.N)
    (zs : (Space params.N × Space params.N) × ℝ) : ℝ :=
  (sigma zs.1.1 * sigma zs.1.2) *
    rieszDistanceRow params.N params.alpha ‖zs.1.1 - zs.1.2‖ zs.2

private theorem pair_coefficient_nonnegative_ae {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    ∀ᵐ z : Space params.N × Space params.N
      ∂((lebesgue params.N).prod (lebesgue params.N)),
      0 ≤ sigma z.1 * sigma z.2 := by
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsigma.1
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue params.N) (ν := lebesgue params.N)).ae hsigma.1
  filter_upwards [hfst, hsnd] with z h₁ h₂
  exact mul_nonneg h₁ h₂

private theorem pair_difference_ne_zero_ae {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
      z.1 - z.2 ≠ 0 := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet.compl).mpr
  exact Filter.Eventually.of_forall (fun x => by
    have h : ∀ᵐ y ∂lebesgue N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
    filter_upwards [h] with y hy
    exact fun hn => hy (sub_eq_zero.mp hn).symm)

private theorem integral_norm_const_mul_nonnegative {nu : Measure ℝ}
    {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ᵐ s ∂nu, 0 ≤ f s) :
    (∫ s, ‖c * f s‖ ∂nu) = c * ∫ s, f s ∂nu := by
  calc
    _ = ∫ s, c * f s ∂nu := by
      apply integral_congr_ae
      filter_upwards [hf] with s hs
      exact Real.norm_of_nonneg (mul_nonneg hc hs)
    _ = _ := integral_const_mul c f

theorem densityNearDistance_integrable {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) (s : ℝ) :
    Integrable (fun z : Space params.N × Space params.N =>
      if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  change Integrable (({z : Space params.N × Space params.N | ‖z.1 - z.2‖ < s}).indicator
    (fun z => sigma z.1 * sigma z.2)) _
  exact (hsigma.2.1.mul_prod hsigma.2.1).indicator
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

theorem densityNearDistance_nonnegative {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) (s : ℝ) :
    0 ≤ densityNearDistance params sigma s := by
  apply integral_nonneg_of_ae
  filter_upwards [pair_coefficient_nonnegative_ae hsigma] with z hz
  change (0 : ℝ) ≤ if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0
  by_cases h : ‖z.1 - z.2‖ < s
  · simpa only [if_pos h] using hz
  · simp only [if_neg h, le_refl]

theorem densityNearDistance_le_one {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) (s : ℝ) :
    densityNearDistance params sigma s ≤ 1 := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hcoeff := hsigma.2.1.mul_prod hsigma.2.1
  calc
    densityNearDistance params sigma s ≤
        ∫ z : Space params.N × Space params.N, sigma z.1 * sigma z.2
          ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_mono_ae (densityNearDistance_integrable hsigma s) hcoeff
      filter_upwards [pair_coefficient_nonnegative_ae hsigma] with z hz
      by_cases h : ‖z.1 - z.2‖ < s
      · simp only [if_pos h, le_refl]
      · simpa only [if_neg h] using hz
    _ = (∫ x, sigma x ∂lebesgue params.N) * ∫ y, sigma y ∂lebesgue params.N :=
      integral_prod_mul sigma sigma
    _ = 1 := by rw [hsigma.2.2.1, one_mul]

theorem rieszDistanceRows_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (fun zs : (Space N × Space N) × ℝ =>
      rieszDistanceRow N alpha ‖zs.1.1 - zs.1.2‖ zs.2) := by
  unfold rieszDistanceRow rieszDistanceWeight
  exact Measurable.ite
    (isOpen_lt (continuous_fst.fst.sub continuous_fst.snd).norm continuous_snd).measurableSet
    ((measurable_const.mul measurable_const).mul
      (measurable_snd.pow_const (alpha - (N : ℝ) - 1))) measurable_const

theorem densityRieszDistance_aestronglyMeasurable {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    AEStronglyMeasurable (densityRieszDistanceIntegrand params sigma)
      (((lebesgue params.N).prod (lebesgue params.N)).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm := hsigma.2.1.aestronglyMeasurable.aemeasurable
  have hcoeff : AEMeasurable (fun z : Space params.N × Space params.N =>
      sigma z.1 * sigma z.2) ((lebesgue params.N).prod (lebesgue params.N)) :=
    hm.comp_fst.mul hm.comp_snd
  exact (hcoeff.comp_fst.mul
    (rieszDistanceRows_measurable params.N params.alpha).aemeasurable).aestronglyMeasurable

theorem densityRieszDistance_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    Integrable (densityRieszDistanceIntegrand params sigma)
      (((lebesgue params.N).prod (lebesgue params.N)).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hrow_nonneg (d : ℝ) : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ rieszDistanceRow params.N params.alpha d s := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioi :
      ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), s ∈ Ioi (0 : ℝ))] with s hs
    change 0 < s at hs
    unfold rieszDistanceRow
    split_ifs
    · exact (rieszDistanceWeight_pos hparams.alpha_pos hparams.alpha_lt_N hs).le
    · exact le_rfl
  apply (integrable_prod_iff (densityRieszDistance_aestronglyMeasurable hsigma)).mpr
  refine ⟨?_, ?_⟩
  · filter_upwards [pair_difference_ne_zero_ae hparams.1] with z hz
    exact (rieszDistanceRow_integrable hparams.alpha_lt_N (norm_pos_iff.mpr hz)).const_mul
      (sigma z.1 * sigma z.2)
  · have hi := densityInteraction_double_integrable hparams hp hsigma (A := 1) zero_lt_one
    apply hi.congr
    filter_upwards [pair_coefficient_nonnegative_ae hsigma,
      rieszKernel_eq_distance_row_integral_ae hparams.1 hparams.alpha_lt_N] with z hc hk
    change sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2) =
      ∫ s in Ioi (0 : ℝ),
        ‖(sigma z.1 * sigma z.2) *
          rieszDistanceRow params.N params.alpha ‖z.1 - z.2‖ s‖
    rw [integral_norm_const_mul_nonnegative hc (hrow_nonneg _), ← hk]
    ring

theorem densityRieszDistance_spatial_integral (params : Parameters)
    (sigma : Profile params.N) (s : ℝ) :
    (∫ z : Space params.N × Space params.N,
      densityRieszDistanceIntegrand params sigma (z, s)
      ∂((lebesgue params.N).prod (lebesgue params.N))) =
      rieszDistanceWeight params.N params.alpha s * densityNearDistance params sigma s := by
  calc
    _ = ∫ z : Space params.N × Space params.N,
        rieszDistanceWeight params.N params.alpha s *
          (if ‖z.1 - z.2‖ < s then sigma z.1 * sigma z.2 else 0)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      unfold densityRieszDistanceIntegrand rieszDistanceRow
      split_ifs <;> ring
    _ = _ := integral_const_mul _ _

theorem densityDistanceLayer_outer_integrable {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    IntegrableOn (fun s => rieszDistanceWeight params.N params.alpha s *
      densityNearDistance params sigma s) (Ioi (0 : ℝ)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  apply (densityRieszDistance_integrable hparams hp hsigma).integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun s =>
    densityRieszDistance_spatial_integral params sigma s)

theorem densityInteraction_eq_distance_layers {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    densityInteraction params sigma = ∫ s in Ioi (0 : ℝ),
      rieszDistanceWeight params.N params.alpha s * densityNearDistance params sigma s := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hi := densityRieszDistance_integrable hparams hp hsigma
  calc
    _ = ∫ z : Space params.N × Space params.N,
        sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) :=
      densityInteraction_eq_double hparams hp hsigma (A := 1) zero_lt_one
    _ = ∫ z : Space params.N × Space params.N,
        (∫ s in Ioi (0 : ℝ), densityRieszDistanceIntegrand params sigma (z, s))
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      filter_upwards [rieszKernel_eq_distance_row_integral_ae hparams.1 hparams.alpha_lt_N]
        with z hz
      change sigma z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * sigma z.2) =
        ∫ s in Ioi (0 : ℝ), (sigma z.1 * sigma z.2) *
          rieszDistanceRow params.N params.alpha ‖z.1 - z.2‖ s
      rw [integral_const_mul, ← hz]
      ring
    _ = ∫ zs, densityRieszDistanceIntegrand params sigma zs
        ∂(((lebesgue params.N).prod (lebesgue params.N)).prod
          (volume.restrict (Ioi (0 : ℝ)))) := (integral_prod _ hi).symm
    _ = ∫ s in Ioi (0 : ℝ), ∫ z : Space params.N × Space params.N,
        densityRieszDistanceIntegrand params sigma (z, s)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := integral_prod_symm _ hi
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun s =>
      densityRieszDistance_spatial_integral params sigma s))

end TfcTf000.P2Mass
end
