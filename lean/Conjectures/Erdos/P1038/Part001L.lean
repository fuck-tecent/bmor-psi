import Mathlib

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
open Set
namespace Erdos1038
noncomputable section
def platformCenter (a : ℝ) : ℝ := (a + 2) / 2
def platformRadius (a : ℝ) : ℝ := (2 - a) / 2
def platformCapacity (a : ℝ) : ℝ := (2 - a) / 4
def platformD0 (a : ℝ) : ℝ :=
  (a + 2 + 2 * Real.sqrt (2 * a)) / 4
def platformDensityCoefficient (k a d : ℝ) : ℝ :=
  k + 1 - k * Real.sqrt (2 * a) / d
def platformThreshold (k : ℝ) : ℝ :=
  2 * (k / (k + 1)) ^ 2
lemma platformCenter_sub_radius (a : ℝ) :
    platformCenter a - platformRadius a = a := by
  simp [platformCenter, platformRadius]
  ring
lemma platformCenter_add_radius (a : ℝ) :
    platformCenter a + platformRadius a = 2 := by
  simp [platformCenter, platformRadius]
  ring
lemma platformRadius_pos {a : ℝ} (ha : a < 2) :
    0 < platformRadius a := by
  simp [platformRadius]
  linarith
lemma platformCapacity_pos {a : ℝ} (ha : a < 2) :
    0 < platformCapacity a := by
  simp [platformCapacity]
  linarith
lemma platformThreshold_nonneg {k : ℝ} : 0 ≤ platformThreshold k := by
  exact mul_nonneg (by norm_num) (sq_nonneg _)
lemma platformDensityCoefficient_monoOn {k a : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) :
    MonotoneOn (platformDensityCoefficient k a) (Ici a) := by
  intro d hd e he hde
  have hd0 : 0 < d := ha.trans_le hd
  have he0 : 0 < e := hd0.trans_le hde
  have hsqrt : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
  have hdiv : Real.sqrt (2 * a) / e ≤ Real.sqrt (2 * a) / d := by
    exact div_le_div_of_nonneg_left hsqrt hd0 hde
  unfold platformDensityCoefficient
  apply sub_le_sub_left
  simpa [mul_div_assoc] using! mul_le_mul_of_nonneg_left hdiv hk
lemma platformThreshold_iff_square {k a : ℝ} (hk : 0 ≤ k) :
    platformThreshold k ≤ a ↔ 2 * k ^ 2 ≤ a * (k + 1) ^ 2 := by
  have hk1 : 0 < k + 1 := by linarith
  rw [platformThreshold]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg (k + 1))
    field_simp [hk1.ne'] at hmul
    nlinarith
  · intro h
    rw [show k / (k + 1) = k * (k + 1)⁻¹ by ring]
    rw [mul_pow]
    field_simp [hk1.ne']
    nlinarith
lemma platformDensityCoefficient_at_left_nonneg_iff
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    0 ≤ platformDensityCoefficient k a a ↔ platformThreshold k ≤ a := by
  have hk1 : 0 < k + 1 := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
  have hsqrtSq : (Real.sqrt (2 * a)) ^ 2 = 2 * a :=
    Real.sq_sqrt (by positivity)
  rw [platformThreshold_iff_square hk]
  unfold platformDensityCoefficient
  rw [sub_nonneg, div_le_iff₀ ha]
  have hleft : 0 ≤ k * Real.sqrt (2 * a) := mul_nonneg hk hsqrt0
  have hright : 0 ≤ (k + 1) * a := mul_nonneg hk1.le ha.le
  rw [← (sq_le_sq₀ hleft hright)]
  rw [mul_pow, hsqrtSq, mul_pow]
  constructor <;> intro h
  · nlinarith [mul_pos ha (show 0 < a by exact ha)]
  · nlinarith [mul_pos ha (show 0 < a by exact ha)]
theorem platformDensityCoefficient_nonneg_iff
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2) :
    (∀ d ∈ Icc a 2, 0 ≤ platformDensityCoefficient k a d) ↔
      platformThreshold k ≤ a := by
  constructor
  · intro h
    exact (platformDensityCoefficient_at_left_nonneg_iff hk ha).1
      (h a ⟨le_rfl, by linarith⟩)
  · intro hthreshold d hd
    have hleft :=
      (platformDensityCoefficient_at_left_nonneg_iff hk ha).2 hthreshold
    exact hleft.trans
      (platformDensityCoefficient_monoOn hk ha
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd.1) hd.1)
def platformCrossingScale (a x : ℝ) : ℝ :=
  Real.sqrt ((a - x) * (2 - x))
def adjointNormalization
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : ℝ :=
  sigmaMinus * platformCrossingScale a xMinus / (a - xMinus) +
    sigmaPlus * platformCrossingScale a xPlus / (a - xPlus)
def adjointNumerator
    (a xMinus xPlus sigmaMinus sigmaPlus d : ℝ) : ℝ :=
  adjointNormalization a xMinus xPlus sigmaMinus sigmaPlus -
    sigmaMinus * platformCrossingScale a xMinus / (d - xMinus) -
    sigmaPlus * platformCrossingScale a xPlus / (d - xPlus)
lemma platformCrossingScale_pos {a x : ℝ} (hxa : x < a) (ha2 : a < 2) :
    0 < platformCrossingScale a x := by
  rw [platformCrossingScale]
  apply Real.sqrt_pos.2
  exact mul_pos (sub_pos.mpr hxa) (sub_pos.mpr (hxa.trans ha2))
@[simp]
lemma adjointNumerator_at_left
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) :
    adjointNumerator a xMinus xPlus sigmaMinus sigmaPlus a = 0 := by
  unfold adjointNumerator adjointNormalization
  field_simp [(sub_pos.mpr hxMinus).ne', (sub_pos.mpr hxPlus).ne']
  ring
lemma adjoint_fraction_strictMonoOn
    {a x sigma : ℝ} (hxa : x < a) (hsigma : 0 < sigma) :
    StrictMonoOn (fun d ↦ -(sigma / (d - x))) (Ici a) := by
  intro d hd e he hde
  have hdx : 0 < d - x := sub_pos.mpr (hxa.trans_le hd)
  have hex : 0 < e - x := sub_pos.mpr (hxa.trans_le he)
  have hrecip : sigma / (e - x) < sigma / (d - x) := by
    exact div_lt_div_of_pos_left hsigma hdx (sub_lt_sub_right hde x)
  linarith
theorem adjointNumerator_strictMonoOn
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    StrictMonoOn
      (adjointNumerator a xMinus xPlus sigmaMinus sigmaPlus) (Ici a) := by
  have hKMinus := platformCrossingScale_pos hxMinus ha2
  have hKPlus := platformCrossingScale_pos hxPlus ha2
  have hminus := adjoint_fraction_strictMonoOn hxMinus
    (mul_pos hsigmaMinus hKMinus)
  have hplus := adjoint_fraction_strictMonoOn hxPlus
    (mul_pos hsigmaPlus hKPlus)
  intro d hd e he hde
  have hm := hminus hd he hde
  have hp := hplus hd he hde
  unfold adjointNumerator
  dsimp only at hm hp
  linarith
theorem adjointNumerator_nonneg_on
    {a xMinus xPlus sigmaMinus sigmaPlus d : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hd : d ∈ Icc a 2) :
    0 ≤ adjointNumerator a xMinus xPlus sigmaMinus sigmaPlus d := by
  rw [← adjointNumerator_at_left hxMinus hxPlus]
  exact (adjointNumerator_strictMonoOn hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2).monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd.1) hd.1
theorem adjointNumerator_pos_of_left_lt
    {a xMinus xPlus sigmaMinus sigmaPlus d : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (had : a < d) :
    0 < adjointNumerator a xMinus xPlus sigmaMinus sigmaPlus d := by
  rw [← adjointNumerator_at_left hxMinus hxPlus]
  exact adjointNumerator_strictMonoOn hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr had.le) had
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def platformAngularDistance (a θ : ℝ) : ℝ :=
  platformCenter a - platformRadius a * Real.cos θ
def platformAngularDensity (k a θ : ℝ) : ℝ :=
  platformDensityCoefficient k a (platformAngularDistance a θ)
@[simp]
lemma platformAngularDistance_zero (a : ℝ) :
    platformAngularDistance a 0 = a := by
  simp [platformAngularDistance, platformCenter_sub_radius]
@[simp]
lemma platformAngularDistance_pi (a : ℝ) :
    platformAngularDistance a Real.pi = 2 := by
  simp [platformAngularDistance, platformCenter_add_radius]
lemma platformAngularDistance_mem_Icc {a θ : ℝ}
    (ha2 : a ≤ 2) (_hθ : θ ∈ Icc 0 Real.pi) :
    platformAngularDistance a θ ∈ Icc a 2 := by
  have hr : 0 ≤ platformRadius a := by
    simp [platformRadius]
    linarith
  have hcosLower : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcosUpper : Real.cos θ ≤ 1 := Real.cos_le_one θ
  constructor
  · simp only [platformAngularDistance, platformCenter, platformRadius]
    nlinarith
  · simp only [platformAngularDistance, platformCenter, platformRadius]
    nlinarith
lemma platformAngularDistance_pos {a θ : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) (hθ : θ ∈ Icc 0 Real.pi) :
    0 < platformAngularDistance a θ :=
  ha.trans_le (platformAngularDistance_mem_Icc ha2 hθ).1
lemma platformAngularDensity_nonneg {k a θ : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a) (hθ : θ ∈ Icc 0 Real.pi) :
    0 ≤ platformAngularDensity k a θ := by
  apply (platformDensityCoefficient_nonneg_iff hk ha ha2).2 hthreshold
  exact platformAngularDistance_mem_Icc ha2 hθ
def platformReciprocalPrimitive (a x : ℝ) : ℝ :=
  2 / Real.sqrt (2 * a) *
    Real.arctan
      ((platformRadius a + platformCenter a * Real.tan (x / 2)) /
        Real.sqrt (2 * a))
private lemma platformCenter_sq_sub_radius_sq (a : ℝ) :
    platformCenter a ^ 2 - platformRadius a ^ 2 = 2 * a := by
  simp only [platformCenter, platformRadius]
  ring
private lemma platformReciprocalPrimitive_derivative_identity
    {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ 2)
    (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    2 / Real.sqrt (2 * a) *
          (1 /
              (1 +
                ((platformRadius a + platformCenter a * Real.tan (x / 2)) /
                    Real.sqrt (2 * a)) ^ 2) *
            ((platformCenter a * (1 / Real.cos (x / 2) ^ 2 * (1 / 2))) /
              Real.sqrt (2 * a))) =
      1 / (platformCenter a + platformRadius a * Real.sin x) := by
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have hsSq : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  rcases hx with ⟨hxLower, hxUpper⟩
  have hhalf : -(Real.pi / 2) < x / 2 ∧ x / 2 < Real.pi / 2 := by
    constructor <;> nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo hhalf
  have hsum :
      0 < 1 +
        ((platformRadius a + platformCenter a * Real.tan (x / 2)) /
          Real.sqrt (2 * a)) ^ 2 := by positivity
  have hr : 0 ≤ platformRadius a := by
    simp [platformRadius]
    linarith
  have hden : 0 < platformCenter a + platformRadius a * Real.sin x := by
    have hsin : -1 ≤ Real.sin x := Real.neg_one_le_sin x
    have hleft := platformCenter_sub_radius a
    nlinarith
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hs.ne', hc.ne', hsum.ne', hden.ne']
  rw [show Real.sin x =
      2 * Real.sin (x / 2) * Real.cos (x / 2) by
        rw [← Real.sin_two_mul]
        congr 2
        ring]
  have htrig := Real.sin_sq_add_cos_sq (x / 2)
  have hcr := platformCenter_sq_sub_radius_sq a
  nlinarith
lemma hasDerivAt_platformReciprocalPrimitive {a x : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2)
    (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (platformReciprocalPrimitive a)
      (1 / (platformCenter a + platformRadius a * Real.sin x)) x := by
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  rcases hx with ⟨hxLower, hxUpper⟩
  have hhalf : -(Real.pi / 2) < x / 2 ∧ x / 2 < Real.pi / 2 := by
    constructor <;> nlinarith [Real.pi_pos]
  have hc : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo hhalf).ne'
  have ht : HasDerivAt (fun y : ℝ ↦ Real.tan (y / 2))
      (1 / Real.cos (x / 2) ^ 2 * (1 / 2)) x :=
    by
      convert! (Real.hasDerivAt_tan hc).comp x
        ((hasDerivAt_id x).div_const 2) using 1
  have hu : HasDerivAt
      (fun y : ℝ ↦
        (platformRadius a + platformCenter a * Real.tan (y / 2)) /
          Real.sqrt (2 * a))
      ((platformCenter a * (1 / Real.cos (x / 2) ^ 2 * (1 / 2))) /
        Real.sqrt (2 * a)) x := by
    convert! ((ht.const_mul (platformCenter a)).const_add (platformRadius a)).div_const
      (Real.sqrt (2 * a)) using 1
  have hfinal := hu.arctan.const_mul (2 / Real.sqrt (2 * a))
  rw [platformReciprocalPrimitive_derivative_identity ha ha2 ⟨hxLower, hxUpper⟩] at hfinal
  simpa only [platformReciprocalPrimitive] using! hfinal
private lemma platformShiftedDenominator_pos {a x : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    0 < platformCenter a + platformRadius a * Real.sin x := by
  have hr : 0 ≤ platformRadius a := by
    simp [platformRadius]
    linarith
  have hsin : -1 ≤ Real.sin x := Real.neg_one_le_sin x
  have hleft := platformCenter_sub_radius a
  nlinarith
private lemma intervalIntegrable_platformShiftedReciprocal {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    IntervalIntegrable
      (fun x : ℝ ↦ 1 / (platformCenter a + platformRadius a * Real.sin x))
      MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div
    (continuousOn_const.add (continuousOn_const.mul Real.continuous_sin.continuousOn))
    (fun x _hx ↦ (platformShiftedDenominator_pos ha ha2).ne')
private lemma platformReciprocalPrimitive_endpoint_sub
    {a : ℝ} (ha : 0 < a) :
    platformReciprocalPrimitive a (Real.pi / 2) -
        platformReciprocalPrimitive a (-(Real.pi / 2)) =
      Real.pi / Real.sqrt (2 * a) := by
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have hsSq : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hplus : platformRadius a + platformCenter a = 2 := by
    simpa only [add_comm] using! platformCenter_add_radius a
  have hminus : platformRadius a - platformCenter a = -a := by
    linarith [platformCenter_sub_radius a]
  have hminusAdd : platformRadius a + -platformCenter a = -a := by
    simpa only [sub_eq_add_neg] using! hminus
  have hinv :
      a / Real.sqrt (2 * a) = (2 / Real.sqrt (2 * a))⁻¹ := by
    rw [inv_div]
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ a * 2 by positivity)]
  have harctan := Real.arctan_inv_of_pos (show 0 < 2 / Real.sqrt (2 * a) by positivity)
  rw [← hinv] at harctan
  simp only [platformReciprocalPrimitive]
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    Real.tan_pi_div_four]
  rw [show (-(Real.pi / 2)) / 2 = -(Real.pi / 4) by ring,
    Real.tan_neg, Real.tan_pi_div_four]
  simp only [mul_one, mul_neg]
  rw [hplus, hminusAdd]
  rw [neg_div, Real.arctan_neg]
  rw [harctan]
  field_simp [hs.ne']
  ring
lemma integral_platformShiftedReciprocal {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    (∫ x in (-(Real.pi / 2))..(Real.pi / 2),
        1 / (platformCenter a + platformRadius a * Real.sin x)) =
      Real.pi / Real.sqrt (2 * a) := by
  have horder : -(Real.pi / 2) ≤ Real.pi / 2 := by
    linarith [Real.pi_pos]
  have hderiv : ∀ x ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (platformReciprocalPrimitive a)
        (1 / (platformCenter a + platformRadius a * Real.sin x)) x := by
    intro x hx
    rw [uIcc_of_le horder] at hx
    exact hasDerivAt_platformReciprocalPrimitive ha ha2 hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_platformShiftedReciprocal ha ha2)]
  exact platformReciprocalPrimitive_endpoint_sub ha
lemma intervalIntegrable_one_div_platformAngularDistance {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    IntervalIntegrable (fun θ : ℝ ↦ 1 / platformAngularDistance a θ)
      MeasureTheory.volume 0 Real.pi := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div
    (continuousOn_const.sub
      (continuousOn_const.mul Real.continuous_cos.continuousOn))
    (fun θ hθ ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact (platformAngularDistance_pos ha ha2 hθ).ne')
theorem integral_one_div_platformAngularDistance {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    (∫ θ in 0..Real.pi, 1 / platformAngularDistance a θ) =
      Real.pi / Real.sqrt (2 * a) := by
  calc
    (∫ θ in 0..Real.pi, 1 / platformAngularDistance a θ) =
        ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
          1 / platformAngularDistance a (x + Real.pi / 2) := by
      symm
      convert! intervalIntegral.integral_comp_add_right
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
        (fun θ : ℝ ↦ 1 / platformAngularDistance a θ) (Real.pi / 2) using 1
      all_goals ring_nf
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
          1 / (platformCenter a + platformRadius a * Real.sin x) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      simp only [platformAngularDistance, Real.cos_add, Real.cos_pi_div_two,
        mul_zero, Real.sin_pi_div_two, mul_one, zero_sub, mul_neg, sub_neg_eq_add]
    _ = Real.pi / Real.sqrt (2 * a) := integral_platformShiftedReciprocal ha ha2
lemma intervalIntegrable_platformAngularDensity (k : ℝ) {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    IntervalIntegrable (platformAngularDensity k a)
      MeasureTheory.volume 0 Real.pi := by
  have hrec := intervalIntegrable_one_div_platformAngularDistance ha ha2
  have hscaled := hrec.const_mul (k * Real.sqrt (2 * a))
  have hsub := (intervalIntegrable_const :
    IntervalIntegrable (fun _ : ℝ ↦ k + 1) MeasureTheory.volume 0 Real.pi).sub hscaled
  rw [show platformAngularDensity k a =
      fun θ : ℝ ↦ (k + 1) -
        (k * Real.sqrt (2 * a)) * (1 / platformAngularDistance a θ) by
      funext θ
      simp only [platformAngularDensity, platformDensityCoefficient, div_eq_mul_inv]
      ring]
  exact hsub
theorem integral_platformAngularDensity (k : ℝ) {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    (∫ θ in 0..Real.pi, platformAngularDensity k a θ) = Real.pi := by
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have hrec := intervalIntegrable_one_div_platformAngularDistance ha ha2
  have hscaled := hrec.const_mul (k * Real.sqrt (2 * a))
  rw [show platformAngularDensity k a =
      fun θ : ℝ ↦ (k + 1) -
        (k * Real.sqrt (2 * a)) * (1 / platformAngularDistance a θ) by
      funext θ
      simp only [platformAngularDensity, platformDensityCoefficient, div_eq_mul_inv]
      ring]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hscaled,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_one_div_platformAngularDistance ha ha2]
  simp only [smul_eq_mul]
  field_simp [hs.ne']
  ring
theorem normalized_integral_platformAngularDensity (k : ℝ) {a : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 2) :
    (1 / Real.pi) *
        (∫ θ in 0..Real.pi, platformAngularDensity k a θ) = 1 := by
  rw [integral_platformAngularDensity k ha ha2]
  exact one_div_mul_cancel Real.pi_ne_zero
def platformAngularReferenceMeasure (k a : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Ioc 0 Real.pi)).withDensity
    (fun θ ↦ ENNReal.ofReal ((1 / Real.pi) * platformAngularDensity k a θ))
theorem platformAngularReferenceMeasure_apply_univ
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformAngularReferenceMeasure k a Set.univ = 1 := by
  let f : ℝ → ℝ := fun θ ↦ (1 / Real.pi) * platformAngularDensity k a θ
  have hfIntegrable :
      MeasureTheory.Integrable f
        (MeasureTheory.volume.restrict (Ioc 0 Real.pi)) := by
    exact (intervalIntegrable_platformAngularDensity k ha ha2).1.const_mul (1 / Real.pi)
  have hfNonneg :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Ioc 0 Real.pi)] f := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le)
      (platformAngularDensity_nonneg hk ha ha2 hthreshold ⟨hθ.1.le, hθ.2⟩)
  have hfIntegral :
      (∫ θ, f θ ∂(MeasureTheory.volume.restrict (Ioc 0 Real.pi))) = 1 := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    rw [intervalIntegral.integral_const_mul,
      integral_platformAngularDensity k ha ha2]
    exact one_div_mul_cancel Real.pi_ne_zero
  rw [platformAngularReferenceMeasure, MeasureTheory.withDensity_apply _
    MeasurableSet.univ]
  simp only [MeasureTheory.Measure.restrict_univ]
  change (∫⁻ θ, ENNReal.ofReal (f θ)
    ∂(MeasureTheory.volume.restrict (Ioc 0 Real.pi))) = 1
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfIntegrable hfNonneg]
  rw [hfIntegral]
  norm_num
theorem platformAngularReferenceMeasure_compl_Ioc (k a : ℝ) :
    platformAngularReferenceMeasure k a (Ioc 0 Real.pi)ᶜ = 0 := by
  rw [platformAngularReferenceMeasure, MeasureTheory.withDensity_apply _
    measurableSet_Ioc.compl]
  simp
def platformConstantReferenceMeasure (k a : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map (platformAngularDistance a)
    (platformAngularReferenceMeasure k a)
theorem platformConstantReferenceMeasure_apply_univ
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformConstantReferenceMeasure k a Set.univ = 1 := by
  have hdMeasurable : Measurable (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  rw [platformConstantReferenceMeasure, MeasureTheory.Measure.map_apply
    hdMeasurable MeasurableSet.univ, preimage_univ]
  exact platformAngularReferenceMeasure_apply_univ hk ha ha2 hthreshold
theorem platformConstantReferenceMeasure_compl_Icc
    (k : ℝ) {a : ℝ} (ha2 : a ≤ 2) :
    platformConstantReferenceMeasure k a (Icc a 2)ᶜ = 0 := by
  have hdMeasurable : Measurable (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  rw [platformConstantReferenceMeasure, MeasureTheory.Measure.map_apply
    hdMeasurable measurableSet_Icc.compl]
  apply le_antisymm
  · calc
      platformAngularReferenceMeasure k a
          (platformAngularDistance a ⁻¹' (Icc a 2)ᶜ) ≤
          platformAngularReferenceMeasure k a (Ioc 0 Real.pi)ᶜ := by
            apply MeasureTheory.measure_mono
            intro θ hθ
            change platformAngularDistance a θ ∉ Icc a 2 at hθ
            change θ ∉ Ioc 0 Real.pi
            intro hθIoc
            exact hθ (platformAngularDistance_mem_Icc ha2
              ⟨hθIoc.1.le, hθIoc.2⟩)
      _ = 0 := platformAngularReferenceMeasure_compl_Ioc k a
  · exact bot_le
theorem isProbabilityMeasure_platformConstantReferenceMeasure
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a) :
    MeasureTheory.IsProbabilityMeasure (platformConstantReferenceMeasure k a) :=
  ⟨platformConstantReferenceMeasure_apply_univ hk ha ha2 hthreshold⟩
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
theorem platformAngularDistance_strictMonoOn {a : ℝ} (ha2 : a < 2) :
    StrictMonoOn (platformAngularDistance a) (Icc 0 Real.pi) := by
  intro θ hθ φ hφ hθφ
  have hcos : Real.cos φ < Real.cos θ :=
    Real.strictAntiOn_cos hθ hφ hθφ
  have hr : 0 < platformRadius a := platformRadius_pos ha2
  unfold platformAngularDistance
  nlinarith [mul_pos hr (sub_pos.mpr hcos)]
theorem platformAngularDistance_monoOn {a : ℝ} (ha2 : a ≤ 2) :
    MonotoneOn (platformAngularDistance a) (Icc 0 Real.pi) := by
  rcases ha2.eq_or_lt with rfl | ha2
  · intro θ hθ φ hφ hθφ
    simp [platformAngularDistance, platformRadius]
  · exact (platformAngularDistance_strictMonoOn ha2).monotoneOn
theorem platformAngularDensity_monoOn {k a : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2) :
    MonotoneOn (platformAngularDensity k a) (Icc 0 Real.pi) := by
  intro θ hθ φ hφ hθφ
  apply platformDensityCoefficient_monoOn hk ha
  · exact Set.mem_Ici.mpr (platformAngularDistance_mem_Icc ha2 hθ).1
  · exact Set.mem_Ici.mpr (platformAngularDistance_mem_Icc ha2 hφ).1
  · exact platformAngularDistance_monoOn ha2 hθ hφ hθφ
def platformAPi (k a : ℝ) : ℝ :=
  platformAngularDensity k a Real.pi
theorem one_le_platformAPi {k a : ℝ} (hk : 0 ≤ k)
    (ha : 0 < a) (ha2 : a ≤ 2) :
    1 ≤ platformAPi k a := by
  have hsnonneg : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
  have hsSq : (Real.sqrt (2 * a)) ^ 2 = 2 * a :=
    Real.sq_sqrt (by positivity)
  have hsle : Real.sqrt (2 * a) ≤ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (2 * a) + 2)]
  have hscaled : k * Real.sqrt (2 * a) ≤ k * 2 :=
    mul_le_mul_of_nonneg_left hsle hk
  unfold platformAPi platformAngularDensity platformDensityCoefficient
  rw [platformAngularDistance_pi]
  nlinarith
theorem platformAPi_pos {k a : ℝ} (hk : 0 ≤ k)
    (ha : 0 < a) (ha2 : a ≤ 2) :
    0 < platformAPi k a :=
  zero_lt_one.trans_le (one_le_platformAPi hk ha ha2)
def platformAngularAdjointDensity
    (a xMinus xPlus sigmaMinus sigmaPlus θ : ℝ) : ℝ :=
  adjointNumerator a xMinus xPlus sigmaMinus sigmaPlus
    (platformAngularDistance a θ)
theorem platformAngularAdjointDensity_strictMonoOn
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    StrictMonoOn
      (platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc 0 Real.pi) := by
  intro θ hθ φ hφ hθφ
  apply adjointNumerator_strictMonoOn hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2
  · exact Set.mem_Ici.mpr
      (platformAngularDistance_mem_Icc ha2.le hθ).1
  · exact Set.mem_Ici.mpr
      (platformAngularDistance_mem_Icc ha2.le hφ).1
  · exact platformAngularDistance_strictMonoOn ha2 hθ hφ hθφ
theorem platformAngularAdjointDensity_nonneg
    {a xMinus xPlus sigmaMinus sigmaPlus θ : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hθ : θ ∈ Icc 0 Real.pi) :
    0 ≤ platformAngularAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus θ := by
  apply adjointNumerator_nonneg_on hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2
  exact platformAngularDistance_mem_Icc ha2.le hθ
theorem platformAngularAdjointDensity_pos
    {a xMinus xPlus sigmaMinus sigmaPlus θ : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hθ : θ ∈ Ioc 0 Real.pi) :
    0 < platformAngularAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus θ := by
  apply adjointNumerator_pos_of_left_lt hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2
  have hd := platformAngularDistance_strictMonoOn ha2
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1
  simpa only [platformAngularDistance_zero] using! hd
def platformBPi
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : ℝ :=
  platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus Real.pi
theorem platformBPi_pos
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    0 < platformBPi a xMinus xPlus sigmaMinus sigmaPlus := by
  apply platformAngularAdjointDensity_pos hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2
  exact ⟨Real.pi_pos, le_rfl⟩
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def platformRho (a x : ℝ) : ℝ :=
  platformRadius a /
    (platformCenter a - x + platformCrossingScale a x)
def platformPoissonKernel (rho θ : ℝ) : ℝ :=
  (1 - rho ^ 2) / (1 - 2 * rho * Real.cos θ + rho ^ 2)
lemma platformCenter_sub_x_sq_sub_radius_sq (a x : ℝ) :
    (platformCenter a - x) ^ 2 - platformRadius a ^ 2 =
      (a - x) * (2 - x) := by
  simp only [platformCenter, platformRadius]
  ring
lemma platformCrossingScale_sq {a x : ℝ} (hx : x < a) (ha2 : a < 2) :
    platformCrossingScale a x ^ 2 = (a - x) * (2 - x) := by
  unfold platformCrossingScale
  exact Real.sq_sqrt (mul_nonneg (sub_pos.mpr hx).le
    (sub_pos.mpr (hx.trans ha2)).le)
lemma platformRho_pos {a x : ℝ} (hx : x < a) (ha2 : a < 2) :
    0 < platformRho a x := by
  apply div_pos (platformRadius_pos ha2)
  have hK := platformCrossingScale_pos hx ha2
  have hz : 0 < platformCenter a - x := by
    have hc : a < platformCenter a := by
      simp [platformCenter]
      linarith
    linarith
  exact add_pos hz hK
lemma platformRho_lt_one {a x : ℝ} (hx : x < a) (ha2 : a < 2) :
    platformRho a x < 1 := by
  have hr := platformRadius_pos ha2
  have hK := platformCrossingScale_pos hx ha2
  have hden : 0 < platformCenter a - x + platformCrossingScale a x := by
    have hc : a < platformCenter a := by
      simp [platformCenter]
      linarith
    have hz : 0 < platformCenter a - x := by linarith
    exact add_pos hz hK
  rw [platformRho, div_lt_one hden]
  have hleft := platformCenter_sub_radius a
  linarith
lemma platformRho_mem_Ioo {a x : ℝ} (hx : x < a) (ha2 : a < 2) :
    platformRho a x ∈ Ioo (0 : ℝ) 1 :=
  ⟨platformRho_pos hx ha2, platformRho_lt_one hx ha2⟩
lemma platformPoissonKernel_den_pos {rho θ : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    0 < 1 - 2 * rho * Real.cos θ + rho ^ 2 := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hfirst : 0 < (1 - rho) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hsecond : 0 ≤ 2 * rho * (1 - Real.cos θ) :=
    mul_nonneg (mul_nonneg (by norm_num) hrho0) (sub_nonneg.mpr hcos)
  nlinarith
lemma platformRho_center_identity {a x : ℝ}
    (hx : x < a) (ha2 : a < 2) :
    2 * platformRho a x * (platformCenter a - x) =
      platformRadius a * (1 + platformRho a x ^ 2) := by
  let z := platformCenter a - x
  let r := platformRadius a
  let K := platformCrossingScale a x
  let rho := platformRho a x
  change 2 * rho * z = r * (1 + rho ^ 2)
  have hr : 0 < r := platformRadius_pos ha2
  have hK : 0 < K := platformCrossingScale_pos hx ha2
  have hz : 0 < z := by
    have hc : a < platformCenter a := by
      simp [platformCenter]
      linarith
    dsimp [z]
    linarith
  have hden : z + K ≠ 0 := (add_pos hz hK).ne'
  have hrho : rho * (z + K) = r := by
    change (r / (z + K)) * (z + K) = r
    exact div_mul_cancel₀ r hden
  have hKsq : K ^ 2 = z ^ 2 - r ^ 2 := by
    dsimp [K, z, r]
    rw [platformCrossingScale_sq hx ha2,
      platformCenter_sub_x_sq_sub_radius_sq]
  have hlinear : rho * K = r - rho * z := by
    nlinarith [hrho]
  have hsquare := congrArg (fun y : ℝ ↦ y ^ 2) hlinear
  change (rho * K) ^ 2 = (r - rho * z) ^ 2 at hsquare
  ring_nf at hsquare hKsq ⊢
  nlinarith
lemma platformRho_crossing_identity {a x : ℝ}
    (hx : x < a) (ha2 : a < 2) :
    2 * platformRho a x * platformCrossingScale a x =
      platformRadius a * (1 - platformRho a x ^ 2) := by
  let z := platformCenter a - x
  let r := platformRadius a
  let K := platformCrossingScale a x
  let rho := platformRho a x
  change 2 * rho * K = r * (1 - rho ^ 2)
  have hrho0 : 0 < rho := platformRho_pos hx ha2
  have hcenter := platformRho_center_identity hx ha2
  change 2 * rho * z = r * (1 + rho ^ 2) at hcenter
  have hden : z + K ≠ 0 := by
    have hz : 0 < z := by
      have hc : a < platformCenter a := by
        simp [platformCenter]
        linarith
      dsimp [z]
      linarith
    exact (add_pos hz (platformCrossingScale_pos hx ha2)).ne'
  have hrho : rho * (z + K) = r := by
    change (r / (z + K)) * (z + K) = r
    exact div_mul_cancel₀ r hden
  nlinarith
theorem platformCrossingScale_div_distance_eq_poisson
    {a x θ : ℝ} (hx : x < a) (ha2 : a < 2)
    (hθ : θ ∈ Icc 0 Real.pi) :
    platformCrossingScale a x / (platformAngularDistance a θ - x) =
      platformPoissonKernel (platformRho a x) θ := by
  have hrho := platformRho_mem_Ioo hx ha2
  have hdmem := platformAngularDistance_mem_Icc ha2.le hθ
  have hdistance : 0 < platformAngularDistance a θ - x := by
    linarith [hdmem.1]
  have hpden := platformPoissonKernel_den_pos (θ := θ) hrho.1.le hrho.2
  have hcenter := platformRho_center_identity hx ha2
  have hcrossing := platformRho_crossing_identity hx ha2
  have hradius : 0 < platformRadius a := platformRadius_pos ha2
  have hcoreMul :
      platformRadius a *
          (platformCrossingScale a x * (1 + platformRho a x ^ 2) -
            (platformCenter a - x) * (1 - platformRho a x ^ 2)) = 0 := by
    linear_combination
      -platformCrossingScale a x * hcenter +
        (platformCenter a - x) * hcrossing
  have hcore :
      platformCrossingScale a x * (1 + platformRho a x ^ 2) =
        (platformCenter a - x) * (1 - platformRho a x ^ 2) := by
    have hzero := (mul_eq_zero.mp hcoreMul).resolve_left hradius.ne'
    exact sub_eq_zero.mp hzero
  unfold platformPoissonKernel
  apply (div_eq_div_iff hdistance.ne' hpden.ne').2
  unfold platformAngularDistance
  linear_combination hcore - Real.cos θ * hcrossing
@[simp]
lemma platformPoissonKernel_zero {rho : ℝ} (hrho : rho ≠ 1) :
    platformPoissonKernel rho 0 = (1 + rho) / (1 - rho) := by
  unfold platformPoissonKernel
  simp only [Real.cos_zero]
  have hne : 1 - rho ≠ 0 := sub_ne_zero.mpr hrho.symm
  rw [show 1 - 2 * rho * 1 + rho ^ 2 = (1 - rho) ^ 2 by ring]
  field_simp [hne]
  ring
@[simp]
lemma platformPoissonKernel_pi {rho : ℝ} (hrho : rho ≠ -1) :
    platformPoissonKernel rho Real.pi = (1 - rho) / (1 + rho) := by
  unfold platformPoissonKernel
  rw [Real.cos_pi]
  have hne : 1 + rho ≠ 0 := by
    intro hzero
    apply hrho
    linarith
  rw [show 1 - 2 * rho * -1 + rho ^ 2 = (1 + rho) ^ 2 by ring]
  field_simp [hne]
  ring
lemma platformPoissonKernel_zero_sub_pi {rho : ℝ}
    (hrhoOne : rho ≠ 1) (hrhoNegOne : rho ≠ -1) :
    platformPoissonKernel rho 0 - platformPoissonKernel rho Real.pi =
      4 * rho / (1 - rho ^ 2) := by
  rw [platformPoissonKernel_zero hrhoOne,
    platformPoissonKernel_pi hrhoNegOne]
  have hone : 1 - rho ≠ 0 := sub_ne_zero.mpr hrhoOne.symm
  have hneg : 1 + rho ≠ 0 := by
    intro hzero
    apply hrhoNegOne
    linarith
  rw [show 1 - rho ^ 2 = (1 - rho) * (1 + rho) by ring]
  field_simp [hone, hneg]
  ring
lemma adjointNormalization_eq_poisson_zero
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    adjointNormalization a xMinus xPlus sigmaMinus sigmaPlus =
      sigmaMinus * platformPoissonKernel (platformRho a xMinus) 0 +
        sigmaPlus * platformPoissonKernel (platformRho a xPlus) 0 := by
  have hminus := platformCrossingScale_div_distance_eq_poisson
    hxMinus ha2 (show (0 : ℝ) ∈ Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩)
  have hplus := platformCrossingScale_div_distance_eq_poisson
    hxPlus ha2 (show (0 : ℝ) ∈ Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩)
  simp only [platformAngularDistance_zero] at hminus hplus
  unfold adjointNormalization
  rw [show sigmaMinus * platformCrossingScale a xMinus / (a - xMinus) =
      sigmaMinus * (platformCrossingScale a xMinus / (a - xMinus)) by ring,
    show sigmaPlus * platformCrossingScale a xPlus / (a - xPlus) =
      sigmaPlus * (platformCrossingScale a xPlus / (a - xPlus)) by ring]
  rw [hminus, hplus]
theorem platformAngularAdjointDensity_eq_poisson
    {a xMinus xPlus sigmaMinus sigmaPlus θ : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (hθ : θ ∈ Icc 0 Real.pi) :
    platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus θ =
      sigmaMinus *
          (platformPoissonKernel (platformRho a xMinus) 0 -
            platformPoissonKernel (platformRho a xMinus) θ) +
        sigmaPlus *
          (platformPoissonKernel (platformRho a xPlus) 0 -
            platformPoissonKernel (platformRho a xPlus) θ) := by
  have hminus := platformCrossingScale_div_distance_eq_poisson
    hxMinus ha2 hθ
  have hplus := platformCrossingScale_div_distance_eq_poisson
    hxPlus ha2 hθ
  unfold platformAngularAdjointDensity adjointNumerator
  rw [adjointNormalization_eq_poisson_zero hxMinus hxPlus ha2,
    show sigmaMinus * platformCrossingScale a xMinus /
        (platformAngularDistance a θ - xMinus) =
      sigmaMinus * (platformCrossingScale a xMinus /
        (platformAngularDistance a θ - xMinus)) by ring,
    show sigmaPlus * platformCrossingScale a xPlus /
        (platformAngularDistance a θ - xPlus) =
      sigmaPlus * (platformCrossingScale a xPlus /
        (platformAngularDistance a θ - xPlus)) by ring,
    hminus, hplus]
  ring
theorem platformBPi_eq_rho
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    platformBPi a xMinus xPlus sigmaMinus sigmaPlus =
      4 * sigmaMinus * platformRho a xMinus /
          (1 - platformRho a xMinus ^ 2) +
        4 * sigmaPlus * platformRho a xPlus /
          (1 - platformRho a xPlus ^ 2) := by
  have hrm := platformRho_mem_Ioo hxMinus ha2
  have hrp := platformRho_mem_Ioo hxPlus ha2
  rw [platformBPi, platformAngularAdjointDensity_eq_poisson
    hxMinus hxPlus ha2 ⟨Real.pi_pos.le, le_rfl⟩,
    platformPoissonKernel_zero_sub_pi (ne_of_lt hrm.2)
      (ne_of_gt ((show (-1 : ℝ) < 0 by norm_num).trans hrm.1)),
    platformPoissonKernel_zero_sub_pi (ne_of_lt hrp.2)
      (ne_of_gt ((show (-1 : ℝ) < 0 by norm_num).trans hrp.1))]
  ring
end
end Erdos1038
end
section
open Set MeasureTheory
namespace Erdos1038
noncomputable section
private def logAbsSin (x : ℝ) : ℝ := Real.log |Real.sin x|
private lemma logAbsSin_eq (x : ℝ) :
    logAbsSin x = Real.log (Real.sin x) := by
  simp only [logAbsSin, Real.log_abs]
private lemma logAbsSin_periodic : Function.Periodic logAbsSin Real.pi := by
  intro x
  simp only [logAbsSin, Real.sin_add_pi, abs_neg]
private lemma integral_logAbsSin_zero_pi :
    (∫ x : ℝ in 0..Real.pi, logAbsSin x) =
      -Real.log 2 * Real.pi := by
  simpa only [logAbsSin_eq] using! integral_log_sin_zero_pi
private lemma integral_logAbsSin_shifted_period (s : ℝ) :
    (∫ x : ℝ in s..s + Real.pi, logAbsSin x) =
      -Real.log 2 * Real.pi := by
  rw [logAbsSin_periodic.intervalIntegral_add_eq s 0]
  simpa only [zero_add] using! integral_logAbsSin_zero_pi
private lemma integral_logAbsSin_half_add (theta : ℝ) :
    (∫ phi : ℝ in 0..2 * Real.pi,
        logAbsSin ((phi + theta) / 2)) =
      -2 * Real.log 2 * Real.pi := by
  calc
    (∫ phi : ℝ in 0..2 * Real.pi,
        logAbsSin ((phi + theta) / 2)) =
        2 * ∫ u : ℝ in 0..Real.pi, logAbsSin (u + theta / 2) := by
          rw [show (fun phi : ℝ ↦ logAbsSin ((phi + theta) / 2)) =
              fun phi : ℝ ↦ (fun u ↦ logAbsSin (u + theta / 2)) (phi / 2) by
            funext phi
            congr 1
            ring]
          rw [intervalIntegral.integral_comp_div (f :=
            fun u : ℝ ↦ logAbsSin (u + theta / 2)) (by norm_num : (2 : ℝ) ≠ 0)]
          simp only [smul_eq_mul]
          congr 1
          ring_nf
    _ = 2 * ∫ u : ℝ in theta / 2..theta / 2 + Real.pi, logAbsSin u := by
          rw [intervalIntegral.integral_comp_add_right]
          congr 2 <;> ring
    _ = -2 * Real.log 2 * Real.pi := by
          rw [integral_logAbsSin_shifted_period]
          ring
private lemma integral_logAbsSin_half_sub (theta : ℝ) :
    (∫ phi : ℝ in 0..2 * Real.pi,
        logAbsSin ((phi - theta) / 2)) =
      -2 * Real.log 2 * Real.pi := by
  calc
    (∫ phi : ℝ in 0..2 * Real.pi,
        logAbsSin ((phi - theta) / 2)) =
        2 * ∫ u : ℝ in 0..Real.pi, logAbsSin (u - theta / 2) := by
          rw [show (fun phi : ℝ ↦ logAbsSin ((phi - theta) / 2)) =
              fun phi : ℝ ↦ (fun u ↦ logAbsSin (u - theta / 2)) (phi / 2) by
            funext phi
            congr 1
            ring]
          rw [intervalIntegral.integral_comp_div (f :=
            fun u : ℝ ↦ logAbsSin (u - theta / 2)) (by norm_num : (2 : ℝ) ≠ 0)]
          simp only [smul_eq_mul]
          congr 1
          ring_nf
    _ = 2 * ∫ u : ℝ in -theta / 2..-theta / 2 + Real.pi, logAbsSin u := by
          rw [intervalIntegral.integral_comp_sub_right]
          congr 2 <;> ring
    _ = -2 * Real.log 2 * Real.pi := by
          rw [integral_logAbsSin_shifted_period]
          ring
private lemma intervalIntegrable_log_abs_cos_sub (theta : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun phi : ℝ ↦ Real.log |Real.cos phi - Real.cos theta|)
      volume a b := by
  have han : AnalyticOnNhd ℝ
      (fun phi : ℝ ↦ Real.cos phi - Real.cos theta) Set.univ :=
    fun _ _ ↦ by fun_prop
  have hmer : MeromorphicOn (fun phi : ℝ ↦ Real.cos phi - Real.cos theta)
      (Set.uIcc a b) := fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using! MeromorphicOn.intervalIntegrable_log_norm hmer
private lemma integral_log_abs_cos_sub_full (theta : ℝ) :
    (∫ phi : ℝ in 0..2 * Real.pi,
        Real.log |Real.cos phi - Real.cos theta|) =
      -2 * Real.log 2 * Real.pi := by
  have hplus :
      IntervalIntegrable (fun phi : ℝ ↦ logAbsSin ((phi + theta) / 2))
        volume 0 (2 * Real.pi) := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ Real.sin ((phi + theta) / 2)) Set.univ :=
      fun _ _ ↦ by fun_prop (disch := norm_num)
    have hmer : MeromorphicOn
        (fun phi : ℝ ↦ Real.sin ((phi + theta) / 2))
        (Set.uIcc 0 (2 * Real.pi)) :=
      fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
    simpa only [logAbsSin, Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  have hminus :
      IntervalIntegrable (fun phi : ℝ ↦ logAbsSin ((phi - theta) / 2))
        volume 0 (2 * Real.pi) := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ Real.sin ((phi - theta) / 2)) Set.univ :=
      fun _ _ ↦ by fun_prop (disch := norm_num)
    have hmer : MeromorphicOn
        (fun phi : ℝ ↦ Real.sin ((phi - theta) / 2))
        (Set.uIcc 0 (2 * Real.pi)) :=
      fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
    simpa only [logAbsSin, Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  have hsinPlus :
      {phi : ℝ | Real.sin ((phi + theta) / 2) ≠ 0} ∈
        Filter.codiscreteWithin (Set.uIoc (0 : ℝ) (2 * Real.pi)) := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ Real.sin ((phi + theta) / 2)) Set.univ :=
      fun _ _ ↦ by fun_prop (disch := norm_num)
    apply Filter.codiscreteWithin_mono (Set.subset_univ _)
    apply han.preimage_zero_mem_codiscrete (x := Real.pi - theta)
    simp
  have hsinMinus :
      {phi : ℝ | Real.sin ((phi - theta) / 2) ≠ 0} ∈
        Filter.codiscreteWithin (Set.uIoc (0 : ℝ) (2 * Real.pi)) := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ Real.sin ((phi - theta) / 2)) Set.univ :=
      fun _ _ ↦ by fun_prop (disch := norm_num)
    apply Filter.codiscreteWithin_mono (Set.subset_univ _)
    apply han.preimage_zero_mem_codiscrete (x := Real.pi + theta)
    simp
  calc
    (∫ phi : ℝ in 0..2 * Real.pi,
        Real.log |Real.cos phi - Real.cos theta|) =
        ∫ phi : ℝ in 0..2 * Real.pi,
          (Real.log 2 + logAbsSin ((phi + theta) / 2)) +
            logAbsSin ((phi - theta) / 2) := by
      apply intervalIntegral.integral_congr_codiscreteWithin
      filter_upwards [hsinPlus, hsinMinus] with phi hp hm
      rw [Real.cos_sub_cos, abs_mul, abs_mul,
        Real.log_mul
          (mul_ne_zero (abs_ne_zero.mpr (by norm_num : (-2 : ℝ) ≠ 0))
            (abs_ne_zero.mpr hp))
          (abs_ne_zero.mpr hm),
        Real.log_mul (abs_ne_zero.mpr (by norm_num : (-2 : ℝ) ≠ 0))
          (abs_ne_zero.mpr hp)]
      simp only [abs_neg, logAbsSin]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (∫ _phi : ℝ in 0..2 * Real.pi, Real.log 2) +
          (∫ phi : ℝ in 0..2 * Real.pi, logAbsSin ((phi + theta) / 2)) +
          (∫ phi : ℝ in 0..2 * Real.pi, logAbsSin ((phi - theta) / 2)) := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_const : IntervalIntegrable
          (fun _phi : ℝ ↦ Real.log 2) volume 0 (2 * Real.pi)).add hplus) hminus,
        intervalIntegral.integral_add intervalIntegrable_const hplus]
    _ = -2 * Real.log 2 * Real.pi := by
      rw [intervalIntegral.integral_const, integral_logAbsSin_half_add,
        integral_logAbsSin_half_sub]
      simp only [sub_zero, smul_eq_mul]
      ring
theorem integral_log_abs_cos_sub_zero_pi {theta : ℝ}
    (_htheta : theta ∈ Icc 0 Real.pi) :
    (∫ phi : ℝ in 0..Real.pi,
        Real.log |Real.cos phi - Real.cos theta|) =
      -Real.log 2 * Real.pi := by
  let F : ℝ → ℝ := fun phi ↦ Real.log |Real.cos phi - Real.cos theta|
  have hF : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    simpa only [F] using! intervalIntegrable_log_abs_cos_sub theta 0 (2 * Real.pi)
  have hFleft : IntervalIntegrable F volume 0 Real.pi :=
    hF.mono_set (by
      rw [uIcc_of_le Real.pi_pos.le,
        uIcc_of_le (mul_pos (by norm_num) Real.pi_pos).le]
      exact Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  have hFright : IntervalIntegrable F volume Real.pi (2 * Real.pi) :=
    hF.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos]),
        uIcc_of_le (mul_pos (by norm_num) Real.pi_pos).le]
      exact Icc_subset_Icc_left Real.pi_pos.le)
  have hsym : (∫ phi : ℝ in Real.pi..2 * Real.pi, F phi) =
      ∫ phi : ℝ in 0..Real.pi, F phi := by
    calc
      (∫ phi : ℝ in Real.pi..2 * Real.pi, F phi) =
          ∫ phi : ℝ in 0..Real.pi, F (2 * Real.pi - phi) := by
            rw [intervalIntegral.integral_comp_sub_left]
            congr 1 <;> ring
      _ = ∫ phi : ℝ in 0..Real.pi, F phi := by
            apply intervalIntegral.integral_congr
            intro phi _hphi
            simp only [F, Real.cos_two_pi_sub]
  have hsplit :
      (∫ phi : ℝ in 0..2 * Real.pi, F phi) =
        (∫ phi : ℝ in 0..Real.pi, F phi) +
          ∫ phi : ℝ in Real.pi..2 * Real.pi, F phi := by
    exact (intervalIntegral.integral_add_adjacent_intervals hFleft hFright).symm
  have hfull : (∫ phi : ℝ in 0..2 * Real.pi, F phi) =
      -2 * Real.log 2 * Real.pi := by
    simpa only [F] using! integral_log_abs_cos_sub_full theta
  rw [hsplit, hsym] at hfull
  linarith
def intervalAngularDistance (A B theta : ℝ) : ℝ :=
  (A + B) / 2 - (B - A) / 2 * Real.cos theta
def intervalLogCapacity (A B : ℝ) : ℝ := (B - A) / 4
def intervalExteriorD0 (A B : ℝ) : ℝ :=
  (A + B + 2 * Real.sqrt (A * B)) / 4
@[simp] lemma intervalAngularDistance_zero (A B : ℝ) :
    intervalAngularDistance A B 0 = A := by
  simp [intervalAngularDistance]
  ring
@[simp] lemma intervalAngularDistance_pi (A B : ℝ) :
    intervalAngularDistance A B Real.pi = B := by
  simp [intervalAngularDistance]
  ring
theorem integral_intervalEquilibrium_log_potential
    {A B theta : ℝ} (hAB : A < B) (htheta : theta ∈ Icc 0 Real.pi) :
    (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          Real.log (abs
            (intervalAngularDistance A B theta -
              intervalAngularDistance A B phi))) =
      Real.log (intervalLogCapacity A B) := by
  have hr : 0 < (B - A) / 2 := by linarith
  have hcos := intervalIntegrable_log_abs_cos_sub theta 0 Real.pi
  have hzero :
      {phi : ℝ | Real.cos phi - Real.cos theta ≠ 0} ∈
        Filter.codiscreteWithin (Set.uIoc (0 : ℝ) Real.pi) := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ Real.cos phi - Real.cos theta) Set.univ :=
      fun _ _ ↦ by fun_prop
    by_cases hc : Real.cos theta = 1
    · apply Filter.codiscreteWithin_mono (Set.subset_univ _)
      apply han.preimage_zero_mem_codiscrete (x := Real.pi)
      norm_num [hc]
    · apply Filter.codiscreteWithin_mono (Set.subset_univ _)
      apply han.preimage_zero_mem_codiscrete (x := 0)
      exact sub_ne_zero.mpr (fun h ↦ hc (by simpa using! h.symm))
  have hrewrite :
      (∫ phi : ℝ in 0..Real.pi,
          Real.log (abs
            (intervalAngularDistance A B theta -
              intervalAngularDistance A B phi))) =
        ∫ phi : ℝ in 0..Real.pi,
          Real.log ((B - A) / 2) +
            Real.log |Real.cos phi - Real.cos theta| := by
    apply intervalIntegral.integral_congr_codiscreteWithin
    filter_upwards [hzero] with phi hphi
    have hfactor :
        intervalAngularDistance A B theta -
            intervalAngularDistance A B phi =
          ((B - A) / 2) * (Real.cos phi - Real.cos theta) := by
      unfold intervalAngularDistance
      ring
    rw [hfactor, abs_mul,
      Real.log_mul (abs_ne_zero.mpr hr.ne') (abs_ne_zero.mpr hphi),
      abs_of_pos hr]
  rw [hrewrite, intervalIntegral.integral_add intervalIntegrable_const hcos,
    intervalIntegral.integral_const, integral_log_abs_cos_sub_zero_pi htheta]
  simp only [sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcap : intervalLogCapacity A B = ((B - A) / 2) / 2 := by
    simp only [intervalLogCapacity]
    ring
  rw [hcap, Real.log_div hr.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [hpi]
  ring
private lemma intervalExteriorRho_mem_Ioo {A B : ℝ}
    (hA : 0 < A) (hAB : A < B) :
    (B - A) / (A + B + 2 * Real.sqrt (A * B)) ∈ Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sqrt (A * B) := Real.sqrt_pos.2 (mul_pos hA (hA.trans hAB))
  have hB : 0 < B := hA.trans hAB
  have hden : 0 < A + B + 2 * Real.sqrt (A * B) := by linarith
  constructor
  · exact div_pos (sub_pos.mpr hAB) hden
  · rw [div_lt_one hden]
    linarith
private lemma intervalAngularDistance_factor_exterior
    {A B theta : ℝ} (hA : 0 < A) (hAB : A < B) :
    intervalAngularDistance A B theta =
      intervalExteriorD0 A B *
        (1 - 2 *
            ((B - A) / (A + B + 2 * Real.sqrt (A * B))) *
              Real.cos theta +
          ((B - A) / (A + B + 2 * Real.sqrt (A * B))) ^ 2) := by
  have hsSq : (Real.sqrt (A * B)) ^ 2 = A * B :=
    Real.sq_sqrt (mul_nonneg hA.le (hA.trans hAB).le)
  have hs : 0 < Real.sqrt (A * B) := Real.sqrt_pos.2 (mul_pos hA (hA.trans hAB))
  have hB : 0 < B := hA.trans hAB
  have hden : A + B + 2 * Real.sqrt (A * B) ≠ 0 := by
    linarith
  unfold intervalAngularDistance intervalExteriorD0
  field_simp [hden]
  nlinarith
private lemma circleMap_sub_real_norm_sq (q phi : ℝ) :
    ‖circleMap 0 1 phi - (q : ℂ)‖ ^ 2 =
      1 - 2 * q * Real.cos phi + q ^ 2 := by
  rw [Complex.sq_norm]
  have hre : (circleMap 0 1 phi).re = Real.cos phi := by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have him : (circleMap 0 1 phi).im = Real.sin phi := by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    hre, him, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq phi]
private lemma integral_log_exteriorDenominator_zero {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∫ phi : ℝ in 0..Real.pi,
      Real.log (1 - 2 * q * Real.cos phi + q ^ 2)) = 0 := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using! hq1
  have hcircle := circleAverage_log_norm_sub_const₀ (a := (q : ℂ)) hqnorm
  rw [Real.circleAverage] at hcircle
  simp only [smul_eq_mul] at hcircle
  have hfullNorm :
      (∫ phi : ℝ in 0..2 * Real.pi,
        Real.log ‖circleMap 0 1 phi - (q : ℂ)‖) = 0 := by
    apply (mul_eq_zero.mp hcircle).resolve_left
    exact inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hfull :
      (∫ phi : ℝ in 0..2 * Real.pi,
        Real.log (1 - 2 * q * Real.cos phi + q ^ 2)) = 0 := by
    calc
      (∫ phi : ℝ in 0..2 * Real.pi,
          Real.log (1 - 2 * q * Real.cos phi + q ^ 2)) =
          ∫ phi : ℝ in 0..2 * Real.pi,
            2 * Real.log ‖circleMap 0 1 phi - (q : ℂ)‖ := by
        apply intervalIntegral.integral_congr
        intro phi _hphi
        change Real.log (1 - 2 * q * Real.cos phi + q ^ 2) =
          2 * Real.log ‖circleMap 0 1 phi - (q : ℂ)‖
        rw [← circleMap_sub_real_norm_sq q phi, Real.log_pow]
        norm_num
      _ = 0 := by
        rw [intervalIntegral.integral_const_mul, hfullNorm]
        ring
  let F : ℝ → ℝ := fun phi ↦
    Real.log (1 - 2 * q * Real.cos phi + q ^ 2)
  have hden : ∀ phi : ℝ, 0 < 1 - 2 * q * Real.cos phi + q ^ 2 :=
    fun phi ↦ platformPoissonKernel_den_pos hq0 hq1
  have hF : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold F
    have hbase : Continuous
        (fun phi : ℝ ↦ 1 - 2 * q * Real.cos phi + q ^ 2) := by
      fun_prop
    exact hbase.log (fun phi ↦ (hden phi).ne')
  have hFleft : IntervalIntegrable F volume 0 Real.pi :=
    hF.mono_set (by
      rw [uIcc_of_le Real.pi_pos.le,
        uIcc_of_le (mul_pos (by norm_num) Real.pi_pos).le]
      exact Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  have hFright : IntervalIntegrable F volume Real.pi (2 * Real.pi) :=
    hF.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos]),
        uIcc_of_le (mul_pos (by norm_num) Real.pi_pos).le]
      exact Icc_subset_Icc_left Real.pi_pos.le)
  have hsym : (∫ phi : ℝ in Real.pi..2 * Real.pi, F phi) =
      ∫ phi : ℝ in 0..Real.pi, F phi := by
    calc
      (∫ phi : ℝ in Real.pi..2 * Real.pi, F phi) =
          ∫ phi : ℝ in 0..Real.pi, F (2 * Real.pi - phi) := by
            rw [intervalIntegral.integral_comp_sub_left]
            congr 1 <;> ring
      _ = ∫ phi : ℝ in 0..Real.pi, F phi := by
            apply intervalIntegral.integral_congr
            intro phi _hphi
            simp only [F, Real.cos_two_pi_sub]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hFleft hFright
  have hfullF : (∫ phi : ℝ in 0..2 * Real.pi, F phi) = 0 := by
    simpa only [F] using! hfull
  have hhalf : (∫ phi : ℝ in 0..Real.pi, F phi) = 0 := by
    linarith [hsplit, hfullF, hsym]
  simpa only [F] using! hhalf
theorem integral_intervalEquilibrium_log_exterior
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          Real.log (intervalAngularDistance A B phi)) =
      Real.log (intervalExteriorD0 A B) := by
  let q : ℝ :=
    (B - A) / (A + B + 2 * Real.sqrt (A * B))
  have hq := intervalExteriorRho_mem_Ioo hA hAB
  change q ∈ Ioo (0 : ℝ) 1 at hq
  have hD : 0 < intervalExteriorD0 A B := by
    unfold intervalExteriorD0
    have hs : 0 < Real.sqrt (A * B) :=
      Real.sqrt_pos.2 (mul_pos hA (hA.trans hAB))
    have hnum : 0 < A + B + 2 * Real.sqrt (A * B) := by
      linarith [hA.trans hAB]
    positivity
  have hden : ∀ phi : ℝ,
      0 < 1 - 2 * q * Real.cos phi + q ^ 2 :=
    fun phi ↦ platformPoissonKernel_den_pos hq.1.le hq.2
  have hdenInt : IntervalIntegrable
      (fun phi : ℝ ↦ Real.log (1 - 2 * q * Real.cos phi + q ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    have hbase : Continuous
        (fun phi : ℝ ↦ 1 - 2 * q * Real.cos phi + q ^ 2) := by
      fun_prop
    exact hbase.log (fun phi ↦ (hden phi).ne')
  have hrewrite :
      (∫ phi : ℝ in 0..Real.pi,
          Real.log (intervalAngularDistance A B phi)) =
        ∫ phi : ℝ in 0..Real.pi,
          Real.log (intervalExteriorD0 A B) +
            Real.log (1 - 2 * q * Real.cos phi + q ^ 2) := by
    apply intervalIntegral.integral_congr
    intro phi _hphi
    change Real.log (intervalAngularDistance A B phi) =
      Real.log (intervalExteriorD0 A B) +
        Real.log (1 - 2 * q * Real.cos phi + q ^ 2)
    rw [intervalAngularDistance_factor_exterior hA hAB]
    change Real.log
        (intervalExteriorD0 A B *
          (1 - 2 * q * Real.cos phi + q ^ 2)) = _
    rw [Real.log_mul hD.ne' (hden phi).ne']
  rw [hrewrite,
    intervalIntegral.integral_add intervalIntegrable_const hdenInt,
    intervalIntegral.integral_const,
    integral_log_exteriorDenominator_zero hq.1.le hq.2]
  simp only [sub_zero, smul_eq_mul, add_zero]
  field_simp [Real.pi_ne_zero]
lemma intervalAngularDistance_sub_mul (A B theta : ℝ) :
    (intervalAngularDistance A B theta - A) *
        (B - intervalAngularDistance A B theta) =
      (((B - A) / 2) * Real.sin theta) ^ 2 := by
  unfold intervalAngularDistance
  have htrig := Real.sin_sq_add_cos_sq theta
  have hsinSq : Real.sin theta ^ 2 = 1 - Real.cos theta ^ 2 := by
    nlinarith
  rw [mul_pow, hsinSq]
  ring
lemma sqrt_intervalAngularDistance_sub_mul {A B theta : ℝ}
    (hAB : A ≤ B) (htheta : theta ∈ Icc 0 Real.pi) :
    Real.sqrt
        ((intervalAngularDistance A B theta - A) *
          (B - intervalAngularDistance A B theta)) =
      ((B - A) / 2) * Real.sin theta := by
  rw [intervalAngularDistance_sub_mul, Real.sqrt_sq_eq_abs]
  rw [abs_of_nonneg]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hAB) (by norm_num))
    (Real.sin_nonneg_of_nonneg_of_le_pi htheta.1 htheta.2)
lemma hasDerivAt_intervalAngularDistance (A B theta : ℝ) :
    HasDerivAt (intervalAngularDistance A B)
      (((B - A) / 2) * Real.sin theta) theta := by
  unfold intervalAngularDistance
  convert! (hasDerivAt_const theta ((A + B) / 2)).sub
    ((Real.hasDerivAt_cos theta).const_mul ((B - A) / 2)) using 1
  all_goals ring
theorem intervalAngularDistance_strictMonoOn {A B : ℝ} (hAB : A < B) :
    StrictMonoOn (intervalAngularDistance A B) (Icc 0 Real.pi) := by
  intro theta htheta phi hphi hthetaPhi
  have hcos : Real.cos phi < Real.cos theta :=
    Real.strictAntiOn_cos htheta hphi hthetaPhi
  unfold intervalAngularDistance
  nlinarith [mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hcos)]
theorem intervalAngularDistance_image_Icc {A B : ℝ} (hAB : A < B) :
    intervalAngularDistance A B '' Icc 0 Real.pi = Icc A B := by
  have hcont : ContinuousOn (intervalAngularDistance A B) (Icc 0 Real.pi) := by
    unfold intervalAngularDistance
    fun_prop
  have hmono := (intervalAngularDistance_strictMonoOn hAB).monotoneOn
  calc
    intervalAngularDistance A B '' Icc 0 Real.pi =
        Icc (sInf (intervalAngularDistance A B '' Icc 0 Real.pi))
          (sSup (intervalAngularDistance A B '' Icc 0 Real.pi)) :=
      hcont.image_Icc Real.pi_pos.le
    _ = Icc (intervalAngularDistance A B 0)
        (intervalAngularDistance A B Real.pi) := by
      rw [hmono.sInf_image_Icc Real.pi_pos.le,
        hmono.sSup_image_Icc Real.pi_pos.le]
    _ = Icc A B := by simp
theorem integral_intervalAngular_comp_eq_arcsine
    {A B : ℝ} (hAB : A < B) (g : ℝ → ℝ) :
    (∫ theta : ℝ in 0..Real.pi,
        g (intervalAngularDistance A B theta)) =
      ∫ y : ℝ in A..B,
        g y / Real.sqrt ((y - A) * (B - y)) := by
  let m : ℝ → ℝ := intervalAngularDistance A B
  let radius : ℝ := (B - A) / 2
  let G : ℝ → ℝ := fun y ↦
    g y / Real.sqrt ((y - A) * (B - y))
  have hmono : MonotoneOn m (Icc 0 Real.pi) :=
    (intervalAngularDistance_strictMonoOn hAB).monotoneOn
  have hderiv : ∀ theta ∈ Icc (0 : ℝ) Real.pi,
      HasDerivWithinAt m (radius * Real.sin theta) (Icc 0 Real.pi) theta := by
    intro theta _htheta
    exact (hasDerivAt_intervalAngularDistance A B theta).hasDerivWithinAt
  have hsubst := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Icc hderiv hmono G
  have himage : m '' Icc 0 Real.pi = Icc A B := by
    exact intervalAngularDistance_image_Icc hAB
  rw [himage] at hsubst
  simp only [smul_eq_mul] at hsubst
  have hae : ∀ᵐ theta : ℝ ∂volume,
      theta ∈ Icc (0 : ℝ) Real.pi →
        radius * Real.sin theta * G (m theta) = g (m theta) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0,
      Measure.ae_ne (volume : Measure ℝ) Real.pi] with theta htheta0 hthetaPi
    intro htheta
    have hthetaPos : 0 < theta :=
      lt_of_le_of_ne htheta.1 (Ne.symm htheta0)
    have hthetaLt : theta < Real.pi :=
      lt_of_le_of_ne htheta.2 hthetaPi
    have hsin : 0 < Real.sin theta :=
      Real.sin_pos_of_pos_of_lt_pi hthetaPos hthetaLt
    have hradius : 0 < radius := by
      dsimp only [radius]
      linarith
    have hsqrt :
        Real.sqrt ((m theta - A) * (B - m theta)) =
          radius * Real.sin theta := by
      dsimp only [m, radius]
      exact sqrt_intervalAngularDistance_sub_mul hAB.le htheta
    dsimp only [G]
    rw [hsqrt]
    field_simp [(mul_pos hradius hsin).ne']
  have hsetCongr :
      (∫ theta in Icc (0 : ℝ) Real.pi,
          radius * Real.sin theta * G (m theta)) =
        ∫ theta in Icc (0 : ℝ) Real.pi, g (m theta) :=
    setIntegral_congr_ae measurableSet_Icc hae
  have hset :
      (∫ theta in Icc (0 : ℝ) Real.pi, g (m theta)) =
        ∫ y in Icc A B, G y := by
    rw [← hsetCongr]
    exact hsubst.symm
  calc
    (∫ theta : ℝ in 0..Real.pi,
        g (intervalAngularDistance A B theta)) =
        ∫ theta in Icc (0 : ℝ) Real.pi, g (m theta) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        ← integral_Icc_eq_integral_Ioc]
    _ = ∫ y in Icc A B, G y := hset
    _ = ∫ y : ℝ in A..B,
        g y / Real.sqrt ((y - A) * (B - y)) := by
      rw [intervalIntegral.integral_of_le hAB.le,
        ← integral_Icc_eq_integral_Ioc]
private lemma sqrt_inverted_arcsine_product
    {a e : ℝ} (ha : 0 < a) (he : e ∈ Icc a 2) :
    Real.sqrt ((e⁻¹ - (1 / 2 : ℝ)) * (a⁻¹ - e⁻¹)) =
      Real.sqrt ((e - a) * (2 - e)) /
        (Real.sqrt (2 * a) * e) := by
  have he0 : 0 < e := ha.trans_le he.1
  have ha2 : 0 < (2 : ℝ) := by norm_num
  have hK : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hX : 0 ≤ (e - a) * (2 - e) :=
    mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)
  have hY : 0 ≤ (e⁻¹ - (1 / 2 : ℝ)) * (a⁻¹ - e⁻¹) := by
    have hleft : (1 / 2 : ℝ) ≤ e⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) he0]
      exact he.2
    have hright : e⁻¹ ≤ a⁻¹ := by
      exact inv_anti₀ ha he.1
    exact mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)
  have hrightNonneg :
      0 ≤ Real.sqrt ((e - a) * (2 - e)) /
        (Real.sqrt (2 * a) * e) := by positivity
  rw [Real.sqrt_eq_iff_eq_sq hY hrightNonneg]
  have hKsq : Real.sqrt (2 * a) ^ 2 = 2 * a :=
    Real.sq_sqrt (mul_nonneg (by norm_num) ha.le)
  rw [div_pow, Real.sq_sqrt hX, mul_pow, hKsq]
  field_simp [ha.ne', he0.ne']
private lemma inv_image_Icc {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    (fun e : ℝ ↦ e⁻¹) '' Icc a 2 = Icc (1 / 2 : ℝ) a⁻¹ := by
  let f : ℝ → ℝ := fun e ↦ e⁻¹
  have hanti : AntitoneOn f (Icc a 2) := by
    intro x hx y hy hxy
    exact inv_anti₀ (ha.trans_le hx.1) hxy
  have hcont : ContinuousOn f (Icc a 2) := by
    apply continuousOn_id.inv₀
    intro x hx
    exact (ha.trans_le hx.1).ne'
  calc
    f '' Icc a 2 = Icc (sInf (f '' Icc a 2)) (sSup (f '' Icc a 2)) :=
      hcont.image_Icc ha2.le
    _ = Icc (f 2) (f a) := by
      rw [hanti.sInf_image_Icc ha2.le, hanti.sSup_image_Icc ha2.le]
    _ = Icc (1 / 2 : ℝ) a⁻¹ := by
      simp only [f]
      norm_num
theorem integral_arcsine_balayage_inversion
    {a : ℝ} (ha : 0 < a) (ha2 : a < 2) (H : ℝ → ℝ) :
    (∫ e : ℝ in a..2,
        (Real.sqrt (2 * a) / e) * H e /
          Real.sqrt ((e - a) * (2 - e))) =
      ∫ y : ℝ in (1 / 2 : ℝ)..a⁻¹,
        H y⁻¹ /
          Real.sqrt ((y - (1 / 2 : ℝ)) * (a⁻¹ - y)) := by
  let f : ℝ → ℝ := fun e ↦ e⁻¹
  let G : ℝ → ℝ := fun y ↦
    H y⁻¹ / Real.sqrt ((y - (1 / 2 : ℝ)) * (a⁻¹ - y))
  have hanti : AntitoneOn f (Icc a 2) := by
    intro x hx y hy hxy
    exact inv_anti₀ (ha.trans_le hx.1) hxy
  have hderiv : ∀ e ∈ Icc a 2,
      HasDerivWithinAt f (-(e ^ 2)⁻¹) (Icc a 2) e := by
    intro e he
    exact (hasDerivAt_inv (ha.trans_le he.1).ne').hasDerivWithinAt
  have hsubst := integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Icc hderiv hanti G
  have himage : f '' Icc a 2 = Icc (1 / 2 : ℝ) a⁻¹ :=
    inv_image_Icc ha ha2
  rw [himage] at hsubst
  simp only [neg_neg, smul_eq_mul] at hsubst
  have hae : ∀ᵐ e : ℝ ∂volume,
      e ∈ Icc a 2 →
        (e ^ 2)⁻¹ * G (f e) =
          (Real.sqrt (2 * a) / e) * H e /
            Real.sqrt ((e - a) * (2 - e)) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) a,
      Measure.ae_ne (volume : Measure ℝ) 2] with e hea he2
    intro he
    have hae' : a < e := lt_of_le_of_ne he.1 (Ne.symm hea)
    have he2' : e < 2 := lt_of_le_of_ne he.2 he2
    have he0 : 0 < e := ha.trans hae'
    have hK : 0 < Real.sqrt (2 * a) :=
      Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
    have hX : 0 < (e - a) * (2 - e) :=
      mul_pos (sub_pos.mpr hae') (sub_pos.mpr he2')
    have hsqrtX : 0 < Real.sqrt ((e - a) * (2 - e)) :=
      Real.sqrt_pos.2 hX
    have hsqrtInv := sqrt_inverted_arcsine_product ha he
    dsimp only [G, f]
    rw [inv_inv, hsqrtInv]
    field_simp [he0.ne', hK.ne', hsqrtX.ne']
  have hsetCongr :
      (∫ e in Icc a 2, (e ^ 2)⁻¹ * G (f e)) =
        ∫ e in Icc a 2,
          (Real.sqrt (2 * a) / e) * H e /
            Real.sqrt ((e - a) * (2 - e)) :=
    setIntegral_congr_ae measurableSet_Icc hae
  have hset :
      (∫ e in Icc a 2,
          (Real.sqrt (2 * a) / e) * H e /
            Real.sqrt ((e - a) * (2 - e))) =
        ∫ y in Icc (1 / 2 : ℝ) a⁻¹, G y := by
    rw [← hsetCongr]
    exact hsubst.symm
  have hhalfInv : (1 / 2 : ℝ) < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  calc
    (∫ e : ℝ in a..2,
        (Real.sqrt (2 * a) / e) * H e /
          Real.sqrt ((e - a) * (2 - e))) =
        ∫ e in Icc a 2,
          (Real.sqrt (2 * a) / e) * H e /
            Real.sqrt ((e - a) * (2 - e)) := by
      rw [intervalIntegral.integral_of_le ha2.le,
        ← integral_Icc_eq_integral_Ioc]
    _ = ∫ y in Icc (1 / 2 : ℝ) a⁻¹, G y := hset
    _ = ∫ y : ℝ in (1 / 2 : ℝ)..a⁻¹,
        H y⁻¹ /
          Real.sqrt ((y - (1 / 2 : ℝ)) * (a⁻¹ - y)) := by
      rw [intervalIntegral.integral_of_le hhalfInv.le,
        ← integral_Icc_eq_integral_Ioc]
lemma platformAngularDistance_eq_intervalAngularDistance (a theta : ℝ) :
    platformAngularDistance a theta = intervalAngularDistance a 2 theta := by
  unfold platformAngularDistance platformCenter platformRadius
    intervalAngularDistance
  ring
theorem integral_platformBalayage_comp_eq_invertedInterval
    {a : ℝ} (ha : 0 < a) (ha2 : a < 2) (H : ℝ → ℝ) :
    (∫ theta : ℝ in 0..Real.pi,
        (Real.sqrt (2 * a) / platformAngularDistance a theta) *
          H (platformAngularDistance a theta)) =
      ∫ psi : ℝ in 0..Real.pi,
        H (intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi)⁻¹ := by
  have hJ : (1 / 2 : ℝ) < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  calc
    (∫ theta : ℝ in 0..Real.pi,
        (Real.sqrt (2 * a) / platformAngularDistance a theta) *
          H (platformAngularDistance a theta)) =
        ∫ theta : ℝ in 0..Real.pi,
          (Real.sqrt (2 * a) /
              intervalAngularDistance a 2 theta) *
            H (intervalAngularDistance a 2 theta) := by
      apply intervalIntegral.integral_congr
      intro theta _htheta
      change
        (Real.sqrt (2 * a) / platformAngularDistance a theta) *
            H (platformAngularDistance a theta) =
          (Real.sqrt (2 * a) /
              intervalAngularDistance a 2 theta) *
            H (intervalAngularDistance a 2 theta)
      rw [platformAngularDistance_eq_intervalAngularDistance]
    _ = ∫ e : ℝ in a..2,
        ((Real.sqrt (2 * a) / e) * H e) /
          Real.sqrt ((e - a) * (2 - e)) :=
      integral_intervalAngular_comp_eq_arcsine ha2
        (fun e ↦ (Real.sqrt (2 * a) / e) * H e)
    _ = ∫ y : ℝ in (1 / 2 : ℝ)..a⁻¹,
        H y⁻¹ /
          Real.sqrt ((y - (1 / 2 : ℝ)) * (a⁻¹ - y)) :=
      integral_arcsine_balayage_inversion ha ha2 H
    _ = ∫ psi : ℝ in 0..Real.pi,
        H (intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi)⁻¹ := by
      symm
      exact integral_intervalAngular_comp_eq_arcsine hJ (fun y ↦ H y⁻¹)
private lemma invertedInterval_capacity {a : ℝ} (ha : 0 < a) :
    intervalLogCapacity (1 / 2 : ℝ) a⁻¹ =
      platformCapacity a / (2 * a) := by
  unfold intervalLogCapacity platformCapacity
  field_simp [ha.ne']
private lemma sqrt_half_mul_inv {a : ℝ} (ha : 0 < a) :
    Real.sqrt ((1 / 2 : ℝ) * a⁻¹) =
      Real.sqrt (2 * a) / (2 * a) := by
  have hrewrite : (1 / 2 : ℝ) * a⁻¹ = (2 * a)⁻¹ := by
    field_simp [ha.ne']
  rw [hrewrite, Real.sqrt_inv, ← Real.sqrt_div_self]
private lemma invertedInterval_exteriorD0 {a : ℝ} (ha : 0 < a) :
    intervalExteriorD0 (1 / 2 : ℝ) a⁻¹ =
      platformD0 a / (2 * a) := by
  rw [intervalExteriorD0, platformD0, sqrt_half_mul_inv ha]
  field_simp [ha.ne']
private lemma platformD0_pos {a : ℝ} (ha : 0 < a) :
    0 < platformD0 a := by
  unfold platformD0
  have hs : 0 < Real.sqrt (2 * a) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  positivity
private lemma inverted_logCapacity_sub_logD0
    {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    Real.log (intervalLogCapacity (1 / 2 : ℝ) a⁻¹) -
        Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) =
      Real.log (platformCapacity a) - Real.log (platformD0 a) := by
  have hcap : 0 < platformCapacity a := platformCapacity_pos ha2
  have hD : 0 < platformD0 a := platformD0_pos ha
  have hscale : 0 < 2 * a := mul_pos (by norm_num) ha
  rw [invertedInterval_capacity ha, invertedInterval_exteriorD0 ha,
    Real.log_div hcap.ne' hscale.ne', Real.log_div hD.ne' hscale.ne']
  ring
theorem integral_platformBalayage_log_potential
    {a theta : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (htheta : theta ∈ Icc 0 Real.pi) :
    (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          (Real.sqrt (2 * a) / platformAngularDistance a phi) *
            Real.log (abs
              (platformAngularDistance a theta -
                platformAngularDistance a phi))) =
      Real.log (platformAngularDistance a theta) +
        Real.log (platformCapacity a) - Real.log (platformD0 a) := by
  let d : ℝ := platformAngularDistance a theta
  let J : ℝ → ℝ :=
    intervalAngularDistance (1 / 2 : ℝ) a⁻¹
  have hdmem : d ∈ Icc a 2 :=
    platformAngularDistance_mem_Icc ha2.le htheta
  have hd : 0 < d := ha.trans_le hdmem.1
  have hJ : (1 / 2 : ℝ) < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  have hdinvMem : d⁻¹ ∈ Icc (1 / 2 : ℝ) a⁻¹ := by
    constructor
    · simpa only [one_div] using! inv_anti₀ hd hdmem.2
    · exact inv_anti₀ ha hdmem.1
  obtain ⟨thetaJ, hthetaJ, hthetaJEq⟩ :
      ∃ thetaJ ∈ Icc (0 : ℝ) Real.pi, J thetaJ = d⁻¹ := by
    have himage := intervalAngularDistance_image_Icc hJ
    rw [← himage] at hdinvMem
    rcases hdinvMem with ⟨thetaJ, hthetaJ, hthetaJEq⟩
    exact ⟨thetaJ, hthetaJ, hthetaJEq⟩
  have hEq := integral_intervalEquilibrium_log_potential hJ hthetaJ
  change (1 / Real.pi) *
      (∫ psi : ℝ in 0..Real.pi,
        Real.log (abs (J thetaJ - J psi))) =
    Real.log (intervalLogCapacity (1 / 2 : ℝ) a⁻¹) at hEq
  rw [hthetaJEq] at hEq
  have hExt := integral_intervalEquilibrium_log_exterior
    (show (0 : ℝ) < 1 / 2 by norm_num) hJ
  change (1 / Real.pi) *
      (∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) =
    Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) at hExt
  have hJpos : ∀ psi ∈ Icc (0 : ℝ) Real.pi, 0 < J psi := by
    intro psi hpsi
    change 0 < intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi
    have hJmem : J psi ∈ Icc (1 / 2 : ℝ) a⁻¹ := by
      rw [← intervalAngularDistance_image_Icc hJ]
      exact ⟨psi, hpsi, rfl⟩
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le hJmem.1
  have hzero :
      {psi : ℝ | d⁻¹ - J psi ≠ 0} ∈
        Filter.codiscreteWithin (Set.uIoc (0 : ℝ) Real.pi) := by
    have han : AnalyticOnNhd ℝ (fun psi ↦ d⁻¹ - J psi) Set.univ :=
      fun _ _ ↦ by
        dsimp only [J, intervalAngularDistance]
        fun_prop
    by_cases h0 : d⁻¹ - J 0 = 0
    · have hpi : d⁻¹ - J Real.pi ≠ 0 := by
        intro hpi
        have heq : J 0 = J Real.pi := by linarith
        have hne : J 0 ≠ J Real.pi := by
          dsimp only [J]
          simp only [intervalAngularDistance_zero,
            intervalAngularDistance_pi]
          exact ne_of_lt hJ
        exact hne heq
      apply Filter.codiscreteWithin_mono (Set.subset_univ _)
      exact han.preimage_zero_mem_codiscrete hpi
    · apply Filter.codiscreteWithin_mono (Set.subset_univ _)
      exact han.preimage_zero_mem_codiscrete h0
  have hdecomp :
      (∫ psi : ℝ in 0..Real.pi,
          Real.log (abs (d - (J psi)⁻¹))) =
        ∫ psi : ℝ in 0..Real.pi,
          Real.log d + Real.log (abs (d⁻¹ - J psi)) -
            Real.log (J psi) := by
    apply intervalIntegral.integral_congr_codiscreteWithin
    filter_upwards [hzero,
      Filter.self_mem_codiscreteWithin (Set.uIoc (0 : ℝ) Real.pi)]
      with psi hne hpsi
    have hpsiIcc : psi ∈ Icc (0 : ℝ) Real.pi := by
      rw [uIoc_of_le Real.pi_pos.le] at hpsi
      exact ⟨hpsi.1.le, hpsi.2⟩
    have hy := hJpos psi hpsiIcc
    have hfactor : d - (J psi)⁻¹ = d * (J psi - d⁻¹) / J psi := by
      field_simp [hd.ne', hy.ne']
    have hsub : J psi - d⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne (sub_eq_zero.mpr h.symm))
    have habsSub : |J psi - d⁻¹| ≠ 0 := abs_ne_zero.mpr hsub
    rw [hfactor, abs_div, abs_mul]
    rw [Real.log_div
      (mul_ne_zero (abs_ne_zero.mpr hd.ne') habsSub)
      (abs_ne_zero.mpr hy.ne')]
    rw [Real.log_mul (abs_ne_zero.mpr hd.ne') habsSub]
    rw [abs_of_pos hd, abs_of_pos hy, abs_sub_comm]
  have hlogEqInt :
      (∫ psi : ℝ in 0..Real.pi,
        Real.log (abs (d⁻¹ - J psi))) =
      Real.pi * Real.log
        (intervalLogCapacity (1 / 2 : ℝ) a⁻¹) := by
    calc
      (∫ psi : ℝ in 0..Real.pi,
          Real.log (abs (d⁻¹ - J psi))) =
          Real.pi * ((1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi,
              Real.log (abs (d⁻¹ - J psi)))) := by
            field_simp [Real.pi_ne_zero]
      _ = Real.pi * Real.log
          (intervalLogCapacity (1 / 2 : ℝ) a⁻¹) := by rw [hEq]
  have hlogExtInt :
      (∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) =
      Real.pi * Real.log
        (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) := by
    calc
      (∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) =
          Real.pi * ((1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi, Real.log (J psi))) := by
            field_simp [Real.pi_ne_zero]
      _ = Real.pi * Real.log
          (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) := by rw [hExt]
  have hEqIntegrable : IntervalIntegrable
      (fun psi : ℝ ↦ Real.log (abs (d⁻¹ - J psi)))
      volume 0 Real.pi := by
    have han : AnalyticOnNhd ℝ (fun psi ↦ d⁻¹ - J psi) Set.univ :=
      fun _ _ ↦ by
        dsimp only [J, intervalAngularDistance]
        fun_prop
    have hmer : MeromorphicOn (fun psi ↦ d⁻¹ - J psi)
        (Set.uIcc 0 Real.pi) :=
      fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  have hExtIntegrable : IntervalIntegrable
      (fun psi : ℝ ↦ Real.log (J psi)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    have hJcont : ContinuousOn J (Set.uIcc 0 Real.pi) := by
      change ContinuousOn
        (fun psi : ℝ ↦
          ((1 / 2 : ℝ) + a⁻¹) / 2 -
            (a⁻¹ - (1 / 2 : ℝ)) / 2 * Real.cos psi)
        (Set.uIcc 0 Real.pi)
      fun_prop
    exact hJcont.log (fun psi hpsi ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hpsi
      exact (hJpos psi hpsi).ne')
  have hInv := integral_platformBalayage_comp_eq_invertedInterval ha ha2
    (fun e ↦ Real.log (abs (d - e)))
  change (∫ phi : ℝ in 0..Real.pi,
      (Real.sqrt (2 * a) / platformAngularDistance a phi) *
        Real.log (abs (d - platformAngularDistance a phi))) =
    ∫ psi : ℝ in 0..Real.pi,
      Real.log (abs (d - (J psi)⁻¹)) at hInv
  rw [hInv, hdecomp,
    intervalIntegral.integral_sub
      ((intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ ↦ Real.log d) volume 0 Real.pi).add hEqIntegrable)
      hExtIntegrable,
    intervalIntegral.integral_add intervalIntegrable_const hEqIntegrable,
    intervalIntegral.integral_const, hlogEqInt, hlogExtInt]
  simp only [sub_zero, smul_eq_mul]
  dsimp only [d]
  field_simp [Real.pi_ne_zero]
  calc
    Real.log (platformAngularDistance a theta) +
          Real.log (intervalLogCapacity (1 / 2 : ℝ) (1 / a)) -
          Real.log (intervalExteriorD0 (1 / 2 : ℝ) (1 / a)) =
        Real.log (platformAngularDistance a theta) +
          (Real.log (intervalLogCapacity (1 / 2 : ℝ) (1 / a)) -
            Real.log (intervalExteriorD0 (1 / 2 : ℝ) (1 / a))) := by ring
    _ = Real.log (platformAngularDistance a theta) +
          (Real.log (platformCapacity a) - Real.log (platformD0 a)) := by
      rw [show
        Real.log (intervalLogCapacity (1 / 2 : ℝ) (1 / a)) -
              Real.log (intervalExteriorD0 (1 / 2 : ℝ) (1 / a)) =
            Real.log (platformCapacity a) - Real.log (platformD0 a) by
          simpa only [one_div] using! inverted_logCapacity_sub_logD0 ha ha2]
    _ = Real.log (platformAngularDistance a theta) +
          Real.log (platformCapacity a) - Real.log (platformD0 a) := by ring
private lemma intervalIntegrable_platform_equilibrium_kernel
    {a theta : ℝ} (_ha2 : a < 2) :
    IntervalIntegrable
      (fun phi : ℝ ↦ Real.log (abs
        (platformAngularDistance a theta - platformAngularDistance a phi)))
      volume 0 Real.pi := by
  have han : AnalyticOnNhd ℝ
      (fun phi : ℝ ↦
        platformAngularDistance a theta - platformAngularDistance a phi)
      Set.univ := fun _ _ ↦ by
        unfold platformAngularDistance
        fun_prop
  have hmer : MeromorphicOn
      (fun phi : ℝ ↦
        platformAngularDistance a theta - platformAngularDistance a phi)
      (Set.uIcc 0 Real.pi) :=
    fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using! MeromorphicOn.intervalIntegrable_log_norm hmer
theorem integral_platformEquilibrium_log_potential
    {a theta : ℝ} (ha2 : a < 2) (htheta : theta ∈ Icc 0 Real.pi) :
    (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          Real.log (abs
            (platformAngularDistance a theta - platformAngularDistance a phi))) =
      Real.log (platformCapacity a) := by
  have hr : 0 < platformRadius a := platformRadius_pos ha2
  have hcos := intervalIntegrable_log_abs_cos_sub theta 0 Real.pi
  have hzero :
      {phi : ℝ | Real.cos phi - Real.cos theta ≠ 0} ∈
        Filter.codiscreteWithin (Set.uIoc (0 : ℝ) Real.pi) := by
    have han : AnalyticOnNhd ℝ
        (fun phi : ℝ ↦ Real.cos phi - Real.cos theta) Set.univ :=
      fun _ _ ↦ by fun_prop
    by_cases hc : Real.cos theta = 1
    · apply Filter.codiscreteWithin_mono (Set.subset_univ _)
      apply han.preimage_zero_mem_codiscrete (x := Real.pi)
      norm_num [hc]
    · apply Filter.codiscreteWithin_mono (Set.subset_univ _)
      apply han.preimage_zero_mem_codiscrete (x := 0)
      exact sub_ne_zero.mpr (fun h ↦ hc (by simpa using! h.symm))
  have hrewrite :
      (∫ phi : ℝ in 0..Real.pi,
          Real.log (abs
            (platformAngularDistance a theta - platformAngularDistance a phi))) =
        ∫ phi : ℝ in 0..Real.pi,
          Real.log (platformRadius a) +
            Real.log |Real.cos phi - Real.cos theta| := by
    apply intervalIntegral.integral_congr_codiscreteWithin
    filter_upwards [hzero] with phi hphi
    have hfactor :
        platformAngularDistance a theta - platformAngularDistance a phi =
          platformRadius a * (Real.cos phi - Real.cos theta) := by
      unfold platformAngularDistance
      ring
    rw [hfactor, abs_mul,
      Real.log_mul (abs_ne_zero.mpr hr.ne') (abs_ne_zero.mpr hphi),
      abs_of_pos hr]
  rw [hrewrite, intervalIntegral.integral_add intervalIntegrable_const hcos,
    intervalIntegral.integral_const, integral_log_abs_cos_sub_zero_pi htheta]
  simp only [sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcap : platformCapacity a = platformRadius a / 2 := by
    simp only [platformCapacity, platformRadius]
    ring
  rw [hcap, Real.log_div hr.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [hpi]
  ring
theorem integral_platformAngularDensity_log_potential
    {k a theta : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (htheta : theta ∈ Icc 0 Real.pi) :
    k * Real.log (platformAngularDistance a theta) +
        (1 / Real.pi) *
          (∫ phi : ℝ in 0..Real.pi,
            Real.log (abs
                (platformAngularDistance a theta -
                  platformAngularDistance a phi)) *
              platformAngularDensity k a phi) =
      Real.log (platformCapacity a) + k * Real.log (platformD0 a) := by
  let F : ℝ → ℝ := fun phi ↦
    Real.log (abs
      (platformAngularDistance a theta - platformAngularDistance a phi))
  let W : ℝ → ℝ := fun phi ↦
    (Real.sqrt (2 * a) / platformAngularDistance a phi) * F phi
  have hF : IntervalIntegrable F volume 0 Real.pi := by
    simpa only [F] using!
      intervalIntegrable_platform_equilibrium_kernel (a := a) (theta := theta) ha2
  have hweightContinuous : ContinuousOn
      (fun phi : ℝ ↦
        Real.sqrt (2 * a) / platformAngularDistance a phi)
      (Set.uIcc 0 Real.pi) := by
    apply continuousOn_const.div
    · have hD : Continuous (fun phi : ℝ =>
          platformCenter a - platformRadius a * Real.cos phi) :=
        continuous_const.sub (continuous_const.mul Real.continuous_cos)
      exact hD.continuousOn
    · intro phi hphi
      rw [uIcc_of_le Real.pi_pos.le] at hphi
      exact (platformAngularDistance_pos ha ha2.le hphi).ne'
  have hW : IntervalIntegrable W volume 0 Real.pi := by
    simpa only [W] using! hF.continuousOn_mul hweightContinuous
  have hEq := integral_platformEquilibrium_log_potential ha2 htheta
  change (1 / Real.pi) * (∫ phi : ℝ in 0..Real.pi, F phi) =
    Real.log (platformCapacity a) at hEq
  have hBal := integral_platformBalayage_log_potential ha ha2 htheta
  change (1 / Real.pi) * (∫ phi : ℝ in 0..Real.pi, W phi) =
    Real.log (platformAngularDistance a theta) +
      Real.log (platformCapacity a) - Real.log (platformD0 a) at hBal
  have hDensity :
      (fun phi : ℝ ↦ F phi * platformAngularDensity k a phi) =
        fun phi ↦ (k + 1) * F phi - k * W phi := by
    funext phi
    simp only [F, W, platformAngularDensity, platformDensityCoefficient]
    ring
  have hsplit :
      (∫ phi : ℝ in 0..Real.pi,
          F phi * platformAngularDensity k a phi) =
        (k + 1) * (∫ phi : ℝ in 0..Real.pi, F phi) -
          k * (∫ phi : ℝ in 0..Real.pi, W phi) := by
    rw [hDensity,
      intervalIntegral.integral_sub (hF.const_mul (k + 1)) (hW.const_mul k),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  change k * Real.log (platformAngularDistance a theta) +
        (1 / Real.pi) *
          (∫ phi : ℝ in 0..Real.pi,
            F phi * platformAngularDensity k a phi) =
      Real.log (platformCapacity a) + k * Real.log (platformD0 a)
  rw [hsplit]
  calc
    k * Real.log (platformAngularDistance a theta) +
          (1 / Real.pi) *
            ((k + 1) * (∫ phi : ℝ in 0..Real.pi, F phi) -
              k * (∫ phi : ℝ in 0..Real.pi, W phi)) =
        k * Real.log (platformAngularDistance a theta) +
          (k + 1) *
            ((1 / Real.pi) * (∫ phi : ℝ in 0..Real.pi, F phi)) -
          k * ((1 / Real.pi) * (∫ phi : ℝ in 0..Real.pi, W phi)) := by ring
    _ = k * Real.log (platformAngularDistance a theta) +
          (k + 1) * Real.log (platformCapacity a) -
          k * (Real.log (platformAngularDistance a theta) +
            Real.log (platformCapacity a) - Real.log (platformD0 a)) := by
      rw [hEq, hBal]
    _ = Real.log (platformCapacity a) + k * Real.log (platformD0 a) := by ring
theorem integral_platformAngularDensity_log_potential_of_mem
    {k a d : ℝ} (ha : 0 < a) (ha2 : a < 2) (hd : d ∈ Icc a 2) :
    k * Real.log d +
        (1 / Real.pi) *
          (∫ phi : ℝ in 0..Real.pi,
            Real.log (abs (d - platformAngularDistance a phi)) *
              platformAngularDensity k a phi) =
      Real.log (platformCapacity a) + k * Real.log (platformD0 a) := by
  have hdimage : d ∈ platformAngularDistance a '' Icc (0 : ℝ) Real.pi := by
    rw [show platformAngularDistance a = intervalAngularDistance a 2 by
      funext theta
      exact platformAngularDistance_eq_intervalAngularDistance a theta,
      intervalAngularDistance_image_Icc ha2]
    exact hd
  rcases hdimage with ⟨theta, htheta, rfl⟩
  exact integral_platformAngularDensity_log_potential ha ha2 htheta
theorem integral_platformConstantReferenceMeasure_log_kernel_eq_angular
    {k a d : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    (∫ e : ℝ, Real.log (abs (d - e))
        ∂(platformConstantReferenceMeasure k a)) =
      (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          Real.log (abs (d - platformAngularDistance a phi)) *
            platformAngularDensity k a phi) := by
  let G : ℝ → ℝ := fun e ↦ Real.log (abs (d - e))
  let rho : ℝ → ℝ := fun phi ↦
    (1 / Real.pi) * platformAngularDensity k a phi
  have hDistanceMeasurable : Measurable (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hGMeasurable : Measurable G := by
    dsimp only [G]
    fun_prop
  have hRhoMeasurable : Measurable
      (fun phi ↦ ENNReal.ofReal (rho phi)) := by
    apply Measurable.ennreal_ofReal
    dsimp only [rho, platformAngularDensity, platformDensityCoefficient,
      platformAngularDistance]
    fun_prop
  rw [platformConstantReferenceMeasure,
    integral_map hDistanceMeasurable.aemeasurable
      hGMeasurable.aestronglyMeasurable,
    platformAngularReferenceMeasure]
  change (∫ phi : ℝ, G (platformAngularDistance a phi)
      ∂(volume.restrict (Ioc 0 Real.pi)).withDensity
        (fun phi ↦ ENNReal.ofReal (rho phi))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hRhoMeasurable
    (ae_of_all _ fun phi ↦ ENNReal.ofReal_lt_top)]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  calc
    (∫ phi : ℝ in 0..Real.pi,
        (ENNReal.ofReal (rho phi)).toReal •
          G (platformAngularDistance a phi)) =
        ∫ phi : ℝ in 0..Real.pi,
          (1 / Real.pi) *
            (G (platformAngularDistance a phi) *
              platformAngularDensity k a phi) := by
      apply intervalIntegral.integral_congr
      intro phi hphi
      rw [uIcc_of_le Real.pi_pos.le] at hphi
      have hnonneg : 0 ≤ rho phi :=
        mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le)
          (platformAngularDensity_nonneg hk ha ha2.le hthreshold hphi)
      change (ENNReal.ofReal (rho phi)).toReal •
          G (platformAngularDistance a phi) =
        (1 / Real.pi) *
          (G (platformAngularDistance a phi) *
            platformAngularDensity k a phi)
      rw [ENNReal.toReal_ofReal hnonneg]
      simp only [rho, smul_eq_mul]
      ring
    _ = (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          G (platformAngularDistance a phi) *
            platformAngularDensity k a phi) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (1 / Real.pi) *
        (∫ phi : ℝ in 0..Real.pi,
          Real.log (abs (d - platformAngularDistance a phi)) *
            platformAngularDensity k a phi) := by
      rfl
theorem integral_platformConstantReferenceMeasure_log_potential
    {k a d : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (hd : d ∈ Icc a 2) :
    k * Real.log d +
        (∫ e : ℝ, Real.log (abs (d - e))
          ∂(platformConstantReferenceMeasure k a)) =
      Real.log (platformCapacity a) + k * Real.log (platformD0 a) := by
  rw [integral_platformConstantReferenceMeasure_log_kernel_eq_angular
    hk ha ha2 hthreshold]
  exact integral_platformAngularDensity_log_potential_of_mem ha ha2 hd
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
private def poissonRescaledLeft (rho : ℝ) : ℝ :=
  2 * ((1 - rho) / (1 + rho)) ^ 2
private lemma poissonRescaledLeft_pos {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    0 < poissonRescaledLeft rho := by
  have hnum : 0 < 1 - rho := sub_pos.mpr hrho1
  have hden : 0 < 1 + rho := by linarith
  unfold poissonRescaledLeft
  positivity
private lemma poissonRescaledLeft_le_two {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    poissonRescaledLeft rho ≤ 2 := by
  have hden : 0 < 1 + rho := by linarith
  have hquotNonneg : 0 ≤ (1 - rho) / (1 + rho) :=
    div_nonneg (sub_nonneg.mpr hrho1.le) hden.le
  have hquotLe : (1 - rho) / (1 + rho) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  unfold poissonRescaledLeft
  nlinarith [sq_nonneg ((1 - rho) / (1 + rho))]
private lemma platformAngularDistance_poissonRescaledLeft
    {rho θ : ℝ} (hrho : rho ≠ -1) :
    platformAngularDistance (poissonRescaledLeft rho) θ =
      (2 / (1 + rho) ^ 2) *
        (1 - 2 * rho * Real.cos θ + rho ^ 2) := by
  unfold platformAngularDistance platformCenter platformRadius
    poissonRescaledLeft
  field_simp [show 1 + rho ≠ 0 by
    intro h
    apply hrho
    linarith]
  ring
private lemma sqrt_two_mul_poissonRescaledLeft {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    Real.sqrt (2 * poissonRescaledLeft rho) =
      2 * (1 - rho) / (1 + rho) := by
  have hden : 0 < 1 + rho := by linarith
  have hquot : 0 ≤ 2 * (1 - rho) / (1 + rho) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hrho1.le)) hden.le
  rw [show 2 * poissonRescaledLeft rho =
      (2 * (1 - rho) / (1 + rho)) ^ 2 by
        unfold poissonRescaledLeft
        field_simp [hden.ne']]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hquot]
lemma intervalIntegrable_platformPoissonKernel {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    IntervalIntegrable (platformPoissonKernel rho)
      MeasureTheory.volume 0 Real.pi := by
  have hden : ∀ θ : ℝ,
      0 < 1 - 2 * rho * Real.cos θ + rho ^ 2 :=
    fun θ ↦ platformPoissonKernel_den_pos hrho0 hrho1
  apply ContinuousOn.intervalIntegrable
  unfold platformPoissonKernel
  exact continuousOn_const.div
    (continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_const).mul
        Real.continuous_cos.continuousOn) |>.add continuousOn_const)
    (fun θ _hθ ↦ (hden θ).ne')
theorem integral_platformPoissonKernel {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    (∫ θ in 0..Real.pi, platformPoissonKernel rho θ) = Real.pi := by
  let a := poissonRescaledLeft rho
  have ha : 0 < a := poissonRescaledLeft_pos hrho0 hrho1
  have ha2 : a ≤ 2 := poissonRescaledLeft_le_two hrho0 hrho1
  have hrhoNeg : rho ≠ -1 := by linarith
  have hscale : 0 < 2 / (1 + rho) ^ 2 := by positivity
  have hrecip := integral_one_div_platformAngularDistance ha ha2
  have hsqrt := sqrt_two_mul_poissonRescaledLeft hrho0 hrho1
  have hreciprocal :
      (∫ θ in 0..Real.pi,
          1 / (1 - 2 * rho * Real.cos θ + rho ^ 2)) =
        Real.pi / (1 - rho ^ 2) := by
    calc
      (∫ θ in 0..Real.pi,
          1 / (1 - 2 * rho * Real.cos θ + rho ^ 2)) =
          ∫ θ in 0..Real.pi,
            (2 / (1 + rho) ^ 2) /
              platformAngularDistance a θ := by
        apply intervalIntegral.integral_congr
        intro θ _hθ
        dsimp [a]
        rw [platformAngularDistance_poissonRescaledLeft hrhoNeg]
        field_simp [hscale.ne']
      _ = (2 / (1 + rho) ^ 2) *
          (∫ θ in 0..Real.pi, 1 / platformAngularDistance a θ) := by
        rw [show (fun θ : ℝ ↦
            (2 / (1 + rho) ^ 2) / platformAngularDistance a θ) =
            fun θ ↦ (2 / (1 + rho) ^ 2) *
              (1 / platformAngularDistance a θ) by
              funext θ
              ring,
          intervalIntegral.integral_const_mul]
      _ = Real.pi / (1 - rho ^ 2) := by
        rw [hrecip, hsqrt]
        have honePlus : 1 + rho ≠ 0 := by linarith
        have honeMinus : 1 - rho ≠ 0 := by linarith
        have hsquare : 1 - rho ^ 2 ≠ 0 := by nlinarith
        field_simp [honePlus, honeMinus, hsquare]
        ring
  unfold platformPoissonKernel
  rw [show (fun θ : ℝ ↦
      (1 - rho ^ 2) / (1 - 2 * rho * Real.cos θ + rho ^ 2)) =
      fun θ ↦ (1 - rho ^ 2) *
        (1 / (1 - 2 * rho * Real.cos θ + rho ^ 2)) by
        funext θ
        ring,
    intervalIntegral.integral_const_mul, hreciprocal]
  have hne : 1 - rho ^ 2 ≠ 0 := by nlinarith
  field_simp [hne]
lemma integral_poisson_zero_sub {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    (∫ θ in 0..Real.pi,
        (platformPoissonKernel rho 0 - platformPoissonKernel rho θ)) =
      Real.pi * (platformPoissonKernel rho 0 - 1) := by
  have hkernel := intervalIntegrable_platformPoissonKernel hrho0 hrho1
  rw [intervalIntegral.integral_sub intervalIntegrable_const hkernel,
    intervalIntegral.integral_const, integral_platformPoissonKernel hrho0 hrho1]
  simp only [sub_zero, smul_eq_mul]
  ring
def platformAdjointMass
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : ℝ :=
  adjointNormalization a xMinus xPlus sigmaMinus sigmaPlus -
    sigmaMinus - sigmaPlus
theorem platformAdjointMass_pos
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    0 < platformAdjointMass
      a xMinus xPlus sigmaMinus sigmaPlus := by
  have hrm := platformRho_mem_Ioo hxMinus ha2
  have hrp := platformRho_mem_Ioo hxPlus ha2
  have hPm : 1 < platformPoissonKernel (platformRho a xMinus) 0 := by
    rw [platformPoissonKernel_zero (ne_of_lt hrm.2)]
    rw [lt_div_iff₀ (sub_pos.mpr hrm.2)]
    linarith [hrm.1]
  have hPp : 1 < platformPoissonKernel (platformRho a xPlus) 0 := by
    rw [platformPoissonKernel_zero (ne_of_lt hrp.2)]
    rw [lt_div_iff₀ (sub_pos.mpr hrp.2)]
    linarith [hrp.1]
  have hm : 0 < sigmaMinus *
      (platformPoissonKernel (platformRho a xMinus) 0 - 1) :=
    mul_pos hsigmaMinus (sub_pos.mpr hPm)
  have hp : 0 < sigmaPlus *
      (platformPoissonKernel (platformRho a xPlus) 0 - 1) :=
    mul_pos hsigmaPlus (sub_pos.mpr hPp)
  unfold platformAdjointMass
  rw [adjointNormalization_eq_poisson_zero hxMinus hxPlus ha2]
  nlinarith
lemma intervalIntegrable_platformAngularAdjointDensity
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    IntervalIntegrable
      (platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus)
      MeasureTheory.volume 0 Real.pi := by
  have hrm := platformRho_mem_Ioo hxMinus ha2
  have hrp := platformRho_mem_Ioo hxPlus ha2
  have hcm : IntervalIntegrable
      (fun _θ : ℝ ↦ platformPoissonKernel (platformRho a xMinus) 0)
      MeasureTheory.volume 0 Real.pi := intervalIntegrable_const
  have hcp : IntervalIntegrable
      (fun _θ : ℝ ↦ platformPoissonKernel (platformRho a xPlus) 0)
      MeasureTheory.volume 0 Real.pi := intervalIntegrable_const
  have hm := (hcm.sub
    (intervalIntegrable_platformPoissonKernel hrm.1.le hrm.2)).const_mul
      sigmaMinus
  have hp := (hcp.sub
    (intervalIntegrable_platformPoissonKernel hrp.1.le hrp.2)).const_mul
      sigmaPlus
  apply (hm.add hp).congr
  intro θ hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  exact (platformAngularAdjointDensity_eq_poisson
    hxMinus hxPlus ha2 ⟨hθ.1.le, hθ.2⟩).symm
theorem integral_platformAngularAdjointDensity
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    (∫ θ in 0..Real.pi,
        platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus θ) =
      Real.pi * platformAdjointMass
        a xMinus xPlus sigmaMinus sigmaPlus := by
  have hrm := platformRho_mem_Ioo hxMinus ha2
  have hrp := platformRho_mem_Ioo hxPlus ha2
  have hcm : IntervalIntegrable
      (fun _θ : ℝ ↦ platformPoissonKernel (platformRho a xMinus) 0)
      MeasureTheory.volume 0 Real.pi := intervalIntegrable_const
  have hcp : IntervalIntegrable
      (fun _θ : ℝ ↦ platformPoissonKernel (platformRho a xPlus) 0)
      MeasureTheory.volume 0 Real.pi := intervalIntegrable_const
  have hm := (hcm.sub
    (intervalIntegrable_platformPoissonKernel hrm.1.le hrm.2)).const_mul
      sigmaMinus
  have hp := (hcp.sub
    (intervalIntegrable_platformPoissonKernel hrp.1.le hrp.2)).const_mul
      sigmaPlus
  calc
    (∫ θ in 0..Real.pi,
        platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus θ) =
        ∫ θ in 0..Real.pi,
          (sigmaMinus *
              (platformPoissonKernel (platformRho a xMinus) 0 -
                platformPoissonKernel (platformRho a xMinus) θ) +
            sigmaPlus *
              (platformPoissonKernel (platformRho a xPlus) 0 -
                platformPoissonKernel (platformRho a xPlus) θ)) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact platformAngularAdjointDensity_eq_poisson
        hxMinus hxPlus ha2 hθ
    _ = Real.pi * platformAdjointMass
        a xMinus xPlus sigmaMinus sigmaPlus := by
      rw [intervalIntegral.integral_add hm hp,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_poisson_zero_sub hrm.1.le hrm.2,
        integral_poisson_zero_sub hrp.1.le hrp.2]
      unfold platformAdjointMass
      rw [adjointNormalization_eq_poisson_zero hxMinus hxPlus ha2]
      ring
theorem normalized_integral_platformAngularAdjointDensity
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    (1 / Real.pi) *
        (∫ θ in 0..Real.pi,
          platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus θ) =
      platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus := by
  rw [integral_platformAngularAdjointDensity hxMinus hxPlus ha2]
  field_simp [Real.pi_ne_zero]
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def platformNormalizedReferenceDensity (k a θ : ℝ) : ℝ :=
  platformAngularDensity k a θ / platformAPi k a
def platformNormalizedAdjointDensity
    (a xMinus xPlus sigmaMinus sigmaPlus θ : ℝ) : ℝ :=
  platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus θ /
      platformBPi a xMinus xPlus sigmaMinus sigmaPlus
@[simp]
theorem platformNormalizedReferenceDensity_pi
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2) :
    platformNormalizedReferenceDensity k a Real.pi = 1 := by
  unfold platformNormalizedReferenceDensity platformAPi
  exact div_self (platformAPi_pos hk ha ha2).ne'
@[simp]
theorem platformNormalizedAdjointDensity_pi
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus Real.pi = 1 := by
  unfold platformNormalizedAdjointDensity platformBPi
  exact div_self
    (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).ne'
theorem platformNormalizedReferenceDensity_mem_Icc
    {k a θ : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a) (hθ : θ ∈ Icc 0 Real.pi) :
    platformNormalizedReferenceDensity k a θ ∈ Icc 0 1 := by
  have hapi : 0 < platformAPi k a := platformAPi_pos hk ha ha2
  have hnonneg := platformAngularDensity_nonneg
    hk ha ha2 hthreshold hθ
  have hle : platformAngularDensity k a θ ≤ platformAPi k a := by
    exact platformAngularDensity_monoOn hk ha ha2 hθ
      ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  unfold platformNormalizedReferenceDensity
  exact ⟨div_nonneg hnonneg hapi.le, (div_le_one hapi).2 hle⟩
theorem platformNormalizedAdjointDensity_mem_Icc
    {a xMinus xPlus sigmaMinus sigmaPlus θ : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hθ : θ ∈ Icc 0 Real.pi) :
    platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus θ ∈ Icc 0 1 := by
  have hbpi : 0 < platformBPi
      a xMinus xPlus sigmaMinus sigmaPlus :=
    platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  have hnonneg := platformAngularAdjointDensity_nonneg
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hθ
  have hle : platformAngularAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus θ ≤
      platformBPi a xMinus xPlus sigmaMinus sigmaPlus := by
    exact (platformAngularAdjointDensity_strictMonoOn
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).monotoneOn hθ
        ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  unfold platformNormalizedAdjointDensity
  exact ⟨div_nonneg hnonneg hbpi.le, (div_le_one hbpi).2 hle⟩
theorem platformNormalizedReferenceDensity_monoOn
    {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2) :
    MonotoneOn (platformNormalizedReferenceDensity k a)
      (Icc 0 Real.pi) := by
  have hapi : 0 < platformAPi k a := platformAPi_pos hk ha ha2
  intro θ hθ φ hφ hθφ
  unfold platformNormalizedReferenceDensity
  exact div_le_div_of_nonneg_right
    (platformAngularDensity_monoOn hk ha ha2 hθ hφ hθφ) hapi.le
theorem platformNormalizedAdjointDensity_strictMonoOn
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    StrictMonoOn
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc 0 Real.pi) := by
  have hbpi : 0 < platformBPi
      a xMinus xPlus sigmaMinus sigmaPlus :=
    platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  intro θ hθ φ hφ hθφ
  unfold platformNormalizedAdjointDensity
  exact div_lt_div_of_pos_right
    (platformAngularAdjointDensity_strictMonoOn
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hθ hφ hθφ) hbpi
lemma intervalIntegrable_platformNormalizedReferenceDensity
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    IntervalIntegrable (platformNormalizedReferenceDensity k a)
      MeasureTheory.volume 0 Real.pi := by
  unfold platformNormalizedReferenceDensity
  exact (intervalIntegrable_platformAngularDensity k ha ha2).div_const
    (platformAPi k a)
lemma intervalIntegrable_platformNormalizedAdjointDensity
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (ha2 : a < 2) :
    IntervalIntegrable
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus)
      MeasureTheory.volume 0 Real.pi := by
  unfold platformNormalizedAdjointDensity
  exact (intervalIntegrable_platformAngularAdjointDensity
    hxMinus hxPlus ha2).div_const
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus)
theorem integral_platformNormalizedReferenceDensity
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    (∫ θ in 0..Real.pi, platformNormalizedReferenceDensity k a θ) =
      Real.pi / platformAPi k a := by
  unfold platformNormalizedReferenceDensity
  rw [intervalIntegral.integral_div, integral_platformAngularDensity k ha ha2]
theorem integral_platformNormalizedAdjointDensity
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (ha2 : a < 2) :
    (∫ θ in 0..Real.pi,
        platformNormalizedAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus θ) =
      Real.pi * platformAdjointMass
          a xMinus xPlus sigmaMinus sigmaPlus /
        platformBPi a xMinus xPlus sigmaMinus sigmaPlus := by
  unfold platformNormalizedAdjointDensity
  rw [intervalIntegral.integral_div,
    integral_platformAngularAdjointDensity hxMinus hxPlus ha2]
end
end Erdos1038
end
section
open Set Filter
open scoped Topology
namespace Erdos1038
noncomputable section
def sincNumerator (x : ℝ) : ℝ := Real.sin x - x * Real.cos x
@[simp]
lemma sincNumerator_zero : sincNumerator 0 = 0 := by
  simp [sincNumerator]
lemma hasDerivAt_sincNumerator (x : ℝ) :
    HasDerivAt sincNumerator (x * Real.sin x) x := by
  have h := Real.hasDerivAt_sin x |>.sub
    ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
  convert! h using 1
  simp [id_eq]
theorem sincNumerator_strictMonoOn :
    StrictMonoOn sincNumerator (Icc (0 : ℝ) Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
  · exact (Real.continuous_sin.sub
      (continuous_id.mul Real.continuous_cos)).continuousOn
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    rw [(hasDerivAt_sincNumerator x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
theorem sincNumerator_pos {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi) :
    0 < sincNumerator x := by
  rw [← sincNumerator_zero]
  exact sincNumerator_strictMonoOn
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hxpi⟩ hx0
lemma hasDerivAt_sinc_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sinc (-sincNumerator x / x ^ 2) x := by
  have hquot := (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.ne'
  have heq : Real.sinc =ᶠ[𝓝 x] (fun y ↦ Real.sin y / y) := by
    filter_upwards [compl_singleton_mem_nhds_iff.mpr hx.ne'] with y hy
    exact Real.sinc_of_ne_zero hy
  have hquot' := hquot.congr_of_eventuallyEq heq
  convert! hquot' using 1
  simp [sincNumerator]
  ring
theorem sinc_strictAntiOn_Icc_zero_pi :
    StrictAntiOn Real.sinc (Icc (0 : ℝ) Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
  · exact Real.continuous_sinc.continuousOn
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    rw [(hasDerivAt_sinc_of_pos hx.1).deriv]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (sincNumerator_pos hx.1 hx.2.le)) (sq_pos_of_pos hx.1)
theorem sinc_strictAntiOn_Ioc_zero_pi :
    StrictAntiOn Real.sinc (Ioc (0 : ℝ) Real.pi) :=
  sinc_strictAntiOn_Icc_zero_pi.mono Ioc_subset_Icc_self
theorem sinc_antitoneOn_Icc_zero_pi :
    AntitoneOn Real.sinc (Icc (0 : ℝ) Real.pi) :=
  sinc_strictAntiOn_Icc_zero_pi.antitoneOn
lemma sinc_pos_of_mem_Ioo_zero_pi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi) :
    0 < Real.sinc x := by
  rw [Real.sinc_of_ne_zero hx.1.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) hx.1
end
end Erdos1038
end
