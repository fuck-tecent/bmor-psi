import Conjectures.Erdos.P1038.Part002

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
open Set MeasureTheory
open scoped BigOperators
namespace Erdos1038
noncomputable section
def circleRectangleBase
    (H aPi bPi Qmax Rmax : ℝ) : ℝ :=
  Real.log (2 * H / (aPi * bPi)) +
    circleCorrection Qmax + circleCorrection Rmax
def circleEffectivePenalty (aPi Ceff : ℝ) : ℝ :=
  -Real.pi * Ceff / aPi
def affineCircleScalar
    (H aPi bPi Ceff Rmax Qmax Q : ℝ) : ℝ :=
  circleRectangleBase H aPi bPi Qmax Rmax +
    circleEffectivePenalty aPi Ceff / Q +
      (Real.sinc Q - Real.sinc Rmax) ^ 2
def affineCircleScalarDerivative
    (aPi Ceff Rmax Q : ℝ) : ℝ :=
  -circleEffectivePenalty aPi Ceff / Q ^ 2 +
    2 * (Real.sinc Q - Real.sinc Rmax) *
      (-sincNumerator Q / Q ^ 2)
theorem sinc_first_mode_sq_le_circleSincSquareGap
    {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    (Real.sinc Q - Real.sinc R) ^ 2 ≤
      circleSincSquareGap Q R := by
  have hsum := summable_circleSincSquareGapTerm hQ hR
  have hterm : circleSincSquareGapTerm Q R 0 ≤
      circleSincSquareGap Q R := by
    unfold circleSincSquareGap
    exact hsum.le_tsum 0 fun n hn ↦ by
      unfold circleSincSquareGapTerm
      positivity
  simpa [circleSincSquareGapTerm] using! hterm
theorem hasDerivAt_affineCircleScalar
    {H aPi bPi Ceff Rmax Qmax Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt
      (affineCircleScalar H aPi bPi Ceff Rmax Qmax)
      (affineCircleScalarDerivative aPi Ceff Rmax Q) Q := by
  have hpenalty : HasDerivAt
      (fun x : ℝ ↦ circleEffectivePenalty aPi Ceff / x)
      (-circleEffectivePenalty aPi Ceff / Q ^ 2) Q := by
    convert! ((hasDerivAt_const Q (circleEffectivePenalty aPi Ceff)).div
      (hasDerivAt_id Q) hQ.ne') using 1
    simp [id_eq]
  have hsquare : HasDerivAt
      (fun x : ℝ ↦ (Real.sinc x - Real.sinc Rmax) ^ 2)
      (2 * (Real.sinc Q - Real.sinc Rmax) *
        (-sincNumerator Q / Q ^ 2)) Q := by
    convert! ((hasDerivAt_sinc_of_pos hQ).sub_const
      (Real.sinc Rmax)).pow 2 using 1
    ring
  have h := ((hasDerivAt_const Q
    (circleRectangleBase H aPi bPi Qmax Rmax)).add hpenalty).add hsquare
  convert! h using 1
  unfold affineCircleScalarDerivative
  field_simp [hQ.ne']
  ring
theorem retainedSquare_lower_bound_circleBlockMargin
    {H aPi bPi Ceff Q R Qmax Rmax : ℝ}
    (haPi : 0 < aPi)
    (hQ : 0 < Q) (hQmax : Q ≤ Qmax) (hQmaxPi : Qmax ≤ Real.pi)
    (hR : 0 < R) (hRmax : R ≤ Rmax) (hRmaxPi : Rmax ≤ Real.pi) :
    circleRectangleBase H aPi bPi Qmax Rmax +
        circleEffectivePenalty aPi Ceff / Q +
          (Real.sinc Q - Real.sinc R) ^ 2 ≤
      circleBlockMargin H aPi bPi Ceff Q R := by
  have hQmax0 : 0 < Qmax := hQ.trans_le hQmax
  have hRmax0 : 0 < Rmax := hR.trans_le hRmax
  have hcorrectionQ : circleCorrection Qmax ≤ circleCorrection Q :=
    circleCorrection_antitoneOn
      ⟨hQ, hQmax.trans hQmaxPi⟩ ⟨hQmax0, hQmaxPi⟩ hQmax
  have hcorrectionR : circleCorrection Rmax ≤ circleCorrection R :=
    circleCorrection_antitoneOn
      ⟨hR, hRmax.trans hRmaxPi⟩ ⟨hRmax0, hRmaxPi⟩ hRmax
  have hsquare := sinc_first_mode_sq_le_circleSincSquareGap hQ hR
  calc
    circleRectangleBase H aPi bPi Qmax Rmax +
          circleEffectivePenalty aPi Ceff / Q +
            (Real.sinc Q - Real.sinc R) ^ 2 ≤
        Real.log (2 * H / (aPi * bPi)) +
          circleCorrection Q + circleCorrection R +
            circleSincSquareGap Q R +
              circleEffectivePenalty aPi Ceff / Q := by
      unfold circleRectangleBase
      linarith
    _ = circleBlockMargin H aPi bPi Ceff Q R := by
      unfold circleBlockMargin circleEffectivePenalty
      field_simp [haPi.ne', hQ.ne']
      ring
structure ConstantEdgeCircleCertificate
    (H aPi bPi Ceff Qmax Rmax : ℝ) : Prop where
  aPi_pos : 0 < aPi
  Qmax_pos : 0 < Qmax
  Qmax_le_pi : Qmax ≤ Real.pi
  Rmax_pos : 0 < Rmax
  Rmax_le_pi : Rmax ≤ Real.pi
  Ceff_nonpos : Ceff ≤ 0
  endpoint_pos :
    0 < circleRectangleBase H aPi bPi Qmax Rmax +
      circleEffectivePenalty aPi Ceff / Qmax
theorem circleBlockMargin_pos_of_constantEdgeCertificate
    {H aPi bPi Ceff Qmax Rmax Q R : ℝ}
    (hcert : ConstantEdgeCircleCertificate
      H aPi bPi Ceff Qmax Rmax)
    (hQ : 0 < Q) (hQmax : Q ≤ Qmax)
    (hR : 0 < R) (hRmax : R ≤ Rmax) :
    0 < circleBlockMargin H aPi bPi Ceff Q R := by
  have hpenalty : 0 ≤ circleEffectivePenalty aPi Ceff := by
    unfold circleEffectivePenalty
    exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr Real.pi_pos.le) hcert.Ceff_nonpos)
      hcert.aPi_pos.le
  have hpenaltyMono :
      circleEffectivePenalty aPi Ceff / Qmax ≤
        circleEffectivePenalty aPi Ceff / Q := by
    rw [div_le_div_iff₀ hcert.Qmax_pos hQ]
    nlinarith [mul_nonneg hpenalty (sub_nonneg.mpr hQmax)]
  have hlower := retainedSquare_lower_bound_circleBlockMargin
    (H := H) (bPi := bPi) (Ceff := Ceff)
    hcert.aPi_pos hQ hQmax hcert.Qmax_le_pi
      hR hRmax hcert.Rmax_le_pi
  have hsquare : 0 ≤ (Real.sinc Q - Real.sinc R) ^ 2 := sq_nonneg _
  linarith [hcert.endpoint_pos]
structure TerminalCircleCertificate
    (H aPi bPi Ceff Qmax Rmax : ℝ) : Prop where
  aPi_pos : 0 < aPi
  Qmax_pos : 0 < Qmax
  Qmax_le_pi : Qmax ≤ Real.pi
  Rmax_pos : 0 < Rmax
  Rmax_le_pi : Rmax ≤ Real.pi
  Ceff_nonpos : Ceff ≤ 0
  base_pos : 0 < circleRectangleBase H aPi bPi Qmax Rmax
theorem circleBlockMargin_pos_of_terminalCertificate
    {H aPi bPi Ceff Qmax Rmax Q R : ℝ}
    (hcert : TerminalCircleCertificate H aPi bPi Ceff Qmax Rmax)
    (hQ : 0 < Q) (hQmax : Q ≤ Qmax)
    (hR : 0 < R) (hRmax : R ≤ Rmax) :
    0 < circleBlockMargin H aPi bPi Ceff Q R := by
  have hpenalty : 0 ≤ circleEffectivePenalty aPi Ceff := by
    unfold circleEffectivePenalty
    exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr Real.pi_pos.le) hcert.Ceff_nonpos)
      hcert.aPi_pos.le
  have hpenaltyQ : 0 ≤ circleEffectivePenalty aPi Ceff / Q :=
    div_nonneg hpenalty hQ.le
  have hlower := retainedSquare_lower_bound_circleBlockMargin
    (H := H) (bPi := bPi) (Ceff := Ceff)
    hcert.aPi_pos hQ hQmax hcert.Qmax_le_pi
      hR hRmax hcert.Rmax_le_pi
  have hsquare : 0 ≤ (Real.sinc Q - Real.sinc R) ^ 2 := sq_nonneg _
  linarith [hcert.base_pos]
theorem terminalCircleCertificate_of_prefactor_pos
    {H aPi bPi Ceff Qmax Rmax : ℝ}
    (haPi : 0 < aPi)
    (hQmax : 0 < Qmax) (hQmaxPi : Qmax ≤ Real.pi)
    (hRmax : 0 < Rmax) (hRmaxPi : Rmax ≤ Real.pi)
    (hCeff : Ceff ≤ 0)
    (hprefactor : 0 < Real.log (2 * H / (aPi * bPi))) :
    TerminalCircleCertificate H aPi bPi Ceff Qmax Rmax := by
  refine ⟨haPi, hQmax, hQmaxPi, hRmax, hRmaxPi, hCeff, ?_⟩
  unfold circleRectangleBase
  have hQcorrection := circleCorrection_nonneg hQmax hQmaxPi
  have hRcorrection := circleCorrection_nonneg hRmax hRmaxPi
  linarith
structure AffineCircleCertificate
    (H aPi bPi Ceff Qmax Rmax : ℝ) : Prop where
  aPi_pos : 0 < aPi
  Rmax_pos : 0 < Rmax
  Rmax_lt_Qmax : Rmax < Qmax
  Qmax_le_pi : Qmax ≤ Real.pi
  Ceff_neg : Ceff < 0
  left_pos :
    0 < circleRectangleBase H aPi bPi Qmax Rmax +
      circleEffectivePenalty aPi Ceff / Rmax
  corner_pos : 0 < affineCircleScalar H aPi bPi Ceff Rmax Qmax Qmax
  derivative_neg : ∀ Q ∈ Ioo Rmax Qmax,
    affineCircleScalarDerivative aPi Ceff Rmax Q < 0
theorem affineCircleScalar_antitoneOn_of_certificate
    {H aPi bPi Ceff Qmax Rmax : ℝ}
    (hcert : AffineCircleCertificate H aPi bPi Ceff Qmax Rmax) :
    AntitoneOn (affineCircleScalar H aPi bPi Ceff Rmax Qmax)
      (Icc Rmax Qmax) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc Rmax Qmax)
  · intro Q hQ
    exact (hasDerivAt_affineCircleScalar
      (hcert.Rmax_pos.trans_le hQ.1)).continuousAt.continuousWithinAt
  · intro Q hQ
    rw [interior_Icc] at hQ
    exact (hasDerivAt_affineCircleScalar
      (hcert.Rmax_pos.trans hQ.1)).hasDerivWithinAt
  · intro Q hQ
    rw [interior_Icc] at hQ
    exact (hcert.derivative_neg Q hQ).le
theorem affineCircleScalar_pos_of_certificate
    {H aPi bPi Ceff Qmax Rmax Q : ℝ}
    (hcert : AffineCircleCertificate H aPi bPi Ceff Qmax Rmax)
    (hQ : Q ∈ Icc Rmax Qmax) :
    0 < affineCircleScalar H aPi bPi Ceff Rmax Qmax Q := by
  have hmono := affineCircleScalar_antitoneOn_of_certificate hcert
    hQ ⟨hcert.Rmax_lt_Qmax.le, le_rfl⟩ hQ.2
  exact hcert.corner_pos.trans_le hmono
theorem circleBlockMargin_pos_of_affineCertificate
    {H aPi bPi Ceff Qmax Rmax Q R : ℝ}
    (hcert : AffineCircleCertificate H aPi bPi Ceff Qmax Rmax)
    (hQ : 0 < Q) (hQmax : Q ≤ Qmax)
    (hR : 0 < R) (hRmax : R ≤ Rmax) :
    0 < circleBlockMargin H aPi bPi Ceff Q R := by
  have hRmaxPi : Rmax ≤ Real.pi :=
    hcert.Rmax_lt_Qmax.le.trans hcert.Qmax_le_pi
  have hpenalty : 0 < circleEffectivePenalty aPi Ceff := by
    unfold circleEffectivePenalty
    exact div_pos
      (mul_pos_of_neg_of_neg (neg_neg_of_pos Real.pi_pos) hcert.Ceff_neg)
      hcert.aPi_pos
  have hlower := retainedSquare_lower_bound_circleBlockMargin
    (H := H) (bPi := bPi) (Ceff := Ceff)
    hcert.aPi_pos hQ hQmax hcert.Qmax_le_pi
      hR hRmax hRmaxPi
  by_cases hQR : Q ≤ Rmax
  · have hpenaltyMono :
        circleEffectivePenalty aPi Ceff / Rmax ≤
          circleEffectivePenalty aPi Ceff / Q := by
      rw [div_le_div_iff₀ hcert.Rmax_pos hQ]
      nlinarith [mul_nonneg hpenalty.le (sub_nonneg.mpr hQR)]
    have hsquare : 0 ≤ (Real.sinc Q - Real.sinc R) ^ 2 := sq_nonneg _
    linarith [hcert.left_pos]
  · have hRmaxQ : Rmax < Q := lt_of_not_ge hQR
    have hscalar := affineCircleScalar_pos_of_certificate hcert
      ⟨hRmaxQ.le, hQmax⟩
    have hsincQRmax : Real.sinc Q ≤ Real.sinc Rmax :=
      sinc_antitoneOn_Icc_zero_pi
        ⟨hcert.Rmax_pos.le, hRmaxPi⟩
        ⟨hQ.le, hQmax.trans hcert.Qmax_le_pi⟩ hRmaxQ.le
    have hsincRmaxR : Real.sinc Rmax ≤ Real.sinc R :=
      sinc_antitoneOn_Icc_zero_pi
        ⟨hR.le, hRmax.trans hRmaxPi⟩
        ⟨hcert.Rmax_pos.le, hRmaxPi⟩ hRmax
    have hnonnegSmall : 0 ≤ Real.sinc Rmax - Real.sinc Q :=
      sub_nonneg.mpr hsincQRmax
    have hnonnegLarge : 0 ≤ Real.sinc R - Real.sinc Q :=
      sub_nonneg.mpr (hsincQRmax.trans hsincRmaxR)
    have hdiff : Real.sinc Rmax - Real.sinc Q ≤
        Real.sinc R - Real.sinc Q := sub_le_sub_right hsincRmaxR _
    have hsquare :
        (Real.sinc Q - Real.sinc Rmax) ^ 2 ≤
          (Real.sinc Q - Real.sinc R) ^ 2 := by
      have hsq := (sq_le_sq₀ hnonnegSmall hnonnegLarge).2 hdiff
      nlinarith
    unfold affineCircleScalar at hscalar
    linarith
def platformReferenceCircleRadiusCap (k a : ℝ) : ℝ :=
  Real.pi / platformAPi k a
def platformAdjointCircleRadiusCap
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : ℝ :=
  Real.pi * platformAdjointMass
      a xMinus xPlus sigmaMinus sigmaPlus /
    platformBPi a xMinus xPlus sigmaMinus sigmaPlus
theorem platformReferenceCircleRadius_le_cap
    {k a left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    platformReferenceCircleRadius k a left right ≤
      platformReferenceCircleRadiusCap k a := by
  have hnonneg : 0 ≤ᵐ[
      volume.restrict (Ioc (0 : ℝ) Real.pi)]
      platformNormalizedReferenceDensity k a := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with theta htheta
    exact (platformNormalizedReferenceDensity_mem_Icc
      hk ha ha2.le hthreshold ⟨htheta.1.le, htheta.2⟩).1
  unfold platformReferenceCircleRadius platformReferenceCircleRadiusCap
  calc
    (∫ theta : ℝ in left..right,
        platformNormalizedReferenceDensity k a theta) ≤
        ∫ theta : ℝ in 0..Real.pi,
          platformNormalizedReferenceDensity k a theta :=
      intervalIntegral.integral_mono_interval
        hleft hle hright hnonneg
          (intervalIntegrable_platformNormalizedReferenceDensity
            k ha ha2.le)
    _ = Real.pi / platformAPi k a :=
      integral_platformNormalizedReferenceDensity k ha ha2.le
theorem platformAdjointCircleRadius_le_cap
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right ≤
      platformAdjointCircleRadiusCap
        a xMinus xPlus sigmaMinus sigmaPlus := by
  have hnonneg : 0 ≤ᵐ[
      volume.restrict (Ioc (0 : ℝ) Real.pi)]
      platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with theta htheta
    exact (platformNormalizedAdjointDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
        ⟨htheta.1.le, htheta.2⟩).1
  unfold platformAdjointCircleRadius platformAdjointCircleRadiusCap
  calc
    (∫ theta : ℝ in left..right,
        platformNormalizedAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta) ≤
        ∫ theta : ℝ in 0..Real.pi,
          platformNormalizedAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta :=
      intervalIntegral.integral_mono_interval
        hleft hle hright hnonneg
          (intervalIntegrable_platformNormalizedAdjointDensity
            hxMinus hxPlus ha2)
    _ = Real.pi * platformAdjointMass
          a xMinus xPlus sigmaMinus sigmaPlus /
        platformBPi a xMinus xPlus sigmaMinus sigmaPlus :=
      integral_platformNormalizedAdjointDensity hxMinus hxPlus ha2
def affineHighKPlatformEdge (k : ℝ) : ℝ :=
  1153 / 500 - k / 4
def constantHighKPlatformEdge : ℝ :=
  9 / 5
theorem affineHighKPlatformEdge_structural
    {k : ℝ} (hk : k ∈ Icc (36 / 25 : ℝ) (21 / 10)) :
    1 ≤ k ∧
      0 < affineHighKPlatformEdge k ∧
      affineHighKPlatformEdge k < 2 ∧
      platformThreshold k ≤ affineHighKPlatformEdge k := by
  have hk0 : 0 ≤ k := by linarith [hk.1]
  have hproduct : 0 ≤ k * (21 / 10 - k) :=
    mul_nonneg hk0 (sub_nonneg.mpr hk.2)
  have hedgeLower : (1781 / 1000 : ℝ) ≤ affineHighKPlatformEdge k := by
    unfold affineHighKPlatformEdge
    linarith [hk.2]
  have hthreshold : platformThreshold k ≤ affineHighKPlatformEdge k := by
    rw [platformThreshold_iff_square hk0]
    have hpositive :
        2 * k ^ 2 ≤ (1781 / 1000 : ℝ) * (k + 1) ^ 2 := by
      nlinarith
    have hsquare : 0 ≤ (k + 1) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨by linarith [hk.1], ?_, ?_, hthreshold⟩
  · linarith [hedgeLower]
  · unfold affineHighKPlatformEdge
    linarith [hk.1]
theorem constantHighKPlatformEdge_structural
    {k : ℝ} (hk : k ∈ Icc (21 / 10 : ℝ) (21 / 5)) :
    1 ≤ k ∧
      0 < constantHighKPlatformEdge ∧
      constantHighKPlatformEdge < 2 ∧
      platformThreshold k ≤ constantHighKPlatformEdge := by
  have hk0 : 0 ≤ k := by linarith [hk.1]
  have hproduct : 0 ≤ k * (21 / 5 - k) :=
    mul_nonneg hk0 (sub_nonneg.mpr hk.2)
  have hthreshold : platformThreshold k ≤ constantHighKPlatformEdge := by
    rw [platformThreshold_iff_square hk0]
    unfold constantHighKPlatformEdge
    nlinarith
  refine ⟨by linarith [hk.1], by norm_num [constantHighKPlatformEdge],
    by norm_num [constantHighKPlatformEdge], hthreshold⟩
def PlatformConstantEdgeCalibration
    (k a xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ) : Prop :=
  ConstantEdgeCircleCertificate
    (platformCapacity a) (platformAPi k a)
    (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
    (platformReferenceCircleRadiusCap k a)
    (platformAdjointCircleRadiusCap
      a xMinus xPlus sigmaMinus sigmaPlus)
def PlatformAffineCalibration
    (k a xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ) : Prop :=
  AffineCircleCertificate
    (platformCapacity a) (platformAPi k a)
    (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
    (platformReferenceCircleRadiusCap k a)
    (platformAdjointCircleRadiusCap
      a xMinus xPlus sigmaMinus sigmaPlus)
def PlatformTerminalCalibration
    (k a xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ) : Prop :=
  TerminalCircleCertificate
    (platformCapacity a) (platformAPi k a)
    (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
    (platformReferenceCircleRadiusCap k a)
    (platformAdjointCircleRadiusCap
      a xMinus xPlus sigmaMinus sigmaPlus)
theorem platformCircleBlockMargin_pos_of_constantEdgeCalibration
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi)
    (hcert : PlatformConstantEdgeCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff) :
    0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a left right)
      (platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  apply circleBlockMargin_pos_of_constantEdgeCertificate hcert
  · exact platformReferenceCircleRadius_pos
      hk ha ha2 hthreshold hleft hlt hright
  · exact platformReferenceCircleRadius_le_cap
      hk0 ha ha2 hthreshold hleft hlt.le hright
  · exact platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  · exact platformAdjointCircleRadius_le_cap
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt.le hright
theorem platformCircleBlockMargin_pos_of_affineCalibration
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi)
    (hcert : PlatformAffineCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff) :
    0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a left right)
      (platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  apply circleBlockMargin_pos_of_affineCertificate hcert
  · exact platformReferenceCircleRadius_pos
      hk ha ha2 hthreshold hleft hlt hright
  · exact platformReferenceCircleRadius_le_cap
      hk0 ha ha2 hthreshold hleft hlt.le hright
  · exact platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  · exact platformAdjointCircleRadius_le_cap
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt.le hright
theorem platformCircleBlockMargin_pos_of_terminalCalibration
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi)
    (hcert : PlatformTerminalCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff) :
    0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a left right)
      (platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  apply circleBlockMargin_pos_of_terminalCertificate hcert
  · exact platformReferenceCircleRadius_pos
      hk ha ha2 hthreshold hleft hlt hright
  · exact platformReferenceCircleRadius_le_cap
      hk0 ha ha2 hthreshold hleft hlt.le hright
  · exact platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  · exact platformAdjointCircleRadius_le_cap
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt.le hright
theorem normalizedCircleLogEnergy_twoArc_eq_self_add_gap
    {H Q R : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (hR : 0 < R) (hRpi : R ≤ Real.pi) :
    normalizedCircleLogEnergy H Q R (circleLogTwoArcEnergy Q R 0) =
      Real.log H + circleSelfEnergy Q + circleSelfEnergy R +
        circleSincSquareGap Q R := by
  rw [normalizedCircleLogEnergy,
    circleLogTwoArcEnergy_zero_toReal_eq_arcEnergy hQ hQpi hR hRpi,
    ← circleArcEnergy_self_eq_circleSelfEnergy hQ hQpi,
    ← circleArcEnergy_self_eq_circleSelfEnergy hR hRpi]
  have hsquare := circleArcEnergy_square_completion hQ hR
  field_simp [hQ.ne', hR.ne']
  linarith
theorem circleSelfEnergy_add_gap_le_platformDeficitBlockEnergy_div
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    Real.log (platformCapacity a) +
          circleSelfEnergy (platformReferenceCircleRadius k a left right) +
          circleSelfEnergy (platformAdjointCircleRadius
            a xMinus xPlus sigmaMinus sigmaPlus left right) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a left right)
            (platformAdjointCircleRadius
              a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      platformDeficitBlockEnergy
          k a xMinus xPlus sigmaMinus sigmaPlus left right /
        (platformReferenceIntervalMass k a left right *
          platformAdjointIntervalMass
            a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  have hQ : 0 < platformReferenceCircleRadius k a left right :=
    platformReferenceCircleRadius_pos hk ha ha2 hthreshold
      hleft hlt hright
  have hR : 0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right :=
    platformAdjointCircleRadius_pos hxMinus hxPlus
      hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  have hQpi : platformReferenceCircleRadius k a left right ≤ Real.pi :=
    (platformReferenceCircleRadius_mem_Icc
      (le_trans (by norm_num) hk) ha ha2 hthreshold
        hleft hlt.le hright).2
  have hRpi : platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right ≤ Real.pi :=
    (platformAdjointCircleRadius_mem_Icc hxMinus hxPlus
      hsigmaMinus hsigmaPlus ha2 hleft hlt.le hright).2
  rw [← normalizedCircleLogEnergy_twoArc_eq_self_add_gap
    hQ hQpi hR hRpi]
  exact centered_normalizedCircleLogEnergy_le_deficitBlockEnergy_div
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hleft hlt hright
theorem platformCircleBlock_strict_energy_bound_of_margin_pos
    {k a xMinus xPlus sigmaMinus sigmaPlus left right Ceff E : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hQ : 0 < platformReferenceCircleRadius k a left right)
    (hR : 0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right)
    (henergy :
      Real.log (platformCapacity a) +
          circleSelfEnergy (platformReferenceCircleRadius k a left right) +
          circleSelfEnergy (platformAdjointCircleRadius
            a xMinus xPlus sigmaMinus sigmaPlus left right) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a left right)
            (platformAdjointCircleRadius
              a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
        E /
          (platformReferenceIntervalMass k a left right *
            platformAdjointIntervalMass
              a xMinus xPlus sigmaMinus sigmaPlus left right))
    (hmargin : 0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a left right)
      (platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right)) :
    platformReferenceIntervalMass k a left right *
          platformAdjointIntervalMass
            a xMinus xPlus sigmaMinus sigmaPlus left right *
          Real.log
            (platformReferenceIntervalMass k a left right *
                platformAdjointIntervalMass
                  a xMinus xPlus sigmaMinus sigmaPlus left right /
              2) +
        Ceff * platformAdjointIntervalMass
          a xMinus xPlus sigmaMinus sigmaPlus left right < E := by
  apply circleBlock_strict_energy_bound_of_margin_pos
    (platformCapacity_pos ha2)
    (platformAPi_pos hk ha ha2.le)
    (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2)
    hQ hR
  · exact platformReferenceIntervalMass_eq_endpoint_mul_radius hk ha ha2.le
  · exact platformAdjointIntervalMass_eq_endpoint_mul_radius
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  · exact henergy
  · exact hmargin
theorem platformCircleBlock_strict_deficitEnergy_bound_of_margin_pos
    {k a xMinus xPlus sigmaMinus sigmaPlus left right Ceff : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi)
    (hmargin : 0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a left right)
      (platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right)) :
    platformReferenceIntervalMass k a left right *
          platformAdjointIntervalMass
            a xMinus xPlus sigmaMinus sigmaPlus left right *
          Real.log
            (platformReferenceIntervalMass k a left right *
                platformAdjointIntervalMass
                  a xMinus xPlus sigmaMinus sigmaPlus left right /
              2) +
        Ceff * platformAdjointIntervalMass
          a xMinus xPlus sigmaMinus sigmaPlus left right <
      platformDeficitBlockEnergy
        k a xMinus xPlus sigmaMinus sigmaPlus left right := by
  have hQ := platformReferenceCircleRadius_pos
    hk ha ha2 hthreshold hleft hlt hright
  have hR := platformAdjointCircleRadius_pos
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  exact platformCircleBlock_strict_energy_bound_of_margin_pos
    (le_trans (by norm_num) hk) ha ha2 hxMinus hxPlus
      hsigmaMinus hsigmaPlus hQ hR
      (circleSelfEnergy_add_gap_le_platformDeficitBlockEnergy_div
        hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
          hleft hlt hright)
      hmargin
theorem blockRadiusExpression_strict_of_energy_bound
    {q r C Ceff E R : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hR : 0 < R)
    (henergy : q * r * Real.log (q * r / 2) + Ceff * r < E) :
    (Ceff - C) * r < blockRadiusExpression q r C E R := by
  have hmin := block_radius_minimum (C := C) (E := E) hq hr hR
  linarith
theorem finite_block_reduction_strict
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (q r E R : iota → ℝ) {C Ceff M0 L R0 : ℝ}
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hR : ∀ i, 0 < R i)
    (hrsum : ∑ i, r i = R0)
    (henergy : ∀ i,
      q i * r i * Real.log (q i * r i / 2) + Ceff * r i < E i)
    (hcalibration : M0 + (Ceff - C) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression (q i) (r i) C (E i) (R i) := by
  have hsum :
      ∑ i, (Ceff - C) * r i <
        ∑ i, blockRadiusExpression (q i) (r i) C (E i) (R i) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _hi
    exact blockRadiusExpression_strict_of_energy_bound
      (hq i) (hr i) (hR i) (henergy i)
  rw [← Finset.mul_sum, hrsum] at hsum
  linarith
theorem finite_platformCircleBlock_strict_reduction
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right energy targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (henergy : ∀ i,
      Real.log (platformCapacity a) +
          circleSelfEnergy
            (platformReferenceCircleRadius k a (left i) (right i)) +
          circleSelfEnergy
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a (left i) (right i))
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) ≤
        energy i /
          (platformReferenceIntervalMass k a (left i) (right i) *
            platformAdjointIntervalMass a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)))
    (hmargin : ∀ i, 0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a (left i) (right i))
      (platformAdjointCircleRadius a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i)))
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a) (energy i) (targetRadius i) := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  let q : iota → ℝ := fun i ↦
    platformReferenceIntervalMass k a (left i) (right i)
  let r : iota → ℝ := fun i ↦
    platformAdjointIntervalMass a xMinus xPlus
      sigmaMinus sigmaPlus (left i) (right i)
  have hQ : ∀ i, 0 <
      platformReferenceCircleRadius k a (left i) (right i) := by
    intro i
    exact platformReferenceCircleRadius_pos hk ha ha2 hthreshold
      (hleft i) (hlr i) (hright i)
  have hR : ∀ i, 0 <
      platformAdjointCircleRadius a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i) := by
    intro i
    exact platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      (hleft i) (hlr i) (hright i)
  have hq : ∀ i, 0 < q i := by
    intro i
    dsimp only [q]
    rw [platformReferenceIntervalMass_eq_endpoint_mul_radius hk0 ha ha2.le]
    exact div_pos
      (mul_pos (platformAPi_pos hk0 ha ha2.le) (hQ i)) Real.pi_pos
  have hr : ∀ i, 0 < r i := by
    intro i
    dsimp only [r]
    rw [platformAdjointIntervalMass_eq_endpoint_mul_radius
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2]
    exact div_pos
      (mul_pos
        (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2)
        (hR i)) Real.pi_pos
  have hblock : ∀ i,
      q i * r i * Real.log (q i * r i / 2) + Ceff * r i < energy i := by
    intro i
    dsimp only [q, r]
    exact platformCircleBlock_strict_energy_bound_of_margin_pos
      hk0 ha ha2 hxMinus hxPlus hsigmaMinus hsigmaPlus
      (hQ i) (hR i) (henergy i) (hmargin i)
  apply finite_block_reduction_strict q r energy targetRadius
    hq hr hTargetRadius
  · simpa only [r] using! hAdjointMassSum
  · exact hblock
  · exact hcalibration
theorem finite_platformCircleBlock_strict_reduction_of_constantEdgeCalibration
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right energy targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (henergy : ∀ i,
      Real.log (platformCapacity a) +
          circleSelfEnergy
            (platformReferenceCircleRadius k a (left i) (right i)) +
          circleSelfEnergy
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a (left i) (right i))
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) ≤
        energy i /
          (platformReferenceIntervalMass k a (left i) (right i) *
            platformAdjointIntervalMass a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)))
    (hcert : PlatformConstantEdgeCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a) (energy i) (targetRadius i) := by
  apply finite_platformCircleBlock_strict_reduction
    left right energy targetRadius hk ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus hleft hlr hright
      hTargetRadius hAdjointMassSum henergy
  · intro i
    exact platformCircleBlockMargin_pos_of_constantEdgeCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (hleft i) (hlr i) (hright i) hcert
  · exact hcalibration
theorem finite_platformCircleBlock_strict_reduction_of_affineCalibration
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right energy targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (henergy : ∀ i,
      Real.log (platformCapacity a) +
          circleSelfEnergy
            (platformReferenceCircleRadius k a (left i) (right i)) +
          circleSelfEnergy
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a (left i) (right i))
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) ≤
        energy i /
          (platformReferenceIntervalMass k a (left i) (right i) *
            platformAdjointIntervalMass a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)))
    (hcert : PlatformAffineCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a) (energy i) (targetRadius i) := by
  apply finite_platformCircleBlock_strict_reduction
    left right energy targetRadius hk ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus hleft hlr hright
      hTargetRadius hAdjointMassSum henergy
  · intro i
    exact platformCircleBlockMargin_pos_of_affineCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (hleft i) (hlr i) (hright i) hcert
  · exact hcalibration
theorem exists_uniformGrid_cell
    {start step : ℝ} {N : ℕ} (hstep : 0 < step) (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Icc start (start + N * step)) :
    ∃ i : Fin N,
      x ∈ Icc (start + i * step) (start + (i + 1) * step) := by
  let y : ℝ := (x - start) / step
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) hstep.le
  have hyN : y ≤ N := by
    rw [div_le_iff₀ hstep]
    linarith [hx.2]
  by_cases hyEq : y = N
  · let i : Fin N :=
      ⟨N - 1, Nat.sub_lt hN (by norm_num)⟩
    have hxy : x - start = N * step := by
      rw [← hyEq]
      dsimp only [y]
      field_simp [hstep.ne']
    refine ⟨i, ?_, ?_⟩
    · have hiN : (((N - 1 : ℕ) : ℝ)) ≤ N := by
        exact_mod_cast Nat.sub_le N 1
      change start + ((N - 1 : ℕ) : ℝ) * step ≤ x
      linarith [mul_le_mul_of_nonneg_right hiN hstep.le]
    · have hpred : N - 1 + 1 = N := Nat.succ_pred_eq_of_pos hN
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        exact_mod_cast hpred
      change x ≤ start + (((N - 1 : ℕ) : ℝ) + 1) * step
      rw [hcast]
      linarith
  · have hyLt : y < N := lt_of_le_of_ne hyN hyEq
    have hfloorLt : ⌊y⌋₊ < N := (Nat.floor_lt hy0).mpr hyLt
    let i : Fin N := ⟨⌊y⌋₊, hfloorLt⟩
    refine ⟨i, ?_⟩
    have hfloorLe : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0
    have hySucc : y ≤ ((⌊y⌋₊ : ℕ) : ℝ) + 1 :=
      (Nat.lt_floor_add_one y).le
    have hxy : x - start = y * step := by
      dsimp only [y]
      field_simp [hstep.ne']
    rw [mem_Icc]
    constructor
    · dsimp only [i]
      nlinarith [mul_le_mul_of_nonneg_right hfloorLe hstep.le]
    · dsimp only [i]
      nlinarith [mul_le_mul_of_nonneg_right hySucc hstep.le]
theorem of_forall_uniformGrid_cells
    {start step : ℝ} {N : ℕ} (hstep : 0 < step) (hN : 0 < N)
    {P : ℝ → Prop}
    (hcells : ∀ i : Fin N, ∀ x ∈
      Icc (start + i * step) (start + (i + 1) * step), P x) :
    ∀ x ∈ Icc start (start + N * step), P x := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_uniformGrid_cell hstep hN hx
  exact hcells i x hi
def affineCalibrationSlab (i : Fin 264) : Set ℝ :=
  Icc (36 / 25 + i / 400) (36 / 25 + (i + 1) / 400)
def constantEdgeCalibrationSlab (i : Fin 840) : Set ℝ :=
  Icc (21 / 10 + i / 400) (21 / 10 + (i + 1) / 400)
theorem affineCalibrationSlabs_cover
    {P : ℝ → Prop}
    (hcells : ∀ i : Fin 264, ∀ k ∈ affineCalibrationSlab i, P k) :
    ∀ k ∈ Icc (36 / 25 : ℝ) (21 / 10), P k := by
  have hcover := of_forall_uniformGrid_cells
    (start := (36 / 25 : ℝ)) (step := (1 / 400 : ℝ))
    (N := 264) (by norm_num) (by norm_num)
    (P := P) (by
      intro i x hx
      apply hcells i x
      simpa [affineCalibrationSlab, div_eq_mul_inv] using! hx)
  intro k hk
  apply hcover k
  convert! hk using 1
  norm_num
theorem constantEdgeCalibrationSlabs_cover
    {P : ℝ → Prop}
    (hcells : ∀ i : Fin 840, ∀ k ∈ constantEdgeCalibrationSlab i, P k) :
    ∀ k ∈ Icc (21 / 10 : ℝ) (21 / 5), P k := by
  have hcover := of_forall_uniformGrid_cells
    (start := (21 / 10 : ℝ)) (step := (1 / 400 : ℝ))
    (N := 840) (by norm_num) (by norm_num)
    (P := P) (by
      intro i x hx
      apply hcells i x
      simpa [constantEdgeCalibrationSlab, div_eq_mul_inv] using! hx)
  intro k hk
  apply hcover k
  convert! hk using 1
  norm_num
theorem affinePlatformCalibration_of_slabCertificates
    (xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ → ℝ)
    (hcells : ∀ i : Fin 264, ∀ k ∈ affineCalibrationSlab i,
      PlatformAffineCalibration k (affineHighKPlatformEdge k)
        (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) (Ceff k))
    {k : ℝ} (hk : k ∈ Icc (36 / 25 : ℝ) (21 / 10)) :
    PlatformAffineCalibration k (affineHighKPlatformEdge k)
      (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) (Ceff k) := by
  exact affineCalibrationSlabs_cover hcells k hk
theorem constantPlatformCalibration_of_slabCertificates
    (xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ → ℝ)
    (hcells : ∀ i : Fin 840, ∀ k ∈ constantEdgeCalibrationSlab i,
      PlatformConstantEdgeCalibration k constantHighKPlatformEdge
        (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) (Ceff k))
    {k : ℝ} (hk : k ∈ Icc (21 / 10 : ℝ) (21 / 5)) :
    PlatformConstantEdgeCalibration k constantHighKPlatformEdge
      (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) (Ceff k) := by
  exact constantEdgeCalibrationSlabs_cover hcells k hk
theorem affineHighKCircleBlockMargin_pos_of_slabCertificates
    (xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ → ℝ)
    (hcells : ∀ i : Fin 264, ∀ k ∈ affineCalibrationSlab i,
      PlatformAffineCalibration k (affineHighKPlatformEdge k)
        (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) (Ceff k))
    {k left right : ℝ}
    (hk : k ∈ Icc (36 / 25 : ℝ) (21 / 10))
    (hxMinus : xMinus k < affineHighKPlatformEdge k)
    (hxPlus : xPlus k < affineHighKPlatformEdge k)
    (hsigmaMinus : 0 < sigmaMinus k) (hsigmaPlus : 0 < sigmaPlus k)
    (hleft : 0 ≤ left) (hlt : left < right) (hright : right ≤ Real.pi) :
    0 < circleBlockMargin
      (platformCapacity (affineHighKPlatformEdge k))
      (platformAPi k (affineHighKPlatformEdge k))
      (platformBPi (affineHighKPlatformEdge k) (xMinus k) (xPlus k)
        (sigmaMinus k) (sigmaPlus k)) (Ceff k)
      (platformReferenceCircleRadius k (affineHighKPlatformEdge k) left right)
      (platformAdjointCircleRadius (affineHighKPlatformEdge k)
        (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) left right) := by
  obtain ⟨hk1, ha, ha2, hthreshold⟩ :=
    affineHighKPlatformEdge_structural hk
  exact platformCircleBlockMargin_pos_of_affineCalibration
    hk1 ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hleft hlt hright
      (affinePlatformCalibration_of_slabCertificates
        xMinus xPlus sigmaMinus sigmaPlus Ceff hcells hk)
theorem constantHighKCircleBlockMargin_pos_of_slabCertificates
    (xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ → ℝ)
    (hcells : ∀ i : Fin 840, ∀ k ∈ constantEdgeCalibrationSlab i,
      PlatformConstantEdgeCalibration k constantHighKPlatformEdge
        (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) (Ceff k))
    {k left right : ℝ}
    (hk : k ∈ Icc (21 / 10 : ℝ) (21 / 5))
    (hxMinus : xMinus k < constantHighKPlatformEdge)
    (hxPlus : xPlus k < constantHighKPlatformEdge)
    (hsigmaMinus : 0 < sigmaMinus k) (hsigmaPlus : 0 < sigmaPlus k)
    (hleft : 0 ≤ left) (hlt : left < right) (hright : right ≤ Real.pi) :
    0 < circleBlockMargin
      (platformCapacity constantHighKPlatformEdge)
      (platformAPi k constantHighKPlatformEdge)
      (platformBPi constantHighKPlatformEdge (xMinus k) (xPlus k)
        (sigmaMinus k) (sigmaPlus k)) (Ceff k)
      (platformReferenceCircleRadius k constantHighKPlatformEdge left right)
      (platformAdjointCircleRadius constantHighKPlatformEdge
        (xMinus k) (xPlus k) (sigmaMinus k) (sigmaPlus k) left right) := by
  obtain ⟨hk1, ha, ha2, hthreshold⟩ :=
    constantHighKPlatformEdge_structural hk
  exact platformCircleBlockMargin_pos_of_constantEdgeCalibration
    hk1 ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hleft hlt hright
      (constantPlatformCalibration_of_slabCertificates
        xMinus xPlus sigmaMinus sigmaPlus Ceff hcells hk)
end
end Erdos1038
end
section
open Finset
namespace Erdos1038
noncomputable section
def atanhLowerRat : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, t =>
      atanhLowerRat n t + 2 * t ^ (2 * n + 1) / (2 * n + 1)
def atanhUpperRat (n : Nat) (t : Rat) : Rat :=
  atanhLowerRat n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)
def atanhLowerReal (n : Nat) (t : ℝ) : ℝ :=
  2 * (∑ i ∈ Finset.range n,
    t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
def atanhUpperReal (n : Nat) (t : ℝ) : ℝ :=
  atanhLowerReal n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)
theorem atanhLowerRat_cast (n : Nat) (t : Rat) :
    ((atanhLowerRat n t : Rat) : ℝ) = atanhLowerReal n (t : ℝ) := by
  induction n with
  | zero =>
      simp [atanhLowerRat, atanhLowerReal]
  | succ n ih =>
      rw [atanhLowerRat]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_pow]
      rw [ih]
      simp [atanhLowerReal, Finset.sum_range_succ]
      ring
theorem atanhUpperRat_cast (n : Nat) (t : Rat) :
    ((atanhUpperRat n t : Rat) : ℝ) = atanhUpperReal n (t : ℝ) := by
  simp [atanhUpperRat, atanhUpperReal, atanhLowerRat_cast]
theorem log_lower_bound_of_rat (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    ((atanhLowerRat n t : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  have h := Real.sum_range_le_log_div ht0 ht1 n
  rw [atanhLowerRat_cast]
  unfold atanhLowerReal
  rw [hr]
  nlinarith
theorem log_upper_bound_of_rat (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    Real.log (r : ℝ) ≤ ((atanhUpperRat n t : Rat) : ℝ) := by
  have h := Real.log_div_le_sum_range_add ht0 ht1 n
  rw [atanhUpperRat_cast]
  unfold atanhUpperReal atanhLowerReal
  rw [hr]
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  calc
    Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ))) =
        2 * (1 / 2 * Real.log
          ((1 + (t : ℝ)) / (1 - (t : ℝ)))) := by ring
    _ ≤ 2 * (∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2)) := h2
    _ = 2 * ∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          2 * (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2) := by ring
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
def logAtanhParameterRat (r : Rat) : Rat := (r - 1) / (r + 1)
def logLowerRat (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    atanhLowerRat n (logAtanhParameterRat r)
  else
    -atanhUpperRat n (logAtanhParameterRat (1 / r))
def logUpperRat (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    atanhUpperRat n (logAtanhParameterRat r)
  else
    -atanhLowerRat n (logAtanhParameterRat (1 / r))
private theorem atanhParameter_nonneg_lt_one_of_one_le
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (0 : ℝ) ≤ (logAtanhParameterRat r : Rat) ∧
      ((logAtanhParameterRat r : Rat) : ℝ) < 1 := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  constructor
  · rw [logAtanhParameterRat]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    exact div_nonneg (by linarith) hden.le
  · rw [logAtanhParameterRat]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    rw [div_lt_one hden]
    linarith
private theorem atanhParameter_ratio_of_one_le
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (r : ℝ) =
      (1 + ((logAtanhParameterRat r : Rat) : ℝ)) /
        (1 - ((logAtanhParameterRat r : Rat) : ℝ)) := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (r : ℝ) + 1 ≠ 0 := by linarith
  rw [logAtanhParameterRat]
  norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  field_simp [hden]
  ring
theorem logLowerRat_le_log {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    ((logLowerRat n r : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [logLowerRat, if_pos h1]
    exact log_lower_bound_of_rat r (logAtanhParameterRat r) n
      (atanhParameter_nonneg_lt_one_of_one_le h1).1
      (atanhParameter_nonneg_lt_one_of_one_le h1).2
      (atanhParameter_ratio_of_one_le h1)
  · rw [logLowerRat, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hupper := log_upper_bound_of_rat (1 / r)
      (logAtanhParameterRat (1 / r)) n
      (atanhParameter_nonneg_lt_one_of_one_le hinv).1
      (atanhParameter_nonneg_lt_one_of_one_le hinv).2
      (atanhParameter_ratio_of_one_le hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hupper ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hupper
    linarith
theorem log_le_logUpperRat {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    Real.log (r : ℝ) ≤ ((logUpperRat n r : Rat) : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [logUpperRat, if_pos h1]
    exact log_upper_bound_of_rat r (logAtanhParameterRat r) n
      (atanhParameter_nonneg_lt_one_of_one_le h1).1
      (atanhParameter_nonneg_lt_one_of_one_le h1).2
      (atanhParameter_ratio_of_one_le h1)
  · rw [logUpperRat, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hlower := log_lower_bound_of_rat (1 / r)
      (logAtanhParameterRat (1 / r)) n
      (atanhParameter_nonneg_lt_one_of_one_le hinv).1
      (atanhParameter_nonneg_lt_one_of_one_le hinv).2
      (atanhParameter_ratio_of_one_le hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hlower ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hlower
    linarith
def sqrtBoundsRat : Nat → Rat → Rat × Rat
  | 0, r => (0, max 1 r)
  | n + 1, r =>
      let B := sqrtBoundsRat n r
      let m := (B.1 + B.2) / 2
      if m * m ≤ r then (m, B.2) else (B.1, m)
def sqrtLowerRat (n : Nat) (r : Rat) : Rat := (sqrtBoundsRat n r).1
def sqrtUpperRat (n : Nat) (r : Rat) : Rat := (sqrtBoundsRat n r).2
theorem sqrtBoundsRat_invariant (n : Nat) {r : Rat} (hr : 0 ≤ r) :
    0 ≤ (sqrtBoundsRat n r).1 ∧
      (sqrtBoundsRat n r).1 ≤ (sqrtBoundsRat n r).2 ∧
      (sqrtBoundsRat n r).1 * (sqrtBoundsRat n r).1 ≤ r ∧
      r ≤ (sqrtBoundsRat n r).2 * (sqrtBoundsRat n r).2 := by
  induction n with
  | zero =>
      simp only [sqrtBoundsRat, zero_mul]
      constructor
      · exact le_rfl
      constructor
      · exact (show (0 : Rat) ≤ 1 by norm_num).trans (le_max_left 1 r)
      constructor
      · exact hr
      · by_cases hr1 : r ≤ 1
        · rw [max_eq_left hr1]
          norm_num
          exact hr1
        · have h1r : 1 ≤ r := le_of_not_ge hr1
          rw [max_eq_right h1r]
          nlinarith
  | succ n ih =>
      let B := sqrtBoundsRat n r
      let m := (B.1 + B.2) / 2
      have hB : 0 ≤ B.1 ∧ B.1 ≤ B.2 ∧ B.1 * B.1 ≤ r ∧
          r ≤ B.2 * B.2 := by
        simpa only [B] using! ih
      have hm0 : 0 ≤ m := by
        dsimp only [m]
        nlinarith [hB.1, hB.2.1]
      have hlm : B.1 ≤ m := by
        dsimp only [m]
        nlinarith [hB.2.1]
      have hmh : m ≤ B.2 := by
        dsimp only [m]
        nlinarith [hB.2.1]
      by_cases hsq : m * m ≤ r
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_pos hsq]
        exact ⟨hm0, hmh, hsq, hB.2.2.2⟩
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_neg hsq]
        exact ⟨hB.1, hlm, hB.2.2.1, le_of_not_ge hsq⟩
theorem sqrtLowerRat_le_sqrt {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    ((sqrtLowerRat n r : Rat) : ℝ) ≤ Real.sqrt (r : ℝ) := by
  have hB := sqrtBoundsRat_invariant n hr
  have hlo : (0 : ℝ) ≤ ((sqrtLowerRat n r : Rat) : ℝ) := by
    exact_mod_cast hB.1
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  apply (Real.le_sqrt hlo hr').2
  have hsq : ((sqrtLowerRat n r : Rat) : ℝ) * ((sqrtLowerRat n r : Rat) : ℝ) ≤
      (r : ℝ) := by
    exact_mod_cast hB.2.2.1
  simpa only [pow_two] using! hsq
theorem sqrt_le_sqrtUpperRat {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    Real.sqrt (r : ℝ) ≤ ((sqrtUpperRat n r : Rat) : ℝ) := by
  have hB := sqrtBoundsRat_invariant n hr
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast hB.1.trans hB.2.1
  · have hsq : (r : ℝ) ≤
        ((sqrtUpperRat n r : Rat) : ℝ) * ((sqrtUpperRat n r : Rat) : ℝ) := by
      exact_mod_cast hB.2.2.2
    simpa only [pow_two] using! hsq
structure RatInterval where
  lo : Rat
  hi : Rat
deriving DecidableEq, Repr
namespace RatInterval
def Ordered (I : RatInterval) : Prop := I.lo ≤ I.hi
def Contains (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)
def point (r : Rat) : RatInterval := ⟨r, r⟩
def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : RatInterval) : RatInterval := ⟨-I.hi, -I.lo⟩
def sub (I J : RatInterval) : RatInterval := add I (neg J)
def mul (I J : RatInterval) : RatInterval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi))
      (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi))
      (max (I.hi * J.lo) (I.hi * J.hi))⟩
def inv? (I : RatInterval) : Option RatInterval :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨1 / I.hi, 1 / I.lo⟩ else none
def div? (I J : RatInterval) : Option RatInterval := do
  let Jinv ← inv? J
  pure (mul I Jinv)
def log? (n : Nat) (I : RatInterval) : Option RatInterval :=
  if 0 < I.lo then some ⟨logLowerRat n I.lo, logUpperRat n I.hi⟩ else none
def sqrt? (n : Nat) (I : RatInterval) : Option RatInterval :=
  if 0 ≤ I.lo then some ⟨sqrtLowerRat n I.lo, sqrtUpperRat n I.hi⟩ else none
def powNat : Nat → RatInterval → RatInterval
  | 0, _ => point 1
  | n + 1, I => mul (powNat n I) I
def powInt? : Int → RatInterval → Option RatInterval
  | .ofNat n, I => some (powNat n I)
  | .negSucc n, I => do
      let Iinv ← inv? I
      pure (powNat (n + 1) Iinv)
theorem point_ordered (r : Rat) : (point r).Ordered := le_rfl
theorem point_contains (r : Rat) : (point r).Contains (r : ℝ) := ⟨le_rfl, le_rfl⟩
theorem add_ordered {I J : RatInterval} (hI : I.Ordered) (hJ : J.Ordered) :
    (add I J).Ordered := by
  exact add_le_add hI hJ
theorem add_contains {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (add I J).Contains (x + y) := by
  constructor <;> norm_num only [add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]
theorem neg_ordered {I : RatInterval} (hI : I.Ordered) : (neg I).Ordered := by
  exact neg_le_neg hI
theorem neg_contains {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    (neg I).Contains (-x) := by
  constructor <;> norm_num only [neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]
theorem sub_ordered {I J : RatInterval} (hI : I.Ordered) (hJ : J.Ordered) :
    (sub I J).Ordered := by
  exact add_ordered hI (neg_ordered hJ)
theorem sub_contains {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (sub I J).Contains (x - y) := by
  simpa only [sub, sub_eq_add_neg] using! add_contains hx (neg_contains hy)
private theorem mul_minmax_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hcd : c ≤ d := hy.1.trans hy.2
  rcases le_total 0 x with hx0 | hx0 <;>
    rcases le_total 0 y with hy0 | hy0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · by_cases ha0 : 0 ≤ a
      · apply min_le_of_left_le
        apply min_le_of_left_le
        calc
          a * c ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha0
          _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      · apply min_le_of_left_le
        apply min_le_of_right_le
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) hd0).trans
          (mul_nonneg hx0 hy0)
    · apply le_max_of_le_right
      apply le_max_of_le_right
      exact mul_le_mul hx.2 hy.2 hy0 hb0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · apply min_le_of_right_le
      apply min_le_of_left_le
      calc
        b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.1 hb0
        _ ≤ x * y := mul_le_mul_of_nonpos_right hx.2 hy0
    · by_cases ha0 : 0 ≤ a
      · apply le_max_of_le_left
        apply le_max_of_le_right
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * d := mul_le_mul_of_nonneg_left hy.2 ha0
      · apply le_max_of_le_left
        apply le_max_of_le_left
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · apply min_le_of_left_le
      apply min_le_of_right_le
      calc
        a * d ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha0
        _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
    · by_cases hb0 : 0 ≤ b
      · apply le_max_of_le_right
        apply le_max_of_le_right
        exact (mul_nonpos_of_nonpos_of_nonneg hx0 hy0).trans
          (mul_nonneg hb0 hd0)
      · apply le_max_of_le_right
        apply le_max_of_le_left
        calc
          x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hy0
          _ ≤ b * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · by_cases hb0 : 0 ≤ b
      · apply min_le_of_right_le
        apply min_le_of_left_le
        exact (mul_nonpos_of_nonneg_of_nonpos hb0 hc0).trans (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
      · by_cases hd0 : 0 ≤ d
        · apply min_le_of_left_le
          apply min_le_of_right_le
          exact (mul_nonpos_of_nonpos_of_nonneg ha0 hd0).trans
            (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
        · apply min_le_of_right_le
          apply min_le_of_right_le
          calc
            b * d ≤ x * d := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hd0)
            _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx0
    · apply le_max_of_le_left
      apply le_max_of_le_left
      calc
        x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
        _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 ha0
theorem mul_contains {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (mul I J).Contains (x * y) := by
  simpa only [mul, Contains, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using!
    mul_minmax_bounds hx hy
theorem mul_ordered {I J : RatInterval} (hI : I.Ordered) (hJ : J.Ordered) :
    (mul I J).Ordered := by
  have hx : I.Contains (I.lo : ℝ) := by
    exact ⟨le_rfl, by exact_mod_cast hI⟩
  have hy : J.Contains (J.lo : ℝ) := by
    exact ⟨le_rfl, by exact_mod_cast hJ⟩
  have h := mul_contains hx hy
  exact_mod_cast h.1.trans h.2
theorem inv_ordered {I J : RatInterval} (hI : I.Ordered)
    (h : inv? I = some J) : J.Ordered := by
  by_cases hsign : 0 < I.lo ∨ I.hi < 0
  · rw [inv?, if_pos hsign] at h
    cases h
    change 1 / I.hi ≤ 1 / I.lo
    rcases hsign with hlo | hhi
    · exact one_div_le_one_div_of_le hlo hI
    · exact one_div_le_one_div_of_neg_of_le hhi hI
  · simp only [inv?, if_neg hsign, reduceCtorEq] at h
theorem inv_contains {I J : RatInterval} {x : ℝ} (hx : I.Contains x)
    (h : inv? I = some J) : J.Contains x⁻¹ := by
  by_cases hsign : 0 < I.lo ∨ I.hi < 0
  · rw [inv?, if_pos hsign] at h
    cases h
    simp only [Contains]
    norm_num
    rcases hsign with hlo | hhi
    · have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
      have hx' : 0 < x := hlo'.trans_le hx.1
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_le hx' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_le hlo' hx.1
    · have hhi' : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
      have hx' : x < 0 := hx.2.trans_lt hhi'
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hhi' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hx' hx.1
  · simp only [inv?, if_neg hsign, reduceCtorEq] at h
theorem div_ordered {I J K : RatInterval} (hI : I.Ordered) (hJ : J.Ordered)
    (h : div? I J = some K) : K.Ordered := by
  cases hinv : inv? J with
  | none => simp [div?, hinv] at h
  | some Jinv =>
      have hJinv : Jinv.Ordered := inv_ordered hJ hinv
      simp [div?, hinv] at h
      subst K
      exact mul_ordered hI hJinv
theorem div_contains {I J K : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (h : div? I J = some K) :
    K.Contains (x / y) := by
  cases hinv : inv? J with
  | none => simp [div?, hinv] at h
  | some Jinv =>
      have hyinv : Jinv.Contains y⁻¹ := inv_contains hy hinv
      simp [div?, hinv] at h
      subst K
      simpa only [div_eq_mul_inv] using! mul_contains hx hyinv
theorem log_ordered {n : Nat} {I J : RatInterval} (hI : I.Ordered)
    (h : log? n I = some J) : J.Ordered := by
  by_cases hlo : 0 < I.lo
  · rw [log?, if_pos hlo] at h
    cases h
    change logLowerRat n I.lo ≤ logUpperRat n I.hi
    have hhi : (0 : Rat) < I.hi := hlo.trans_le hI
    have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hcast : (I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI
    have hreal := (logLowerRat_le_log (n := n) hlo).trans
      ((Real.log_le_log hlo' hcast).trans (log_le_logUpperRat (n := n) hhi))
    exact_mod_cast hreal
  · simp only [log?, if_neg hlo, reduceCtorEq] at h
theorem log_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : log? n I = some J) : J.Contains (Real.log x) := by
  by_cases hlo : 0 < I.lo
  · rw [log?, if_pos hlo] at h
    cases h
    change ((logLowerRat n I.lo : Rat) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ ((logUpperRat n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hx' : 0 < x := hlo'.trans_le hx.1
    have hhi : (0 : Rat) < I.hi := by
      have hhi' : (0 : ℝ) < (I.hi : ℝ) := hx'.trans_le hx.2
      exact_mod_cast hhi'
    constructor
    · exact (logLowerRat_le_log (n := n) hlo).trans (Real.log_le_log hlo' hx.1)
    · exact (Real.log_le_log hx' hx.2).trans (log_le_logUpperRat (n := n) hhi)
  · simp only [log?, if_neg hlo, reduceCtorEq] at h
theorem sqrt_ordered {n : Nat} {I J : RatInterval} (hI : I.Ordered)
    (h : sqrt? n I = some J) : J.Ordered := by
  by_cases hlo : 0 ≤ I.lo
  · rw [sqrt?, if_pos hlo] at h
    cases h
    change sqrtLowerRat n I.lo ≤ sqrtUpperRat n I.hi
    have hhi : (0 : Rat) ≤ I.hi := hlo.trans hI
    have hcast : (I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI
    have hreal := (sqrtLowerRat_le_sqrt (n := n) hlo).trans
      ((Real.sqrt_le_sqrt hcast).trans (sqrt_le_sqrtUpperRat (n := n) hhi))
    exact_mod_cast hreal
  · simp only [sqrt?, if_neg hlo, reduceCtorEq] at h
theorem sqrt_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : sqrt? n I = some J) : J.Contains (Real.sqrt x) := by
  by_cases hlo : 0 ≤ I.lo
  · rw [sqrt?, if_pos hlo] at h
    cases h
    change ((sqrtLowerRat n I.lo : Rat) : ℝ) ≤ Real.sqrt x ∧
      Real.sqrt x ≤ ((sqrtUpperRat n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    have hx0 : 0 ≤ x := hlo'.trans hx.1
    have hhi : (0 : Rat) ≤ I.hi := by
      have hhi' : (0 : ℝ) ≤ (I.hi : ℝ) := hx0.trans hx.2
      exact_mod_cast hhi'
    constructor
    · exact (sqrtLowerRat_le_sqrt (n := n) hlo).trans (Real.sqrt_le_sqrt hx.1)
    · exact (Real.sqrt_le_sqrt hx.2).trans (sqrt_le_sqrtUpperRat (n := n) hhi)
  · simp only [sqrt?, if_neg hlo, reduceCtorEq] at h
theorem powNat_ordered (n : Nat) {I : RatInterval} (hI : I.Ordered) :
    (powNat n I).Ordered := by
  induction n with
  | zero => exact point_ordered 1
  | succ n ih => exact mul_ordered ih hI
theorem powNat_contains (n : Nat) {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    (powNat n I).Contains (x ^ n) := by
  induction n with
  | zero => simpa only [powNat, pow_zero, Rat.cast_one] using! point_contains (1 : Rat)
  | succ n ih => simpa only [powNat, pow_succ] using! mul_contains ih hx
theorem powInt_ordered {z : Int} {I J : RatInterval} (hI : I.Ordered)
    (h : powInt? z I = some J) : J.Ordered := by
  cases z with
  | ofNat n =>
      simp only [powInt?, Option.some.injEq] at h
      subst J
      exact powNat_ordered n hI
  | negSucc n =>
      cases hinv : inv? I with
      | none => simp [powInt?, hinv] at h
      | some Iinv =>
          have hIinv : Iinv.Ordered := inv_ordered hI hinv
          simp [powInt?, hinv] at h
          subst J
          exact powNat_ordered (n + 1) hIinv
theorem powInt_contains {z : Int} {I J : RatInterval} {x : ℝ} (hx : I.Contains x)
    (h : powInt? z I = some J) : J.Contains (x ^ z) := by
  cases z with
  | ofNat n =>
      simp only [powInt?, Option.some.injEq] at h
      subst J
      simpa only [zpow_natCast] using! powNat_contains n hx
  | negSucc n =>
      cases hinv : inv? I with
      | none => simp [powInt?, hinv] at h
      | some Iinv =>
          have hxinv : Iinv.Contains x⁻¹ := inv_contains hx hinv
          simp [powInt?, hinv] at h
          subst J
          simpa only [zpow_negSucc, inv_pow] using! powNat_contains (n + 1) hxinv
end RatInterval
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open RatInterval
namespace RatInterval
def maxAbs (I : RatInterval) : Rat := max |I.lo| |I.hi|
def inflate (I : RatInterval) (e : Rat) : RatInterval :=
  ⟨I.lo - e, I.hi + e⟩
theorem abs_le_maxAbs {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    |x| ≤ (I.maxAbs : ℝ) := by
  rw [abs_le]
  constructor
  · have hlo : -((|I.lo| : Rat) : ℝ) ≤ (I.lo : ℝ) := by
      norm_num only [Rat.cast_abs]
      exact neg_abs_le (I.lo : ℝ)
    have hmax : ((|I.lo| : Rat) : ℝ) ≤ (I.maxAbs : ℝ) := by
      exact_mod_cast le_max_left |I.lo| |I.hi|
    linarith [hx.1]
  · have hhi : (I.hi : ℝ) ≤ ((|I.hi| : Rat) : ℝ) := by
      norm_num only [Rat.cast_abs]
      exact le_abs_self (I.hi : ℝ)
    have hmax : ((|I.hi| : Rat) : ℝ) ≤ (I.maxAbs : ℝ) := by
      exact_mod_cast le_max_right |I.lo| |I.hi|
    linarith [hx.2]
theorem maxAbs_nonneg (I : RatInterval) : 0 ≤ I.maxAbs := by
  exact (abs_nonneg I.lo).trans (le_max_left |I.lo| |I.hi|)
theorem inflate_ordered {I : RatInterval} {e : Rat}
    (hI : I.Ordered) (he : 0 ≤ e) : (I.inflate e).Ordered := by
  change I.lo - e ≤ I.hi + e
  change I.lo ≤ I.hi at hI
  linarith
theorem inflate_contains_of_abs_sub_le {I : RatInterval} {e : Rat}
    {x y : ℝ} (hy : I.Contains y) (he : |x - y| ≤ (e : ℝ)) :
    (I.inflate e).Contains x := by
  have hbounds := (abs_le.mp he)
  unfold inflate Contains
  norm_num only [Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith [hy.1, hy.2, hbounds.1, hbounds.2]
def trigSeedError (I : RatInterval) : Rat :=
  I.maxAbs ^ 4 * (5 / 96)
def sinSeedPolynomial (I : RatInterval) : RatInterval :=
  I.sub ((I.mul I).mul I |>.mul (point (1 / 6)))
def cosSeedPolynomial (I : RatInterval) : RatInterval :=
  (point 1).sub ((I.mul I).mul (point (1 / 2)))
def sinSeed (I : RatInterval) : RatInterval :=
  (sinSeedPolynomial I).inflate (trigSeedError I)
def cosSeed (I : RatInterval) : RatInterval :=
  (cosSeedPolynomial I).inflate (trigSeedError I)
theorem trigSeedError_nonneg (I : RatInterval) : 0 ≤ trigSeedError I := by
  unfold trigSeedError
  positivity
theorem sinSeedPolynomial_ordered {I : RatInterval} (hI : I.Ordered) :
    (sinSeedPolynomial I).Ordered := by
  unfold sinSeedPolynomial
  exact sub_ordered hI
    (mul_ordered (mul_ordered (mul_ordered hI hI) hI)
      (point_ordered (1 / 6)))
theorem cosSeedPolynomial_ordered {I : RatInterval} (hI : I.Ordered) :
    (cosSeedPolynomial I).Ordered := by
  unfold cosSeedPolynomial
  exact sub_ordered (point_ordered 1)
    (mul_ordered (mul_ordered hI hI) (point_ordered (1 / 2)))
theorem sinSeed_ordered {I : RatInterval} (hI : I.Ordered) :
    (sinSeed I).Ordered :=
  inflate_ordered (sinSeedPolynomial_ordered hI) (trigSeedError_nonneg I)
theorem cosSeed_ordered {I : RatInterval} (hI : I.Ordered) :
    (cosSeed I).Ordered :=
  inflate_ordered (cosSeedPolynomial_ordered hI) (trigSeedError_nonneg I)
theorem sinSeedPolynomial_contains {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) :
    (sinSeedPolynomial I).Contains (x - x ^ 3 / 6) := by
  have hx2 : (I.mul I).Contains (x * x) := mul_contains hx hx
  have hx3 : ((I.mul I).mul I).Contains ((x * x) * x) := mul_contains hx2 hx
  have hscale := mul_contains hx3 (point_contains (1 / 6 : Rat))
  have hsub := sub_contains hx hscale
  convert! hsub using 1
  norm_num
  ring
theorem cosSeedPolynomial_contains {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) :
    (cosSeedPolynomial I).Contains (1 - x ^ 2 / 2) := by
  have hx2 : (I.mul I).Contains (x * x) := mul_contains hx hx
  have hscale := mul_contains hx2 (point_contains (1 / 2 : Rat))
  have hsub := sub_contains (point_contains (1 : Rat)) hscale
  convert! hsub using 1
  norm_num
  ring
theorem sinSeed_contains {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) (hunit : I.maxAbs ≤ 1) :
    (sinSeed I).Contains (Real.sin x) := by
  have habs : |x| ≤ 1 := by
    exact (abs_le_maxAbs hx).trans (by exact_mod_cast hunit)
  have hbound := Real.sin_bound habs
  have hmax0 : (0 : ℝ) ≤ (I.maxAbs : ℝ) := by
    exact_mod_cast maxAbs_nonneg I
  have habs0 : 0 ≤ |x| := abs_nonneg x
  have hpow : |x| ^ 4 ≤ (I.maxAbs : ℝ) ^ 4 :=
    pow_le_pow_left₀ habs0 (abs_le_maxAbs hx) 4
  have herr :
      |Real.sin x - (x - x ^ 3 / 6)| ≤ (trigSeedError I : ℝ) := by
    unfold trigSeedError
    norm_num only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat]
    have hpow5 : |x| ^ 5 ≤ |x| ^ 4 := by
      calc
        |x| ^ 5 = |x| ^ 4 * |x| := by ring
        _ ≤ |x| ^ 4 * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = |x| ^ 4 := mul_one _
    nlinarith [pow_nonneg habs0 4]
  exact inflate_contains_of_abs_sub_le (sinSeedPolynomial_contains hx) herr
theorem cosSeed_contains {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) (hunit : I.maxAbs ≤ 1) :
    (cosSeed I).Contains (Real.cos x) := by
  have habs : |x| ≤ 1 := by
    exact (abs_le_maxAbs hx).trans (by exact_mod_cast hunit)
  have hbound := Real.cos_bound habs
  have habs0 : 0 ≤ |x| := abs_nonneg x
  have hpow : |x| ^ 4 ≤ (I.maxAbs : ℝ) ^ 4 :=
    pow_le_pow_left₀ habs0 (abs_le_maxAbs hx) 4
  have herr :
      |Real.cos x - (1 - x ^ 2 / 2)| ≤ (trigSeedError I : ℝ) := by
    unfold trigSeedError
    norm_num only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat]
    exact hbound.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))
  exact inflate_contains_of_abs_sub_le (cosSeedPolynomial_contains hx) herr
structure SinCosBox where
  sin : RatInterval
  cos : RatInterval
deriving DecidableEq, Repr
def SinCosBox.Ordered (B : SinCosBox) : Prop :=
  B.sin.Ordered ∧ B.cos.Ordered
def SinCosBox.Contains (B : SinCosBox) (x : ℝ) : Prop :=
  B.sin.Contains (Real.sin x) ∧ B.cos.Contains (Real.cos x)
def trigSeed (I : RatInterval) : SinCosBox :=
  ⟨sinSeed I, cosSeed I⟩
def doubleAngle (B : SinCosBox) : SinCosBox :=
  ⟨(point 2 |>.mul (B.sin.mul B.cos)),
    (point 2 |>.mul (B.cos.mul B.cos)).sub (point 1)⟩
def iterateDouble : Nat → SinCosBox → SinCosBox
  | 0, B => B
  | n + 1, B => doubleAngle (iterateDouble n B)
theorem trigSeed_ordered {I : RatInterval} (hI : I.Ordered) :
    (trigSeed I).Ordered := ⟨sinSeed_ordered hI, cosSeed_ordered hI⟩
theorem trigSeed_contains {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) (hunit : I.maxAbs ≤ 1) :
    (trigSeed I).Contains x :=
  ⟨sinSeed_contains hx hunit, cosSeed_contains hx hunit⟩
theorem doubleAngle_ordered {B : SinCosBox} (hB : B.Ordered) :
    (doubleAngle B).Ordered := by
  constructor
  · exact mul_ordered (point_ordered 2) (mul_ordered hB.1 hB.2)
  · exact sub_ordered
      (mul_ordered (point_ordered 2) (mul_ordered hB.2 hB.2))
      (point_ordered 1)
theorem doubleAngle_contains {B : SinCosBox} {x : ℝ}
    (hB : B.Contains x) : (doubleAngle B).Contains (2 * x) := by
  constructor
  · have hmul := mul_contains hB.1 hB.2
    have htwo := mul_contains (point_contains (2 : Rat)) hmul
    change ((point 2).mul (B.sin.mul B.cos)).Contains (Real.sin (2 * x))
    rw [Real.sin_two_mul]
    convert! htwo using 1
    ring
  · have hsq := mul_contains hB.2 hB.2
    have htwo := mul_contains (point_contains (2 : Rat)) hsq
    have hsub := sub_contains htwo (point_contains (1 : Rat))
    change (((point 2).mul (B.cos.mul B.cos)).sub (point 1)).Contains
      (Real.cos (2 * x))
    rw [Real.cos_two_mul, pow_two]
    convert! hsub using 1
theorem iterateDouble_ordered (n : Nat) {B : SinCosBox} (hB : B.Ordered) :
    (iterateDouble n B).Ordered := by
  induction n with
  | zero => exact hB
  | succ n ih => exact doubleAngle_ordered ih
theorem iterateDouble_contains (n : Nat) {B : SinCosBox} {x : ℝ}
    (hB : B.Contains x) :
    (iterateDouble n B).Contains ((2 : ℝ) ^ n * x) := by
  induction n with
  | zero => simpa using! hB
  | succ n ih =>
      have hdouble := doubleAngle_contains ih
      convert! hdouble using 1
      rw [pow_succ]
      ring
def scaleDownPowTwo (n : Nat) (I : RatInterval) : RatInterval :=
  (point (1 / (2 : Rat) ^ n)).mul I
def sinCosBox (n : Nat) (I : RatInterval) : SinCosBox :=
  iterateDouble n (trigSeed (scaleDownPowTwo n I))
theorem scaleDownPowTwo_ordered (n : Nat) {I : RatInterval}
    (hI : I.Ordered) : (scaleDownPowTwo n I).Ordered :=
  mul_ordered (point_ordered _) hI
theorem scaleDownPowTwo_contains (n : Nat) {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) :
    (scaleDownPowTwo n I).Contains (x / (2 : ℝ) ^ n) := by
  have hmul := mul_contains (point_contains (1 / (2 : Rat) ^ n)) hx
  convert! hmul using 1
  norm_num
  field_simp
theorem sinCosBox_ordered (n : Nat) {I : RatInterval} (hI : I.Ordered) :
    (sinCosBox n I).Ordered :=
  iterateDouble_ordered n (trigSeed_ordered (scaleDownPowTwo_ordered n hI))
theorem sinCosBox_contains (n : Nat) {I : RatInterval} {x : ℝ}
    (hx : I.Contains x)
    (hunit : (scaleDownPowTwo n I).maxAbs ≤ 1) :
    (sinCosBox n I).Contains x := by
  have hscaled := scaleDownPowTwo_contains n hx
  have hseed := trigSeed_contains hscaled hunit
  have hresult := iterateDouble_contains n hseed
  convert! hresult using 1
  field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
end RatInterval
end
end Erdos1038
end
section

/-!
Integer fixed-point accumulation for the original atanh logarithm bounds.

For p = 2*k+1, the term is 2*num(t)^p / (den(t)^p*p).
Its scaled floor is computed by INTEGER powers and INTEGER division.
All n finite terms accumulate as Int; no Rat sum is computed.

The upper bound pays one fixed-point unit per term and rounds the ENTIRE
original geometric tail upward.  This first prototype still forms that
single exact Rat tail once.  It does not claim to eliminate its gcd cost.
No concrete evaluation, interpreter replacement, or performance assertion
is included.  This is an uncompiled analysis draft.
-/

namespace Erdos1038.FixedPointLog

def seriesTerm (t : Rat) (k : Nat) : Rat :=
  2 * t ^ (2 * k + 1) / (2 * (k : Rat) + 1)

def termNum (t : Rat) (k : Nat) : Int :=
  2 * t.num ^ (2 * k + 1)

def termDen (t : Rat) (k : Nat) : Nat :=
  t.den ^ (2 * k + 1) * (2 * k + 1)

def termFloor (D : Int) (t : Rat) (k : Nat) : Int :=
  (D * termNum t k) / (termDen t k : Int)

def partialInt (D : Int) (t : Rat) : Nat → Int
  | 0 => 0
  | n + 1 => partialInt D t n + termFloor D t n

def tailRat (n : Nat) (t : Rat) : Rat :=
  2 * t ^ (2 * n + 1) / (1 - t ^ 2)

/-- Upward rounding via signed Euclidean division; valid for every Rat tail. -/
def tailCeil (D : Int) (n : Nat) (t : Rat) : Int :=
  - ((-(D * (tailRat n t).num)) / ((tailRat n t).den : Int))

def lowerRat (D : Int) (n : Nat) (t : Rat) : Rat :=
  (partialInt D t n : Rat) / (D : Rat)

def upperRat (D : Int) (n : Nat) (t : Rat) : Rat :=
  ((partialInt D t n + (n : Int) + tailCeil D n t : Int) : Rat) / (D : Rat)

theorem termDen_pos (t : Rat) (k : Nat) : 0 < termDen t k := by
  unfold termDen
  exact mul_pos (pow_pos t.den_pos _) (by omega)

theorem term_fraction (t : Rat) (k : Nat) :
    (termNum t k : Rat) / (termDen t k : Rat) = seriesTerm t k := by
  have hd : (t.den : Rat) ≠ 0 := by exact_mod_cast t.den_pos.ne'
  have hk : (2 * (k : Rat) + 1) ≠ 0 := by positivity
  have hnum : (termNum t k : Rat) = 2 * (t.num : Rat) ^ (2 * k + 1) := by
    simp only [termNum, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
  have hden : (termDen t k : Rat) =
      (t.den : Rat) ^ (2 * k + 1) * (2 * (k : Rat) + 1) := by
    simp only [termDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [hnum, hden]
  calc
    (2 * (t.num : Rat) ^ (2 * k + 1)) /
        ((t.den : Rat) ^ (2 * k + 1) * (2 * (k : Rat) + 1)) =
        2 * ((t.num : Rat) / (t.den : Rat)) ^ (2 * k + 1) /
          (2 * (k : Rat) + 1) := by
      rw [div_pow]
      field_simp [hd, hk] <;> ring
    _ = seriesTerm t k := by
      rw [t.num_div_den]
      rfl

theorem termFloor_eq (D : Int) (t : Rat) (k : Nat) :
    termFloor D t k = ⌊(D : Rat) * seriesTerm t k⌋ := by
  calc
    termFloor D t k =
        ⌊((D * termNum t k : Int) : Rat) / (termDen t k : Rat)⌋ :=
      (Rat.floor_intCast_div_natCast (D * termNum t k) (termDen t k)).symm
    _ = ⌊(D : Rat) * seriesTerm t k⌋ := by
      congr 1
      rw [Int.cast_mul, ← term_fraction t k]
      ring

theorem partialInt_scaled_bounds (D : Int) (n : Nat) (t : Rat) :
    (partialInt D t n : Rat) ≤ (D : Rat) * atanhLowerRat n t ∧
      (D : Rat) * atanhLowerRat n t ≤ (partialInt D t n : Rat) + (n : Rat) := by
  induction n with
  | zero => simp only [partialInt, atanhLowerRat, Int.cast_zero, Nat.cast_zero,
      mul_zero, add_zero, le_refl, and_self]
  | succ n ih =>
      have htlo : (termFloor D t n : Rat) ≤ (D : Rat) * seriesTerm t n := by
        rw [termFloor_eq]
        exact Int.floor_le _
      have hthi : (D : Rat) * seriesTerm t n ≤ (termFloor D t n : Rat) + 1 := by
        rw [termFloor_eq]
        exact (Int.lt_floor_add_one _).le
      have hrec : atanhLowerRat (n + 1) t =
          atanhLowerRat n t + seriesTerm t n := rfl
      rw [hrec]
      simp only [partialInt, Int.cast_add, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith [ih.1, ih.2, htlo, hthi]

theorem tailCeil_eq (D : Int) (n : Nat) (t : Rat) :
    tailCeil D n t = ⌈(D : Rat) * tailRat n t⌉ := by
  let q := tailRat n t
  change - ((-(D * q.num)) / (q.den : Int)) = ⌈(D : Rat) * q⌉
  calc
    - ((-(D * q.num)) / (q.den : Int)) =
        ⌈((D * q.num : Int) : Rat) / (q.den : Rat)⌉ :=
      (Rat.ceil_intCast_div_natCast (D * q.num) q.den).symm
    _ = ⌈(D : Rat) * q⌉ := by
      congr 1
      calc
        ((D * q.num : Int) : Rat) / (q.den : Rat) =
            (D : Rat) * ((q.num : Rat) / (q.den : Rat)) := by
          rw [Int.cast_mul]
          ring
        _ = (D : Rat) * q := by rw [q.num_div_den]

theorem scaled_bounds (D : Int) (n : Nat) (t : Rat) :
    (partialInt D t n : Rat) ≤ (D : Rat) * atanhLowerRat n t ∧
      (D : Rat) * atanhUpperRat n t ≤
        ((partialInt D t n + (n : Int) + tailCeil D n t : Int) : Rat) := by
  have hp := partialInt_scaled_bounds D n t
  have ht : (D : Rat) * tailRat n t ≤ (tailCeil D n t : Rat) := by
    rw [tailCeil_eq]
    exact Int.le_ceil _
  refine ⟨hp.1, ?_⟩
  change (D : Rat) * (atanhLowerRat n t + tailRat n t) ≤ _
  simp only [Int.cast_add, Int.cast_natCast]
  nlinarith [hp.2, ht]

/-- Includes every finite-term rounding loss and the full original tail. -/
theorem atanh_comparison (D : Int) (hD : 0 < D) (n : Nat) (t : Rat) :
    lowerRat D n t ≤ atanhLowerRat n t ∧
      atanhUpperRat n t ≤ upperRat D n t := by
  have hDR : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have hs := scaled_bounds D n t
  unfold lowerRat upperRat
  constructor
  · exact (div_le_iff₀ hDR).2 (by simpa only [mul_comm] using hs.1)
  · exact (le_div_iff₀ hDR).2 (by simpa only [mul_comm] using hs.2)

def scale (bits : Nat) : Int := (2 : Int) ^ bits

theorem scale_pos (bits : Nat) : 0 < scale bits := by
  unfold scale
  positivity

def fixedLogLowerRat (bits n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    lowerRat (scale bits) n (logAtanhParameterRat r)
  else
    -upperRat (scale bits) n (logAtanhParameterRat (1 / r))

def fixedLogUpperRat (bits n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    upperRat (scale bits) n (logAtanhParameterRat r)
  else
    -lowerRat (scale bits) n (logAtanhParameterRat (1 / r))

theorem fixedLogLowerRat_le_original (bits n : Nat) (r : Rat) :
    fixedLogLowerRat bits n r ≤ logLowerRat n r := by
  by_cases h1 : (1 : Rat) ≤ r
  · simpa only [fixedLogLowerRat, logLowerRat, if_pos h1] using
      (atanh_comparison (scale bits) (scale_pos bits) n
        (logAtanhParameterRat r)).1
  · simpa only [fixedLogLowerRat, logLowerRat, if_neg h1] using
      neg_le_neg ((atanh_comparison (scale bits) (scale_pos bits) n
        (logAtanhParameterRat (1 / r))).2)

theorem original_le_fixedLogUpperRat (bits n : Nat) (r : Rat) :
    logUpperRat n r ≤ fixedLogUpperRat bits n r := by
  by_cases h1 : (1 : Rat) ≤ r
  · simpa only [fixedLogUpperRat, logUpperRat, if_pos h1] using
      (atanh_comparison (scale bits) (scale_pos bits) n
        (logAtanhParameterRat r)).2
  · simpa only [fixedLogUpperRat, logUpperRat, if_neg h1] using
      neg_le_neg ((atanh_comparison (scale bits) (scale_pos bits) n
        (logAtanhParameterRat (1 / r))).1)

theorem fixedLogLowerRat_le_log (bits n : Nat) {r : Rat} (hr : 0 < r) :
    (fixedLogLowerRat bits n r : ℝ) ≤ Real.log (r : ℝ) := by
  have h : (fixedLogLowerRat bits n r : ℝ) ≤ (logLowerRat n r : ℝ) := by
    exact_mod_cast fixedLogLowerRat_le_original bits n r
  exact h.trans (logLowerRat_le_log (n := n) hr)

theorem log_le_fixedLogUpperRat (bits n : Nat) {r : Rat} (hr : 0 < r) :
    Real.log (r : ℝ) ≤ (fixedLogUpperRat bits n r : ℝ) := by
  have h : (logUpperRat n r : ℝ) ≤ (fixedLogUpperRat bits n r : ℝ) := by
    exact_mod_cast original_le_fixedLogUpperRat bits n r
  exact (log_le_logUpperRat (n := n) hr).trans h

/-- A fixed practical precision, without specializing or reducing terms. -/
def fixed160LogLowerRat (n : Nat) (r : Rat) : Rat := fixedLogLowerRat 160 n r
def fixed160LogUpperRat (n : Nat) (r : Rat) : Rat := fixedLogUpperRat 160 n r

end Erdos1038.FixedPointLog


/-
Exact formula for a possible later fully-integer tail implementation:
  a = t.num, b = (t.den : Int), p = 2*n+1,
  tail = (2*a^p*b^2) / (b^p*(b^2-a^2)).
For 0 ≤ t < 1 the denominator is positive. Its scaled ceiling is
  - ((-(D * (2*a^p*b^2))) / (b^p*(b^2-a^2))).
That optimization is NOT used or claimed proved by this prototype.

Dyadic reuse: keep the existing dyadic fuel/branches unchanged. Replace
each base logLowerRat/logUpperRat occurrence (including the log 2 terms)
by fixedLogLowerRat bits/fixedLogUpperRat bits, and use the two Real.log
bound theorems above at the same proof steps. Terms remain a parameter;
no new numerical hypothesis and no assumption that fuel suffices is added.
-/
end

section

namespace Erdos1038
open FixedPointLog

theorem fixed160LogLowerRat_le_log {n : Nat} {r : Rat} (hr : 0 < r) :
    (fixed160LogLowerRat n r : ℝ) ≤ Real.log (r : ℝ) :=
  FixedPointLog.fixedLogLowerRat_le_log 160 n hr

theorem log_le_fixed160LogUpperRat {n : Nat} {r : Rat} (hr : 0 < r) :
    Real.log (r : ℝ) ≤ (fixed160LogUpperRat n r : ℝ) :=
  FixedPointLog.log_le_fixedLogUpperRat 160 n hr

def dyadicLogBoundsRat (n : Nat) : Nat → Rat → Rat × Rat
  | 0, r => (fixed160LogLowerRat n r, fixed160LogUpperRat n r)
  | fuel + 1, r =>
      if 2 ≤ r then
        let b := dyadicLogBoundsRat n fuel (r / 2)
        (fixed160LogLowerRat n 2 + b.1, fixed160LogUpperRat n 2 + b.2)
      else if r < 1 then
        let b := dyadicLogBoundsRat n fuel (1 / r)
        (-b.2, -b.1)
      else
        (fixed160LogLowerRat n r, fixed160LogUpperRat n r)

theorem dyadicLogBoundsRat_sound (n fuel : Nat) {r : Rat}
    (hr : 0 < r) :
    ((dyadicLogBoundsRat n fuel r).1 : ℝ) ≤ Real.log (r : ℝ) ∧
      Real.log (r : ℝ) ≤ ((dyadicLogBoundsRat n fuel r).2 : ℝ) := by
  induction fuel generalizing r with
  | zero =>
      simpa only [dyadicLogBoundsRat] using
        And.intro (fixed160LogLowerRat_le_log (n := n) hr)
          (log_le_fixed160LogUpperRat (n := n) hr)
  | succ fuel ih =>
      by_cases hlarge : (2 : Rat) ≤ r
      · have hhalf : (0 : Rat) < r / 2 := div_pos hr (by norm_num)
        have hhalfReal : (0 : ℝ) < ((r / 2 : Rat) : ℝ) := by
          exact_mod_cast hhalf
        have hb := ih hhalf
        have hlo2 : (fixed160LogLowerRat n 2 : ℝ) ≤ Real.log (2 : ℝ) := by
          simpa using (fixed160LogLowerRat_le_log (n := n) (r := (2 : Rat)) (by norm_num))
        have hhi2 : Real.log (2 : ℝ) ≤ (fixed160LogUpperRat n 2 : ℝ) := by
          simpa using (log_le_fixed160LogUpperRat (n := n) (r := (2 : Rat)) (by norm_num))
        have hmul : (2 : ℝ) * ((r / 2 : Rat) : ℝ) = (r : ℝ) := by
          norm_num only [Rat.cast_div, Rat.cast_ofNat]
          ring
        have hlog : Real.log (r : ℝ) =
            Real.log (2 : ℝ) + Real.log ((r / 2 : Rat) : ℝ) := by
          calc
            Real.log (r : ℝ) =
                Real.log ((2 : ℝ) * ((r / 2 : Rat) : ℝ)) :=
              congrArg Real.log hmul.symm
            _ = _ := Real.log_mul (by norm_num) hhalfReal.ne'
        simp only [dyadicLogBoundsRat, if_pos hlarge]
        constructor
        · simpa only [Rat.cast_add, hlog] using add_le_add hlo2 hb.1
        · simpa only [Rat.cast_add, hlog] using add_le_add hhi2 hb.2
      · by_cases hsmall : r < 1
        · have hinv : (0 : Rat) < 1 / r := one_div_pos.mpr hr
          have hb := ih hinv
          have hlog : Real.log ((1 / r : Rat) : ℝ) =
              -Real.log (r : ℝ) := by
            norm_num only [Rat.cast_div, Rat.cast_one]
            rw [one_div, Real.log_inv]
          simp only [dyadicLogBoundsRat, if_neg hlarge, if_pos hsmall]
          constructor
          · simpa only [Rat.cast_neg, hlog, neg_neg] using neg_le_neg hb.2
          · simpa only [Rat.cast_neg, hlog, neg_neg] using neg_le_neg hb.1
        · simpa only [dyadicLogBoundsRat, if_neg hlarge, if_neg hsmall] using
            And.intro (fixed160LogLowerRat_le_log (n := n) hr)
              (log_le_fixed160LogUpperRat (n := n) hr)

def dyadicLogLowerRat (n fuel : Nat) (r : Rat) : Rat :=
  (dyadicLogBoundsRat n fuel r).1

def dyadicLogUpperRat (n fuel : Nat) (r : Rat) : Rat :=
  (dyadicLogBoundsRat n fuel r).2

theorem dyadicLogLowerRat_le_log {n fuel : Nat} {r : Rat}
    (hr : 0 < r) :
    (dyadicLogLowerRat n fuel r : ℝ) ≤ Real.log (r : ℝ) :=
  (dyadicLogBoundsRat_sound n fuel hr).1

theorem log_le_dyadicLogUpperRat {n fuel : Nat} {r : Rat}
    (hr : 0 < r) :
    Real.log (r : ℝ) ≤ (dyadicLogUpperRat n fuel r : ℝ) :=
  (dyadicLogBoundsRat_sound n fuel hr).2

namespace RatInterval

def logRangeReduced? (n fuel : Nat) (I : RatInterval) : Option RatInterval :=
  if 0 < I.lo then
    some ⟨dyadicLogLowerRat n fuel I.lo, dyadicLogUpperRat n fuel I.hi⟩
  else none

theorem logRangeReduced_ordered {n fuel : Nat} {I J : RatInterval}
    (hI : I.Ordered) (h : logRangeReduced? n fuel I = some J) :
    J.Ordered := by
  by_cases hlo : 0 < I.lo
  · rw [logRangeReduced?, if_pos hlo] at h
    cases h
    change dyadicLogLowerRat n fuel I.lo ≤ dyadicLogUpperRat n fuel I.hi
    have hhi : (0 : Rat) < I.hi := hlo.trans_le hI
    have hloReal : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hcast : (I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI
    have hreal := (dyadicLogLowerRat_le_log (n := n) (fuel := fuel) hlo).trans
      ((Real.log_le_log hloReal hcast).trans
        (log_le_dyadicLogUpperRat (n := n) (fuel := fuel) hhi))
    exact_mod_cast hreal
  · simp only [logRangeReduced?, if_neg hlo, reduceCtorEq] at h

theorem logRangeReduced_contains {n fuel : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : logRangeReduced? n fuel I = some J) :
    J.Contains (Real.log x) := by
  by_cases hlo : 0 < I.lo
  · rw [logRangeReduced?, if_pos hlo] at h
    cases h
    change (dyadicLogLowerRat n fuel I.lo : ℝ) ≤ Real.log x ∧
      Real.log x ≤ (dyadicLogUpperRat n fuel I.hi : ℝ)
    have hloReal : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hxpos : 0 < x := hloReal.trans_le hx.1
    have hhi : (0 : Rat) < I.hi := by
      have hhiReal : (0 : ℝ) < (I.hi : ℝ) := hxpos.trans_le hx.2
      exact_mod_cast hhiReal
    constructor
    · exact (dyadicLogLowerRat_le_log (n := n) (fuel := fuel) hlo).trans
        (Real.log_le_log hloReal hx.1)
    · exact (Real.log_le_log hxpos hx.2).trans
        (log_le_dyadicLogUpperRat (n := n) (fuel := fuel) hhi)
  · simp only [logRangeReduced?, if_neg hlo, reduceCtorEq] at h

def logDyadic? (n : Nat) (I : RatInterval) : Option RatInterval :=
  logRangeReduced? n 64 I

theorem logDyadic_ordered {n : Nat} {I J : RatInterval}
    (hI : I.Ordered) (h : logDyadic? n I = some J) : J.Ordered :=
  logRangeReduced_ordered (n := n) (fuel := 64) hI h

theorem logDyadic_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : logDyadic? n I = some J) :
    J.Contains (Real.log x) :=
  logRangeReduced_contains (n := n) (fuel := 64) hx h

end RatInterval
end Erdos1038

end

section

/-!
Private, uncompiled draft: one integer division and Nat.sqrt per rational
endpoint, rather than n exact-rational bisections. No numerical evaluation or
performance assertion is included. Every bound below is for arbitrary n,
including n = 0, and arbitrary nonnegative r, including r = 0.
-/

namespace Erdos1038.IntegerSqrt

def scale (n : Nat) : Nat := 2 ^ n

def bounds (n : Nat) (r : Rat) : Rat × Rat :=
  let S := scale n
  let N := (r.num.toNat * S ^ 2) / r.den
  let m := Nat.sqrt N
  ((m : Rat) / (S : Rat), ((m : Rat) + 1) / (S : Rat))

def lowerRat (n : Nat) (r : Rat) : Rat := (bounds n r).1
def upperRat (n : Nat) (r : Rat) : Rat := (bounds n r).2

theorem scale_pos (n : Nat) : 0 < scale n := by
  unfold scale
  positivity

/-- This is derived from r.num_div_den and nonnegativity, not an extra input. -/
theorem num_toNat_cast (r : Rat) (hr : 0 ≤ r) :
    (r.num.toNat : Rat) = r * (r.den : Rat) := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hcast : (r.num.toNat : Rat) = (r.num : Rat) := by
    exact_mod_cast (Int.toNat_of_nonneg hn)
  have hd : (r.den : Rat) ≠ 0 := by
    exact_mod_cast r.den_pos.ne'
  calc
    (r.num.toNat : Rat) = (r.num : Rat) := hcast
    _ = ((r.num : Rat) / (r.den : Rat)) * (r.den : Rat) := by
      field_simp [hd]
    _ = r * (r.den : Rat) := by rw [r.num_div_den]

/-- Integer floor and integer-square-root bounds imply the rational invariant. -/
theorem bounds_invariant (n : Nat) {r : Rat} (hr : 0 ≤ r) :
    0 ≤ lowerRat n r ∧
      lowerRat n r ≤ upperRat n r ∧
      (lowerRat n r) ^ 2 ≤ r ∧ r ≤ (upperRat n r) ^ 2 := by
  let S : Nat := scale n
  let A : Nat := r.num.toNat * S ^ 2
  let N : Nat := A / r.den
  let m : Nat := Nat.sqrt N
  have hS0 : 0 < S := scale_pos n
  have hSQ : (0 : Rat) < (S : Rat) := by exact_mod_cast hS0
  have hSQ2 : (0 : Rat) < (S : Rat) ^ 2 := pow_pos hSQ _
  have hdQ : (0 : Rat) < (r.den : Rat) := by exact_mod_cast r.den_pos
  have hfloor : N * r.den ≤ A := Nat.div_mul_le_self A r.den
  have hrem : A % r.den < r.den := Nat.mod_lt A r.den_pos
  have hdecomp : r.den * N + A % r.den = A := Nat.div_add_mod A r.den
  have hfloorUpper : A < (N + 1) * r.den := by
    nlinarith only [hrem, hdecomp]
  have hrootLower : m ^ 2 ≤ N := Nat.sqrt_le' N
  have hrootUpper : N + 1 ≤ (m + 1) ^ 2 := Nat.succ_le_succ_sqrt' N
  have hloN : m ^ 2 * r.den ≤ r.num.toNat * S ^ 2 :=
    (Nat.mul_le_mul_right r.den hrootLower).trans hfloor
  have hhiN : r.num.toNat * S ^ 2 ≤ (m + 1) ^ 2 * r.den :=
    (hfloorUpper.trans_le (Nat.mul_le_mul_right r.den hrootUpper)).le
  have hloQ : (m : Rat) ^ 2 * (r.den : Rat) ≤
      (r.num.toNat : Rat) * (S : Rat) ^ 2 := by
    exact_mod_cast hloN
  have hhiQ : (r.num.toNat : Rat) * (S : Rat) ^ 2 ≤
      ((m : Rat) + 1) ^ 2 * (r.den : Rat) := by
    exact_mod_cast hhiN
  rw [num_toNat_cast r hr] at hloQ hhiQ
  have hloSq : (m : Rat) ^ 2 ≤ r * (S : Rat) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hdQ).mp
    nlinarith only [hloQ]
  have hhiSq : r * (S : Rat) ^ 2 ≤ ((m : Rat) + 1) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hdQ).mp
    nlinarith only [hhiQ]
  change 0 ≤ (m : Rat) / (S : Rat) ∧
    (m : Rat) / (S : Rat) ≤ ((m : Rat) + 1) / (S : Rat) ∧
    ((m : Rat) / (S : Rat)) ^ 2 ≤ r ∧
    r ≤ (((m : Rat) + 1) / (S : Rat)) ^ 2
  refine ⟨div_nonneg (by positivity) hSQ.le, ?_, ?_, ?_⟩
  · apply (div_le_div_iff₀ hSQ hSQ).2
    nlinarith
  · rw [div_pow]
    exact (div_le_iff₀ hSQ2).2 hloSq
  · rw [div_pow]
    exact (le_div_iff₀ hSQ2).2 hhiSq

theorem lowerRat_le_sqrt {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    (lowerRat n r : ℝ) ≤ Real.sqrt (r : ℝ) := by
  have hB := bounds_invariant n hr
  have hlo : (0 : ℝ) ≤ (lowerRat n r : ℝ) := by exact_mod_cast hB.1
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  apply (Real.le_sqrt hlo hr').2
  exact_mod_cast hB.2.2.1

theorem sqrt_le_upperRat {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    Real.sqrt (r : ℝ) ≤ (upperRat n r : ℝ) := by
  have hB := bounds_invariant n hr
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast hB.1.trans hB.2.1
  · exact_mod_cast hB.2.2.2

theorem bounds_contains_sqrt (n : Nat) {r : Rat} (hr : 0 ≤ r) :
    (lowerRat n r : ℝ) ≤ Real.sqrt (r : ℝ) ∧
      Real.sqrt (r : ℝ) ≤ (upperRat n r : ℝ) :=
  ⟨lowerRat_le_sqrt hr, sqrt_le_upperRat hr⟩

/-- Edge cases are instances of the same theorem, with no positive-n restriction. -/
theorem zero_contains (n : Nat) :
    (lowerRat n 0 : ℝ) ≤ Real.sqrt (0 : ℝ) ∧
      Real.sqrt (0 : ℝ) ≤ (upperRat n 0 : ℝ) := by
  simpa only [Rat.cast_zero] using
    (bounds_contains_sqrt n (r := 0) (le_refl (0 : Rat)))

theorem precision_zero_contains {r : Rat} (hr : 0 ≤ r) :
    (lowerRat 0 r : ℝ) ≤ Real.sqrt (r : ℝ) ∧
      Real.sqrt (r : ℝ) ≤ (upperRat 0 r : ℝ) :=
  bounds_contains_sqrt 0 hr

end Erdos1038.IntegerSqrt

namespace Erdos1038.RatInterval

/-- Exactly the old domain guard; only the endpoint-enclosure algorithm changes. -/
def fastSqrt? (n : Nat) (I : RatInterval) : Option RatInterval :=
  if 0 ≤ I.lo then
    some ⟨IntegerSqrt.lowerRat n I.lo, IntegerSqrt.upperRat n I.hi⟩
  else none

theorem fastSqrt_ordered {n : Nat} {I J : RatInterval} (hI : I.Ordered)
    (h : fastSqrt? n I = some J) : J.Ordered := by
  by_cases hlo : 0 ≤ I.lo
  · rw [fastSqrt?, if_pos hlo] at h
    cases h
    change IntegerSqrt.lowerRat n I.lo ≤ IntegerSqrt.upperRat n I.hi
    have hhi : (0 : Rat) ≤ I.hi := hlo.trans hI
    have hcast : (I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI
    have hreal := (IntegerSqrt.lowerRat_le_sqrt (n := n) hlo).trans
      ((Real.sqrt_le_sqrt hcast).trans (IntegerSqrt.sqrt_le_upperRat (n := n) hhi))
    exact_mod_cast hreal
  · simp only [fastSqrt?, if_neg hlo, reduceCtorEq] at h

theorem fastSqrt_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : fastSqrt? n I = some J) :
    J.Contains (Real.sqrt x) := by
  by_cases hlo : 0 ≤ I.lo
  · rw [fastSqrt?, if_pos hlo] at h
    cases h
    change (IntegerSqrt.lowerRat n I.lo : ℝ) ≤ Real.sqrt x ∧
      Real.sqrt x ≤ (IntegerSqrt.upperRat n I.hi : ℝ)
    have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    have hx0 : 0 ≤ x := hlo'.trans hx.1
    have hhi : (0 : Rat) ≤ I.hi := by
      have hhi' : (0 : ℝ) ≤ (I.hi : ℝ) := hx0.trans hx.2
      exact_mod_cast hhi'
    constructor
    · exact (IntegerSqrt.lowerRat_le_sqrt (n := n) hlo).trans
        (Real.sqrt_le_sqrt hx.1)
    · exact (Real.sqrt_le_sqrt hx.2).trans
        (IntegerSqrt.sqrt_le_upperRat (n := n) hhi)
  · simp only [fastSqrt?, if_neg hlo, reduceCtorEq] at h

end Erdos1038.RatInterval

end
section
/- Inline proved component: RoundedTrig.lean; source SHA256 38fbdd2b6a5ab6138f2efe2e7313236bd49b72868a5a4b7e1b4e90437e17dc64. -/
namespace Erdos1038.RatInterval
def trigRoundScale : Rat := (2 : Rat) ^ 128
theorem trigRoundScale_pos : (0 : Rat) < trigRoundScale := by
  unfold trigRoundScale
  positivity
def roundDown128 (r : Rat) : Rat :=
  ((⌊r * trigRoundScale⌋ : ℤ) : Rat) / trigRoundScale
def roundUp128 (r : Rat) : Rat :=
  ((⌈r * trigRoundScale⌉ : ℤ) : Rat) / trigRoundScale
theorem roundDown128_le (r : Rat) : roundDown128 r ≤ r := by
  unfold roundDown128
  exact (div_le_iff₀ trigRoundScale_pos).2 (Int.floor_le _)
theorem le_roundUp128 (r : Rat) : r ≤ roundUp128 r := by
  unfold roundUp128
  exact (le_div_iff₀ trigRoundScale_pos).2 (Int.le_ceil _)
def roundOut (I : RatInterval) : RatInterval :=
  ⟨roundDown128 I.lo, roundUp128 I.hi⟩
theorem roundOut_ordered {I : RatInterval} (hI : I.Ordered) :
    I.roundOut.Ordered := by
  change roundDown128 I.lo ≤ roundUp128 I.hi
  change I.lo ≤ I.hi at hI
  exact (roundDown128_le I.lo).trans (hI.trans (le_roundUp128 I.hi))
theorem roundOut_contains {I : RatInterval} {x : ℝ}
    (hx : I.Contains x) : I.roundOut.Contains x := by
  have hlo : (roundDown128 I.lo : ℝ) ≤ (I.lo : ℝ) := by
    exact_mod_cast roundDown128_le I.lo
  have hhi : (I.hi : ℝ) ≤ (roundUp128 I.hi : ℝ) := by
    exact_mod_cast le_roundUp128 I.hi
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
theorem roundOut_lo_grid (I : RatInterval) :
    I.roundOut.lo * trigRoundScale =
      ((⌊I.lo * trigRoundScale⌋ : ℤ) : Rat) := by
  change (_ / trigRoundScale) * trigRoundScale = _
  exact div_mul_cancel₀ _ trigRoundScale_pos.ne'
theorem roundOut_hi_grid (I : RatInterval) :
    I.roundOut.hi * trigRoundScale =
      ((⌈I.hi * trigRoundScale⌉ : ℤ) : Rat) := by
  change (_ / trigRoundScale) * trigRoundScale = _
  exact div_mul_cancel₀ _ trigRoundScale_pos.ne'
def SinCosBox.roundOut (B : SinCosBox) : SinCosBox :=
  ⟨B.sin.roundOut, B.cos.roundOut⟩
theorem SinCosBox.roundOut_ordered {B : SinCosBox} (hB : B.Ordered) :
    B.roundOut.Ordered :=
  ⟨RatInterval.roundOut_ordered hB.1, RatInterval.roundOut_ordered hB.2⟩
theorem SinCosBox.roundOut_contains {B : SinCosBox} {x : ℝ}
    (hB : B.Contains x) : B.roundOut.Contains x :=
  ⟨RatInterval.roundOut_contains hB.1, RatInterval.roundOut_contains hB.2⟩
def iterateDoubleRounded : Nat → SinCosBox → SinCosBox
  | 0, B => B.roundOut
  | n + 1, B => (doubleAngle (iterateDoubleRounded n B)).roundOut
theorem iterateDoubleRounded_ordered (n : Nat) {B : SinCosBox}
    (hB : B.Ordered) : (iterateDoubleRounded n B).Ordered := by
  induction n with
  | zero => exact SinCosBox.roundOut_ordered hB
  | succ n ih => exact SinCosBox.roundOut_ordered (doubleAngle_ordered ih)
theorem iterateDoubleRounded_contains (n : Nat) {B : SinCosBox} {x : ℝ}
    (hB : B.Contains x) :
    (iterateDoubleRounded n B).Contains ((2 : ℝ) ^ n * x) := by
  induction n with
  | zero =>
      simpa only [iterateDoubleRounded, pow_zero, one_mul] using
        SinCosBox.roundOut_contains hB
  | succ n ih =>
      change ((doubleAngle (iterateDoubleRounded n B)).roundOut).Contains
        ((2 : ℝ) ^ (n + 1) * x)
      have heq : (2 : ℝ) ^ (n + 1) * x = 2 * ((2 : ℝ) ^ n * x) := by
        rw [pow_succ]
        ring
      rw [heq]
      exact SinCosBox.roundOut_contains (doubleAngle_contains ih)
def sinCosBoxRounded (n : Nat) (I : RatInterval) : SinCosBox :=
  iterateDoubleRounded n (trigSeed (scaleDownPowTwo n I))
theorem sinCosBoxRounded_ordered (n : Nat) {I : RatInterval}
    (hI : I.Ordered) : (sinCosBoxRounded n I).Ordered :=
  iterateDoubleRounded_ordered n
    (trigSeed_ordered (scaleDownPowTwo_ordered n hI))
theorem sinCosBoxRounded_contains (n : Nat) {I : RatInterval} {x : ℝ}
    (hx : I.Contains x)
    (hunit : (scaleDownPowTwo n I).maxAbs ≤ 1) :
    (sinCosBoxRounded n I).Contains x := by
  have hscaled := scaleDownPowTwo_contains n hx
  have hseed := trigSeed_contains hscaled hunit
  have hresult := iterateDoubleRounded_contains n hseed
  have heq : (2 : ℝ) ^ n * (x / (2 : ℝ) ^ n) = x := by
    field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
  change (iterateDoubleRounded n (trigSeed (scaleDownPowTwo n I))).Contains x
  simpa only [heq] using hresult
end Erdos1038.RatInterval
namespace Erdos1038.HighKIntervalExpr
open Erdos1038.RatInterval
def evalSinRounded? (doubles : Nat) (I : RatInterval) : Option RatInterval :=
  if (scaleDownPowTwo doubles I).maxAbs ≤ 1 then
    some (sinCosBoxRounded doubles I).sin
  else none
def evalCosRounded? (doubles : Nat) (I : RatInterval) : Option RatInterval :=
  if (scaleDownPowTwo doubles I).maxAbs ≤ 1 then
    some (sinCosBoxRounded doubles I).cos
  else none
theorem evalSinRounded_ordered {doubles : Nat} {I J : RatInterval}
    (hI : I.Ordered) (h : evalSinRounded? doubles I = some J) : J.Ordered := by
  by_cases hunit : (scaleDownPowTwo doubles I).maxAbs ≤ 1
  · rw [evalSinRounded?, if_pos hunit] at h
    have hJ : (sinCosBoxRounded doubles I).sin = J := Option.some.inj h
    rw [← hJ]
    exact (sinCosBoxRounded_ordered doubles hI).1
  · simp only [evalSinRounded?, if_neg hunit, reduceCtorEq] at h
theorem evalCosRounded_ordered {doubles : Nat} {I J : RatInterval}
    (hI : I.Ordered) (h : evalCosRounded? doubles I = some J) : J.Ordered := by
  by_cases hunit : (scaleDownPowTwo doubles I).maxAbs ≤ 1
  · rw [evalCosRounded?, if_pos hunit] at h
    have hJ : (sinCosBoxRounded doubles I).cos = J := Option.some.inj h
    rw [← hJ]
    exact (sinCosBoxRounded_ordered doubles hI).2
  · simp only [evalCosRounded?, if_neg hunit, reduceCtorEq] at h
theorem evalSinRounded_contains {doubles : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : evalSinRounded? doubles I = some J) :
    J.Contains (Real.sin x) := by
  by_cases hunit : (scaleDownPowTwo doubles I).maxAbs ≤ 1
  · rw [evalSinRounded?, if_pos hunit] at h
    have hJ : (sinCosBoxRounded doubles I).sin = J := Option.some.inj h
    rw [← hJ]
    exact (sinCosBoxRounded_contains doubles hx hunit).1
  · simp only [evalSinRounded?, if_neg hunit, reduceCtorEq] at h
theorem evalCosRounded_contains {doubles : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : evalCosRounded? doubles I = some J) :
    J.Contains (Real.cos x) := by
  by_cases hunit : (scaleDownPowTwo doubles I).maxAbs ≤ 1
  · rw [evalCosRounded?, if_pos hunit] at h
    have hJ : (sinCosBoxRounded doubles I).cos = J := Option.some.inj h
    rw [← hJ]
    exact (sinCosBoxRounded_contains doubles hx hunit).2
  · simp only [evalCosRounded?, if_neg hunit, reduceCtorEq] at h
end Erdos1038.HighKIntervalExpr
end

section
/- Inline proved component: IntTrig128.lean; source SHA256 8994240ba40133e39de1272c2e453aa853ac1b0a63ef60588a581e0a0ec26021. -/
namespace Erdos1038.IntTrig128
open Erdos1038.RatInterval
def scale : Int := (2 : Int) ^ 128
structure Box where
  sinLo : Int
  sinHi : Int
  cosLo : Int
  cosHi : Int
deriving DecidableEq, Repr
def floorDiv (a : Int) : Int := a / scale
def ceilDiv (a : Int) : Int := - ((-a) / scale)
def mulRange (alo ahi blo bhi : Int) : Int × Int :=
  let ll := alo * blo
  let lh := alo * bhi
  let hl := ahi * blo
  let hh := ahi * bhi
  (min (min ll lh) (min hl hh), max (max ll lh) (max hl hh))
def encode (B : SinCosBox) : Box where
  sinLo := ⌊B.sin.lo * (scale : Rat)⌋
  sinHi := ⌈B.sin.hi * (scale : Rat)⌉
  cosLo := ⌊B.cos.lo * (scale : Rat)⌋
  cosHi := ⌈B.cos.hi * (scale : Rat)⌉
def decode (B : Box) : SinCosBox :=
  ⟨⟨(B.sinLo : Rat) / (scale : Rat), (B.sinHi : Rat) / (scale : Rat)⟩,
   ⟨(B.cosLo : Rat) / (scale : Rat), (B.cosHi : Rat) / (scale : Rat)⟩⟩
def intDouble (B : Box) : Box :=
  let sc := mulRange B.sinLo B.sinHi B.cosLo B.cosHi
  let cc := mulRange B.cosLo B.cosHi B.cosLo B.cosHi
  { sinLo := floorDiv (2 * sc.1)
    sinHi := ceilDiv (2 * sc.2)
    cosLo := floorDiv (2 * cc.1 - scale * scale)
    cosHi := ceilDiv (2 * cc.2 - scale * scale) }
def iterate : Nat → Box → Box
  | 0, B => B
  | n + 1, B => intDouble (iterate n B)
def seed (doubles : Nat) (I : RatInterval) : Box :=
  encode (trigSeed (scaleDownPowTwo doubles I))
def sinCosBoxInt (doubles : Nat) (I : RatInterval) : Box :=
  iterate doubles (seed doubles I)
def evalSinInt? (doubles : Nat) (I : RatInterval) : Option RatInterval :=
  if (scaleDownPowTwo doubles I).maxAbs ≤ 1 then
    some (decode (sinCosBoxInt doubles I)).sin
  else none
def evalCosInt? (doubles : Nat) (I : RatInterval) : Option RatInterval :=
  if (scaleDownPowTwo doubles I).maxAbs ≤ 1 then
    some (decode (sinCosBoxInt doubles I)).cos
  else none
end Erdos1038.IntTrig128
end

section
/- Inline proved component: IntTrig128Semantics.lean; source SHA256 a892c4a5e33db40f4959c32a506e2351dc73583e1bbc747abe5550459fb11eb3. -/
namespace Erdos1038.IntTrig128
open Erdos1038.RatInterval
theorem scale_pos : (0 : Int) < scale := by
  unfold scale
  positivity
theorem scale_rat_pos : (0 : Rat) < (scale : Rat) := by
  exact_mod_cast scale_pos
theorem scale_rat_eq : (scale : Rat) = trigRoundScale := by
  simp only [scale, trigRoundScale, Int.cast_pow, Int.cast_ofNat]
theorem cast_min_rat (a b : Int) :
    ((min a b : Int) : Rat) = min (a : Rat) (b : Rat) := by
  rcases le_total a b with hab | hba
  · have hab' : (a : Rat) ≤ (b : Rat) := by exact_mod_cast hab
    rw [min_eq_left hab, min_eq_left hab']
  · have hba' : (b : Rat) ≤ (a : Rat) := by exact_mod_cast hba
    rw [min_eq_right hba, min_eq_right hba']
theorem cast_max_rat (a b : Int) :
    ((max a b : Int) : Rat) = max (a : Rat) (b : Rat) := by
  rcases le_total a b with hab | hba
  · have hab' : (a : Rat) ≤ (b : Rat) := by exact_mod_cast hab
    rw [max_eq_right hab, max_eq_right hab']
  · have hba' : (b : Rat) ≤ (a : Rat) := by exact_mod_cast hba
    rw [max_eq_left hba, max_eq_left hba']
theorem floorDiv_eq (a : Int) :
    floorDiv a = ⌊(a : Rat) / (scale : Rat)⌋ := by
  convert (Rat.floor_intCast_div_natCast a ((2 : Nat) ^ 128)).symm using 1 <;>
    norm_num [floorDiv, scale]
theorem ceilDiv_eq (a : Int) :
    ceilDiv a = ⌈(a : Rat) / (scale : Rat)⌉ := by
  convert (Rat.ceil_intCast_div_natCast a ((2 : Nat) ^ 128)).symm using 1 <;>
    norm_num [ceilDiv, scale]
theorem roundDown_num (a : Int) :
    roundDown128 ((a : Rat) / ((scale : Rat) * (scale : Rat))) =
      (floorDiv a : Rat) / (scale : Rat) := by
  unfold roundDown128
  rw [← scale_rat_eq]
  have h : ((a : Rat) / ((scale : Rat) * (scale : Rat))) * (scale : Rat) =
      (a : Rat) / (scale : Rat) := by
    field_simp [scale_rat_pos.ne']
  rw [h, ← floorDiv_eq]
theorem roundUp_num (a : Int) :
    roundUp128 ((a : Rat) / ((scale : Rat) * (scale : Rat))) =
      (ceilDiv a : Rat) / (scale : Rat) := by
  unfold roundUp128
  rw [← scale_rat_eq]
  have h : ((a : Rat) / ((scale : Rat) * (scale : Rat))) * (scale : Rat) =
      (a : Rat) / (scale : Rat) := by
    field_simp [scale_rat_pos.ne']
  rw [h, ← ceilDiv_eq]
theorem decode_encode (B : SinCosBox) :
    decode (encode B) = B.roundOut := by
  cases B with
  | mk S C =>
    cases S
    cases C
    simp only [decode, encode, scale_rat_eq,
      SinCosBox.roundOut, RatInterval.roundOut, roundDown128, roundUp128]
theorem mul_ordered_any (I J : RatInterval) : (I.mul J).Ordered := by
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  change min (min a b) (min c d) ≤ max (max a b) (max c d)
  calc
    min (min a b) (min c d) ≤ min a b := min_le_left _ _
    _ ≤ a := min_le_left _ _
    _ ≤ max a b := le_max_left _ _
    _ ≤ max (max a b) (max c d) := le_max_left _ _
theorem point_two_mul (I : RatInterval) (hI : I.Ordered) :
    (point 2).mul I = ⟨2 * I.lo, 2 * I.hi⟩ := by
  change I.lo ≤ I.hi at hI
  have htwo : (2 : Rat) * I.lo ≤ 2 * I.hi := by linarith
  simp only [point, RatInterval.mul, min_self, max_self,
    min_eq_left htwo, max_eq_right htwo]
theorem mul_decode (alo ahi blo bhi : Int) :
    (RatInterval.mk ((alo : Rat) / (scale : Rat)) ((ahi : Rat) / (scale : Rat))).mul
        (RatInterval.mk ((blo : Rat) / (scale : Rat)) ((bhi : Rat) / (scale : Rat))) =
      RatInterval.mk
        (((mulRange alo ahi blo bhi).1 : Rat) / ((scale : Rat) * (scale : Rat)))
        (((mulRange alo ahi blo bhi).2 : Rat) / ((scale : Rat) * (scale : Rat))) := by
  have hden : (0 : Rat) ≤ (scale : Rat) * (scale : Rat) := mul_self_nonneg _
  simp only [RatInterval.mul, mulRange, div_mul_div_comm,
    min_div_div_right hden, max_div_div_right hden]
  simp only [← Int.cast_mul, ← cast_min_rat, ← cast_max_rat, div_div]
theorem doubleAngle_decode (B : Box) :
    doubleAngle (decode B) =
      let sc := mulRange B.sinLo B.sinHi B.cosLo B.cosHi
      let cc := mulRange B.cosLo B.cosHi B.cosLo B.cosHi
      SinCosBox.mk
        ⟨((2 * sc.1 : Int) : Rat) / ((scale : Rat) * (scale : Rat)),
         ((2 * sc.2 : Int) : Rat) / ((scale : Rat) * (scale : Rat))⟩
        ⟨((2 * cc.1 - scale * scale : Int) : Rat) / ((scale : Rat) * (scale : Rat)),
         ((2 * cc.2 - scale * scale : Int) : Rat) / ((scale : Rat) * (scale : Rat))⟩ := by
  let sc := mulRange B.sinLo B.sinHi B.cosLo B.cosHi
  let cc := mulRange B.cosLo B.cosHi B.cosLo B.cosHi
  have hsc : (decode B).sin.mul (decode B).cos =
      ⟨(sc.1 : Rat) / ((scale : Rat) * (scale : Rat)),
       (sc.2 : Rat) / ((scale : Rat) * (scale : Rat))⟩ := by
    simpa only [decode, div_div] using
      (mul_decode B.sinLo B.sinHi B.cosLo B.cosHi)
  have hcc : (decode B).cos.mul (decode B).cos =
      ⟨(cc.1 : Rat) / ((scale : Rat) * (scale : Rat)),
       (cc.2 : Rat) / ((scale : Rat) * (scale : Rat))⟩ := by
    simpa only [decode, div_div] using
      (mul_decode B.cosLo B.cosHi B.cosLo B.cosHi)
  change doubleAngle (decode B) =
    SinCosBox.mk
      ⟨((2 * sc.1 : Int) : Rat) / ((scale : Rat) * (scale : Rat)),
       ((2 * sc.2 : Int) : Rat) / ((scale : Rat) * (scale : Rat))⟩
      ⟨((2 * cc.1 - scale * scale : Int) : Rat) / ((scale : Rat) * (scale : Rat)),
       ((2 * cc.2 - scale * scale : Int) : Rat) / ((scale : Rat) * (scale : Rat))⟩
  unfold doubleAngle
  rw [point_two_mul _ (mul_ordered_any (decode B).sin (decode B).cos),
    point_two_mul _ (mul_ordered_any (decode B).cos (decode B).cos), hsc, hcc]
  simp only [RatInterval.sub, RatInterval.add, RatInterval.neg, RatInterval.point]
  apply congrArg₂ SinCosBox.mk
  · apply congrArg₂ RatInterval.mk <;> push_cast <;>
      field_simp [scale_rat_pos.ne'] <;> ring
  · apply congrArg₂ RatInterval.mk <;> push_cast <;>
      field_simp [scale_rat_pos.ne'] <;> ring
theorem decode_intDouble (B : Box) :
    decode (intDouble B) = (doubleAngle (decode B)).roundOut := by
  rw [doubleAngle_decode]
  simp only [decode, intDouble, SinCosBox.roundOut, RatInterval.roundOut,
    roundDown_num, roundUp_num]
end Erdos1038.IntTrig128
end

section
/- Inline proved component: IntTrig128Bridge.lean; source SHA256 f66d99d0d1d7f8d49f36f4c6c3a3e834b692b7e69185793abea0f511806efbc7. -/
namespace Erdos1038.IntTrig128
open Erdos1038.RatInterval
theorem decode_iterate_encode (n : Nat) (B : RatInterval.SinCosBox) :
    decode (iterate n (encode B)) = RatInterval.iterateDoubleRounded n B := by
  induction n with
  | zero =>
      simpa only [iterate, RatInterval.iterateDoubleRounded] using decode_encode B
  | succ n ih =>
      change decode (intDouble (iterate n (encode B))) =
        (RatInterval.doubleAngle (RatInterval.iterateDoubleRounded n B)).roundOut
      rw [decode_intDouble, ih]
theorem iterate_encode_ordered (n : Nat) {B : RatInterval.SinCosBox}
    (hB : B.Ordered) : (decode (iterate n (encode B))).Ordered := by
  rw [decode_iterate_encode]
  exact RatInterval.iterateDoubleRounded_ordered n hB
theorem iterate_encode_contains (n : Nat) {B : RatInterval.SinCosBox} {x : ℝ}
    (hB : B.Contains x) :
    (decode (iterate n (encode B))).Contains ((2 : ℝ) ^ n * x) := by
  rw [decode_iterate_encode]
  exact RatInterval.iterateDoubleRounded_contains n hB
theorem decode_sinCosBoxInt (n : Nat) (I : RatInterval) :
    decode (sinCosBoxInt n I) = RatInterval.sinCosBoxRounded n I := by
  simpa only [sinCosBoxInt, seed, RatInterval.sinCosBoxRounded] using
    decode_iterate_encode n (RatInterval.trigSeed (RatInterval.scaleDownPowTwo n I))
theorem sinCosBoxInt_ordered (n : Nat) {I : RatInterval}
    (hI : I.Ordered) : (decode (sinCosBoxInt n I)).Ordered := by
  rw [decode_sinCosBoxInt]
  exact RatInterval.sinCosBoxRounded_ordered n hI
theorem sinCosBoxInt_contains (n : Nat) {I : RatInterval} {x : ℝ}
    (hx : I.Contains x)
    (hunit : (RatInterval.scaleDownPowTwo n I).maxAbs ≤ 1) :
    (decode (sinCosBoxInt n I)).Contains x := by
  rw [decode_sinCosBoxInt]
  exact RatInterval.sinCosBoxRounded_contains n hx hunit
theorem evalSinInt_eq (n : Nat) (I : RatInterval) :
    evalSinInt? n I = HighKIntervalExpr.evalSinRounded? n I := by
  simp only [evalSinInt?, HighKIntervalExpr.evalSinRounded?, decode_sinCosBoxInt]
theorem evalCosInt_eq (n : Nat) (I : RatInterval) :
    evalCosInt? n I = HighKIntervalExpr.evalCosRounded? n I := by
  simp only [evalCosInt?, HighKIntervalExpr.evalCosRounded?, decode_sinCosBoxInt]
theorem evalSinInt_ordered {n : Nat} {I J : RatInterval}
    (hI : I.Ordered) (h : evalSinInt? n I = some J) : J.Ordered := by
  exact HighKIntervalExpr.evalSinRounded_ordered hI
    ((evalSinInt_eq n I).symm.trans h)
theorem evalCosInt_ordered {n : Nat} {I J : RatInterval}
    (hI : I.Ordered) (h : evalCosInt? n I = some J) : J.Ordered := by
  exact HighKIntervalExpr.evalCosRounded_ordered hI
    ((evalCosInt_eq n I).symm.trans h)
theorem evalSinInt_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : evalSinInt? n I = some J) :
    J.Contains (Real.sin x) := by
  exact HighKIntervalExpr.evalSinRounded_contains hx
    ((evalSinInt_eq n I).symm.trans h)
theorem evalCosInt_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : evalCosInt? n I = some J) :
    J.Contains (Real.cos x) := by
  exact HighKIntervalExpr.evalCosRounded_contains hx
    ((evalCosInt_eq n I).symm.trans h)
end Erdos1038.IntTrig128
end

