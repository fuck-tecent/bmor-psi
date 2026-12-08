import Conjectures.Erdos.P1038.Part025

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
namespace Erdos1038
noncomputable section
theorem platformTerminalCalibration_of_base_pos
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hCeff : Ceff ≤ 0)
    (hbase : 0 < circleRectangleBase
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus)
      (platformReferenceCircleRadiusCap k a)
      (platformAdjointCircleRadiusCap
        a xMinus xPlus sigmaMinus sigmaPlus)) :
    PlatformTerminalCalibration k a xMinus xPlus
      sigmaMinus sigmaPlus Ceff := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hapi : 0 < platformAPi k a :=
    platformAPi_pos hk0 ha ha2.le
  have hbpi : 0 < platformBPi a xMinus xPlus
      sigmaMinus sigmaPlus :=
    platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  have hmass : 0 < platformAdjointMass a xMinus xPlus
      sigmaMinus sigmaPlus :=
    platformAdjointMass_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  unfold PlatformTerminalCalibration
  refine
    { aPi_pos := hapi
      Qmax_pos := ?_
      Qmax_le_pi := ?_
      Rmax_pos := ?_
      Rmax_le_pi := ?_
      Ceff_nonpos := hCeff
      base_pos := hbase }
  · unfold platformReferenceCircleRadiusCap
    exact div_pos Real.pi_pos hapi
  · unfold platformReferenceCircleRadiusCap
    rw [div_le_iff₀ hapi]
    nlinarith [one_le_platformAPi hk0 ha ha2.le, Real.pi_pos]
  · unfold platformAdjointCircleRadiusCap
    exact div_pos (mul_pos Real.pi_pos hmass) hbpi
  · have hfull := platformAdjointCircleRadius_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      (show (0 : ℝ) ≤ 0 by rfl) Real.pi_pos.le le_rfl
    rw [platformAdjointCircleRadius,
      integral_platformNormalizedAdjointDensity hxMinus hxPlus ha2] at hfull
    simpa only [platformAdjointCircleRadiusCap] using! hfull.2
def terminalPlatformSigmaMinus (q : ℝ) : ℝ :=
  -1 / platformExteriorWx (terminalPlatformRatio q)
    (terminalPlatformEdge q) (terminalPlatformXMinus q)
def terminalPlatformSigmaPlus (q : ℝ) : ℝ :=
  1 / platformExteriorWx (terminalPlatformRatio q)
    (terminalPlatformEdge q) (terminalPlatformXPlus q)
theorem one_le_terminalPlatformEdge
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    1 ≤ terminalPlatformEdge q := by
  have hqSeven : q < 1 / 7 :=
    hqs.trans qSoft_mem_Ioo_one_ninth_one_seventh.2
  have hden : 0 < 1 + q := one_add_pos hq
  have hsLower : 3 / 4 < s q := by
    unfold s
    rw [lt_div_iff₀ hden]
    linarith
  unfold terminalPlatformEdge positiveBufferDistanceLeft
  nlinarith
theorem terminalPlatformSigmaMinus_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < terminalPlatformSigmaMinus q := by
  unfold terminalPlatformSigmaMinus
  exact div_pos_of_neg_of_neg (by norm_num)
    (terminalPlatformXMinus_slope_neg hq hqs)
theorem terminalPlatformSigmaPlus_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < terminalPlatformSigmaPlus q := by
  unfold terminalPlatformSigmaPlus
  exact one_div_pos.mpr (terminalPlatformXPlus_slope_pos hq hqs)
theorem terminalPlatform_effectiveConstant_nonpos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformEffectiveConstant L (terminalPlatformRatio q)
      (terminalPlatformEdge q) (terminalPlatformXMinus q)
      (terminalPlatformXPlus q) (terminalPlatformSigmaMinus q)
      (terminalPlatformSigmaPlus q) ≤ 0 := by
  have hparams := terminalPlatform_parameters hq hqs
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  have hmass : 0 < platformAdjointMass (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) :=
    platformAdjointMass_pos
      (hbounds.1.trans hparams.2.1) hbounds.2.2.2
      (terminalPlatformSigmaMinus_pos hq hqs)
      (terminalPlatformSigmaPlus_pos hq hqs) hparams.2.2.1
  have hminimum := oneCut_global_certificate.2.1
  have hLle : L ≤ Lambda q := by
    have hqmem : q ∈ Set.Ioc (0 : ℝ) qSoft := ⟨hq, hqs.le⟩
    simpa only [L] using! hminimum.2 q hqmem
  unfold platformEffectiveConstant
  rw [terminalPlatform_potentialConstant_eq_zero hq hqs,
    terminalPlatform_crossing_width q]
  simp only [zero_add]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLle) hmass.le
theorem terminalPlatform_effectiveCalibration_of_terminalCalibration
    {q : ℝ}
    (hcalibration : PlatformTerminalCalibration
      (terminalPlatformRatio q) (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q)
      (platformEffectiveConstant L (terminalPlatformRatio q)
        (terminalPlatformEdge q) (terminalPlatformXMinus q)
        (terminalPlatformXPlus q) (terminalPlatformSigmaMinus q)
        (terminalPlatformSigmaPlus q))) :
    PlatformEffectiveCalibration
      (terminalPlatformRatio q) (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) := by
  exact Or.inr (Or.inr hcalibration)
theorem terminalPlatform_effectiveCalibration_of_base_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hk : 1 ≤ terminalPlatformRatio q)
    (hbase : 0 < circleRectangleBase
      (platformCapacity (terminalPlatformEdge q))
      (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q))
      (platformBPi (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
      (platformReferenceCircleRadiusCap
        (terminalPlatformRatio q) (terminalPlatformEdge q))
      (platformAdjointCircleRadiusCap (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))) :
    PlatformEffectiveCalibration
      (terminalPlatformRatio q) (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) := by
  have hparams := terminalPlatform_parameters hq hqs
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  apply terminalPlatform_effectiveCalibration_of_terminalCalibration
  apply platformTerminalCalibration_of_base_pos
    hk hparams.2.1 hparams.2.2.1
      (hbounds.1.trans hparams.2.1) hbounds.2.2.2
      (terminalPlatformSigmaMinus_pos hq hqs)
      (terminalPlatformSigmaPlus_pos hq hqs)
      (terminalPlatform_effectiveConstant_nonpos hq hqs)
  exact hbase
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open HighKPlatformFormula
open HighKPlatformGlobalCrossingProbes
open HighKPlatformGlobalCrossingCertificates
open HighKPlatformGlobalCrossingRestriction
def HighKAffineGlobalCalibrationCertificate : Prop :=
  ∀ k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
    PlatformAffineCalibration k (highKPlatformEdge .affine k)
      (affineCrossingPair.xMinus k) (affineCrossingPair.xPlus k)
      (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
        (affineCrossingPair.xMinus k))
      (1 / platformExteriorWx k (highKPlatformEdge .affine k)
        (affineCrossingPair.xPlus k))
      (platformEffectiveConstant L k (highKPlatformEdge .affine k)
        (affineCrossingPair.xMinus k) (affineCrossingPair.xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
          (affineCrossingPair.xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge .affine k)
          (affineCrossingPair.xPlus k)))
def HighKConstantGlobalCalibrationCertificate : Prop :=
  ∀ k : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ),
    PlatformConstantEdgeCalibration k (highKPlatformEdge .constant k)
      (constantCrossingPair.xMinus k) (constantCrossingPair.xPlus k)
      (-1 / platformExteriorWx k (highKPlatformEdge .constant k)
        (constantCrossingPair.xMinus k))
      (1 / platformExteriorWx k (highKPlatformEdge .constant k)
        (constantCrossingPair.xPlus k))
      (platformEffectiveConstant L k (highKPlatformEdge .constant k)
        (constantCrossingPair.xMinus k) (constantCrossingPair.xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge .constant k)
          (constantCrossingPair.xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge .constant k)
          (constantCrossingPair.xPlus k)))
def HighKTerminalExplicitCalibrationCover : Prop :=
  ∀ k : ℝ, 21 / 5 < k →
    ∃ (platformA xMinus xPlus : ℝ)
      (_hk : 1 ≤ k) (_ha : 0 < platformA)
      (_ha1 : 1 ≤ platformA) (_ha2 : platformA < 2)
      (_hthreshold : platformThreshold k ≤ platformA),
      PlatformExplicitExteriorCrossingCertificate
          k platformA xMinus xPlus ∧
        PlatformEffectiveCalibration k platformA xMinus xPlus
          (-1 / platformExteriorWx k platformA xMinus)
          (1 / platformExteriorWx k platformA xPlus)
def HighKTerminalRatioCover : Prop :=
  ∀ k : ℝ, 21 / 5 < k →
    ∃ q : ℝ, 0 < q ∧ q < qSoft ∧ terminalPlatformRatio q = k
def HighKTerminalBaseCertificate : Prop :=
  ∀ (q : ℝ) (_hq : 0 < q) (_hqs : q < qSoft)
    (_hk : 21 / 5 < terminalPlatformRatio q),
    0 < circleRectangleBase
      (platformCapacity (terminalPlatformEdge q))
      (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q))
      (platformBPi (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
      (platformReferenceCircleRadiusCap
        (terminalPlatformRatio q) (terminalPlatformEdge q))
      (platformAdjointCircleRadiusCap (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
theorem highKTerminalExplicitCalibrationCover_of_ratio_and_base
    (hratio : HighKTerminalRatioCover)
    (hbase : HighKTerminalBaseCertificate) :
    HighKTerminalExplicitCalibrationCover := by
  intro k hkHigh
  rcases hratio k hkHigh with ⟨q, hq, hqs, hratioEq⟩
  have hparams := terminalPlatform_parameters hq hqs
  have hkTerminal : 1 ≤ terminalPlatformRatio q := by
    rw [hratioEq]
    linarith
  have hcalibration := terminalPlatform_effectiveCalibration_of_base_pos
    hq hqs hkTerminal (hbase q hq hqs (by simpa [hratioEq] using! hkHigh))
  refine ⟨terminalPlatformEdge q, terminalPlatformXMinus q,
    terminalPlatformXPlus q, ?_, hparams.2.1,
    one_le_terminalPlatformEdge hq hqs, hparams.2.2.1, ?_, ?_, ?_⟩
  · rw [← hratioEq]
    exact hkTerminal
  · rw [← hratioEq]
    exact hparams.2.2.2
  · simpa only [← hratioEq] using!
      terminalPlatform_explicitCrossingCertificate hq hqs
  · simpa only [← hratioEq, terminalPlatformSigmaMinus,
      terminalPlatformSigmaPlus] using! hcalibration
theorem highKExplicitPlatformCalibrationCover_of_regimes
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hconstant : HighKConstantGlobalCalibrationCertificate)
    (hterminal : HighKTerminalExplicitCalibrationCover) :
    HighKExplicitPlatformCalibrationCover := by
  intro k hkHigh
  by_cases hAffineUpper : k ≤ 21 / 10
  · have hkRange : k ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ) := by
      constructor
      · norm_num [affineKBox] at hkHigh ⊢
        linarith
      · simpa [affineKBox] using! hAffineUpper
    let kp : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ) := ⟨k, hkRange⟩
    have hstruct := affineHighKPlatformEdge_structural (k := k) (by
      simpa [affineKBox] using! hkRange)
    have ha1 : 1 ≤ highKPlatformEdge .affine k := by
      have hkUpper := hkRange.2
      norm_num [affineKBox, highKPlatformEdge] at hkUpper ⊢
      linarith
    refine ⟨highKPlatformEdge .affine k,
      affineCrossingPair.xMinus kp, affineCrossingPair.xPlus kp,
      hstruct.1, ?_, ha1, ?_, ?_,
      affineCrossingPair_explicitCertificate kp, ?_⟩
    · simpa [highKPlatformEdge, affineHighKPlatformEdge] using! hstruct.2.1
    · simpa [highKPlatformEdge, affineHighKPlatformEdge] using! hstruct.2.2.1
    · simpa [highKPlatformEdge, affineHighKPlatformEdge] using! hstruct.2.2.2
    · exact Or.inl (haffine kp)
  · have hConstantLower : 21 / 10 < k := lt_of_not_ge hAffineUpper
    by_cases hConstantUpper : k ≤ 21 / 5
    · have hkRange : k ∈ Icc
          (constantKBox.lo : ℝ) (constantKBox.hi : ℝ) := by
        constructor
        · simpa [constantKBox] using! hConstantLower.le
        · simpa [constantKBox] using! hConstantUpper
      let kp : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ) :=
        ⟨k, hkRange⟩
      have hstruct := constantHighKPlatformEdge_structural (k := k) (by
        simpa [constantKBox] using! hkRange)
      have ha1 : 1 ≤ highKPlatformEdge .constant k := by
        norm_num [highKPlatformEdge]
      refine ⟨highKPlatformEdge .constant k,
        constantCrossingPair.xMinus kp, constantCrossingPair.xPlus kp,
        hstruct.1, ?_, ha1, ?_, ?_,
        constantCrossingPair_explicitCertificate kp, ?_⟩
      · norm_num [highKPlatformEdge]
      · norm_num [highKPlatformEdge]
      · simpa [highKPlatformEdge, constantHighKPlatformEdge] using! hstruct.2.2.2
      · exact Or.inr (Or.inl (hconstant kp))
    · exact hterminal k (lt_of_not_ge hConstantUpper)
theorem mainTheorem_of_completePlatformRegimeCertificates
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hconstant : HighKConstantGlobalCalibrationCertificate)
    (hterminalRatio : HighKTerminalRatioCover)
    (hterminalBase : HighKTerminalBaseCertificate)
    (hfiniteJump : PlatformResidualMaterialUniformFiniteJumpCertificate) :
    MainTheorem := by
  apply mainTheorem_of_explicitPlatformCover_and_uniformFiniteJump
  · exact highKExplicitPlatformCalibrationCover_of_regimes haffine hconstant
      (highKTerminalExplicitCalibrationCover_of_ratio_and_base
        hterminalRatio hterminalBase)
  · exact hfiniteJump
theorem mainTheorem_of_completePlatformRegimes
    (haffine : HighKAffineGlobalCalibrationCertificate)
    (hconstant : HighKConstantGlobalCalibrationCertificate)
    (hterminalRatio : HighKTerminalRatioCover)
    (hterminalBase : HighKTerminalBaseCertificate) :
    MainTheorem := by
  apply mainTheorem_of_explicitPlatformCover
  exact highKExplicitPlatformCalibrationCover_of_regimes haffine hconstant
    (highKTerminalExplicitCalibrationCover_of_ratio_and_base
      hterminalRatio hterminalBase)
end
end Erdos1038
end
section
namespace Erdos1038.HighKPlatformAffineTable
open Erdos1038 Set RatInterval
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformGlobalCrossingProbes
open Erdos1038.HighKPlatformGlobalCrossingCertificates
open Erdos1038.HighKPlatformAffineCell
open Erdos1038.HighKPlatformAffineTableData
set_option maxRecDepth 100000 in
theorem rawChecks (i : Fin cellCount) : RawChecks (data i) := by
  fin_cases i
  · exact Erdos1038.HighKPlatformAffineTableChunk0.raw_000
  · exact Erdos1038.HighKPlatformAffineTableChunk1.raw_001
  · exact Erdos1038.HighKPlatformAffineTableChunk2.raw_002
  · exact Erdos1038.HighKPlatformAffineTableChunk3.raw_003
  · exact Erdos1038.HighKPlatformAffineTableChunk4.raw_004
  · exact Erdos1038.HighKPlatformAffineTableChunk5.raw_005
  · exact Erdos1038.HighKPlatformAffineTableChunk6.raw_006
  · exact Erdos1038.HighKPlatformAffineTableChunk7.raw_007
  · exact Erdos1038.HighKPlatformAffineTableChunk8.raw_008
  · exact Erdos1038.HighKPlatformAffineTableChunk9.raw_009
  · exact Erdos1038.HighKPlatformAffineTableChunk10.raw_010
  · exact Erdos1038.HighKPlatformAffineTableChunk11.raw_011
  · exact Erdos1038.HighKPlatformAffineTableChunk12.raw_012
  · exact Erdos1038.HighKPlatformAffineTableChunk13.raw_013
  · exact Erdos1038.HighKPlatformAffineTableChunk14.raw_014
  · exact Erdos1038.HighKPlatformAffineTableChunk15.raw_015
  · exact Erdos1038.HighKPlatformAffineTableChunk16.raw_016
  · exact Erdos1038.HighKPlatformAffineTableChunk17.raw_017
  · exact Erdos1038.HighKPlatformAffineTableChunk18.raw_018
  · exact Erdos1038.HighKPlatformAffineTableChunk19.raw_019
  · exact Erdos1038.HighKPlatformAffineTableChunk20.raw_020
  · exact Erdos1038.HighKPlatformAffineTableChunk21.raw_021
  · exact Erdos1038.HighKPlatformAffineTableChunk22.raw_022
  · exact Erdos1038.HighKPlatformAffineTableChunk23.raw_023
  · exact Erdos1038.HighKPlatformAffineTableChunk24.raw_024
  · exact Erdos1038.HighKPlatformAffineTableChunk25.raw_025
  · exact Erdos1038.HighKPlatformAffineTableChunk26.raw_026
  · exact Erdos1038.HighKPlatformAffineTableChunk27.raw_027
  · exact Erdos1038.HighKPlatformAffineTableChunk28.raw_028
  · exact Erdos1038.HighKPlatformAffineTableChunk29.raw_029
  · exact Erdos1038.HighKPlatformAffineTableChunk30.raw_030
  · exact Erdos1038.HighKPlatformAffineTableChunk31.raw_031
  · exact Erdos1038.HighKPlatformAffineTableChunk32.raw_032
  · exact Erdos1038.HighKPlatformAffineTableChunk33.raw_033
  · exact Erdos1038.HighKPlatformAffineTableChunk34.raw_034
  · exact Erdos1038.HighKPlatformAffineTableChunk35.raw_035
  · exact Erdos1038.HighKPlatformAffineTableChunk36.raw_036
  · exact Erdos1038.HighKPlatformAffineTableChunk37.raw_037
  · exact Erdos1038.HighKPlatformAffineTableChunk38.raw_038
  · exact Erdos1038.HighKPlatformAffineTableChunk39.raw_039
  · exact Erdos1038.HighKPlatformAffineTableChunk40.raw_040
  · exact Erdos1038.HighKPlatformAffineTableChunk41.raw_041
  · exact Erdos1038.HighKPlatformAffineTableChunk42.raw_042
  · exact Erdos1038.HighKPlatformAffineTableChunk43.raw_043
  · exact Erdos1038.HighKPlatformAffineTableChunk44.raw_044
  · exact Erdos1038.HighKPlatformAffineTableChunk45.raw_045
  · exact Erdos1038.HighKPlatformAffineTableChunk46.raw_046
  · exact Erdos1038.HighKPlatformAffineTableChunk47.raw_047
  · exact Erdos1038.HighKPlatformAffineTableChunk48.raw_048
  · exact Erdos1038.HighKPlatformAffineTableChunk49.raw_049
  · exact Erdos1038.HighKPlatformAffineTableChunk50.raw_050
  · exact Erdos1038.HighKPlatformAffineTableChunk51.raw_051
  · exact Erdos1038.HighKPlatformAffineTableChunk52.raw_052
  · exact Erdos1038.HighKPlatformAffineTableChunk53.raw_053
  · exact Erdos1038.HighKPlatformAffineTableChunk54.raw_054
  · exact Erdos1038.HighKPlatformAffineTableChunk55.raw_055
  · exact Erdos1038.HighKPlatformAffineTableChunk56.raw_056
  · exact Erdos1038.HighKPlatformAffineTableChunk57.raw_057
  · exact Erdos1038.HighKPlatformAffineTableChunk58.raw_058
  · exact Erdos1038.HighKPlatformAffineTableChunk59.raw_059
  · exact Erdos1038.HighKPlatformAffineTableChunk60.raw_060
  · exact Erdos1038.HighKPlatformAffineTableChunk61.raw_061
  · exact Erdos1038.HighKPlatformAffineTableChunk62.raw_062
  · exact Erdos1038.HighKPlatformAffineTableChunk63.raw_063
  · exact Erdos1038.HighKPlatformAffineTableChunk64.raw_064
  · exact Erdos1038.HighKPlatformAffineTableChunk65.raw_065
  · exact Erdos1038.HighKPlatformAffineTableChunk66.raw_066
  · exact Erdos1038.HighKPlatformAffineTableChunk67.raw_067
  · exact Erdos1038.HighKPlatformAffineTableChunk68.raw_068
  · exact Erdos1038.HighKPlatformAffineTableChunk69.raw_069
  · exact Erdos1038.HighKPlatformAffineTableChunk70.raw_070
  · exact Erdos1038.HighKPlatformAffineTableChunk71.raw_071
  · exact Erdos1038.HighKPlatformAffineTableChunk72.raw_072
  · exact Erdos1038.HighKPlatformAffineTableChunk73.raw_073
  · exact Erdos1038.HighKPlatformAffineTableChunk74.raw_074
  · exact Erdos1038.HighKPlatformAffineTableChunk75.raw_075
  · exact Erdos1038.HighKPlatformAffineTableChunk76.raw_076
  · exact Erdos1038.HighKPlatformAffineTableChunk77.raw_077
  · exact Erdos1038.HighKPlatformAffineTableChunk78.raw_078
  · exact Erdos1038.HighKPlatformAffineTableChunk79.raw_079
  · exact Erdos1038.HighKPlatformAffineTableChunk80.raw_080
  · exact Erdos1038.HighKPlatformAffineTableChunk81.raw_081
  · exact Erdos1038.HighKPlatformAffineTableChunk82.raw_082
  · exact Erdos1038.HighKPlatformAffineTableChunk83.raw_083
  · exact Erdos1038.HighKPlatformAffineTableChunk84.raw_084
  · exact Erdos1038.HighKPlatformAffineTableChunk85.raw_085
  · exact Erdos1038.HighKPlatformAffineTableChunk86.raw_086
  · exact Erdos1038.HighKPlatformAffineTableChunk87.raw_087
  · exact Erdos1038.HighKPlatformAffineTableChunk88.raw_088
  · exact Erdos1038.HighKPlatformAffineTableChunk89.raw_089
  · exact Erdos1038.HighKPlatformAffineTableChunk90.raw_090
  · exact Erdos1038.HighKPlatformAffineTableChunk91.raw_091
  · exact Erdos1038.HighKPlatformAffineTableChunk92.raw_092
  · exact Erdos1038.HighKPlatformAffineTableChunk93.raw_093
  · exact Erdos1038.HighKPlatformAffineTableChunk94.raw_094
  · exact Erdos1038.HighKPlatformAffineTableChunk95.raw_095
  · exact Erdos1038.HighKPlatformAffineTableChunk96.raw_096
  · exact Erdos1038.HighKPlatformAffineTableChunk97.raw_097
  · exact Erdos1038.HighKPlatformAffineTableChunk98.raw_098
  · exact Erdos1038.HighKPlatformAffineTableChunk99.raw_099
  · exact Erdos1038.HighKPlatformAffineTableChunk100.raw_100
  · exact Erdos1038.HighKPlatformAffineTableChunk101.raw_101
  · exact Erdos1038.HighKPlatformAffineTableChunk102.raw_102
  · exact Erdos1038.HighKPlatformAffineTableChunk103.raw_103
  · exact Erdos1038.HighKPlatformAffineTableChunk104.raw_104
  · exact Erdos1038.HighKPlatformAffineTableChunk105.raw_105
  · exact Erdos1038.HighKPlatformAffineTableChunk106.raw_106
  · exact Erdos1038.HighKPlatformAffineTableChunk107.raw_107
  · exact Erdos1038.HighKPlatformAffineTableChunk108.raw_108
  · exact Erdos1038.HighKPlatformAffineTableChunk109.raw_109
  · exact Erdos1038.HighKPlatformAffineTableChunk110.raw_110
  · exact Erdos1038.HighKPlatformAffineTableChunk111.raw_111
  · exact Erdos1038.HighKPlatformAffineTableChunk112.raw_112
  · exact Erdos1038.HighKPlatformAffineTableChunk113.raw_113
  · exact Erdos1038.HighKPlatformAffineTableChunk114.raw_114
  · exact Erdos1038.HighKPlatformAffineTableChunk115.raw_115
  · exact Erdos1038.HighKPlatformAffineTableChunk116.raw_116
  · exact Erdos1038.HighKPlatformAffineTableChunk117.raw_117
  · exact Erdos1038.HighKPlatformAffineTableChunk118.raw_118
  · exact Erdos1038.HighKPlatformAffineTableChunk119.raw_119
  · exact Erdos1038.HighKPlatformAffineTableChunk120.raw_120
  · exact Erdos1038.HighKPlatformAffineTableChunk121.raw_121
  · exact Erdos1038.HighKPlatformAffineTableChunk122.raw_122
  · exact Erdos1038.HighKPlatformAffineTableChunk123.raw_123
  · exact Erdos1038.HighKPlatformAffineTableChunk124.raw_124
  · exact Erdos1038.HighKPlatformAffineTableChunk125.raw_125
  · exact Erdos1038.HighKPlatformAffineTableChunk126.raw_126
  · exact Erdos1038.HighKPlatformAffineTableChunk127.raw_127
  · exact Erdos1038.HighKPlatformAffineTableChunk128.raw_128
  · exact Erdos1038.HighKPlatformAffineTableChunk129.raw_129
  · exact Erdos1038.HighKPlatformAffineTableChunk130.raw_130
  · exact Erdos1038.HighKPlatformAffineTableChunk131.raw_131
  · exact Erdos1038.HighKPlatformAffineTableChunk132.raw_132
  · exact Erdos1038.HighKPlatformAffineTableChunk133.raw_133
  · exact Erdos1038.HighKPlatformAffineTableChunk134.raw_134
  · exact Erdos1038.HighKPlatformAffineTableChunk135.raw_135
  · exact Erdos1038.HighKPlatformAffineTableChunk136.raw_136
  · exact Erdos1038.HighKPlatformAffineTableChunk137.raw_137
  · exact Erdos1038.HighKPlatformAffineTableChunk138.raw_138
  · exact Erdos1038.HighKPlatformAffineTableChunk139.raw_139
  · exact Erdos1038.HighKPlatformAffineTableChunk140.raw_140
  · exact Erdos1038.HighKPlatformAffineTableChunk141.raw_141
  · exact Erdos1038.HighKPlatformAffineTableChunk142.raw_142
  · exact Erdos1038.HighKPlatformAffineTableChunk143.raw_143
  · exact Erdos1038.HighKPlatformAffineTableChunk144.raw_144
  · exact Erdos1038.HighKPlatformAffineTableChunk145.raw_145
  · exact Erdos1038.HighKPlatformAffineTableChunk146.raw_146
  · exact Erdos1038.HighKPlatformAffineTableChunk147.raw_147
  · exact Erdos1038.HighKPlatformAffineTableChunk148.raw_148
  · exact Erdos1038.HighKPlatformAffineTableChunk149.raw_149
  · exact Erdos1038.HighKPlatformAffineTableChunk150.raw_150
  · exact Erdos1038.HighKPlatformAffineTableChunk151.raw_151
  · exact Erdos1038.HighKPlatformAffineTableChunk152.raw_152
  · exact Erdos1038.HighKPlatformAffineTableChunk153.raw_153
  · exact Erdos1038.HighKPlatformAffineTableChunk154.raw_154
  · exact Erdos1038.HighKPlatformAffineTableChunk155.raw_155
  · exact Erdos1038.HighKPlatformAffineTableChunk156.raw_156
  · exact Erdos1038.HighKPlatformAffineTableChunk157.raw_157
  · exact Erdos1038.HighKPlatformAffineTableChunk158.raw_158
  · exact Erdos1038.HighKPlatformAffineTableChunk159.raw_159
  · exact Erdos1038.HighKPlatformAffineTableChunk160.raw_160
  · exact Erdos1038.HighKPlatformAffineTableChunk161.raw_161
  · exact Erdos1038.HighKPlatformAffineTableChunk162.raw_162
  · exact Erdos1038.HighKPlatformAffineTableChunk163.raw_163
  · exact Erdos1038.HighKPlatformAffineTableChunk164.raw_164
  · exact Erdos1038.HighKPlatformAffineTableChunk165.raw_165
  · exact Erdos1038.HighKPlatformAffineTableChunk166.raw_166
  · exact Erdos1038.HighKPlatformAffineTableChunk167.raw_167
  · exact Erdos1038.HighKPlatformAffineTableChunk168.raw_168
  · exact Erdos1038.HighKPlatformAffineTableChunk169.raw_169
  · exact Erdos1038.HighKPlatformAffineTableChunk170.raw_170
  · exact Erdos1038.HighKPlatformAffineTableChunk171.raw_171
  · exact Erdos1038.HighKPlatformAffineTableChunk172.raw_172
  · exact Erdos1038.HighKPlatformAffineTableChunk173.raw_173
  · exact Erdos1038.HighKPlatformAffineTableChunk174.raw_174
  · exact Erdos1038.HighKPlatformAffineTableChunk175.raw_175
  · exact Erdos1038.HighKPlatformAffineTableChunk176.raw_176
  · exact Erdos1038.HighKPlatformAffineTableChunk177.raw_177
  · exact Erdos1038.HighKPlatformAffineTableChunk178.raw_178
  · exact Erdos1038.HighKPlatformAffineTableChunk179.raw_179
  · exact Erdos1038.HighKPlatformAffineTableChunk180.raw_180
  · exact Erdos1038.HighKPlatformAffineTableChunk181.raw_181
  · exact Erdos1038.HighKPlatformAffineTableChunk182.raw_182
  · exact Erdos1038.HighKPlatformAffineTableChunk183.raw_183
  · exact Erdos1038.HighKPlatformAffineTableChunk184.raw_184
  · exact Erdos1038.HighKPlatformAffineTableChunk185.raw_185
  · exact Erdos1038.HighKPlatformAffineTableChunk186.raw_186
  · exact Erdos1038.HighKPlatformAffineTableChunk187.raw_187
  · exact Erdos1038.HighKPlatformAffineTableChunk188.raw_188
  · exact Erdos1038.HighKPlatformAffineTableChunk189.raw_189
  · exact Erdos1038.HighKPlatformAffineTableChunk190.raw_190
  · exact Erdos1038.HighKPlatformAffineTableChunk191.raw_191
  · exact Erdos1038.HighKPlatformAffineTableChunk192.raw_192
  · exact Erdos1038.HighKPlatformAffineTableChunk193.raw_193
  · exact Erdos1038.HighKPlatformAffineTableChunk194.raw_194
  · exact Erdos1038.HighKPlatformAffineTableChunk195.raw_195
  · exact Erdos1038.HighKPlatformAffineTableChunk196.raw_196
  · exact Erdos1038.HighKPlatformAffineTableChunk197.raw_197
  · exact Erdos1038.HighKPlatformAffineTableChunk198.raw_198
  · exact Erdos1038.HighKPlatformAffineTableChunk199.raw_199
  · exact Erdos1038.HighKPlatformAffineTableChunk200.raw_200
  · exact Erdos1038.HighKPlatformAffineTableChunk201.raw_201
  · exact Erdos1038.HighKPlatformAffineTableChunk202.raw_202
  · exact Erdos1038.HighKPlatformAffineTableChunk203.raw_203
  · exact Erdos1038.HighKPlatformAffineTableChunk204.raw_204
  · exact Erdos1038.HighKPlatformAffineTableChunk205.raw_205
  · exact Erdos1038.HighKPlatformAffineTableChunk206.raw_206
  · exact Erdos1038.HighKPlatformAffineTableChunk207.raw_207
  · exact Erdos1038.HighKPlatformAffineTableChunk208.raw_208
  · exact Erdos1038.HighKPlatformAffineTableChunk209.raw_209
  · exact Erdos1038.HighKPlatformAffineTableChunk210.raw_210
  · exact Erdos1038.HighKPlatformAffineTableChunk211.raw_211
  · exact Erdos1038.HighKPlatformAffineTableChunk212.raw_212
  · exact Erdos1038.HighKPlatformAffineTableChunk213.raw_213
  · exact Erdos1038.HighKPlatformAffineTableChunk214.raw_214
  · exact Erdos1038.HighKPlatformAffineTableChunk215.raw_215
  · exact Erdos1038.HighKPlatformAffineTableChunk216.raw_216
  · exact Erdos1038.HighKPlatformAffineTableChunk217.raw_217
  · exact Erdos1038.HighKPlatformAffineTableChunk218.raw_218
  · exact Erdos1038.HighKPlatformAffineTableChunk219.raw_219
  · exact Erdos1038.HighKPlatformAffineTableChunk220.raw_220
  · exact Erdos1038.HighKPlatformAffineTableChunk221.raw_221
  · exact Erdos1038.HighKPlatformAffineTableChunk222.raw_222
  · exact Erdos1038.HighKPlatformAffineTableChunk223.raw_223
  · exact Erdos1038.HighKPlatformAffineTableChunk224.raw_224
  · exact Erdos1038.HighKPlatformAffineTableChunk225.raw_225
  · exact Erdos1038.HighKPlatformAffineTableChunk226.raw_226
  · exact Erdos1038.HighKPlatformAffineTableChunk227.raw_227
  · exact Erdos1038.HighKPlatformAffineTableChunk228.raw_228
  · exact Erdos1038.HighKPlatformAffineTableChunk229.raw_229
  · exact Erdos1038.HighKPlatformAffineTableChunk230.raw_230
  · exact Erdos1038.HighKPlatformAffineTableChunk231.raw_231
  · exact Erdos1038.HighKPlatformAffineTableChunk232.raw_232
  · exact Erdos1038.HighKPlatformAffineTableChunk233.raw_233
  · exact Erdos1038.HighKPlatformAffineTableChunk234.raw_234
  · exact Erdos1038.HighKPlatformAffineTableChunk235.raw_235
  · exact Erdos1038.HighKPlatformAffineTableChunk236.raw_236
  · exact Erdos1038.HighKPlatformAffineTableChunk237.raw_237
  · exact Erdos1038.HighKPlatformAffineTableChunk238.raw_238
  · exact Erdos1038.HighKPlatformAffineTableChunk239.raw_239
  · exact Erdos1038.HighKPlatformAffineTableChunk240.raw_240
  · exact Erdos1038.HighKPlatformAffineTableChunk241.raw_241
  · exact Erdos1038.HighKPlatformAffineTableChunk242.raw_242
  · exact Erdos1038.HighKPlatformAffineTableChunk243.raw_243
  · exact Erdos1038.HighKPlatformAffineTableChunk244.raw_244
  · exact Erdos1038.HighKPlatformAffineTableChunk245.raw_245
  · exact Erdos1038.HighKPlatformAffineTableChunk246.raw_246
  · exact Erdos1038.HighKPlatformAffineTableChunk247.raw_247
  · exact Erdos1038.HighKPlatformAffineTableChunk248.raw_248
  · exact Erdos1038.HighKPlatformAffineTableChunk249.raw_249
  · exact Erdos1038.HighKPlatformAffineTableChunk250.raw_250
  · exact Erdos1038.HighKPlatformAffineTableChunk251.raw_251
  · exact Erdos1038.HighKPlatformAffineTableChunk252.raw_252
  · exact Erdos1038.HighKPlatformAffineTableChunk253.raw_253
  · exact Erdos1038.HighKPlatformAffineTableChunk254.raw_254
  · exact Erdos1038.HighKPlatformAffineTableChunk255.raw_255
  · exact Erdos1038.HighKPlatformAffineTableChunk256.raw_256
  · exact Erdos1038.HighKPlatformAffineTableChunk257.raw_257
  · exact Erdos1038.HighKPlatformAffineTableChunk258.raw_258
  · exact Erdos1038.HighKPlatformAffineTableChunk259.raw_259
  · exact Erdos1038.HighKPlatformAffineTableChunk260.raw_260
  · exact Erdos1038.HighKPlatformAffineTableChunk261.raw_261
  · exact Erdos1038.HighKPlatformAffineTableChunk262.raw_262
  · exact Erdos1038.HighKPlatformAffineTableChunk263.raw_263
set_option maxRecDepth 100000 in
theorem tableCovers {k : ℝ}
    (hk : k ∈ Icc (gridStart : ℝ) (gridEnd : ℝ)) :
    ∃ i : Fin cellCount,
      k ∈ Icc (gridKLo i : ℝ) (gridKHi i : ℝ) :=
  exists_gridCell hk
set_option maxRecDepth 100000 in
theorem L_mem_highKAffineEllBox :
    HighKPlatformAffineCell.ellBox.Contains Erdos1038.L := by
  simpa [HighKPlatformAffineCell.ellBox, RatInterval.Contains] using!
    And.intro Erdos1038.oneCut_global_certificate.2.2.2.2.1.le
      Erdos1038.oneCut_global_certificate.2.2.2.2.2.le
set_option maxRecDepth 100000 in
theorem affineCalibration_on_fullRange
    {ell : ℝ} (hell : HighKPlatformAffineCell.ellBox.Contains ell) :
    ∀ k : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
      PlatformAffineCalibration k (highKPlatformEdge .affine k)
        (affineCrossingPair.xMinus k) (affineCrossingPair.xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
          (affineCrossingPair.xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge .affine k)
          (affineCrossingPair.xPlus k))
        (platformEffectiveConstant ell k (highKPlatformEdge .affine k)
          (affineCrossingPair.xMinus k) (affineCrossingPair.xPlus k)
          (-1 / platformExteriorWx k (highKPlatformEdge .affine k)
            (affineCrossingPair.xMinus k))
          (1 / platformExteriorWx k (highKPlatformEdge .affine k)
            (affineCrossingPair.xPlus k))) := by
  intro k
  have hkGrid : (k : ℝ) ∈ Icc (gridStart : ℝ) (gridEnd : ℝ) := by
    simpa [gridStart, gridEnd, affineKBox] using! k.property
  obtain ⟨i, hi⟩ := tableCovers hkGrid
  let localK : Icc ((data i).kLo : ℝ) ((data i).kHi : ℝ) :=
    ⟨k, by simpa [data] using! hi⟩
  have h :=
    Erdos1038.HighKPlatformAffineCell.affineCalibration_along_globalCrossingPair
      (data i) (rawChecks i) hell localK
  simpa [localK] using! h
end Erdos1038.HighKPlatformAffineTable
namespace Erdos1038
set_option maxRecDepth 100000 in
theorem highKAffineGlobalCalibrationCertificate :
    HighKAffineGlobalCalibrationCertificate :=
  HighKPlatformAffineTable.affineCalibration_on_fullRange
    HighKPlatformAffineTable.L_mem_highKAffineEllBox
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
set_option maxHeartbeats 4000000 in
def terminalRaw (q z : ℝ) : ℝ :=
  1 - A q * (1 - q ^ 2) * z / ((1 - z) * (z - q ^ 2))
set_option maxHeartbeats 4000000 in
def terminalPlusWeight (q zp : ℝ) : ℝ :=
  -1 / terminalRaw q zp
set_option maxHeartbeats 4000000 in
def terminalMinusWeight (q zm : ℝ) : ℝ :=
  1 / terminalRaw q zm
set_option maxHeartbeats 4000000 in
def terminalP (q : ℝ) : ℝ :=
  (1 - A q) + 2 * q * A q / (1 + q)
set_option maxHeartbeats 4000000 in
def terminalScalarDenominator (q zp zm : ℝ) : ℝ :=
  2 * terminalP q *
    (terminalPlusWeight q zp + terminalMinusWeight q zm)
set_option maxHeartbeats 4000000 in
def terminalStableQmax (q : ℝ) : ℝ :=
  Real.pi * (1 - A q) / terminalP q
set_option maxHeartbeats 4000000 in
def terminalStableRratio (q zp zm : ℝ) : ℝ :=
  ((1 + q / zp) * terminalPlusWeight q zp +
      (1 + q / zm) * terminalMinusWeight q zm) /
    (2 * (terminalPlusWeight q zp + terminalMinusWeight q zm))
set_option maxHeartbeats 4000000 in
def terminalStableRmax (q zp zm : ℝ) : ℝ :=
  Real.pi * terminalStableRratio q zp zm
set_option maxHeartbeats 4000000 in
theorem four_mul_H_eq_two_sub_terminalPlatformEdge
    {q : ℝ} (hq : 0 < q) :
    4 * H q = 2 - terminalPlatformEdge q := by
  have hqneg : q ≠ -1 := by linarith
  have h := platformCapacity_positiveBufferDistanceLeft_s (q := q) hqneg
  rw [platformCapacity] at h
  change (2 - terminalPlatformEdge q) / 4 = H q at h
  linarith
set_option maxHeartbeats 4000000 in
theorem sqrt_terminalPlatformEdge
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Real.sqrt (terminalPlatformEdge q) = Real.sqrt 2 * s q := by
  have hs : 0 < s q := s_pos hq hq1
  rw [terminalPlatformEdge, positiveBufferDistanceLeft,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
    abs_of_pos hs]
set_option maxHeartbeats 4000000 in
theorem terminalRhoZero_eq_q
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (Real.sqrt 2 - Real.sqrt (terminalPlatformEdge q)) /
        (Real.sqrt 2 + Real.sqrt (terminalPlatformEdge q)) = q := by
  rw [sqrt_terminalPlatformEdge hq hq1, s]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hden : 1 + q ≠ 0 := by linarith
  field_simp [hsqrt.ne', hden]
  ring
set_option maxHeartbeats 4000000 in
theorem platformCrossingScale_terminal
    {q u : ℝ} (hq : 0 < q) (hu : 1 < u) :
    platformCrossingScale (terminalPlatformEdge q)
        (oneCutExteriorDistance q u) = H q * (u ^ 2 - 1) / u := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqneg : q ≠ -1 := by linarith
  have hu0 : u ≠ 0 := by linarith
  have hleft := positiveBufferDistanceLeft_sub_oneCutExteriorDistance
    hq0 hqneg hu0
  have hright := two_sub_oneCutExteriorDistance hq0 hqneg hu0
  have hH : 0 < H q := H_pos hq
  have hrhs : 0 < H q * (u ^ 2 - 1) / u := by
    apply div_pos
    · exact mul_pos hH (by nlinarith)
    · linarith
  rw [platformCrossingScale, terminalPlatformEdge, hleft, hright]
  rw [show
      (H q * (u - 1) ^ 2 / u) * (H q * (u + 1) ^ 2 / u) =
        (H q * (u ^ 2 - 1) / u) ^ 2 by ring]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hrhs]
set_option maxHeartbeats 4000000 in
theorem platformRho_terminal
    {q u : ℝ} (hq : 0 < q) (hu : 1 < u) :
    platformRho (terminalPlatformEdge q) (oneCutExteriorDistance q u) =
      1 / u := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqneg : q ≠ -1 := by linarith
  have hu0 : u ≠ 0 := by linarith
  have hleft := positiveBufferDistanceLeft_sub_oneCutExteriorDistance
    hq0 hqneg hu0
  have hright := two_sub_oneCutExteriorDistance hq0 hqneg hu0
  have hscale := platformCrossingScale_terminal hq hu
  have hH0 : H q ≠ 0 := (H_pos hq).ne'
  have hcenter :
      platformCenter (terminalPlatformEdge q) - oneCutExteriorDistance q u =
        H q * (u ^ 2 + 1) / u := by
    calc
      platformCenter (terminalPlatformEdge q) - oneCutExteriorDistance q u =
          ((positiveBufferDistanceLeft (s q) -
              oneCutExteriorDistance q u) +
            (2 - oneCutExteriorDistance q u)) / 2 := by
              unfold platformCenter terminalPlatformEdge
              ring
      _ = H q * (u ^ 2 + 1) / u := by
        rw [hleft, hright]
        ring
  have hradius : platformRadius (terminalPlatformEdge q) = 2 * H q := by
    unfold platformRadius
    nlinarith [four_mul_H_eq_two_sub_terminalPlatformEdge hq]
  rw [platformRho, hradius, hcenter, hscale]
  field_simp [hH0, hu0]
  ring
set_option maxHeartbeats 4000000 in
def terminalRawU (q u : ℝ) : ℝ :=
  1 - A q * (1 - q ^ 2) * u / ((1 - q * u) * (u - q))
set_option maxHeartbeats 4000000 in
theorem terminalRaw_mul (q u : ℝ) (hq : q ≠ 0) :
    terminalRaw q (q * u) = terminalRawU q u := by
  unfold terminalRaw terminalRawU
  field_simp [hq]
set_option maxHeartbeats 4000000 in
theorem platformExteriorWx_terminal
    {q u : ℝ} (hq : 0 < q) (hqs : q < qSoft) (hu : 1 < u)
    (huinv : u ≠ q⁻¹) :
    platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
        (oneCutExteriorDistance q u) =
      -terminalRawU q u /
        ((1 - A q) *
          platformCrossingScale (terminalPlatformEdge q)
            (oneCutExteriorDistance q u)) := by
  have hqdom : q ∈ Ioo (0 : ℝ) qCeiling :=
    q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hq0 : q ≠ 0 := hq.ne'
  have hqneg : q ≠ -1 := by linarith
  have hu0 : u ≠ 0 := by linarith
  have huq : u - q ≠ 0 := by linarith
  have hqu : 1 - q * u ≠ 0 := by
    intro hzero
    apply huinv
    rw [← one_div]
    apply (eq_div_iff hq0).2
    have hmul : q * u = 1 := by linarith
    simpa [mul_comm] using! hmul
  have hxFactor := oneCutExteriorDistance_factor hq0 hqneg hu0
  have hx0 : oneCutExteriorDistance q u ≠ 0 := by
    rw [hxFactor]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (H_pos hq).ne' huq) hqu)
      (mul_ne_zero hq0 hu0)
  have hscale := platformCrossingScale_terminal hq hu
  have hscale0 :
      platformCrossingScale (terminalPlatformEdge q)
        (oneCutExteriorDistance q u) ≠ 0 := by
    rw [hscale]
    exact div_ne_zero (mul_ne_zero (H_pos hq).ne' (by nlinarith)) hu0
  have hcorr : 1 - q * (1 / u) ≠ 0 := by
    rw [show 1 - q * (1 / u) = (u - q) / u by
      field_simp [hu0]]
    exact div_ne_zero huq hu0
  rw [platformExteriorWx_eq, terminalPlatformRatio,
    terminalRhoZero_eq_q hq hq1, platformRho_terminal hq hu]
  rw [hscale]
  unfold positiveBufferRatio terminalRawU
  field_simp [hx0, hscale0, hA.2.ne', hu0, hcorr, huq, hqu]
  rw [hxFactor]
  field_simp [hq0, hu0, huq, hqu, (H_pos hq).ne']
  have hA0 : 1 - A q ≠ 0 := by linarith [hA.2]
  have hu2 : -1 + u ^ 2 ≠ 0 := by nlinarith
  have hu2' : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hcombo : -1 + (A q - A q * u ^ 2) + u ^ 2 ≠ 0 := by
    rw [show -1 + (A q - A q * u ^ 2) + u ^ 2 =
      (1 - A q) * (u ^ 2 - 1) by ring]
    exact mul_ne_zero hA0 (by nlinarith)
  field_simp [hA0, hu2, hu2', hcombo, hqu]
  ring
set_option maxHeartbeats 4000000 in
theorem terminalRaw_plus_ne_zero
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalRaw q (zPlus q) ≠ 0 := by
  have hup := uPlus_spec hq hqs
  have hformula := platformExteriorWx_terminal hq hqs hup.1 hup.2.1.ne
  have hwx := (terminalPlatformXPlus_slope_pos hq hqs).ne'
  have hq0 := hq.ne'
  rw [zPlus, terminalRaw_mul q (uPlus q) hq0]
  intro hraw
  rw [hraw] at hformula
  simp only [neg_zero, zero_div] at hformula
  exact hwx hformula
set_option maxHeartbeats 4000000 in
theorem terminalRaw_minus_ne_zero
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalRaw q (zMinus q) ≠ 0 := by
  have hum := uMinus_spec hq hqs.le
  have hu1 : 1 < uMinus q :=
    (one_lt_inv_q hq (q_lt_one_of_pos_le_qSoft hq hqs.le)).trans hum.1
  have hformula := platformExteriorWx_terminal hq hqs hu1 hum.1.ne'
  have hwx := (terminalPlatformXMinus_slope_neg hq hqs).ne
  have hq0 := hq.ne'
  rw [zMinus, terminalRaw_mul q (uMinus q) hq0]
  intro hraw
  rw [hraw] at hformula
  simp only [neg_zero, zero_div] at hformula
  exact hwx hformula
set_option maxHeartbeats 4000000 in
theorem terminalPlatformSigmaPlus_eq_weight
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalPlatformSigmaPlus q =
      (1 - A q) *
        platformCrossingScale (terminalPlatformEdge q)
          (terminalPlatformXPlus q) * terminalPlusWeight q (zPlus q) := by
  have hup := uPlus_spec hq hqs
  have hformula := platformExteriorWx_terminal hq hqs hup.1 hup.2.1.ne
  have hq0 := hq.ne'
  change 1 / platformExteriorWx (terminalPlatformRatio q)
      (terminalPlatformEdge q) (oneCutExteriorDistance q (uPlus q)) = _
  rw [hformula, ← terminalRaw_mul q (uPlus q) hq0]
  rw [show zPlus q = q * uPlus q by rfl]
  simp only [terminalPlatformXPlus]
  unfold terminalPlusWeight
  field_simp [terminalRaw_plus_ne_zero hq hqs]
set_option maxHeartbeats 4000000 in
theorem terminalPlatformSigmaMinus_eq_weight
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalPlatformSigmaMinus q =
      (1 - A q) *
        platformCrossingScale (terminalPlatformEdge q)
          (terminalPlatformXMinus q) * terminalMinusWeight q (zMinus q) := by
  have hum := uMinus_spec hq hqs.le
  have hu1 : 1 < uMinus q :=
    (one_lt_inv_q hq (q_lt_one_of_pos_le_qSoft hq hqs.le)).trans hum.1
  have hformula := platformExteriorWx_terminal hq hqs hu1 hum.1.ne'
  have hq0 := hq.ne'
  change -1 / platformExteriorWx (terminalPlatformRatio q)
      (terminalPlatformEdge q) (oneCutExteriorDistance q (uMinus q)) = _
  rw [hformula, ← terminalRaw_mul q (uMinus q) hq0]
  rw [show zMinus q = q * uMinus q by rfl]
  simp only [terminalPlatformXMinus]
  unfold terminalMinusWeight
  field_simp [terminalRaw_minus_ne_zero hq hqs]
set_option maxHeartbeats 4000000 in
theorem sqrt_two_mul_terminalPlatformEdge
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    Real.sqrt (2 * terminalPlatformEdge q) = 2 * s q := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hs := s_pos hq hq1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_terminalPlatformEdge hq hq1]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
set_option maxHeartbeats 4000000 in
theorem platformAPi_terminal_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q) =
      terminalP q / (1 - A q) := by
  have hA := A_mem_Ioo_of_mem_Ioo
    (q_mem_Ioo_of_pos_le_qSoft hq hqs.le)
  have hA0 : 1 - A q ≠ 0 := by linarith [hA.2]
  have hqden : 1 + q ≠ 0 := by linarith
  rw [platformAPi, platformAngularDensity, platformAngularDistance_pi,
    platformDensityCoefficient, sqrt_two_mul_terminalPlatformEdge hq hqs]
  unfold terminalPlatformRatio positiveBufferRatio terminalP s
  field_simp [hA0, hqden]
  ring
set_option maxHeartbeats 4000000 in
private theorem crossingScale_sq_div_left
    {a x : ℝ} (hx : x < a) (ha2 : a < 2) :
    platformCrossingScale a x ^ 2 / (a - x) = 2 - x := by
  rw [platformCrossingScale_sq hx ha2]
  field_simp [(sub_pos.mpr hx).ne']
set_option maxHeartbeats 4000000 in
private theorem crossingScale_sq_div_right
    {a x : ℝ} (hx : x < a) (ha2 : a < 2) :
    platformCrossingScale a x ^ 2 / (2 - x) = a - x := by
  rw [platformCrossingScale_sq hx ha2]
  field_simp [(sub_pos.mpr (hx.trans ha2)).ne']
set_option maxHeartbeats 4000000 in
theorem terminal_two_sub_x_sub_scale
    {q u : ℝ} (hq : 0 < q) (hu : 1 < u) :
    2 - oneCutExteriorDistance q u -
        platformCrossingScale (terminalPlatformEdge q)
          (oneCutExteriorDistance q u) =
      2 * H q * (1 + 1 / u) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqneg : q ≠ -1 := by linarith
  have hu0 : u ≠ 0 := by linarith
  rw [two_sub_oneCutExteriorDistance hq0 hqneg hu0,
    platformCrossingScale_terminal hq hu]
  field_simp [hu0]
  ring
set_option maxHeartbeats 4000000 in
theorem platformBPi_terminal_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformBPi (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) =
      4 * H q * (1 - A q) *
        (terminalPlusWeight q (zPlus q) +
          terminalMinusWeight q (zMinus q)) := by
  have hp := terminalPlatform_parameters hq hqs
  have hb := terminalPlatform_crossing_bounds hq hqs
  have hxm : terminalPlatformXMinus q < terminalPlatformEdge q :=
    hb.1.trans hp.2.1
  have hxp : terminalPlatformXPlus q < terminalPlatformEdge q := hb.2.2.2
  have ha2 : terminalPlatformEdge q < 2 := hp.2.2.1
  have hmLeft :
      (1 - A q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q) *
            terminalMinusWeight q (zMinus q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q) /
          (terminalPlatformEdge q - terminalPlatformXMinus q) =
        (1 - A q) * terminalMinusWeight q (zMinus q) *
          (2 - terminalPlatformXMinus q) := by
    calc
      _ = (1 - A q) * terminalMinusWeight q (zMinus q) *
          (platformCrossingScale (terminalPlatformEdge q)
            (terminalPlatformXMinus q) ^ 2 /
              (terminalPlatformEdge q - terminalPlatformXMinus q)) := by ring
      _ = _ := by rw [crossingScale_sq_div_left hxm ha2]
  have hpLeft :
      (1 - A q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q) *
            terminalPlusWeight q (zPlus q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q) /
          (terminalPlatformEdge q - terminalPlatformXPlus q) =
        (1 - A q) * terminalPlusWeight q (zPlus q) *
          (2 - terminalPlatformXPlus q) := by
    calc
      _ = (1 - A q) * terminalPlusWeight q (zPlus q) *
          (platformCrossingScale (terminalPlatformEdge q)
            (terminalPlatformXPlus q) ^ 2 /
              (terminalPlatformEdge q - terminalPlatformXPlus q)) := by ring
      _ = _ := by rw [crossingScale_sq_div_left hxp ha2]
  have hmRight :
      (1 - A q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q) *
            terminalMinusWeight q (zMinus q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q) /
          (2 - terminalPlatformXMinus q) =
        (1 - A q) * terminalMinusWeight q (zMinus q) *
          (terminalPlatformEdge q - terminalPlatformXMinus q) := by
    calc
      _ = (1 - A q) * terminalMinusWeight q (zMinus q) *
          (platformCrossingScale (terminalPlatformEdge q)
            (terminalPlatformXMinus q) ^ 2 /
              (2 - terminalPlatformXMinus q)) := by ring
      _ = _ := by rw [crossingScale_sq_div_right hxm ha2]
  have hpRight :
      (1 - A q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q) *
            terminalPlusWeight q (zPlus q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q) /
          (2 - terminalPlatformXPlus q) =
        (1 - A q) * terminalPlusWeight q (zPlus q) *
          (terminalPlatformEdge q - terminalPlatformXPlus q) := by
    calc
      _ = (1 - A q) * terminalPlusWeight q (zPlus q) *
          (platformCrossingScale (terminalPlatformEdge q)
            (terminalPlatformXPlus q) ^ 2 /
              (2 - terminalPlatformXPlus q)) := by ring
      _ = _ := by rw [crossingScale_sq_div_right hxp ha2]
  rw [platformBPi, platformAngularAdjointDensity,
    platformAngularDistance_pi, adjointNumerator, adjointNormalization,
    terminalPlatformSigmaMinus_eq_weight hq hqs,
    terminalPlatformSigmaPlus_eq_weight hq hqs]
  rw [hmLeft, hpLeft, hmRight, hpRight]
  rw [four_mul_H_eq_two_sub_terminalPlatformEdge hq]
  ring
set_option maxHeartbeats 4000000 in
theorem platformAdjointMass_terminal_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformAdjointMass (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) =
      2 * H q * (1 - A q) *
        ((1 + q / zPlus q) * terminalPlusWeight q (zPlus q) +
          (1 + q / zMinus q) * terminalMinusWeight q (zMinus q)) := by
  have hp := terminalPlatform_parameters hq hqs
  have hb := terminalPlatform_crossing_bounds hq hqs
  have hxm : terminalPlatformXMinus q < terminalPlatformEdge q :=
    hb.1.trans hp.2.1
  have hxp : terminalPlatformXPlus q < terminalPlatformEdge q := hb.2.2.2
  have ha2 : terminalPlatformEdge q < 2 := hp.2.2.1
  have hup := uPlus_spec hq hqs
  have hum := uMinus_spec hq hqs.le
  have hu1 : 1 < uMinus q :=
    (one_lt_inv_q hq (q_lt_one_of_pos_le_qSoft hq hqs.le)).trans hum.1
  have hmLeft :
      (1 - A q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q) *
            terminalMinusWeight q (zMinus q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q) /
          (terminalPlatformEdge q - terminalPlatformXMinus q) =
        (1 - A q) * terminalMinusWeight q (zMinus q) *
          (2 - terminalPlatformXMinus q) := by
    calc
      _ = (1 - A q) * terminalMinusWeight q (zMinus q) *
          (platformCrossingScale (terminalPlatformEdge q)
            (terminalPlatformXMinus q) ^ 2 /
              (terminalPlatformEdge q - terminalPlatformXMinus q)) := by ring
      _ = _ := by rw [crossingScale_sq_div_left hxm ha2]
  have hpLeft :
      (1 - A q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q) *
            terminalPlusWeight q (zPlus q) *
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q) /
          (terminalPlatformEdge q - terminalPlatformXPlus q) =
        (1 - A q) * terminalPlusWeight q (zPlus q) *
          (2 - terminalPlatformXPlus q) := by
    calc
      _ = (1 - A q) * terminalPlusWeight q (zPlus q) *
          (platformCrossingScale (terminalPlatformEdge q)
            (terminalPlatformXPlus q) ^ 2 /
              (terminalPlatformEdge q - terminalPlatformXPlus q)) := by ring
      _ = _ := by rw [crossingScale_sq_div_left hxp ha2]
  rw [platformAdjointMass, adjointNormalization,
    terminalPlatformSigmaMinus_eq_weight hq hqs,
    terminalPlatformSigmaPlus_eq_weight hq hqs]
  rw [hmLeft, hpLeft]
  have hmDiff : 2 - terminalPlatformXMinus q -
      platformCrossingScale (terminalPlatformEdge q)
        (terminalPlatformXMinus q) =
        2 * H q * (1 + 1 / uMinus q) := by
    simpa [terminalPlatformXMinus] using!
      terminal_two_sub_x_sub_scale hq hu1
  have hpDiff : 2 - terminalPlatformXPlus q -
      platformCrossingScale (terminalPlatformEdge q)
        (terminalPlatformXPlus q) =
        2 * H q * (1 + 1 / uPlus q) := by
    simpa [terminalPlatformXPlus] using!
      terminal_two_sub_x_sub_scale hq hup.1
  have hzp : zPlus q = q * uPlus q := rfl
  have hzm : zMinus q = q * uMinus q := rfl
  calc
    _ = (1 - A q) * terminalMinusWeight q (zMinus q) *
          (2 - terminalPlatformXMinus q -
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXMinus q)) +
        (1 - A q) * terminalPlusWeight q (zPlus q) *
          (2 - terminalPlatformXPlus q -
            platformCrossingScale (terminalPlatformEdge q)
              (terminalPlatformXPlus q)) := by ring
    _ = (1 - A q) * terminalMinusWeight q (zMinus q) *
          (2 * H q * (1 + 1 / uMinus q)) +
        (1 - A q) * terminalPlusWeight q (zPlus q) *
          (2 * H q * (1 + 1 / uPlus q)) := by rw [hmDiff, hpDiff]
    _ = _ := by
      rw [hzp, hzm]
      field_simp [hq.ne', (by linarith [hup.1] : uPlus q ≠ 0),
        (by linarith [hu1] : uMinus q ≠ 0)]
      ring
set_option maxHeartbeats 4000000 in
theorem terminalP_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < terminalP q := by
  have hA := A_mem_Ioo_of_mem_Ioo
    (q_mem_Ioo_of_pos_le_qSoft hq hqs.le)
  have hden : 0 < 1 + q := by linarith
  unfold terminalP
  have hfirst : 0 < 1 - A q := sub_pos.mpr hA.2
  have hsecond : 0 < 2 * q * A q / (1 + q) :=
    div_pos (mul_pos (mul_pos (by norm_num) hq) hA.1) hden
  linarith
set_option maxHeartbeats 4000000 in
theorem terminalWeightSum_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < terminalPlusWeight q (zPlus q) +
      terminalMinusWeight q (zMinus q) := by
  have hp := terminalPlatform_parameters hq hqs
  have hb := terminalPlatform_crossing_bounds hq hqs
  have hbpi : 0 < platformBPi (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) :=
    platformBPi_pos (hb.1.trans hp.2.1) hb.2.2.2
      (terminalPlatformSigmaMinus_pos hq hqs)
      (terminalPlatformSigmaPlus_pos hq hqs) hp.2.2.1
  rw [platformBPi_terminal_eq hq hqs] at hbpi
  have hA := A_mem_Ioo_of_mem_Ioo
    (q_mem_Ioo_of_pos_le_qSoft hq hqs.le)
  have hcoef : 0 < 4 * H q * (1 - A q) :=
    mul_pos (mul_pos (by norm_num) (H_pos hq)) (sub_pos.mpr hA.2)
  rcases mul_pos_iff.mp hbpi with hpos | hneg
  · exact hpos.2
  · exact (lt_asymm hcoef hneg.1).elim
set_option maxHeartbeats 4000000 in
theorem terminalScalarDenominator_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < terminalScalarDenominator q (zPlus q) (zMinus q) := by
  unfold terminalScalarDenominator
  positivity [terminalP_pos hq hqs, terminalWeightSum_pos hq hqs]
set_option maxHeartbeats 4000000 in
theorem platformReferenceCircleRadiusCap_terminal_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformReferenceCircleRadiusCap
        (terminalPlatformRatio q) (terminalPlatformEdge q) =
      terminalStableQmax q := by
  have hA := A_mem_Ioo_of_mem_Ioo
    (q_mem_Ioo_of_pos_le_qSoft hq hqs.le)
  have hA0 : 1 - A q ≠ 0 := by linarith [hA.2]
  have hP0 := (terminalP_pos hq hqs).ne'
  unfold platformReferenceCircleRadiusCap terminalStableQmax
  rw [platformAPi_terminal_eq hq hqs]
  field_simp [hA0, hP0]
set_option maxHeartbeats 4000000 in
theorem platformAdjointCircleRadiusCap_terminal_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformAdjointCircleRadiusCap (terminalPlatformEdge q)
        (terminalPlatformXMinus q) (terminalPlatformXPlus q)
        (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) =
      terminalStableRmax q (zPlus q) (zMinus q) := by
  have hA := A_mem_Ioo_of_mem_Ioo
    (q_mem_Ioo_of_pos_le_qSoft hq hqs.le)
  have hA0 : 1 - A q ≠ 0 := by linarith [hA.2]
  have hH0 := (H_pos hq).ne'
  have hsum0 := (terminalWeightSum_pos hq hqs).ne'
  unfold platformAdjointCircleRadiusCap terminalStableRmax
    terminalStableRratio
  rw [platformAdjointMass_terminal_eq hq hqs,
    platformBPi_terminal_eq hq hqs]
  field_simp [hA0, hH0, hsum0]
  ring
set_option maxHeartbeats 4000000 in
theorem terminalPrefactorArgument_eq_inv
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    2 * platformCapacity (terminalPlatformEdge q) /
        (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q) *
          platformBPi (terminalPlatformEdge q)
            (terminalPlatformXMinus q) (terminalPlatformXPlus q)
            (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q)) =
      (terminalScalarDenominator q (zPlus q) (zMinus q))⁻¹ := by
  have hqneg : q ≠ -1 := by linarith
  have hA := A_mem_Ioo_of_mem_Ioo
    (q_mem_Ioo_of_pos_le_qSoft hq hqs.le)
  have hA0 : 1 - A q ≠ 0 := by linarith [hA.2]
  have hH0 := (H_pos hq).ne'
  have hP0 := (terminalP_pos hq hqs).ne'
  have hsum0 := (terminalWeightSum_pos hq hqs).ne'
  have hcap : platformCapacity (terminalPlatformEdge q) = H q := by
    simpa [terminalPlatformEdge] using!
      platformCapacity_positiveBufferDistanceLeft_s hqneg
  rw [hcap, platformAPi_terminal_eq hq hqs,
    platformBPi_terminal_eq hq hqs]
  unfold terminalScalarDenominator
  field_simp [hA0, hH0, hP0, hsum0]
  ring
set_option maxHeartbeats 4000000 in
theorem terminalPrefactor_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    Real.log
        (2 * platformCapacity (terminalPlatformEdge q) /
          (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q) *
            platformBPi (terminalPlatformEdge q)
              (terminalPlatformXMinus q) (terminalPlatformXPlus q)
              (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))) =
      -Real.log (terminalScalarDenominator q (zPlus q) (zMinus q)) := by
  rw [terminalPrefactorArgument_eq_inv hq hqs, Real.log_inv]
set_option maxHeartbeats 4000000 in
theorem terminalCircleRectangleBase_eq
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    circleRectangleBase
        (platformCapacity (terminalPlatformEdge q))
        (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformBPi (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
        (platformReferenceCircleRadiusCap
          (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformAdjointCircleRadiusCap (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q)) =
      -Real.log (terminalScalarDenominator q (zPlus q) (zMinus q)) +
        circleCorrection (terminalStableQmax q) +
        circleCorrection (terminalStableRmax q (zPlus q) (zMinus q)) := by
  unfold circleRectangleBase
  rw [terminalPrefactor_eq hq hqs,
    platformReferenceCircleRadiusCap_terminal_eq hq hqs,
    platformAdjointCircleRadiusCap_terminal_eq hq hqs]
set_option maxHeartbeats 4000000 in
theorem terminalStableQmax_mem_Ioc
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalStableQmax q ∈ Ioc 0 Real.pi := by
  have hp := terminalPlatform_parameters hq hqs
  have hapi : 0 < platformAPi
      (terminalPlatformRatio q) (terminalPlatformEdge q) :=
    platformAPi_pos hp.1 hp.2.1 hp.2.2.1.le
  rw [← platformReferenceCircleRadiusCap_terminal_eq hq hqs]
  constructor
  · unfold platformReferenceCircleRadiusCap
    exact div_pos Real.pi_pos hapi
  · unfold platformReferenceCircleRadiusCap
    rw [div_le_iff₀ hapi]
    nlinarith [one_le_platformAPi hp.1 hp.2.1 hp.2.2.1.le,
      Real.pi_pos]
set_option maxHeartbeats 4000000 in
theorem terminalStableRmax_mem_Ioc
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalStableRmax q (zPlus q) (zMinus q) ∈ Ioc 0 Real.pi := by
  have hp := terminalPlatform_parameters hq hqs
  have hb := terminalPlatform_crossing_bounds hq hqs
  have hxm : terminalPlatformXMinus q < terminalPlatformEdge q :=
    hb.1.trans hp.2.1
  have hxp : terminalPlatformXPlus q < terminalPlatformEdge q := hb.2.2.2
  have hsm := terminalPlatformSigmaMinus_pos hq hqs
  have hsp := terminalPlatformSigmaPlus_pos hq hqs
  have hbpi : 0 < platformBPi (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) :=
    platformBPi_pos hxm hxp hsm hsp hp.2.2.1
  have hmass : 0 < platformAdjointMass (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q)
      (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q) :=
    platformAdjointMass_pos hxm hxp hsm hsp hp.2.2.1
  rw [← platformAdjointCircleRadiusCap_terminal_eq hq hqs]
  constructor
  · unfold platformAdjointCircleRadiusCap
    exact div_pos (mul_pos Real.pi_pos hmass) hbpi
  · have hfull := platformAdjointCircleRadius_mem_Icc
      hxm hxp hsm hsp hp.2.2.1
      (show (0 : ℝ) ≤ 0 by rfl) Real.pi_pos.le le_rfl
    rw [platformAdjointCircleRadius,
      integral_platformNormalizedAdjointDensity hxm hxp hp.2.2.1] at hfull
    simpa only [platformAdjointCircleRadiusCap] using! hfull.2
set_option maxHeartbeats 4000000 in
theorem terminalCircleRectangleBase_pos_of_denominator_lt_one
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hD : terminalScalarDenominator q (zPlus q) (zMinus q) < 1) :
    0 < circleRectangleBase
        (platformCapacity (terminalPlatformEdge q))
        (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformBPi (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
        (platformReferenceCircleRadiusCap
          (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformAdjointCircleRadiusCap (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q)) := by
  rw [terminalCircleRectangleBase_eq hq hqs]
  have hlog : Real.log
      (terminalScalarDenominator q (zPlus q) (zMinus q)) < 0 :=
    Real.log_neg (terminalScalarDenominator_pos hq hqs) hD
  have hqmax := terminalStableQmax_mem_Ioc hq hqs
  have hrmax := terminalStableRmax_mem_Ioc hq hqs
  have hqcorrection := circleCorrection_nonneg hqmax.1 hqmax.2
  have hrcorrection := circleCorrection_nonneg hrmax.1 hrmax.2
  linarith
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open HighKIntervalExpr
open OneCutTailCertificate
namespace HighKTerminalFormula
set_option maxHeartbeats 4000000 in
abbrev E := HighKIntervalExpr 5
set_option maxHeartbeats 4000000 in
def e0 : E := .rat 0
set_option maxHeartbeats 4000000 in
def e1 : E := .rat 1
set_option maxHeartbeats 4000000 in
def e2 : E := .rat 2
set_option maxHeartbeats 4000000 in
def rE : E := .var 0
set_option maxHeartbeats 4000000 in
def qE : E := .var 1
set_option maxHeartbeats 4000000 in
def zpE : E := .var 2
set_option maxHeartbeats 4000000 in
def zmE : E := .var 3
set_option maxHeartbeats 4000000 in
def piE : E := .var 4
set_option maxHeartbeats 4000000 in
def dE (logTerms : ℕ) : E :=
  .log logTerms (.div e2 (.sq (.add e1 qE)))
set_option maxHeartbeats 4000000 in
def alphaE (logTerms : ℕ) : E :=
  .sub e1 (.mul rE (dE logTerms))
set_option maxHeartbeats 4000000 in
def rawE (logTerms : ℕ) (z : E) : E :=
  .sub e1
    (.div
      (.mul (.mul (alphaE logTerms) (.sub e1 (.sq qE))) z)
      (.mul (.sub e1 z) (.sub z (.sq qE))))
set_option maxHeartbeats 4000000 in
def plusWeightE (logTerms : ℕ) : E :=
  .neg (.inv (rawE logTerms zpE))
set_option maxHeartbeats 4000000 in
def minusWeightE (logTerms : ℕ) : E :=
  .inv (rawE logTerms zmE)
set_option maxHeartbeats 4000000 in
def pE (logTerms : ℕ) : E :=
  .add (.sub e1 (alphaE logTerms))
    (.div (.mul (.mul e2 qE) (alphaE logTerms)) (.add e1 qE))
set_option maxHeartbeats 4000000 in
def denominatorE (logTerms : ℕ) : E :=
  .mul (.mul e2 (pE logTerms))
    (.add (plusWeightE logTerms) (minusWeightE logTerms))
set_option maxHeartbeats 4000000 in
def qmaxE (logTerms : ℕ) : E :=
  .div (.mul piE (.sub e1 (alphaE logTerms))) (pE logTerms)
set_option maxHeartbeats 4000000 in
def rratioE (logTerms : ℕ) : E :=
  .div
    (.add
      (.mul (.add e1 (.div qE zpE)) (plusWeightE logTerms))
      (.mul (.add e1 (.div qE zmE)) (minusWeightE logTerms)))
    (.mul e2 (.add (plusWeightE logTerms) (minusWeightE logTerms)))
set_option maxHeartbeats 4000000 in
def rmaxE (logTerms : ℕ) : E :=
  .mul piE (rratioE logTerms)
set_option maxHeartbeats 4000000 in
def rectangleBaseLowerE (logTerms trigDoubles fourierTerms : ℕ)
    (qCap rCap : Rat) : E :=
  .add
    (.add (.neg (.log logTerms (denominatorE logTerms)))
      (circleCorrectionLowerE logTerms trigDoubles fourierTerms
        (.rat qCap) piE))
    (circleCorrectionLowerE logTerms trigDoubles fourierTerms
      (.rat rCap) piE)
set_option maxHeartbeats 4000000 in
def actualValues (q : ℝ) : Fin 5 → ℝ :=
  ![tailRReal q, q, zPlus q, zMinus q, Real.pi]
set_option maxHeartbeats 4000000 in
@[simp] theorem actualValues_zero (q : ℝ) :
    actualValues q (0 : Fin 5) = tailRReal q := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem actualValues_one (q : ℝ) :
    actualValues q (1 : Fin 5) = q := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem actualValues_two (q : ℝ) :
    actualValues q (2 : Fin 5) = zPlus q := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem actualValues_three (q : ℝ) :
    actualValues q (3 : Fin 5) = zMinus q := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem actualValues_four (q : ℝ) :
    actualValues q (4 : Fin 5) = Real.pi := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem dE_eval (v : Fin 5 → ℝ) (logTerms : ℕ) :
    evalReal v (dE logTerms) = scaledD (v 1) := by
  simp only [dE, HighKIntervalExpr.div, HighKIntervalExpr.sq,
    HighKIntervalExpr.evalReal, e1, e2, qE, scaledD]
  congr 1
  ring
set_option maxHeartbeats 4000000 in
theorem alphaE_eval_actual {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (logTerms : ℕ) :
    evalReal (actualValues q) (alphaE logTerms) = A q := by
  simp only [alphaE, HighKIntervalExpr.sub, HighKIntervalExpr.evalReal,
    e1, rE, dE_eval, actualValues_zero, actualValues_one]
  norm_num at ⊢
  rw [show 1 + -(tailRReal q * scaledD q) =
    1 - tailRReal q * scaledD q by ring]
  rw [← tailDReal_eq_scaledD hq]
  exact tailAReal_eq_A hq hq1
set_option maxHeartbeats 4000000 in
@[simp] theorem rawE_eval_actual {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (logTerms : ℕ) (z : E) :
    evalReal (actualValues q) (rawE logTerms z) =
      terminalRaw q (evalReal (actualValues q) z) := by
  unfold rawE terminalRaw
  simp only [HighKIntervalExpr.sub, HighKIntervalExpr.div,
    HighKIntervalExpr.sq, HighKIntervalExpr.evalReal, e1, qE]
  rw [alphaE_eval_actual hq hq1 logTerms]
  simp only [actualValues_one]
  ring
set_option maxHeartbeats 4000000 in
@[simp] theorem plusWeightE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (plusWeightE logTerms) =
      terminalPlusWeight q (zPlus q) := by
  unfold plusWeightE terminalPlusWeight
  simp only [HighKIntervalExpr.evalReal]
  rw [rawE_eval_actual hq hq1 logTerms]
  simp only [zpE, HighKIntervalExpr.evalReal, actualValues_two]
  ring
set_option maxHeartbeats 4000000 in
@[simp] theorem minusWeightE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (minusWeightE logTerms) =
      terminalMinusWeight q (zMinus q) := by
  unfold minusWeightE terminalMinusWeight
  simp only [HighKIntervalExpr.evalReal]
  rw [rawE_eval_actual hq hq1 logTerms]
  simp only [zmE, HighKIntervalExpr.evalReal, actualValues_three]
  rw [one_div]
set_option maxHeartbeats 4000000 in
@[simp] theorem pE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (pE logTerms) = terminalP q := by
  unfold pE terminalP
  simp only [HighKIntervalExpr.sub, HighKIntervalExpr.div,
    HighKIntervalExpr.evalReal, e1, e2, qE]
  rw [alphaE_eval_actual hq hq1 logTerms]
  simp only [actualValues_one]
  ring
set_option maxHeartbeats 4000000 in
@[simp] theorem denominatorE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (denominatorE logTerms) =
      terminalScalarDenominator q (zPlus q) (zMinus q) := by
  unfold denominatorE terminalScalarDenominator
  simp only [HighKIntervalExpr.evalReal, e2]
  rw [pE_eval_actual hq hq1 logTerms,
    plusWeightE_eval_actual hq hq1 logTerms,
    minusWeightE_eval_actual hq hq1 logTerms]
  norm_num [e2]
set_option maxHeartbeats 4000000 in
@[simp] theorem qmaxE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (qmaxE logTerms) = terminalStableQmax q := by
  unfold qmaxE terminalStableQmax
  simp only [HighKIntervalExpr.sub, HighKIntervalExpr.div,
    HighKIntervalExpr.evalReal, e1, piE]
  rw [alphaE_eval_actual hq hq1 logTerms,
    pE_eval_actual hq hq1 logTerms]
  simp only [actualValues_four]
  ring
set_option maxHeartbeats 4000000 in
@[simp] theorem rratioE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (rratioE logTerms) =
      terminalStableRratio q (zPlus q) (zMinus q) := by
  unfold rratioE terminalStableRratio
  simp only [HighKIntervalExpr.div, HighKIntervalExpr.evalReal,
    e1, e2, qE, zpE, zmE]
  rw [plusWeightE_eval_actual hq hq1 logTerms,
    minusWeightE_eval_actual hq hq1 logTerms]
  simp only [actualValues_one, actualValues_two, actualValues_three]
  ring
set_option maxHeartbeats 4000000 in
@[simp] theorem rmaxE_eval_actual {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (logTerms : ℕ) :
    evalReal (actualValues q) (rmaxE logTerms) =
      terminalStableRmax q (zPlus q) (zMinus q) := by
  unfold rmaxE terminalStableRmax
  simp only [HighKIntervalExpr.evalReal, piE]
  rw [rratioE_eval_actual hq hq1 logTerms]
  simp only [actualValues_four]
set_option maxHeartbeats 4000000 in
def rootTerms : ℕ := 20
set_option maxHeartbeats 4000000 in
def logTerms : ℕ := 24
set_option maxHeartbeats 4000000 in
def trigDoubles : ℕ := 8
set_option maxHeartbeats 4000000 in
def fourierTerms : ℕ := 2
set_option maxHeartbeats 4000000 in
def boxes (B : TailQBox) : Fin 5 → RatInterval :=
  ![B.r, B.q, B.zp, B.zm,
    HighKPlatformIntervalSmoke.piBox]
set_option maxHeartbeats 4000000 in
theorem boxes_ordered {B : TailQBox} (hB : B.BaseCertified rootTerms) :
    ∀ i, (boxes B i).Ordered := by
  intro i
  fin_cases i
  · exact hB.2.1
  · exact hB.1
  · exact hB.2.2.2.1
  · exact hB.2.2.2.2.1
  · norm_num [boxes, HighKPlatformIntervalSmoke.piBox,
      RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
theorem boxes_contains_actual {B : TailQBox} (hB : B.BaseCertified rootTerms)
    {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (boxes B i).Contains (actualValues q i) := by
  have hd := B.derived_contains hB hqB
  have hr := B.roots_mem hB hqB
  intro i
  fin_cases i
  · exact hd.1
  · exact hqB
  · exact ⟨hr.1.1.le, hr.1.2.le⟩
  · exact ⟨hr.2.1.le, hr.2.2.le⟩
  · simpa [boxes, actualValues] using!
      HighKPlatformIntervalSmoke.pi_mem_piBox
set_option maxHeartbeats 4000000 in
def tailBoxes : Fin 5 → RatInterval :=
  ![⟨0, 1 / 50⟩, ⟨0, tailQ⟩,
    ⟨499 / 1000, 501 / 1000⟩,
    ⟨149 / 100, 15001 / 10000⟩,
    HighKPlatformIntervalSmoke.piBox]
set_option maxHeartbeats 4000000 in
theorem tailBoxes_ordered : ∀ i, (tailBoxes i).Ordered := by
  intro i
  fin_cases i <;>
    norm_num [tailBoxes, tailQ, HighKPlatformIntervalSmoke.piBox,
      RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
theorem tailBoxes_contains_actual {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    ∀ i, (tailBoxes i).Contains (actualValues q i) := by
  have hroots := scaledRoots_mem_tail_box hq hqTail
  intro i
  fin_cases i
  all_goals dsimp [tailBoxes, actualValues, RatInterval.Contains]
  · constructor
    · simpa only [Rat.cast_zero] using! (tailRReal_pos hq hqTail).le
    · exact tailRReal_le_fiftieth hq hqTail
  · constructor
    · simpa only [Rat.cast_zero] using! hq.le
    · exact hqTail
  · exact ⟨hroots.1.1.le, hroots.1.2.le⟩
  · exact ⟨hroots.2.1.le, hroots.2.2.le⟩
  · exact HighKPlatformIntervalSmoke.pi_mem_piBox
set_option maxHeartbeats 4000000 in
def denominatorBelowOneE : E :=
  .sub (denominatorE logTerms) e1
set_option maxHeartbeats 4000000 in
def SimpleCertified (B : TailQBox) : Prop :=
  B.BaseCertified rootTerms ∧
    evalNegativeCheck (boxes B) denominatorBelowOneE = true
set_option maxHeartbeats 4000000 in
instance (B : TailQBox) : Decidable (SimpleCertified B) := by
  unfold SimpleCertified
  infer_instance
set_option maxHeartbeats 4000000 in
def tailSimpleCheck : Bool :=
  evalNegativeCheck tailBoxes denominatorBelowOneE
set_option maxHeartbeats 4000000 in
theorem simpleCertified_base {B : TailQBox} (hB : SimpleCertified B) :
    B.BaseCertified rootTerms := hB.1
set_option maxHeartbeats 4000000 in
theorem denominator_lt_one_of_simpleCertified {B : TailQBox}
    (hB : SimpleCertified B) {q : ℝ} (hqB : B.q.Contains q) :
    terminalScalarDenominator q (zPlus q) (zMinus q) < 1 := by
  have hq : 0 < q := by
    have hlo : (0 : ℝ) < (B.q.lo : ℝ) := by
      exact_mod_cast hB.1.2.2.2.2.2.1
    exact hlo.trans_le hqB.1
  have hqs : q < qSoft := by
    have hhi : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
      exact_mod_cast hB.1.2.2.2.2.2.2.1
    exact hqB.2.trans_lt (hhi.trans qSoftLower_lt_qSoft)
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hneg := HighKIntervalExpr.evalNegative_sound (boxes_ordered hB.1)
    (boxes_contains_actual hB.1 hqB) (evalNegative_of_check hB.2)
  simp [denominatorBelowOneE, e1,
    denominatorE_eval_actual hq hq1 logTerms] at hneg
  linarith
set_option maxHeartbeats 4000000 in
theorem denominator_lt_one_of_tailCheck
    (hcheck : tailSimpleCheck = true) {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    terminalScalarDenominator q (zPlus q) (zMinus q) < 1 := by
  have hq1 := hqTail.trans_lt tailQ_lt_one
  have hneg := HighKIntervalExpr.evalNegative_sound tailBoxes_ordered
    (tailBoxes_contains_actual hq hqTail)
    (evalNegative_of_check hcheck)
  simp [denominatorBelowOneE, e1,
    denominatorE_eval_actual hq hq1 logTerms] at hneg
  linarith
set_option maxHeartbeats 4000000 in
structure RefinedData where
  root : TailQBox
  qCap : Rat
  rCap : Rat
deriving DecidableEq, Repr
set_option maxHeartbeats 4000000 in
def RefinedCertified (d : RefinedData) : Prop :=
  d.root.BaseCertified rootTerms ∧
  0 < d.qCap ∧ d.qCap ≤ 3 ∧
  0 < d.rCap ∧ d.rCap ≤ 3 ∧
  evalPositiveCheck (boxes d.root) (qmaxE logTerms) = true ∧
  evalPositiveCheck (boxes d.root) (rmaxE logTerms) = true ∧
  evalNegativeCheck (boxes d.root)
    (.sub (qmaxE logTerms) (.rat d.qCap)) = true ∧
  evalNegativeCheck (boxes d.root)
    (.sub (rmaxE logTerms) (.rat d.rCap)) = true ∧
  evalPositiveCheck (boxes d.root)
    (rectangleBaseLowerE logTerms trigDoubles fourierTerms
      d.qCap d.rCap) = true
set_option maxHeartbeats 4000000 in
instance (d : RefinedData) : Decidable (RefinedCertified d) := by
  unfold RefinedCertified
  infer_instance
set_option maxHeartbeats 4000000 in
def AllSimpleCertified : List TailQBox → Prop
  | [] => True
  | B :: Bs => SimpleCertified B ∧ AllSimpleCertified Bs
set_option maxHeartbeats 4000000 in
instance (Bs : List TailQBox) : Decidable (AllSimpleCertified Bs) := by
  induction Bs with
  | nil => simp [AllSimpleCertified]; infer_instance
  | cons B Bs ih =>
      simp only [AllSimpleCertified]
      exact instDecidableAnd
set_option maxHeartbeats 4000000 in
theorem AllSimpleCertified.append {Bs Cs : List TailQBox}
    (hBs : AllSimpleCertified Bs) (hCs : AllSimpleCertified Cs) :
    AllSimpleCertified (Bs ++ Cs) := by
  induction Bs with
  | nil => simpa [AllSimpleCertified] using! hCs
  | cons B Bs ih =>
      simp only [AllSimpleCertified] at hBs ⊢
      exact ⟨hBs.1, ih hBs.2⟩
set_option maxHeartbeats 4000000 in
theorem AllSimpleCertified.of_mem {Bs : List TailQBox}
    (hall : AllSimpleCertified Bs) {B : TailQBox} (hB : B ∈ Bs) :
    SimpleCertified B := by
  induction Bs with
  | nil => simp at hB
  | cons C Cs ih =>
      simp only [AllSimpleCertified] at hall
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hB
      · exact hall.1
      · exact ih hall.2 hB
set_option maxHeartbeats 4000000 in
def AllRefinedCertified : List RefinedData → Prop
  | [] => True
  | d :: ds => RefinedCertified d ∧ AllRefinedCertified ds
set_option maxHeartbeats 4000000 in
instance (ds : List RefinedData) : Decidable (AllRefinedCertified ds) := by
  induction ds with
  | nil => simp [AllRefinedCertified]; infer_instance
  | cons d ds ih =>
      simp only [AllRefinedCertified]
      exact instDecidableAnd
set_option maxHeartbeats 4000000 in
theorem AllRefinedCertified.append {ds es : List RefinedData}
    (hds : AllRefinedCertified ds) (hes : AllRefinedCertified es) :
    AllRefinedCertified (ds ++ es) := by
  induction ds with
  | nil => simpa [AllRefinedCertified] using! hes
  | cons d ds ih =>
      simp only [AllRefinedCertified] at hds ⊢
      exact ⟨hds.1, ih hds.2⟩
set_option maxHeartbeats 4000000 in
theorem AllRefinedCertified.of_mem {ds : List RefinedData}
    (hall : AllRefinedCertified ds) {d : RefinedData} (hd : d ∈ ds) :
    RefinedCertified d := by
  induction ds with
  | nil => simp at hd
  | cons c cs ih =>
      simp only [AllRefinedCertified] at hall
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hall.1
      · exact ih hall.2 hd
set_option maxHeartbeats 4000000 in
theorem rectangleBaseLowerE_le
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    {qCap rCap : Rat}
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (hqCap : terminalStableQmax q ≤ (qCap : ℝ))
    (hrCap : terminalStableRmax q (zPlus q) (zMinus q) ≤ (rCap : ℝ)) :
    evalReal (actualValues q)
        (rectangleBaseLowerE logTerms trigDoubles fourierTerms qCap rCap) ≤
      circleRectangleBase
        (platformCapacity (terminalPlatformEdge q))
        (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformBPi (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
        (platformReferenceCircleRadiusCap
          (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformAdjointCircleRadiusCap (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q)) := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hqmax := terminalStableQmax_mem_Ioc hq hqs
  have hrmax := terminalStableRmax_mem_Ioc hq hqs
  have hqLower : evalReal (actualValues q)
      (circleCorrectionLowerE logTerms trigDoubles fourierTerms
        (.rat qCap) piE) ≤ circleCorrection (qCap : ℝ) := by
    simpa [piE, actualValues] using! circleCorrectionLowerE_le
      (v := actualValues q) (logTerms := logTerms)
      (trigDoubles := trigDoubles) (N := fourierTerms)
      (q := (.rat qCap : E)) (pi := piE)
      hqCapPos hqCapPi (by simp [piE, actualValues])
      (by norm_num [fourierTerms])
  have hrLower : evalReal (actualValues q)
      (circleCorrectionLowerE logTerms trigDoubles fourierTerms
        (.rat rCap) piE) ≤ circleCorrection (rCap : ℝ) := by
    simpa [piE, actualValues] using! circleCorrectionLowerE_le
      (v := actualValues q) (logTerms := logTerms)
      (trigDoubles := trigDoubles) (N := fourierTerms)
      (q := (.rat rCap : E)) (pi := piE)
      hrCapPos hrCapPi (by simp [piE, actualValues])
      (by norm_num [fourierTerms])
  have hqMono : circleCorrection (qCap : ℝ) ≤
      circleCorrection (terminalStableQmax q) :=
    circleCorrection_antitoneOn
      ⟨hqmax.1, hqCap.trans hqCapPi⟩ ⟨hqCapPos, hqCapPi⟩ hqCap
  have hrMono : circleCorrection (rCap : ℝ) ≤
      circleCorrection (terminalStableRmax q (zPlus q) (zMinus q)) :=
    circleCorrection_antitoneOn
      ⟨hrmax.1, hrCap.trans hrCapPi⟩ ⟨hrCapPos, hrCapPi⟩ hrCap
  rw [terminalCircleRectangleBase_eq hq hqs]
  simp only [rectangleBaseLowerE, HighKIntervalExpr.evalReal,
    denominatorE_eval_actual hq hq1 logTerms]
  linarith
set_option maxHeartbeats 4000000 in
theorem base_pos_of_refinedCertified {d : RefinedData}
    (hd : RefinedCertified d) {q : ℝ} (hqB : d.root.q.Contains q) :
    0 < circleRectangleBase
        (platformCapacity (terminalPlatformEdge q))
        (platformAPi (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformBPi (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q))
        (platformReferenceCircleRadiusCap
          (terminalPlatformRatio q) (terminalPlatformEdge q))
        (platformAdjointCircleRadiusCap (terminalPlatformEdge q)
          (terminalPlatformXMinus q) (terminalPlatformXPlus q)
          (terminalPlatformSigmaMinus q) (terminalPlatformSigmaPlus q)) := by
  have hbase := hd.1
  have hq : 0 < q := by
    have hlo : (0 : ℝ) < (d.root.q.lo : ℝ) := by
      exact_mod_cast hbase.2.2.2.2.2.1
    exact hlo.trans_le hqB.1
  have hqs : q < qSoft := by
    have hhi : (d.root.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
      exact_mod_cast hbase.2.2.2.2.2.2.1
    exact hqB.2.trans_lt (hhi.trans qSoftLower_lt_qSoft)
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hord := boxes_ordered hbase
  have hcontains := boxes_contains_actual hbase hqB
  have hqpos := HighKIntervalExpr.evalPositive_sound hord hcontains
    (evalPositive_of_check hd.2.2.2.2.2.1)
  have hrpos := HighKIntervalExpr.evalPositive_sound hord hcontains
    (evalPositive_of_check hd.2.2.2.2.2.2.1)
  have hqcap' := HighKIntervalExpr.evalNegative_sound hord hcontains
    (evalNegative_of_check hd.2.2.2.2.2.2.2.1)
  have hrcap' := HighKIntervalExpr.evalNegative_sound hord hcontains
    (evalNegative_of_check hd.2.2.2.2.2.2.2.2.1)
  have hlower := HighKIntervalExpr.evalPositive_sound hord hcontains
    (evalPositive_of_check hd.2.2.2.2.2.2.2.2.2)
  simp [qmaxE_eval_actual hq hq1 logTerms] at hqpos
  simp [rmaxE_eval_actual hq hq1 logTerms] at hrpos
  simp [HighKIntervalExpr.sub,
    qmaxE_eval_actual hq hq1 logTerms] at hqcap'
  simp [HighKIntervalExpr.sub,
    rmaxE_eval_actual hq hq1 logTerms] at hrcap'
  have hqCapPos : 0 < (d.qCap : ℝ) := by exact_mod_cast hd.2.1
  have hrCapPos : 0 < (d.rCap : ℝ) := by exact_mod_cast hd.2.2.2.1
  have hqCapPi : (d.qCap : ℝ) ≤ Real.pi := by
    have hthree : (d.qCap : ℝ) ≤ 3 := by exact_mod_cast hd.2.2.1
    exact hthree.trans Real.pi_gt_three.le
  have hrCapPi : (d.rCap : ℝ) ≤ Real.pi := by
    have hthree : (d.rCap : ℝ) ≤ 3 := by exact_mod_cast hd.2.2.2.2.1
    exact hthree.trans Real.pi_gt_three.le
  have hle := rectangleBaseLowerE_le hq hqs hqCapPos hqCapPi
    hrCapPos hrCapPi (by linarith) (by linarith)
  exact hlower.trans_le hle
set_option maxHeartbeats 4000000 in
def QCover (lo hi : Rat) : List TailQBox → Prop
  | [] => hi ≤ lo
  | B :: Bs => B.q.lo ≤ lo ∧ QCover B.q.hi hi Bs
set_option maxHeartbeats 4000000 in
instance (lo hi : Rat) (Bs : List TailQBox) : Decidable (QCover lo hi Bs) := by
  induction Bs generalizing lo with
  | nil => simp [QCover]; infer_instance
  | cons B Bs ih =>
      simp only [QCover]
      exact instDecidableAnd
set_option maxHeartbeats 4000000 in
theorem QCover.sound {lo hi : Rat} {Bs : List TailQBox}
    (hcover : QCover lo hi Bs) {q : ℝ}
    (hlo : (lo : ℝ) ≤ q) (hhi : q < (hi : ℝ)) :
    ∃ B ∈ Bs, B.q.Contains q := by
  induction Bs generalizing lo with
  | nil =>
      simp only [QCover] at hcover
      have hrat : (hi : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hcover
      linarith
  | cons B Bs ih =>
      simp only [QCover] at hcover
      by_cases hq : q ≤ (B.q.hi : ℝ)
      · refine ⟨B, by simp, ?_⟩
        have hleft : (B.q.lo : ℝ) ≤ (lo : ℝ) := by
          exact_mod_cast hcover.1
        exact ⟨hleft.trans hlo, hq⟩
      · obtain ⟨C, hCBs, hCq⟩ := ih hcover.2
          (show (B.q.hi : ℝ) ≤ q from le_of_not_ge hq)
        exact ⟨C, by simp [hCBs], hCq⟩
end HighKTerminalFormula
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open OneCutTailCertificate
namespace HighKTerminalFormula
namespace CertificateData
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def mkTail (shift : Nat)
    (qlo qhi rlo rhi qrlo qrhi zplo zphi zmlo zmhi : Rat) : TailQBox :=
  ⟨shift, ⟨qlo, qhi⟩, ⟨rlo, rhi⟩, ⟨qrlo, qrhi⟩,
    ⟨zplo, zphi⟩, ⟨zmlo, zmhi⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def mkRefined (shift : Nat)
    (qlo qhi rlo rhi qrlo qrhi zplo zphi zmlo zmhi qCap rCap : Rat) :
    RefinedData :=
  ⟨mkTail shift qlo qhi rlo rhi qrlo qrhi zplo zphi zmlo zmhi,
    qCap, rCap⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def simpleBoxes : List TailQBox := [
  mkTail 72 (1/10000000000000000000000) (473/1000000000000000000000000) (98703291341647/5000000000000000) (40730753011217/2000000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (7461164659/5000000000) (1865589601/1250000000),
  mkTail 70 (473/1000000000000000000000000) (1021/500000000000000000000000) (2545672063201/125000000000000) (104953033318623/5000000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (14919940693/10000000000) (2984466077/2000000000),
  mkTail 68 (1021/500000000000000000000000) (8097/1000000000000000000000000) (209906066637241/10000000000000000) (108078212318823/5000000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (2983510513/2000000000) (23312409/15625000),
  mkTail 66 (8097/1000000000000000000000000) (29713/1000000000000000000000000) (216156424637641/10000000000000000) (55601640304943/2500000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (14915164277/10000000000) (14917553633/10000000000),
  mkTail 64 (29713/1000000000000000000000000) (101553/1000000000000000000000000) (222406561219767/10000000000000000) (14291036717527/625000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (7456387893/5000000000) (7457582673/5000000000),
  mkTail 62 (101553/1000000000000000000000000) (325113/1000000000000000000000000) (228656587480427/10000000000000000) (234906581819959/10000000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (14910387061/10000000000) (2982555371/2000000000),
  mkTail 61 (325113/1000000000000000000000000) (489951/500000000000000000000000) (117453290909977/5000000000000000) (120578290434023/5000000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (14907998089/10000000000) (14910388131/10000000000),
  mkTail 59 (489951/500000000000000000000000) (698333/250000000000000000000000) (241156580868041/10000000000000000) (247406581995247/10000000000000000) (0/1) (3/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (14905608871/10000000000) (14907999159/10000000000),
  mkTail 58 (698333/250000000000000000000000) (1890529/250000000000000000000000) (123703290997621/5000000000000000) (63414145619491/2500000000000000) (0/1) (1/25000000000000) (4999999997/10000000000) (2500000001/5000000000) (14903219407/10000000000) (14905609941/10000000000),
  mkTail 56 (1890529/250000000000000000000000) (19514721/1000000000000000000000000) (253656582477959/10000000000000000) (259906582603133/10000000000000000) (0/1) (3/50000000000000) (4999999997/10000000000) (2500000001/5000000000) (14900829697/10000000000) (7451610239/5000000000),
  mkTail 55 (19514721/1000000000000000000000000) (24083247/500000000000000000000000) (32488322825391/1250000000000000) (133078291308403/5000000000000000) (0/1) (1/10000000000000) (4999999997/10000000000) (2500000001/5000000000) (7449219871/5000000000) (14900830769/10000000000),
  mkTail 54 (24083247/500000000000000000000000) (57028553/500000000000000000000000) (266156582616801/10000000000000000) (34050822833003/1250000000000000) (1/25000000000000) (19/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (744802477/500000000) (7449220407/5000000000),
  mkTail 52 (57028553/500000000000000000000000) (129919941/500000000000000000000000) (272406582664019/10000000000000000) (3483207283563/125000000000000) (3/25000000000000) (19/50000000000000) (4999999997/10000000000) (2500000001/5000000000) (14893659093/10000000000) (14896050613/10000000000),
  mkTail 51 (129919941/500000000000000000000000) (285476687/500000000000000000000000) (55731316537007/2000000000000000) (142453291340321/5000000000000000) (3/10000000000000) (19/25000000000000) (4999999997/10000000000) (2500000001/5000000000) (14891268399/10000000000) (7446830083/5000000000),
  mkTail 50 (285476687/500000000000000000000000) (303219537/250000000000000000000000) (284906582680637/10000000000000000) (291156582685587/10000000000000000) (13/20000000000000) (19/12500000000000) (4999999997/10000000000) (2500000001/5000000000) (14888877459/10000000000) (14891269473/10000000000),
  mkTail 49 (303219537/250000000000000000000000) (2496208093/1000000000000000000000000) (145578291342791/5000000000000000) (37175822835221/1250000000000000) (27/20000000000000) (297/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (58150337/39062500) (14888878533/10000000000),
  mkTail 48 (2496208093/1000000000000000000000000) (1937793959/200000000000000000000000) (297406582681763/10000000000000000) (154953291341631/5000000000000000) (257/100000000000000) (549/50000000000000) (4999999997/10000000000) (2500000001/5000000000) (3720425407/2500000000) (1860811133/1250000000),
  mkTail 46 (1937793959/200000000000000000000000) (33853417687/1000000000000000000000000) (309906582683257/10000000000000000) (322406582683333/10000000000000000) (93/10000000000000) (3527/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (7438458763/5000000000) (7440852977/5000000000),
  mkTail 44 (33853417687/1000000000000000000000000) (107738144497/1000000000000000000000000) (5037602854427/156250000000000) (83726645670833/2500000000000000) (377/12500000000000) (10367/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (7436066219/5000000000) (14876921857/10000000000),
  mkTail 42 (107738144497/1000000000000000000000000) (39433603457/125000000000000000000000) (334906582683327/10000000000000000) (69481316536663/2000000000000000) (2231/25000000000000) (28129/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (14867346361/10000000000) (14872136773/10000000000),
  mkTail 41 (39433603457/125000000000000000000000) (857300603727/1000000000000000000000000) (34740658268331/1000000000000000) (359906582683299/10000000000000000) (761/3125000000000) (14207/20000000000000) (4999999997/10000000000) (2500000001/5000000000) (7431279647/5000000000) (148673507/100000000),
  mkTail 39 (857300603727/1000000000000000000000000) (2178527885669/1000000000000000000000000) (179953291341647/5000000000000000) (11637705708853/312500000000000) (61813/100000000000000) (84093/50000000000000) (4999999997/10000000000) (2500000001/5000000000) (7428885619/5000000000) (7431281819/5000000000),
  mkTail 38 (2178527885669/1000000000000000000000000) (2605290101213/500000000000000000000000) (372406582683291/10000000000000000) (192453291341649/5000000000000000) (147043/100000000000000) (375711/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (928311387/625000000) (14857775587/10000000000),
  mkTail 37 (2605290101213/500000000000000000000000) (2949337019967/250000000000000000000000) (384906582683293/10000000000000000) (198703291341649/5000000000000000) (329923/100000000000000) (796297/100000000000000) (4999999997/10000000000) (2500000001/5000000000) (7424096077/5000000000) (928311659/625000000),
  mkTail 35 (2949337019967/250000000000000000000000) (39392077980543/1000000000000000000000000) (397406582683293/10000000000000000) (417406582683299/10000000000000000) (338559/50000000000000) (1247123/50000000000000) (4999999997/10000000000) (2500000001/5000000000) (14840522767/10000000000) (7424100081/5000000000),
  mkTail 34 (39392077980543/1000000000000000000000000) (29450246410357/250000000000000000000000) (208703291341647/5000000000000000) (437406582683299/10000000000000000) (64341/3125000000000) (1352261/20000000000000) (1249999999/2500000000) (2500000001/5000000000) (7416427047/5000000000) (14840534051/10000000000),
  mkTail 32 (29450246410357/250000000000000000000000) (160050011530539/500000000000000000000000) (218703291341647/5000000000000000) (457406582683299/10000000000000000) (281523/5000000000000) (836537/5000000000000) (2499999997/5000000000) (5000000001/10000000000) (118601463/80000000) (7416432699/5000000000),
  mkTail 31 (160050011530539/500000000000000000000000) (799922460687777/1000000000000000000000000) (228703291341647/5000000000000000) (477406582683299/10000000000000000) (7022291/50000000000000) (4779177/12500000000000) (4999999989/10000000000) (4999999999/10000000000) (3704377277/2500000000) (7412597101/5000000000),
  mkTail 30 (799922460687777/1000000000000000000000000) (1857048266715907/1000000000000000000000000) (238703291341647/5000000000000000) (497406582683299/10000000000000000) (16165711/50000000000000) (81479133/100000000000000) (2499999989/5000000000) (2499999997/5000000000) (14809832791/10000000000) (7408760231/5000000000),
  mkTail 28 (1857048266715907/1000000000000000000000000) (1215059542397481/250000000000000000000000) (248703291341647/5000000000000000) (522406582683299/10000000000000000) (17011629/25000000000000) (196442069/100000000000000) (999999989/2000000000) (4999999983/10000000000) (1850028841/1250000000) (1480984763/1000000000),
  mkTail 27 (1215059542397481/250000000000000000000000) (11650029122535529/1000000000000000000000000) (261203291341647/5000000000000000) (547406582683299/10000000000000000) (162195019/100000000000000) (426883857/100000000000000) (4999999871/10000000000) (99999999/200000000) (3697656939/2500000000) (2960049747/2000000000),
  mkTail 26 (11650029122535529/1000000000000000000000000) (25872128160650649/1000000000000000000000000) (273703291341647/5000000000000000) (572406582683299/10000000000000000) (88890997/25000000000000) (431700079/50000000000000) (1249999929/2500000000) (4999999877/10000000000) (14781020819/10000000000) (14790645919/10000000000),
  mkTail 25 (25872128160650649/1000000000000000000000000) (53744808074601317/1000000000000000000000000) (286203291341647/5000000000000000) (597406582683299/10000000000000000) (181230861/25000000000000) (820157541/50000000000000) (1249999853/2500000000) (2499999861/5000000000) (3692852487/2500000000) (14781039241/10000000000),
  mkTail 24 (53744808074601317/1000000000000000000000000) (813586244230317/6250000000000000000000) (298703291341647/5000000000000000) (78842489502079/1250000000000000) (1350939449/100000000000000) (3647401503/100000000000000) (4999998571/10000000000) (2499999709/5000000000) (3689645621/2500000000) (14771436661/10000000000),
  mkTail 22 (813586244230317/6250000000000000000000) (288497397360489613/1000000000000000000000000) (630739916016627/10000000000000000) (132814649869993/2000000000000000) (1475915901/50000000000000) (3625862011/50000000000000) (249999841/500000000) (249999929/500000000) (7372877583/5000000000) (922413591/625000000),
  mkTail 21 (288497397360489613/1000000000000000000000000) (592545610729286697/1000000000000000000000000) (16601831233749/250000000000000) (697406582683299/10000000000000000) (1186314423/20000000000000) (6718306571/50000000000000) (2499996719/5000000000) (156249901/312500000) (14732921543/10000000000) (23040301/15625000),
  mkTail 20 (592545610729286697/1000000000000000000000000) (773186391101778559/500000000000000000000000) (348703291341647/5000000000000000) (747406582683299/10000000000000000) (10607375627/100000000000000) (1271751047/4000000000000) (2499991373/5000000000) (1249998369/2500000000) (14713638113/10000000000) (7366495021/5000000000),
  mkTail 19 (773186391101778559/500000000000000000000000) (357818833844705791/100000000000000000000000) (373703291341647/5000000000000000) (797406582683299/10000000000000000) (24319495647/100000000000000) (32027228869/50000000000000) (624994971/1250000000) (199999313/400000000) (14694365513/10000000000) (14713745499/10000000000),
  mkTail 18 (357818833844705791/100000000000000000000000) (7499225679163402331/1000000000000000000000000) (398703291341647/5000000000000000) (847406582683299/10000000000000000) (49828696849/100000000000000) (117938823277/100000000000000) (2499957511/5000000000) (4999959923/10000000000) (3668772051/2500000000) (14694505039/10000000000),
  mkTail 17 (7499225679163402331/1000000000000000000000000) (14473066243381664727/1000000000000000000000000) (423703291341647/5000000000000000) (897406582683299/10000000000000000) (46559459059/50000000000000) (201547253007/100000000000000) (4999834701/10000000000) (2499957653/5000000000) (7327907477/5000000000) (1834410161/1250000000),
  mkTail 16 (14473066243381664727/1000000000000000000000000) (13029721285178831583/500000000000000000000000) (448703291341647/5000000000000000) (947406582683299/10000000000000000) (161245555963/100000000000000) (64716737509/20000000000000) (1249924999/2500000000) (624979399/1250000000) (2927311691/2000000000) (7328045657/5000000000),
  mkTail 15 (13029721285178831583/500000000000000000000000) (44234673584333834819/1000000000000000000000000) (473703291341647/5000000000000000) (997406582683299/10000000000000000) (261951362263/100000000000000) (246410968317/50000000000000) (2499743329/5000000000) (1249925201/2500000000) (1461733587/1000000000) (14636956927/10000000000),
  mkTail 14 (44234673584333834819/1000000000000000000000000) (110290480239300811333/1000000000000000000000000) (498703291341647/5000000000000000) (1097406582683299/10000000000000000) (367305731329/100000000000000) (1108647718219/100000000000000) (4998698869/10000000000) (2499746149/5000000000) (7289331797/5000000000) (14618464117/10000000000),
  mkTail 13 (110290480239300811333/1000000000000000000000000) (118035000484755114053/500000000000000000000000) (548703291341647/5000000000000000) (1197406582683299/10000000000000000) (769227399367/100000000000000) (490055974903/25000000000000) (2498584089/5000000000) (499871153/1000000000) (14540573363/10000000000) (911319009/625000000),
  mkTail 12 (118035000484755114053/500000000000000000000000) (112340244678737322277/250000000000000000000000) (598703291341647/5000000000000000) (1297406582683299/10000000000000000) (280490788489/20000000000000) (3134094404933/100000000000000) (624314637/1250000000) (4997194153/10000000000) (7251542249/5000000000) (581786463/400000000),
  mkTail 11 (112340244678737322277/250000000000000000000000) (780080514155238193841/1000000000000000000000000) (648703291341647/5000000000000000) (1397406582683299/10000000000000000) (287646967801/12500000000000) (185373319441/4000000000000) (249515757/500000000) (4994567671/10000000000) (3616630071/2500000000) (7254744713/5000000000),
  mkTail 10 (780080514155238193841/1000000000000000000000000) (19656627246394948183/15625000000000000000000) (698703291341647/5000000000000000) (1497406582683299/10000000000000000) (3479044259123/100000000000000) (1610584129539/25000000000000) (4984102503/10000000000) (2495204913/5000000000) (14431237373/10000000000) (3618987461/2500000000),
  mkTail 9 (19656627246394948183/15625000000000000000000) (238870611961240467409/125000000000000000000000) (748703291341647/5000000000000000) (1597406582683299/10000000000000000) (616265775269/12500000000000) (2130655531417/25000000000000) (995082397/2000000000) (155758549/312500000) (575904059/400000000) (7222196539/5000000000),
  mkTail 9 (238870611961240467409/125000000000000000000000) (1381635143249773640337/500000000000000000000000) (798703291341647/5000000000000000) (1697406582683299/10000000000000000) (6632556297983/100000000000000) (10829101580111/100000000000000) (4963786681/10000000000) (1243927559/2500000000) (14365965997/10000000000) (7207570677/5000000000),
  mkTail 8 (1381635143249773640337/500000000000000000000000) (191752754495355824383/50000000000000000000000) (848703291341647/5000000000000000) (1797406582683299/10000000000000000) (8553241043783/100000000000000) (13310667740187/100000000000000) (989758499/2000000000) (4964288521/10000000000) (573466229/400000000) (3597119533/2500000000),
  mkTail 8 (191752754495355824383/50000000000000000000000) (2570900953335822579689/500000000000000000000000) (898703291341647/5000000000000000) (1897406582683299/10000000000000000) (5326240901579/50000000000000) (7957793944739/50000000000000) (4930025561/10000000000) (4949608477/10000000000) (715497801/500000000) (7182321119/5000000000),
  mkTail 7 (2570900953335822579689/500000000000000000000000) (669434618727764871123/100000000000000000000000) (948703291341647/5000000000000000) (1997406582683299/10000000000000000) (6443953408489/50000000000000) (2324327789049/12500000000000) (4907115051/10000000000) (2465655519/5000000000) (14286106981/10000000000) (7171912963/5000000000),
  mkTail 7 (669434618727764871123/100000000000000000000000) (2124779685466332319683/250000000000000000000000) (998703291341647/5000000000000000) (2097406582683299/10000000000000000) (608699444437/4000000000000) (532575215653/2500000000000) (4879721839/10000000000) (4909084217/10000000000) (2853060321/2000000000) (14326175829/10000000000),
  mkTail 7 (2124779685466332319683/250000000000000000000000) (5279275797611964772941/500000000000000000000000) (1048703291341647/5000000000000000) (2197406582683299/10000000000000000) (275025574469/1562500000000) (12000769586521/50000000000000) (4847533053/10000000000) (2441333879/5000000000) (14247686873/10000000000) (7155897931/5000000000),
  mkTail 6 (5279275797611964772941/500000000000000000000000) (12871572115821741928261/1000000000000000000000000) (1098703291341647/5000000000000000) (2297406582683299/10000000000000000) (2500567816391/12500000000000) (13328484038841/50000000000000) (4810251481/10000000000) (4851858937/10000000000) (889585423/625000000) (3575187817/2500000000),
  mkTail 6 (12871572115821741928261/1000000000000000000000000) (15434129848042822845249/1000000000000000000000000) (1148703291341647/5000000000000000) (2397406582683299/10000000000000000) (1119742627491/5000000000000) (3655244568723/12500000000000) (4767576063/10000000000) (1204131143/2500000000) (14222406439/10000000000) (7146536619/5000000000),
  mkTail 6 (15434129848042822845249/1000000000000000000000000) (18239717603915228316327/1000000000000000000000000) (1198703291341647/5000000000000000) (2497406582683299/10000000000000000) (773310072807/3125000000000) (31734723825073/100000000000000) (4719162289/10000000000) (955326271/2000000000) (14214836897/10000000000) (1786095457/1250000000),
  mkTail 6 (18239717603915228316327/1000000000000000000000000) (851194485673534034737/40000000000000000000000) (1248703291341647/5000000000000000) (2597406582683299/10000000000000000) (13517869227341/50000000000000) (34118529579311/100000000000000) (2332262989/5000000000) (2366165619/5000000000) (7105329913/5000000000) (14287799703/10000000000),
  mkTail 6 (851194485673534034737/40000000000000000000000) (10798201717317628111259/500000000000000000000000) (1298703291341647/5000000000000000) (2607406582683299/10000000000000000) (15650250713207/50000000000000) (32011170759319/100000000000000) (1166548239/2500000000) (2336252651/5000000000) (7122559633/5000000000) (7126447111/5000000000),
  mkTail 6 (10798201717317628111259/500000000000000000000000) (21915180582004845862883/1000000000000000000000000) (1303703291341647/5000000000000000) (2617406582683299/10000000000000000) (31523835396609/100000000000000) (32234989893031/100000000000000) (932121267/2000000000) (466699653/1000000000) (14245216143/10000000000) (14253021673/10000000000),
  mkTail 6 (21915180582004845862883/1000000000000000000000000) (173720177913936209169/7812500000000000000000) (1308703291341647/5000000000000000) (2627406582683299/10000000000000000) (396826347181/1250000000000) (32457708419189/100000000000000) (2327481971/5000000000) (932286523/2000000000) (3561336533/2500000000) (14253182157/10000000000),
  mkTail 5 (173720177913936209169/7812500000000000000000) (22559399092189457681957/1000000000000000000000000) (1313703291341647/5000000000000000) (2637406582683299/10000000000000000) (31967307858709/100000000000000) (32679316158423/100000000000000) (1162316411/2500000000) (4655813431/10000000000) (14245509177/10000000000) (14253375617/10000000000),
  mkTail 5 (22559399092189457681957/1000000000000000000000000) (22884818523362782298097/1000000000000000000000000) (1318703291341647/5000000000000000) (2647406582683299/10000000000000000) (32187425303513/100000000000000) (82249508211/250000000000) (290219457/625000000) (581267357/1250000000) (14245705223/10000000000) (2850720399/2000000000),
  mkTail 5 (22884818523362782298097/1000000000000000000000000) (5803107488214588611823/250000000000000000000000) (1323703291341647/5000000000000000) (2657406582683299/10000000000000000) (8101612528337/25000000000000) (3311916031839/10000000000000) (289856301/625000000) (4644408767/10000000000) (14245934209/10000000000) (14253861233/10000000000),
  mkTail 5 (5803107488214588611823/250000000000000000000000) (23542222173080333802217/1000000000000000000000000) (1328703291341647/5000000000000000) (2667406582683299/10000000000000000) (32624372637609/100000000000000) (16668689061933/50000000000000) (185273361/400000000) (927724609/2000000000) (7123098039/5000000000) (14254153267/10000000000),
  mkTail 5 (23542222173080333802217/1000000000000000000000000) (11937091942932652295627/500000000000000000000000) (1333703291341647/5000000000000000) (2677406582683299/10000000000000000) (6568236713071/20000000000000) (33554447901111/100000000000000) (1156477703/2500000000) (18096803/39062500) (14246490767/10000000000) (14254478037/10000000000),
  mkTail 5 (11937091942932652295627/500000000000000000000000) (302603796322649625259/12500000000000000000000) (1338703291341647/5000000000000000) (2687406582683299/10000000000000000) (8264218480013/25000000000000) (16885180590931/50000000000000) (92398621/200000000) (2313442109/5000000000) (7123409107/5000000000) (7127417739/5000000000),
  mkTail 5 (302603796322649625259/12500000000000000000000) (2454457016355796225181/100000000000000000000000) (1343703291341647/5000000000000000) (2697406582683299/10000000000000000) (33271435054331/100000000000000) (1062034681999/3125000000000) (4613894611/10000000000) (4620930877/10000000000) (2849435671/2000000000) (3563806381/2500000000),
  mkTail 5 (2454457016355796225181/100000000000000000000000) (12441485854502010829089/500000000000000000000000) (1348703291341647/5000000000000000) (2707406582683299/10000000000000000) (16742429322387/50000000000000) (6839737201217/20000000000000) (4607801369/10000000000) (4614921427/10000000000) (113980569/80000000) (14255648109/10000000000),
  mkTail 5 (12441485854502010829089/500000000000000000000000) (25223496714485819799683/1000000000000000000000000) (1353703291341647/5000000000000000) (2717406582683299/10000000000000000) (33697136686721/100000000000000) (34411082222397/100000000000000) (4601651199/10000000000) (4608855751/10000000000) (1780999557/1250000000) (2851220633/2000000000),
  mkTail 5 (25223496714485819799683/1000000000000000000000000) (12783066738946860061251/500000000000000000000000) (1358703291341647/5000000000000000) (2727406582683299/10000000000000000) (3390826148911/10000000000000) (34622291277369/100000000000000) (2297721987/5000000000) (2301366867/5000000000) (14248454281/10000000000) (14256590623/10000000000),
  mkTail 5 (12783066738946860061251/500000000000000000000000) (6477717556435197218829/250000000000000000000000) (1363703291341647/5000000000000000) (2737406582683299/10000000000000000) (34118225669337/100000000000000) (34832306280531/100000000000000) (4589179571/10000000000) (229827763/500000000) (1424894453/1000000000) (14257110413/10000000000),
  mkTail 5 (6477717556435197218829/250000000000000000000000) (26257695116179386154361/1000000000000000000000000) (1368703291341647/5000000000000000) (2747406582683299/10000000000000000) (8581755537039/25000000000000) (17520560320653/50000000000000) (916571573/2000000000) (2295160107/5000000000) (14249467133/10000000000) (14257662461/10000000000),
  mkTail 5 (26257695116179386154361/1000000000000000000000000) (26327309624658672456409/1000000000000000000000000) (1373703291341647/5000000000000000) (2749406582683299/10000000000000000) (34735908736977/100000000000000) (34878725905907/100000000000000) (4582049943/10000000000) (1145886509/2500000000) (712654021/500000000) (14254721117/10000000000),
  mkTail 5 (26327309624658672456409/1000000000000000000000000) (2639700708718843276019/100000000000000000000000) (1374703291341647/5000000000000000) (2751406582683299/10000000000000000) (34777386110477/100000000000000) (8730050610431/25000000000000) (2290389417/5000000000) (916455679/2000000000) (89082469/62500000) (14254836907/10000000000),
  mkTail 5 (2639700708718843276019/100000000000000000000000) (26466787408106244413887/1000000000000000000000000) (1375703291341647/5000000000000000) (2753406582683299/10000000000000000) (34818815781073/100000000000000) (8740407754517/25000000000000) (4579505437/10000000000) (458100847/1000000000) (14253310947/10000000000) (27841707/19531250),
  mkTail 5 (26466787408106244413887/1000000000000000000000000) (165854065572822324317/6250000000000000000000) (1376703291341647/5000000000000000) (2755406582683299/10000000000000000) (17430098849663/50000000000000) (35003011586269/100000000000000) (4578229749/10000000000) (4579736261/10000000000) (14253428141/10000000000) (14255072347/10000000000),
  mkTail 5 (165854065572822324317/6250000000000000000000) (1330329812098334169721/50000000000000000000000) (1377703291341647/5000000000000000) (2757406582683299/10000000000000000) (6980306363251/20000000000000) (547567876533/1562500000000) (4576951771/10000000000) (4578461767/10000000000) (14253546621/10000000000) (3563797999/2500000000),
  mkTail 5 (1330329812098334169721/50000000000000000000000) (26631/1000000) (1378703291341647/5000000000000000) (1379051909271827/5000000000000000) (1399033427827/4000000000000) (35025622170787/100000000000000) (457658159/1000000000) (1144277113/2500000000) (7127081681/5000000000) (712736857/500000000)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def refinedData : List RefinedData := [
  mkRefined 5 (26631/1000000) (27335269138373702874997/1000000000000000000000000) (2758103818543649/10000000000000000) (1389051909271827/5000000000000000) (34505675339713/100000000000000) (35933716338091/100000000000000) (4562442637/10000000000) (1144480809/2500000000) (14246816127/10000000000) (7131690987/5000000000) (31923/12500) (170621/100000),
  mkRefined 5 (27335269138373702874997/1000000000000000000000000) (876490482641930989721/31250000000000000000000) (2778103818543649/10000000000000000) (1399051909271827/5000000000000000) (34913686337399/100000000000000) (2271330106447/6250000000000) (4549237753/10000000000) (1141270769/2500000000) (14248093789/10000000000) (14264776159/10000000000) (127207/50000) (17103/10000),
  mkRefined 5 (876490482641930989721/31250000000000000000000) (28768181568606912036363/1000000000000000000000000) (2798103818543649/10000000000000000) (1409051909271827/5000000000000000) (35316951273381/100000000000000) (18371929368967/50000000000000) (4535799159/10000000000) (910403173/2000000000) (7124749703/5000000000) (7133148749/5000000000) (253449/100000) (3429/2000),
  mkRefined 5 (28768181568606912036363/1000000000000000000000000) (29496629384777824135047/1000000000000000000000000) (2818103818543649/10000000000000000) (1419051909271827/5000000000000000) (35715427683373/100000000000000) (18570706188163/50000000000000) (4522125811/10000000000) (2269360383/5000000000) (7125516177/5000000000) (14267945353/10000000000) (252487/100000) (4297/2500),
  mkRefined 5 (29496629384777824135047/1000000000000000000000000) (15116470037154465314251/500000000000000000000000) (2838103818543649/10000000000000000) (1429051909271827/5000000000000000) (36109077310951/100000000000000) (750678232689/2000000000000) (4508216663/10000000000) (90503939/200000000) (14252691993/10000000000) (3567429767/2500000000) (251529/100000) (86161/50000),
  mkRefined 5 (15116470037154465314251/500000000000000000000000) (30977014205410607267479/1000000000000000000000000) (2858103818543649/10000000000000000) (1439051909271827/5000000000000000) (2281116622331/6250000000000) (9480332364543/25000000000000) (2247035331/5000000000) (2255721797/5000000000) (3563619417/2500000000) (1783952247/1250000000) (10023/4000) (6911/4000),
  mkRefined 5 (30977014205410607267479/1000000000000000000000000) (31728751810189941137557/1000000000000000000000000) (2878103818543649/10000000000000000) (1449051909271827/5000000000000000) (36881763333731/100000000000000) (19151821286889/50000000000000) (1119921687/2500000000) (1124364969/2500000000) (14256388707/10000000000) (14273641393/10000000000) (1997/800) (173241/100000),
  mkRefined 5 (31728751810189941137557/1000000000000000000000000) (32488052458683210840647/1000000000000000000000000) (2898103818543649/10000000000000000) (1459051909271827/5000000000000000) (298085943337/800000000000) (38680831341901/100000000000000) (89301277/200000000) (224162249/500000000) (3564606107/2500000000) (14275788623/10000000000) (248679/100000) (173719/100000),
  mkRefined 5 (32488052458683210840647/1000000000000000000000000) (33254815330042864769753/1000000000000000000000000) (2918103818543649/10000000000000000) (1469051909271827/5000000000000000) (37634781808277/100000000000000) (19526439807371/50000000000000) (890040177/2000000000) (558599761/1250000000) (14260584133/10000000000) (7139029479/5000000000) (247737/100000) (17421/10000),
  mkRefined 5 (33254815330042864769753/1000000000000000000000000) (3402893928094289303483/100000000000000000000000) (2938103818543649/10000000000000000) (1479051909271827/5000000000000000) (9500965148331/25000000000000) (19709887298327/50000000000000) (1108774189/2500000000) (4454118383/10000000000) (7131433557/5000000000) (89252823/62500000) (617/250) (87357/50000),
  mkRefined 5 (3402893928094289303483/100000000000000000000000) (17405161455633684438419/500000000000000000000000) (2958103818543649/10000000000000000) (1489051909271827/5000000000000000) (153471852833/400000000000) (310793021157/781250000000) (4419750349/10000000000) (4439205047/10000000000) (14265272651/10000000000) (14282966057/10000000000) (245867/100000) (175233/100000),
  mkRefined 5 (17405161455633684438419/500000000000000000000000) (35598864627147578447149/1000000000000000000000000) (2978103818543649/10000000000000000) (1499051909271827/5000000000000000) (968176920163/2500000000000) (40138069452989/100000000000000) (1101040133/2500000000) (4424057259/10000000000) (3566950003/2500000000) (14285601351/10000000000) (122469/50000) (87883/50000),
  mkRefined 5 (35598864627147578447149/1000000000000000000000000) (2274653918838349006979/62500000000000000000000) (2998103818543649/10000000000000000) (1509051909271827/5000000000000000) (9770297907473/25000000000000) (40489459289493/100000000000000) (548540769/1250000000) (275542137/625000000) (2854089691/2000000000) (1428835681/1000000000) (122007/50000) (88157/50000),
  mkRefined 5 (2274653918838349006979/62500000000000000000000) (18598507665763147555649/500000000000000000000000) (3018103818543649/10000000000000000) (1519051909271827/5000000000000000) (19715150441203/50000000000000) (5104459438023/12500000000000) (4372246031/10000000000) (4393055017/10000000000) (892076077/625000000) (14291231677/10000000000) (48619/20000) (88439/50000),
  mkRefined 5 (18598507665763147555649/500000000000000000000000) (38006420695056168354937/1000000000000000000000000) (3038103818543649/10000000000000000) (1529051909271827/5000000000000000) (1988720030379/5000000000000) (5147090011207/12500000000000) (2177959483/5000000000) (875439779/2000000000) (14276105581/10000000000) (2858845037/2000000000) (12109/5000) (177459/100000),
  mkRefined 5 (38006420695056168354937/1000000000000000000000000) (9705644250693637004647/250000000000000000000000) (3058103818543649/10000000000000000) (1539051909271827/5000000000000000) (40113489568809/100000000000000) (41512597625499/100000000000000) (173573749/400000000) (4361104981/10000000000) (446222273/312500000) (14297336559/10000000000) (241269/100000) (178057/100000),
  mkRefined 5 (9705644250693637004647/250000000000000000000000) (19822691274711695509397/500000000000000000000000) (3078103818543649/10000000000000000) (1549051909271827/5000000000000000) (8089513826591/20000000000000) (20921657581331/50000000000000) (1080629761/2500000000) (217238621/500000000) (7141118961/5000000000) (14300565019/10000000000) (240363/100000) (11167/6250),
  mkRefined 5 (19822691274711695509397/500000000000000000000000) (40474735762228730787411/1000000000000000000000000) (3098103818543649/10000000000000000) (1559051909271827/5000000000000000) (4077664315713/10000000000000) (42168882111149/100000000000000) (34443549/80000000) (1082050087/2500000000) (2857096071/2000000000) (572156391/400000000) (119731/50000) (179307/100000),
  mkRefined 5 (40474735762228730787411/1000000000000000000000000) (10327633811805679387531/250000000000000000000000) (3118103818543649/10000000000000000) (1569051909271827/5000000000000000) (41100717878647/100000000000000) (21244655065521/50000000000000) (428811613/1000000000) (269461743/625000000) (14288839247/10000000000) (7153685017/5000000000) (47713/20000) (179961/100000),
  mkRefined 5 (10327633811805679387531/250000000000000000000000) (20771/500000) (3138103818543649/10000000000000000) (3143615789984199/10000000000000000) (10450616420209/25000000000000) (10546122105313/25000000000000) (428554781/1000000000) (4291941739/10000000000) (14297779519/10000000000) (14302892199/10000000000) (236143/100000) (21679/12500)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def refinedBoxes : List TailQBox := refinedData.map RefinedData.root
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail_certified : tailSimpleCheck = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem simple_cover : QCover tailQ (26631 / 10^6) simpleBoxes := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem refined_cover : QCover (26631 / 10^6) (41542 / 10^6)
    refinedBoxes := by
  decide +kernel
end CertificateData
end HighKTerminalFormula
end
end Erdos1038
end
