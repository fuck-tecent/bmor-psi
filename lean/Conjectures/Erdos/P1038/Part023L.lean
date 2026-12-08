import Conjectures.Erdos.P1038.Part022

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
open scoped ENNReal Real
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
theorem platformAngularReferenceMeasure_singleton_zero (k a theta : ℝ) :
    platformAngularReferenceMeasure k a {theta} = 0 := by
  unfold platformAngularReferenceMeasure
  apply withDensity_absolutelyContinuous
  simp
theorem platformConstantReferenceMeasure_two_eq_zero
    {k a : ℝ} (ha2 : a < 2) :
    platformConstantReferenceMeasure k a {2} = 0 := by
  have hmeas : Measurable (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  rw [platformConstantReferenceMeasure,
    Measure.map_apply hmeas (measurableSet_singleton (2 : ℝ))]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply
    ((measurableSet_singleton (2 : ℝ)).preimage hmeas)]
  apply measure_mono_null (t := {(Real.pi : ℝ)})
  · intro theta htheta
    rcases htheta with ⟨hthetaTwo, hthetaIoc⟩
    have hcos : Real.cos theta = -1 := by
      change platformAngularDistance a theta = 2 at hthetaTwo
      unfold platformAngularDistance platformCenter platformRadius at hthetaTwo
      have hcoef : 0 < (2 - a) / 2 := by linarith
      nlinarith [Real.neg_one_le_cos theta]
    have hthetaIcc : theta ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hthetaIoc.1.le, hthetaIoc.2⟩
    have hpiIcc : Real.pi ∈ Icc (0 : ℝ) Real.pi :=
      ⟨Real.pi_pos.le, le_rfl⟩
    have heq : theta = Real.pi :=
      Real.bijOn_cos.injOn hthetaIcc hpiIcc (by simpa using! hcos)
    simpa only [mem_singleton_iff] using! heq
  · exact Real.volume_singleton
theorem positiveBufferContinuousRootMeasure_one_eq_zero
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    positiveBufferContinuousRootMeasure s alpha {1} = 0 := by
  have hroot : Measurable positiveBufferRootCoordinate := by
    unfold positiveBufferRootCoordinate
    fun_prop
  rw [positiveBufferContinuousRootMeasure,
    Measure.map_apply hroot (measurableSet_singleton (1 : ℝ))]
  have hpre : positiveBufferRootCoordinate ⁻¹' ({1} : Set ℝ) = {2} := by
    ext d
    simp only [mem_preimage, mem_singleton_iff, positiveBufferRootCoordinate]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact platformConstantReferenceMeasure_two_eq_zero (positiveBufferDistanceLeft_lt_two hs hs1)
theorem positiveBufferContinuousRootMeasure_ae_lt_one
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∀ᵐ y ∂(positiveBufferContinuousRootMeasure s alpha), y < 1 := by
  have hsupp : ∀ᵐ y ∂(positiveBufferContinuousRootMeasure s alpha),
      y ∈ Icc (positiveBufferDistanceLeft s - 1) 1 :=
    mem_ae_iff.mpr
      (positiveBufferContinuousRootMeasure_compl_support hs hs1)
  have hne : ∀ᵐ y ∂(positiveBufferContinuousRootMeasure s alpha),
      y ≠ 1 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! positiveBufferContinuousRootMeasure_one_eq_zero hs hs1
  filter_upwards [hsupp, hne] with y hy hyne
  exact lt_of_le_of_ne hy.2 hyne
theorem positiveBufferPotential_zeroPlatform_nonneg_right
    {q x : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hqs : q ≤ qSoft) (hx : 1 < x) :
    0 ≤ positiveBufferPotential (s q) (A q) x := by
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have hA := A_mem_Ioo_of_mem_Ioo hq
  have hAs := A_le_s_of_pos_le_qSoft hq.1 hqs
  let mu : Measure ℝ := positiveBufferContinuousRootMeasure (s q) (A q)
  have hae : ∀ᵐ y ∂mu, y < 1 := by
    simpa only [mu] using! positiveBufferContinuousRootMeasure_ae_lt_one hs.1 hs.2
  have hi1 := integrable_positiveBufferContinuousRootMeasure_log_kernel_global
    hs.1 hs.2 hA.1.le hAs (x := (1 : ℝ))
  have hix := integrable_positiveBufferContinuousRootMeasure_log_kernel_global
    hs.1 hs.2 hA.1.le hAs (x := x)
  have hint :
      (∫ y : ℝ, Real.log |(1 : ℝ) - y| ∂mu) ≤
        ∫ y : ℝ, Real.log |x - y| ∂mu := by
    apply integral_mono_ae hi1 hix
    filter_upwards [hae] with y hy
    have hone : 0 < 1 - y := sub_pos.mpr hy
    have hxy : 0 < x - y := sub_pos.mpr (hy.trans hx)
    rw [abs_of_pos hone, abs_of_pos hxy]
    exact Real.log_le_log hone (sub_le_sub_right hx.le y)
  have hatom : Real.log |(1 : ℝ) + 1| ≤ Real.log |x + 1| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1),
      abs_of_pos (by linarith : 0 < x + 1)]
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hxone : 0 < x + 1 := by linarith
    have hlt : (2 : ℝ) < x + 1 := by linarith
    norm_num only
    exact (Real.strictMonoOn_log htwo hxone hlt).le
  have hmulAtom := mul_le_mul_of_nonneg_left hatom hA.1.le
  have hmulCont := mul_le_mul_of_nonneg_left hint
    (sub_nonneg.mpr (hAs.trans_lt hs.2).le)
  have hcomp : positiveBufferPotential (s q) (A q) 1 ≤
      positiveBufferPotential (s q) (A q) x := by
    rw [positiveBufferPotential_eq_atom_add_root hs.1 hs.2 hA.1.le hAs,
      positiveBufferPotential_eq_atom_add_root hs.1 hs.2 hA.1.le hAs]
    exact add_le_add hmulAtom hmulCont
  have hone : positiveBufferPotential (s q) (A q) 1 = 0 := by
    rw [positiveBufferPotential_eq_platformValue hs.1 hs.2 hA.1.le hAs]
    · exact positiveBufferPlatformValue_s_A_eq_zero hq
    · exact ⟨by linarith [positiveBufferDistanceLeft_lt_two hs.1 hs.2], le_rfl⟩
  linarith
def zeroPlatformNegativeLeftEndpoint (q : ℝ) : ℝ :=
  oneCutExteriorDistance q (uMinus q) - 1
def zeroPlatformNegativeRightEndpoint (q : ℝ) : ℝ :=
  oneCutExteriorDistance q (uPlus q) - 1
theorem zeroPlatformNegativeEndpoints_length (q : ℝ) : zeroPlatformNegativeRightEndpoint q - zeroPlatformNegativeLeftEndpoint q = Lambda q := by
  unfold zeroPlatformNegativeRightEndpoint zeroPlatformNegativeLeftEndpoint oneCutExteriorDistance Lambda
  ring
theorem zeroPlatformNegativeEndpoints_order
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    -1 < zeroPlatformNegativeRightEndpoint q ∧ zeroPlatformNegativeRightEndpoint q < positiveBufferDistanceLeft (s q) - 1 ∧
      zeroPlatformNegativeLeftEndpoint q < -1 ∧ zeroPlatformNegativeLeftEndpoint q < zeroPlatformNegativeRightEndpoint q := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hplus := uPlus_spec hq hqs
  have hminus := uMinus_spec hq hqs.le
  have hanti := oneCutExteriorDistance_strictAntiOn_Ici hq
  have hinv1 : 1 < q⁻¹ := one_lt_inv_q hq hq1
  have hDplusPos : 0 < oneCutExteriorDistance q (uPlus q) := by
    have hlt := hanti hplus.1.le hinv1.le hplus.2.1
    rw [oneCutExteriorDistance_inv q] at hlt
    exact hlt
  have hDplusEdge : oneCutExteriorDistance q (uPlus q) <
      positiveBufferDistanceLeft (s q) := by
    have hlt := hanti (show (1 : ℝ) ∈ Ici 1 by simp)
      hplus.1.le hplus.1
    rwa [oneCutExteriorDistance_one hq] at hlt
  have hDminusNeg : oneCutExteriorDistance q (uMinus q) < 0 := by
    have hlt := hanti hinv1.le (hinv1.trans hminus.1).le hminus.1
    rwa [oneCutExteriorDistance_inv q] at hlt
  have hDorder : oneCutExteriorDistance q (uMinus q) <
      oneCutExteriorDistance q (uPlus q) := by
    exact hanti hplus.1.le (hinv1.trans hminus.1).le
      (hplus.2.1.trans hminus.1)
  unfold zeroPlatformNegativeLeftEndpoint zeroPlatformNegativeRightEndpoint
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem positiveBufferPotential_zeroPlatform_nonneg_neg_two
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hqs : q ≤ qSoft) :
    0 ≤ positiveBufferPotential (s q) (A q) (-2) := by
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have hA := A_mem_Ioo_of_mem_Ioo hq
  have hAs := A_le_s_of_pos_le_qSoft hq.1 hqs
  let mu : Measure ℝ := positiveBufferContinuousRootMeasure (s q) (A q)
  have hsupp : ∀ᵐ y ∂mu,
      y ∈ Icc (positiveBufferDistanceLeft (s q) - 1) 1 := by
    simpa only [mu] using! mem_ae_iff.mpr
      (positiveBufferContinuousRootMeasure_compl_support hs.1 hs.2)
  have hintNonneg : 0 ≤
      ∫ y : ℝ, Real.log |(-2 : ℝ) - y| ∂mu := by
    apply integral_nonneg_of_ae
    filter_upwards [hsupp] with y hy
    have hyneg : 0 < 2 + y := by
      have hdistPos := positiveBufferDistanceLeft_pos hs.1
      linarith [hy.1]
    rw [show (-2 : ℝ) - y = -(2 + y) by ring, abs_neg,
      abs_of_pos hyneg]
    exact Real.log_nonneg (by
      have hdistPos := positiveBufferDistanceLeft_pos hs.1
      linarith [hy.1])
  rw [positiveBufferPotential_eq_atom_add_root hs.1 hs.2 hA.1.le hAs]
  have hatom : Real.log |(-2 : ℝ) + 1| = 0 := by norm_num
  rw [hatom, mul_zero, zero_add]
  exact mul_nonneg (sub_nonneg.mpr (hAs.trans_lt hs.2).le) hintNonneg
theorem zeroPlatformNegativeLeftEndpoint_ge_neg_two
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    -2 ≤ zeroPlatformNegativeLeftEndpoint q := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  obtain ⟨u, hu, huD⟩ :=
    (existsUnique_oneCutExteriorDistance_eq hq
      (d := (-1 : ℝ)) (by linarith [positiveBufferDistanceLeft_pos hs.1])).exists
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hinv1 : 1 < q⁻¹ := one_lt_inv_q hq hq1
  have huOuter : q⁻¹ < u := by
    by_contra hnot
    have hule : u ≤ q⁻¹ := le_of_not_gt hnot
    rcases hule.eq_or_lt with heq | hlt
    · rw [heq, oneCutExteriorDistance_inv q] at huD
      norm_num at huD
    · have hanti := oneCutExteriorDistance_strictAntiOn_Ici hq
        hu.le hinv1.le hlt
      rw [oneCutExteriorDistance_inv q, huD] at hanti
      norm_num at hanti
  have hformula := positiveBufferPotential_zeroPlatform_oneCut_outer
    hqdom hqs.le huOuter
  rw [huD, show (-1 : ℝ) - 1 = -2 by norm_num] at hformula
  have hU := positiveBufferPotential_zeroPlatform_nonneg_neg_two hqdom hqs.le
  have hFle : exteriorFunction q u ≤ 0 := by linarith
  have hminus := uMinus_spec hq hqs.le
  have hroot : exteriorFunction q (uMinus q) = 0 :=
    exteriorEquation_iff_exteriorFunction_eq_zero.mp hminus.2
  have hrootle : uMinus q ≤ u := by
    by_contra hnot
    have hult : u < uMinus q := lt_of_not_ge hnot
    have hanti : exteriorFunction q (uMinus q) < exteriorFunction q u :=
      exteriorFunction_strictAntiOn_outer hq hqs.le
        huOuter hminus.1 hult
    rw [hroot] at hanti
    linarith
  have hDle : oneCutExteriorDistance q u ≤
      oneCutExteriorDistance q (uMinus q) := by
    rcases hrootle.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (oneCutExteriorDistance_strictAntiOn_Ici hq
        (show uMinus q ∈ Ici 1 by
          exact (one_lt_inv_q hq hq1 |>.trans hminus.1).le)
        hu.le hlt).le
  unfold zeroPlatformNegativeLeftEndpoint
  linarith
theorem positiveBufferPotential_zeroPlatform_neg_iff_of_lt_edge
    {q x : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hxedge : x < positiveBufferDistanceLeft (s q) - 1)
    (hxatom : x ≠ -1) :
    positiveBufferPotential (s q) (A q) x < 0 ↔
      x ∈ Ioo (zeroPlatformNegativeLeftEndpoint q) (zeroPlatformNegativeRightEndpoint q) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hinv1 : 1 < q⁻¹ := one_lt_inv_q hq hq1
  have hcross := zeroPlatformNegativeEndpoints_order hq hqs
  obtain ⟨u, hu, huD⟩ :=
    (existsUnique_oneCutExteriorDistance_eq hq
      (d := x + 1) (by linarith)).exists
  have hanti := oneCutExteriorDistance_strictAntiOn_Ici hq
  have hplus := uPlus_spec hq hqs
  have hminus := uMinus_spec hq hqs.le
  have hplusRoot : exteriorFunction q (uPlus q) = 0 :=
    exteriorEquation_iff_exteriorFunction_eq_zero.mp hplus.2.2
  have hminusRoot : exteriorFunction q (uMinus q) = 0 :=
    exteriorEquation_iff_exteriorFunction_eq_zero.mp hminus.2
  rcases lt_or_gt_of_ne (Ne.symm hxatom) with hxright | hxleft
  · have huInner : u < q⁻¹ := by
      by_contra hnot
      have hinvle : q⁻¹ ≤ u := le_of_not_gt hnot
      rcases hinvle.eq_or_lt with heq | hlt
      · rw [← heq, oneCutExteriorDistance_inv q] at huD
        linarith
      · have hstrict := hanti hinv1.le hu.le hlt
        rw [oneCutExteriorDistance_inv q, huD] at hstrict
        linarith
    have hformula := positiveBufferPotential_zeroPlatform_oneCut_inner
      hqdom hqs.le hu huInner
    rw [huD, show x + 1 - 1 = x by ring] at hformula
    constructor
    · intro hneg
      have hFpos : 0 < exteriorFunction q u := by linarith
      have hplusu : uPlus q < u := by
        by_contra hnot
        have hule : u ≤ uPlus q := le_of_not_gt hnot
        rcases hule.eq_or_lt with heq | hlt
        · rw [heq, hplusRoot] at hFpos
          linarith
        · have hFneg := exteriorFunction_inner_neg_before_uPlus
            hq hqs hu huInner hlt
          linarith
      have hDlt := hanti hplus.1.le hu.le hplusu
      constructor
      · exact hcross.2.2.1.trans hxright
      · unfold zeroPlatformNegativeRightEndpoint
        linarith
    · intro hxIoo
      have hplusu : uPlus q < u := by
        by_contra hnot
        have hule : u ≤ uPlus q := le_of_not_gt hnot
        rcases hule.eq_or_lt with heq | hlt
        · rw [heq] at huD
          unfold zeroPlatformNegativeRightEndpoint at hxIoo
          linarith [hxIoo.2]
        · have hDlt := hanti hu.le hplus.1.le hlt
          unfold zeroPlatformNegativeRightEndpoint at hxIoo
          linarith [hxIoo.2]
      have hFpos := exteriorFunction_inner_pos_after_uPlus
        hq hqs huInner hplusu
      linarith
  · have huOuter : q⁻¹ < u := by
      by_contra hnot
      have hule : u ≤ q⁻¹ := le_of_not_gt hnot
      rcases hule.eq_or_lt with heq | hlt
      · rw [heq, oneCutExteriorDistance_inv q] at huD
        linarith
      · have hstrict := hanti hu.le hinv1.le hlt
        rw [oneCutExteriorDistance_inv q, huD] at hstrict
        linarith
    have hformula := positiveBufferPotential_zeroPlatform_oneCut_outer
      hqdom hqs.le huOuter
    rw [huD, show x + 1 - 1 = x by ring] at hformula
    constructor
    · intro hneg
      have hFpos : 0 < exteriorFunction q u := by linarith
      have huminu : u < uMinus q := by
        by_contra hnot
        have hmle : uMinus q ≤ u := le_of_not_gt hnot
        rcases hmle.eq_or_lt with heq | hlt
        · rw [← heq, hminusRoot] at hFpos
          linarith
        · have hFneg : exteriorFunction q u < exteriorFunction q (uMinus q) :=
            exteriorFunction_strictAntiOn_outer hq hqs.le
              hminus.1 huOuter hlt
          rw [hminusRoot] at hFneg
          linarith
      have hDlt := hanti hu.le
        (hinv1.trans hminus.1).le huminu
      constructor
      · unfold zeroPlatformNegativeLeftEndpoint
        linarith
      · exact hxleft.trans hcross.1
    · intro hxIoo
      have huminu : u < uMinus q := by
        by_contra hnot
        have hmle : uMinus q ≤ u := le_of_not_gt hnot
        rcases hmle.eq_or_lt with heq | hlt
        · rw [← heq] at huD
          unfold zeroPlatformNegativeLeftEndpoint at hxIoo
          linarith [hxIoo.1]
        · have hDlt := hanti
            (hinv1.trans hminus.1).le hu.le hlt
          unfold zeroPlatformNegativeLeftEndpoint at hxIoo
          linarith [hxIoo.1]
      have hFpos : exteriorFunction q (uMinus q) < exteriorFunction q u :=
        exteriorFunction_strictAntiOn_outer hq hqs.le
          huOuter hminus.1 huminu
      rw [hminusRoot] at hFpos
      linarith
theorem positiveBufferPotential_zeroPlatform_neg_iff
    {q x : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hxatom : x ≠ -1) :
    positiveBufferPotential (s q) (A q) x < 0 ↔
      x ∈ Ioo (zeroPlatformNegativeLeftEndpoint q) (zeroPlatformNegativeRightEndpoint q) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hAs := A_le_s_of_pos_le_qSoft hq hqs.le
  have hcross := zeroPlatformNegativeEndpoints_order hq hqs
  by_cases hxedge : x < positiveBufferDistanceLeft (s q) - 1
  · exact positiveBufferPotential_zeroPlatform_neg_iff_of_lt_edge hq hqs hxedge hxatom
  · have hedgex : positiveBufferDistanceLeft (s q) - 1 ≤ x :=
      le_of_not_gt hxedge
    constructor
    · intro hneg
      by_cases hxone : x ≤ 1
      · have hxmem : x ∈ Icc (positiveBufferDistanceLeft (s q) - 1) 1 :=
          ⟨hedgex, hxone⟩
        have hzero : positiveBufferPotential (s q) (A q) x = 0 := by
          rw [positiveBufferPotential_eq_platformValue
            hs.1 hs.2 hA.1.le hAs hxmem]
          exact positiveBufferPlatformValue_s_A_eq_zero hqdom
        linarith
      · have hnonneg := positiveBufferPotential_zeroPlatform_nonneg_right hqdom hqs.le
          (lt_of_not_ge hxone)
        linarith
    · intro hxIoo
      exfalso
      exact (not_lt_of_ge hedgex) (hxIoo.2.trans hcross.2.1)
theorem volume_positiveBufferPotential_zeroPlatform_negativeSet
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    volume {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential (s q) (A q) x < 0} =
      ENNReal.ofReal (Lambda q) := by
  have hleft := zeroPlatformNegativeLeftEndpoint_ge_neg_two hq hqs
  have hcross := zeroPlatformNegativeEndpoints_order hq hqs
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hrightTwo : zeroPlatformNegativeRightEndpoint q < 2 := by
    have ha2 := positiveBufferDistanceLeft_lt_two hs.1 hs.2
    linarith [hcross.2.1]
  have hsubset : Ioo (zeroPlatformNegativeLeftEndpoint q) (zeroPlatformNegativeRightEndpoint q) ⊆ Icc (-2 : ℝ) 2 := by
    intro x hx
    exact ⟨hleft.trans hx.1.le, hx.2.trans hrightTwo |>.le⟩
  calc
    volume {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
          positiveBufferPotential (s q) (A q) x < 0} =
        volume (Ioo (zeroPlatformNegativeLeftEndpoint q) (zeroPlatformNegativeRightEndpoint q)) := by
      apply measure_congr
      have hae : ∀ᵐ x : ℝ ∂volume, x ≠ -1 := by
        rw [ae_iff]
        simpa only [not_ne_iff] using!
          (show volume ({-1} : Set ℝ) = 0 from Real.volume_singleton)
      filter_upwards [hae] with x hx
      change (x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential (s q) (A q) x < 0) ↔
          (x ∈ Ioo (zeroPlatformNegativeLeftEndpoint q) (zeroPlatformNegativeRightEndpoint q))
      rw [positiveBufferPotential_zeroPlatform_neg_iff hq hqs hx]
      constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨hsubset h, h⟩
    _ = ENNReal.ofReal (zeroPlatformNegativeRightEndpoint q - zeroPlatformNegativeLeftEndpoint q) := by
      rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (Lambda q) := by rw [zeroPlatformNegativeEndpoints_length]
theorem tendsto_positiveBufferPotential_alpha
    {q x : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    Tendsto
      (fun n ↦ positiveBufferPotential (s q) (positiveBufferAlpha q n) x)
      atTop (nhds (positiveBufferPotential (s q) (A q) x)) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hAs := A_le_s_of_pos_le_qSoft hq hqs.le
  let E : ℝ := (1 / Real.pi) *
    (∫ theta : ℝ in 0..Real.pi,
      Real.log |(x + 1) - platformAngularDistance
        (positiveBufferDistanceLeft (s q)) theta|)
  let B : ℝ := Real.log |x + 1| - (1 / Real.pi) *
    (∫ theta : ℝ in 0..Real.pi,
      (Real.sqrt (2 * positiveBufferDistanceLeft (s q)) /
          platformAngularDistance
            (positiveBufferDistanceLeft (s q)) theta) *
        Real.log |(x + 1) - platformAngularDistance
          (positiveBufferDistanceLeft (s q)) theta|)
  have hn (n : ℕ) :
      positiveBufferPotential (s q) (positiveBufferAlpha q n) x =
        E + positiveBufferAlpha q n * B := by
    have h := positiveBufferPotential_eq_equilibrium_add_atom_sub_balayage
      hs.1 hs.2 (positiveBufferAlpha_nonneg hq hqs n)
      (positiveBufferAlpha_le_s hq hqs n) (d := x + 1)
    simpa only [add_sub_cancel_right, E, B] using! h
  have hlimit : positiveBufferPotential (s q) (A q) x = E + A q * B := by
    have h := positiveBufferPotential_eq_equilibrium_add_atom_sub_balayage
      hs.1 hs.2 hA.1.le hAs (d := x + 1)
    simpa only [add_sub_cancel_right, E, B] using! h
  rw [show (fun n ↦ positiveBufferPotential (s q)
      (positiveBufferAlpha q n) x) =
      fun n ↦ E + positiveBufferAlpha q n * B by
        funext n
        exact hn n,
    hlimit]
  exact tendsto_const_nhds.add
    (tendsto_positiveBufferAlpha.mul tendsto_const_nhds)
theorem finite_positiveBufferPotential_zeroPlatform_off_support_zero
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    {x : ℝ | x ∉ Icc (positiveBufferDistanceLeft (s q) - 1) 1 ∧
      positiveBufferPotential (s q) (A q) x = 0}.Finite := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hAs := A_le_s_of_pos_le_qSoft hq hqs.le
  let U : ℝ → ℝ := positiveBufferPotential (s q) (A q)
  let ell : ℝ := positiveBufferDistanceLeft (s q) - 1
  let Zleft : Set ℝ := {x | x ∈ Iio (-1 : ℝ) ∧ U x = 0}
  let Zgap : Set ℝ := {x | x ∈ Ioo (-1 : ℝ) ell ∧ U x = 0}
  let Zright : Set ℝ := {x | x ∈ Ioi (1 : ℝ) ∧ U x = 0}
  let Cover : Set ℝ := Zleft ∪ ({-1} ∪ (Zgap ∪ Zright))
  have hZleft : Zleft.Finite := by
    apply finite_zeroSet_of_strictConcaveOn
    simpa only [Zleft, U] using! positiveBufferPotential_strictConcaveOn_left
      hs.1 hs.2 hA.1 hAs
  have hZgap : Zgap.Finite := by
    apply finite_zeroSet_of_strictConcaveOn
    simpa only [Zgap, U, ell] using!
      positiveBufferPotential_strictConcaveOn_gap hs.1 hs.2 hA.1 hAs
  have hZright : Zright.Finite := by
    apply finite_zeroSet_of_strictConcaveOn
    simpa only [Zright, U] using!
      positiveBufferPotential_strictConcaveOn_right hs.1 hs.2 hA.1 hAs
  have hCover : Cover.Finite := by
    exact hZleft.union ((Set.finite_singleton (-1 : ℝ)).union
      (hZgap.union hZright))
  apply hCover.subset
  intro x hx
  have hxzero : U x = 0 := by simpa only [U] using! hx.2
  by_cases hxleft : x < -1
  · exact Or.inl ⟨hxleft, hxzero⟩
  by_cases hxatom : x = -1
  · exact Or.inr (Or.inl hxatom)
  have hxatomRight : -1 < x :=
    lt_of_le_of_ne (le_of_not_gt hxleft) (Ne.symm hxatom)
  by_cases hxedge : x < ell
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hxatomRight, hxedge⟩, hxzero⟩))
  have hxedgeLe : ell ≤ x := le_of_not_gt hxedge
  have hxright : 1 < x := by
    by_contra hnot
    apply hx.1
    simpa only [ell] using! ⟨hxedgeLe, le_of_not_gt hnot⟩
  exact Or.inr (Or.inr (Or.inr ⟨hxright, hxzero⟩))
theorem aestronglyMeasurable_positiveBufferPotential
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    AEStronglyMeasurable (positiveBufferPotential s alpha)
      (volume.restrict (Icc (-2 : ℝ) 2)) := by
  have heq := logarithmicPotentialLp_positiveBuffer_ae
    hs hs1 halpha halphas (a := (-2 : ℝ)) (b := 2) (by norm_num)
  exact (L1.integrable_coeFn _).aestronglyMeasurable.congr heq
theorem tendsto_positiveBuffer_negativeSet_volume
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    Tendsto
      (fun n ↦ volume {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential (s q) (positiveBufferAlpha q n) x < 0})
      atTop (nhds (ENNReal.ofReal (Lambda q))) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hAs := A_le_s_of_pos_le_qSoft hq hqs.le
  let mu : Measure ℝ := volume.restrict (Icc (-2 : ℝ) 2)
  let N : ℝ → Set ℝ := fun alpha ↦
    {x | positiveBufferPotential (s q) alpha x < 0}
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (N (positiveBufferAlpha q n)).indicator fun _ ↦ 1
  let f : ℝ → ℝ≥0∞ := (N (A q)).indicator fun _ ↦ 1
  have hmeasN (n : ℕ) : NullMeasurableSet
      (N (positiveBufferAlpha q n)) mu := by
    apply nullMeasurableSet_lt
    · simpa only [mu] using!
        (aestronglyMeasurable_positiveBufferPotential
        hs.1 hs.2 (positiveBufferAlpha_nonneg hq hqs n)
        (positiveBufferAlpha_le_s hq hqs n)).aemeasurable
    · exact stronglyMeasurable_const.measurable.aemeasurable
  have hmeasLimit : NullMeasurableSet (N (A q)) mu := by
    apply nullMeasurableSet_lt
    · simpa only [mu] using!
        (aestronglyMeasurable_positiveBufferPotential
          hs.1 hs.2 hA.1.le hAs).aemeasurable
    · exact stronglyMeasurable_const.measurable.aemeasurable
  have hfiniteZero := finite_positiveBufferPotential_zeroPlatform_off_support_zero hq hqs
  have hzeroVolume : volume {x : ℝ |
      x ∉ Icc (positiveBufferDistanceLeft (s q) - 1) 1 ∧
        positiveBufferPotential (s q) (A q) x = 0} = 0 :=
    hfiniteZero.measure_zero volume
  have haeCasesVolume : ∀ᵐ x : ℝ ∂volume,
      x ∈ Icc (positiveBufferDistanceLeft (s q) - 1) 1 ∨
        positiveBufferPotential (s q) (A q) x ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null (t := {x : ℝ |
      x ∉ Icc (positiveBufferDistanceLeft (s q) - 1) 1 ∧
        positiveBufferPotential (s q) (A q) x = 0})
    · intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      push_neg at hx
      exact hx
    · exact hzeroVolume
  have haeCases : ∀ᵐ x : ℝ ∂mu,
      x ∈ Icc (positiveBufferDistanceLeft (s q) - 1) 1 ∨
        positiveBufferPotential (s q) (A q) x ≠ 0 := by
    exact ae_restrict_of_ae haeCasesVolume
  have hlim : ∀ᵐ x : ℝ ∂mu,
      Tendsto (fun n ↦ F n x) atTop (nhds (f x)) := by
    filter_upwards [haeCases] with x hx
    rcases hx with hxsupport | hxne
    · have hzero : positiveBufferPotential (s q) (A q) x = 0 := by
        rw [positiveBufferPotential_eq_platformValue
          hs.1 hs.2 hA.1.le hAs hxsupport]
        exact positiveBufferPlatformValue_s_A_eq_zero hqdom
      have hpos (n : ℕ) : 0 <
          positiveBufferPotential (s q) (positiveBufferAlpha q n) x :=
        positiveBufferPotential_s_pos_of_A_lt hqdom
          (positiveBufferAlpha_nonneg hq hqs n)
          (A_lt_positiveBufferAlpha hq hqs n)
          (positiveBufferAlpha_le_s hq hqs n) hxsupport
      have heq : (fun n ↦ F n x) = fun _n ↦ (0 : ℝ≥0∞) := by
        funext n
        simp only [F, N, Set.indicator_apply, mem_ofPred_eq,
          not_lt_of_ge (hpos n).le, if_false]
      have hfeq : f x = 0 := by
        simp only [f, N, Set.indicator_apply, mem_ofPred_eq, hzero,
          lt_self_iff_false, if_false]
      rw [heq, hfeq]
      exact tendsto_const_nhds
    · have ht := tendsto_positiveBufferPotential_alpha hq hqs (x := x)
      rcases lt_or_gt_of_ne hxne with hxneg | hxpos
      · have hev : ∀ᶠ n in atTop,
            positiveBufferPotential (s q) (positiveBufferAlpha q n) x < 0 :=
          ht.eventually (isOpen_Iio.mem_nhds hxneg)
        refine (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [hev] with n hn
        simp only [F, f, N, Set.indicator_apply, mem_ofPred_eq, hn,
          hxneg, if_true]
      · have hev : ∀ᶠ n in atTop, 0 <
            positiveBufferPotential (s q) (positiveBufferAlpha q n) x :=
          ht.eventually (isOpen_Ioi.mem_nhds hxpos)
        refine (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [hev] with n hn
        simp only [F, f, N, Set.indicator_apply, mem_ofPred_eq,
          not_lt_of_ge hn.le, not_lt_of_ge hxpos.le, if_false]
  have hDCT : Tendsto (fun n ↦ ∫⁻ x, F n x ∂mu) atTop
      (nhds (∫⁻ x, f x ∂mu)) := by
    apply tendsto_lintegral_of_dominated_convergence'
      (bound := fun _x : ℝ ↦ (1 : ℝ≥0∞))
    · intro n
      exact (stronglyMeasurable_const.aestronglyMeasurable.indicator₀
        (hmeasN n)).aemeasurable
    · intro n
      filter_upwards with x
      simp only [F, Set.indicator_apply]
      split_ifs <;> simp
    · rw [lintegral_one]
      exact (measure_ne_top mu Set.univ)
    · exact hlim
  have hlin (n : ℕ) : (∫⁻ x, F n x ∂mu) =
      volume {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential (s q) (positiveBufferAlpha q n) x < 0} := by
    rw [show F n = (N (positiveBufferAlpha q n)).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) by rfl,
      lintegral_indicator_const₀ (hmeasN n) 1, one_mul]
    change (volume.restrict (Icc (-2 : ℝ) 2))
      (N (positiveBufferAlpha q n)) = _
    rw [Measure.restrict_apply₀ (hmeasN n)]
    congr 1
    ext x
    simp only [N, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    tauto
  have hlinLimit : (∫⁻ x, f x ∂mu) =
      volume {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential (s q) (A q) x < 0} := by
    rw [show f = (N (A q)).indicator (fun _ ↦ (1 : ℝ≥0∞)) by rfl,
      lintegral_indicator_const₀ hmeasLimit 1, one_mul]
    change (volume.restrict (Icc (-2 : ℝ) 2)) (N (A q)) = _
    rw [Measure.restrict_apply₀ hmeasLimit]
    congr 1
    ext x
    simp only [N, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    tauto
  simp_rw [hlin, hlinLimit, volume_positiveBufferPotential_zeroPlatform_negativeSet hq hqs] at hDCT
  exact hDCT
theorem positiveBufferRecoveryAt_of_pos_lt_qSoft
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    PositiveBufferRecoveryAt q := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  constructor
  · intro n
    exact volume_positiveBufferPotential_zeroSet_s_of_A_lt hqdom
      (positiveBufferAlpha_nonneg hq hqs n)
      (A_lt_positiveBufferAlpha hq hqs n)
      (positiveBufferAlpha_le_s hq hqs n)
  · exact tendsto_positiveBuffer_negativeSet_volume hq hqs
theorem positiveBufferRecoveryCertificate_of_qStar_mem_Ioo
    (hqStar : qStar ∈ Ioo (0 : ℝ) qSoft) :
    PositiveBufferRecoveryCertificate :=
  ⟨hqStar.1, hqStar.2,
    positiveBufferRecoveryAt_of_pos_lt_qSoft hqStar.1 hqStar.2⟩
theorem positiveBufferRecoveryCertificate_of_qStar_decimal_bounds
    (hlower : (qStarLowerRat : ℝ) < qStar)
    (hupper : qStar < (qStarUpperRat : ℝ)) :
    PositiveBufferRecoveryCertificate := by
  apply positiveBufferRecoveryCertificate_of_qStar_mem_Ioo
  exact ⟨qStar_candidate_interval_in_domain.1.trans hlower,
    hupper.trans qStar_candidate_interval_in_domain.2⟩
theorem positiveBufferRecoveryCertificate_of_oneCut_global_certificate
    {c : ℝ}
    (hcbox : (qStarLowerRat : ℝ) < c ∧ c < (qStarUpperRat : ℝ))
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, LambdaDerivativeFormula q < 0)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < LambdaDerivativeFormula q)
    (hend : Lambda c < Lambda qSoft)
    (hLbox : (lambdaLowerRat : ℝ) < Lambda c ∧
      Lambda c < (lambdaUpperRat : ℝ)) :
    PositiveBufferRecoveryCertificate := by
  obtain ⟨_, _, hqStarLower, hqStarUpper, _, _⟩ :=
    oneCut_global_certificate_reduction hcbox hneg hpos hend hLbox
  have hlower : (qStarLowerRat : ℝ) < qStar := by
    have heq : (25715536866527 / 10 ^ 15 : ℝ) =
        (qStarLowerRat : ℝ) := by
      norm_num [qStarLowerRat]
    rwa [← heq]
  have hupper : qStar < (qStarUpperRat : ℝ) := by
    have heq : (25715536866528 / 10 ^ 15 : ℝ) =
        (qStarUpperRat : ℝ) := by
      norm_num [qStarUpperRat]
    rwa [← heq]
  exact positiveBufferRecoveryCertificate_of_qStar_decimal_bounds
    hlower hupper
end
end Erdos1038
end
section
open scoped ENNReal
open Filter Polynomial Set Topology
namespace Erdos1038
noncomputable section
theorem mainTheorem_of_remaining_certificates
    {c : ℝ}
    (hcbox : (qStarLowerRat : ℝ) < c ∧ c < (qStarUpperRat : ℝ))
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, LambdaDerivativeFormula q < 0)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < LambdaDerivativeFormula q)
    (hend : Lambda c < Lambda qSoft)
    (hLbox : (lambdaLowerRat : ℝ) < Lambda c ∧
      Lambda c < (lambdaUpperRat : ℝ))
    (hhigh : HighKEndpointStrictLowerBound)
    (hrecovery : ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop
        (𝓝 (ENNReal.ofReal L))) :
    MainTheorem := by
  obtain ⟨hlambdaUnique, hlambdaMin, hqStarLower, hqStarUpper,
      hLLower, hLUpper⟩ :=
    oneCut_global_certificate_reduction hcbox hneg hpos hend hLbox
  have hLtwo : L < 2 := by
    exact hLUpper.trans (by norm_num)
  obtain ⟨hinfimum, hlowerStrict⟩ :=
    mainTheorem_lower_clauses_of_highKEndpointStrictLowerBound
      hLtwo hhigh hrecovery
  obtain ⟨hsupremum, hextremizers, hequality⟩ :=
    mainTheorem_upper_clauses
  obtain ⟨hsoftUnique, hsoftRoot, hsoftLower, hsoftUpper⟩ :=
    mainTheorem_softEdge_clause
  exact ⟨hsoftUnique, hsoftRoot, hsoftLower, hsoftUpper,
    mainTheorem_exterior_clause,
    hlambdaUnique, hlambdaMin, hqStarLower, hqStarUpper,
    hLLower, hLUpper, hinfimum, hsupremum, hlowerStrict,
    hextremizers, hequality⟩
theorem mainTheorem_of_remaining_positiveBuffer_certificates
    {c : ℝ}
    (hcbox : (qStarLowerRat : ℝ) < c ∧ c < (qStarUpperRat : ℝ))
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, LambdaDerivativeFormula q < 0)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < LambdaDerivativeFormula q)
    (hend : Lambda c < Lambda qSoft)
    (hLbox : (lambdaLowerRat : ℝ) < Lambda c ∧
      Lambda c < (lambdaUpperRat : ℝ))
    (hhigh : HighKEndpointStrictLowerBound)
    (hrecovery : PositiveBufferRecoveryCertificate) :
    MainTheorem := by
  apply mainTheorem_of_remaining_certificates
    hcbox hneg hpos hend hLbox hhigh
  exact mainTheorem_recovery_clause_of_positiveBufferRecoveryCertificate
    hrecovery
theorem mainTheorem_of_remaining_oneCut_highK_certificates
    {c : ℝ}
    (hcbox : (qStarLowerRat : ℝ) < c ∧ c < (qStarUpperRat : ℝ))
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, LambdaDerivativeFormula q < 0)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < LambdaDerivativeFormula q)
    (hend : Lambda c < Lambda qSoft)
    (hLbox : (lambdaLowerRat : ℝ) < Lambda c ∧
      Lambda c < (lambdaUpperRat : ℝ))
    (hhigh : HighKEndpointStrictLowerBound) :
    MainTheorem := by
  apply mainTheorem_of_remaining_positiveBuffer_certificates
    hcbox hneg hpos hend hLbox hhigh
  exact positiveBufferRecoveryCertificate_of_oneCut_global_certificate
    hcbox hneg hpos hend hLbox
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
inductive IntervalExpr (n : Nat) where
  | rat (r : Rat)
  | var (i : Fin n)
  | add (a b : IntervalExpr n)
  | neg (a : IntervalExpr n)
  | mul (a b : IntervalExpr n)
  | inv (a : IntervalExpr n)
  | log (terms : Nat) (a : IntervalExpr n)
  | log2Shift (terms shift : Nat) (a : IntervalExpr n)
deriving DecidableEq, Repr
namespace IntervalExpr
def sub {n : Nat} (a b : IntervalExpr n) : IntervalExpr n := add a (neg b)
def div {n : Nat} (a b : IntervalExpr n) : IntervalExpr n := mul a (inv b)
def sq {n : Nat} (a : IntervalExpr n) : IntervalExpr n := mul a a
def cube {n : Nat} (a : IntervalExpr n) : IntervalExpr n := mul (mul a a) a
def evalReal {n : Nat} (x : Fin n → ℝ) : IntervalExpr n → ℝ
  | .rat r => (r : ℝ)
  | .var i => x i
  | .add a b => evalReal x a + evalReal x b
  | .neg a => -evalReal x a
  | .mul a b => evalReal x a * evalReal x b
  | .inv a => (evalReal x a)⁻¹
  | .log _ a => Real.log (evalReal x a)
  | .log2Shift _ _ a => Real.log (evalReal x a)
def log2ShiftInterval (terms shift : Nat) (A : RatInterval) :
    Option RatInterval := do
  let scaled := RatInterval.mul (RatInterval.point ((2 : Rat) ^ shift)) A
  let logScaled ← RatInterval.logDyadic? terms scaled
  let logTwo ← RatInterval.logDyadic? terms (RatInterval.point 2)
  pure (RatInterval.sub logScaled
    (RatInterval.mul (RatInterval.point (shift : Rat)) logTwo))
def evalInterval {n : Nat} (X : Fin n → RatInterval) :
    IntervalExpr n → Option RatInterval
  | .rat r => some (RatInterval.point r)
  | .var i => some (X i)
  | .add a b => do
      let A ← evalInterval X a
      let B ← evalInterval X b
      pure (RatInterval.add A B)
  | .neg a => do
      let A ← evalInterval X a
      pure (RatInterval.neg A)
  | .mul a b => do
      let A ← evalInterval X a
      let B ← evalInterval X b
      pure (RatInterval.mul A B)
  | .inv a => do
      let A ← evalInterval X a
      RatInterval.inv? A
  | .log terms a => do
      let A ← evalInterval X a
      RatInterval.logDyadic? terms A
  | .log2Shift terms shift a => do
      let A ← evalInterval X a
      log2ShiftInterval terms shift A
theorem log2ShiftInterval_sound {terms shift : Nat} {A I : RatInterval}
    {x : ℝ} (hAord : A.Ordered) (hAx : A.Contains x)
    (hI : log2ShiftInterval terms shift A = some I) :
    I.Ordered ∧ I.Contains (Real.log x) := by
  let p : Rat := (2 : Rat) ^ shift
  let scaled := RatInterval.mul (RatInterval.point p) A
  cases hscaled : RatInterval.logDyadic? terms scaled with
  | none => simp [log2ShiftInterval, p, scaled, hscaled] at hI
  | some L =>
      cases htwo : RatInterval.logDyadic? terms (RatInterval.point 2) with
      | none => simp [log2ShiftInterval, p, scaled, hscaled, htwo] at hI
      | some T =>
          have hEq : RatInterval.sub L
              (RatInterval.mul (RatInterval.point (shift : Rat)) T) = I := by
            simpa [log2ShiftInterval, p, scaled, hscaled, htwo] using! hI
          symm at hEq
          subst I
          have hpord := RatInterval.point_ordered p
          have hpcontains := RatInterval.point_contains p
          have hscaledOrd : scaled.Ordered :=
            RatInterval.mul_ordered hpord hAord
          have hscaledContains : scaled.Contains ((p : ℝ) * x) :=
            RatInterval.mul_contains hpcontains hAx
          have hLord := RatInterval.logDyadic_ordered hscaledOrd hscaled
          have hLcontains := RatInterval.logDyadic_contains hscaledContains hscaled
          have hTord := RatInterval.logDyadic_ordered
            (RatInterval.point_ordered (2 : Rat)) htwo
          have hTcontains := RatInterval.logDyadic_contains
            (RatInterval.point_contains (2 : Rat)) htwo
          have hkord := RatInterval.point_ordered (shift : Rat)
          have hkcontains := RatInterval.point_contains (shift : Rat)
          have hmulOrd := RatInterval.mul_ordered hkord hTord
          have hmulContains := RatInterval.mul_contains hkcontains hTcontains
          have hsubOrd := RatInterval.sub_ordered hLord hmulOrd
          have hsubContains := RatInterval.sub_contains hLcontains hmulContains
          have hscaledLo : (0 : Rat) < scaled.lo := by
            by_cases hlo : (0 : Rat) < scaled.lo
            · exact hlo
            · simp [RatInterval.logDyadic?, RatInterval.logRangeReduced?, hlo] at hscaled
          have hprodpos : 0 < (p : ℝ) * x := by
            have hlo : (0 : ℝ) < (scaled.lo : ℝ) := by exact_mod_cast hscaledLo
            exact hlo.trans_le hscaledContains.1
          have hp : 0 < (p : ℝ) := by
            dsimp [p]
            positivity
          have hx : 0 < x := by
            rcases (mul_pos_iff.mp hprodpos) with h | h
            · exact h.2
            · exact False.elim ((not_lt_of_ge hp.le) h.1)
          have hpcast : (p : ℝ) = (2 : ℝ) ^ shift := by
            simp [p]
          have hkcast : (((shift : Rat) : ℝ)) = (shift : ℝ) := by
            norm_num
          have hid : Real.log ((p : ℝ) * x) -
              ((shift : Rat) : ℝ) * Real.log (2 : ℝ) = Real.log x := by
            rw [Real.log_mul hp.ne' hx.ne', hpcast, Real.log_pow, hkcast]
            ring
          exact ⟨hsubOrd, hid ▸ hsubContains⟩
theorem evalInterval_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i)) :
    ∀ (e : IntervalExpr n) (I : RatInterval),
      evalInterval X e = some I →
        I.Ordered ∧ I.Contains (evalReal x e) := by
  intro e
  induction e with
  | rat r =>
      intro I hI
      simp only [evalInterval, Option.some.injEq] at hI
      subst I
      exact ⟨RatInterval.point_ordered r, RatInterval.point_contains r⟩
  | var i =>
      intro I hI
      simp only [evalInterval, Option.some.injEq] at hI
      subst I
      exact ⟨hordered i, hcontains i⟩
  | add a b iha ihb =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          cases hb : evalInterval X b with
          | none => simp [evalInterval, ha, hb] at hI
          | some B =>
              have hEq : RatInterval.add A B = I := by
                simpa [evalInterval, ha, hb] using! hI
              symm at hEq
              subst I
              exact ⟨RatInterval.add_ordered (iha A ha).1 (ihb B hb).1,
                RatInterval.add_contains (iha A ha).2 (ihb B hb).2⟩
  | neg a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hEq : RatInterval.neg A = I := by
            simpa [evalInterval, ha] using! hI
          symm at hEq
          subst I
          exact ⟨RatInterval.neg_ordered (ih A ha).1,
            RatInterval.neg_contains (ih A ha).2⟩
  | mul a b iha ihb =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          cases hb : evalInterval X b with
          | none => simp [evalInterval, ha, hb] at hI
          | some B =>
              have hEq : RatInterval.mul A B = I := by
                simpa [evalInterval, ha, hb] using! hI
              symm at hEq
              subst I
              exact ⟨RatInterval.mul_ordered (iha A ha).1 (ihb B hb).1,
                RatInterval.mul_contains (iha A ha).2 (ihb B hb).2⟩
  | inv a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : RatInterval.inv? A = some I := by
            simpa [evalInterval, ha] using! hI
          exact ⟨RatInterval.inv_ordered hA.1 hI',
            RatInterval.inv_contains hA.2 hI'⟩
  | log terms a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : RatInterval.logDyadic? terms A = some I := by
            simpa [evalInterval, ha] using! hI
          exact ⟨RatInterval.logDyadic_ordered hA.1 hI',
            RatInterval.logDyadic_contains hA.2 hI'⟩
  | log2Shift terms shift a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : log2ShiftInterval terms shift A = some I := by
            simpa [evalInterval, ha] using! hI
          exact log2ShiftInterval_sound hA.1 hA.2 hI'
theorem evalInterval_lt_zero {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n} {I : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (heval : evalInterval X e = some I) (hneg : I.hi < 0) :
    evalReal x e < 0 := by
  have hsound := (evalInterval_sound hordered hcontains e I heval).2.2
  have hcast : (I.hi : ℝ) < 0 := by exact_mod_cast hneg
  exact hsound.trans_lt hcast
theorem evalInterval_pos {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n} {I : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (heval : evalInterval X e = some I) (hpos : 0 < I.lo) :
    0 < evalReal x e := by
  have hsound := (evalInterval_sound hordered hcontains e I heval).2.1
  have hcast : 0 < (I.lo : ℝ) := by exact_mod_cast hpos
  exact hcast.trans_le hsound
def eRat {n : Nat} (r : Rat) : IntervalExpr n := .rat r
def eZero {n : Nat} : IntervalExpr n := eRat 0
def eOne {n : Nat} : IntervalExpr n := eRat 1
def eTwo {n : Nat} : IntervalExpr n := eRat 2
def eFour {n : Nat} : IntervalExpr n := eRat 4
def qExpr : IntervalExpr 3 := .var 0
def zpExpr : IntervalExpr 3 := .var 1
def zmExpr : IntervalExpr 3 := .var 2
def onePlusQExpr : IntervalExpr 3 := .add eOne qExpr
def HExpr : IntervalExpr 3 := .div (.mul eTwo qExpr) (.sq onePlusQExpr)
def HprimeExpr : IntervalExpr 3 :=
  .div (.mul eTwo (.sub eOne qExpr)) (.cube onePlusQExpr)
def logQExpr (terms shift : Nat) : IntervalExpr 3 :=
  .log2Shift terms shift qExpr
def logHExpr (terms shift : Nat) : IntervalExpr 3 :=
  .log2Shift terms shift HExpr
def AExpr (terms shift : Nat) : IntervalExpr 3 :=
  .div (logHExpr terms shift) (logQExpr terms shift)
def AprimeExpr (terms shift : Nat) : IntervalExpr 3 :=
  .div
    (.sub (.mul (.div HprimeExpr HExpr) (logQExpr terms shift))
      (.mul (logHExpr terms shift) (.inv qExpr)))
    (.sq (logQExpr terms shift))
def scaledDprimeExpr : IntervalExpr 3 := .neg (.div eTwo onePlusQExpr)
def scaledDExpr (terms : Nat) : IntervalExpr 3 :=
  .log terms (.div eTwo (.sq onePlusQExpr))
def innerLogArgumentExpr : IntervalExpr 3 :=
  .div (.sub zpExpr (.sq qExpr)) (.sub eOne zpExpr)
def outerLogArgumentExpr : IntervalExpr 3 :=
  .div (.sub zmExpr (.sq qExpr)) (.sub zmExpr eOne)
def innerResidualExpr (terms shift : Nat) : IntervalExpr 3 :=
  .sub (.sub (.mul (AExpr terms shift) (.log terms innerLogArgumentExpr))
    (.log terms zpExpr))
    (scaledDExpr terms)
def outerResidualExpr (terms shift : Nat) : IntervalExpr 3 :=
  .sub (.sub (.mul (AExpr terms shift) (.log terms outerLogArgumentExpr))
    (.log terms zmExpr))
    (scaledDExpr terms)
def innerPartialZExpr (terms shift : Nat) : IntervalExpr 3 :=
  .sub
    (.mul (AExpr terms shift)
      (.add (.inv (.sub zpExpr (.sq qExpr)))
        (.inv (.sub eOne zpExpr))))
    (.inv zpExpr)
def outerPartialZExpr (terms shift : Nat) : IntervalExpr 3 :=
  .sub
    (.mul (AExpr terms shift)
      (.sub (.inv (.sub zmExpr (.sq qExpr)))
        (.inv (.sub zmExpr eOne))))
    (.inv zmExpr)
def innerPartialQExpr (terms shift : Nat) : IntervalExpr 3 :=
  .sub
    (.sub
      (.mul (AprimeExpr terms shift) (.log terms innerLogArgumentExpr))
      (.div (.mul (.mul (AExpr terms shift) eTwo) qExpr)
        (.sub zpExpr (.sq qExpr))))
    scaledDprimeExpr
def outerPartialQExpr (terms shift : Nat) : IntervalExpr 3 :=
  .sub
    (.sub
      (.mul (AprimeExpr terms shift) (.log terms outerLogArgumentExpr))
      (.div (.mul (.mul (AExpr terms shift) eTwo) qExpr)
        (.sub zmExpr (.sq qExpr))))
    scaledDprimeExpr
def zpSlopeExpr (terms shift : Nat) : IntervalExpr 3 :=
  .neg (.div (innerPartialQExpr terms shift) (innerPartialZExpr terms shift))
def zmSlopeExpr (terms shift : Nat) : IntervalExpr 3 :=
  .neg (.div (outerPartialQExpr terms shift) (outerPartialZExpr terms shift))
def scaledHExpr : IntervalExpr 3 := .div eTwo (.sq onePlusQExpr)
def scaledKExpr : IntervalExpr 3 :=
  .div (.mul eTwo (.sq qExpr)) (.sq onePlusQExpr)
def scaledHprimeExpr : IntervalExpr 3 := .neg (.div eFour (.cube onePlusQExpr))
def scaledKprimeExpr : IntervalExpr 3 :=
  .div (.mul eFour qExpr) (.cube onePlusQExpr)
def lambdaDerivativeExpr (terms shift : Nat) : IntervalExpr 3 :=
  .add
    (.add
      (.mul scaledHprimeExpr (.sub zmExpr zpExpr))
      (.mul scaledHExpr
        (.sub (zmSlopeExpr terms shift) (zpSlopeExpr terms shift))))
    (.add
      (.mul scaledKprimeExpr (.sub (.inv zmExpr) (.inv zpExpr)))
      (.mul scaledKExpr
        (.add
          (.neg (.div (zmSlopeExpr terms shift) (.sq zmExpr)))
          (.div (zpSlopeExpr terms shift) (.sq zpExpr)))))
def lambdaExpr : IntervalExpr 3 :=
  .add
    (.mul scaledHExpr (.sub zmExpr zpExpr))
    (.mul scaledKExpr (.sub (.inv zmExpr) (.inv zpExpr)))
def scaledZPlusSlopeAt (q zp : ℝ) : ℝ :=
  -scaledInnerPartialQ q zp / scaledInnerPartialZ q zp
def scaledZMinusSlopeAt (q zm : ℝ) : ℝ :=
  -scaledOuterPartialQ q zm / scaledOuterPartialZ q zm
def scaledLambdaDerivativeAt (q zp zm : ℝ) : ℝ :=
  scaledHprime q * (zm - zp) +
    scaledH q * (scaledZMinusSlopeAt q zm - scaledZPlusSlopeAt q zp) +
    scaledKprime q * (zm⁻¹ - zp⁻¹) +
    scaledK q *
      (-scaledZMinusSlopeAt q zm / zm ^ 2 +
        scaledZPlusSlopeAt q zp / zp ^ 2)
theorem scaledLambdaDerivativeFormula_eq_at (q : ℝ) :
    scaledLambdaDerivativeFormula q =
      scaledLambdaDerivativeAt q (zPlus q) (zMinus q) := by
  rfl
@[simp] theorem qExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] qExpr = q := by
  simp [qExpr, evalReal]
@[simp] theorem zpExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] zpExpr = zp := by
  simp [zpExpr, evalReal]
@[simp] theorem zmExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] zmExpr = zm := by
  simp [zmExpr, evalReal]
@[simp] theorem onePlusQExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] onePlusQExpr = 1 + q := by
  simp [onePlusQExpr, eOne, eRat, evalReal]
@[simp] theorem HExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] HExpr = H q := by
  simp only [HExpr, eTwo, eRat, div, sq, evalReal, qExpr_eval,
    onePlusQExpr_eval, Rat.cast_ofNat]
  rw [H]
  ring
@[simp] theorem HprimeExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] HprimeExpr = Hprime q := by
  simp only [HprimeExpr, eOne, eTwo, eRat, sub, div, cube, evalReal,
    qExpr_eval, onePlusQExpr_eval, Rat.cast_ofNat]
  rw [Hprime]
  ring
@[simp] theorem logQExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (logQExpr terms shift) = Real.log q := by
  simp [logQExpr, evalReal]
@[simp] theorem logHExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (logHExpr terms shift) = Real.log (H q) := by
  simp [logHExpr, evalReal]
@[simp] theorem AExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (AExpr terms shift) = A q := by
  simp only [AExpr, div, evalReal, logHExpr_eval, logQExpr_eval]
  rw [A]
  rfl
@[simp] theorem AprimeExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (AprimeExpr terms shift) = Aprime q := by
  simp only [AprimeExpr, sub, div, sq, evalReal, HprimeExpr_eval,
    HExpr_eval, logQExpr_eval, logHExpr_eval, qExpr_eval]
  rw [Aprime]
  ring
@[simp] theorem scaledDprimeExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] scaledDprimeExpr = scaledDprime q := by
  simp only [scaledDprimeExpr, eTwo, eRat, div, evalReal,
    onePlusQExpr_eval, Rat.cast_ofNat]
  rw [scaledDprime]
  ring
@[simp] theorem scaledDExpr_eval (terms : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (scaledDExpr terms) = scaledD q := by
  simp only [scaledDExpr, eTwo, eRat, div, sq, evalReal,
    onePlusQExpr_eval, Rat.cast_ofNat]
  rw [scaledD]
  congr 1
  ring
@[simp] theorem innerLogArgumentExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] innerLogArgumentExpr =
      (zp - q ^ 2) / (1 - zp) := by
  simp only [innerLogArgumentExpr, eOne, eRat, sub, div, sq, evalReal,
    qExpr_eval, zpExpr_eval, Rat.cast_one]
  ring
@[simp] theorem outerLogArgumentExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] outerLogArgumentExpr =
      (zm - q ^ 2) / (zm - 1) := by
  simp only [outerLogArgumentExpr, eOne, eRat, sub, div, sq, evalReal,
    qExpr_eval, zmExpr_eval, Rat.cast_one]
  ring
theorem innerResidualExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (innerResidualExpr terms shift) =
      scaledInnerResidual (q, zp) := by
  simp only [innerResidualExpr, sub, evalReal, AExpr_eval,
    innerLogArgumentExpr_eval, zpExpr_eval, scaledDExpr_eval]
  rfl
theorem outerResidualExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (outerResidualExpr terms shift) =
      scaledOuterResidual (q, zm) := by
  simp only [outerResidualExpr, sub, evalReal, AExpr_eval,
    outerLogArgumentExpr_eval, zmExpr_eval, scaledDExpr_eval]
  rfl
@[simp] theorem innerPartialZExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (innerPartialZExpr terms shift) =
      scaledInnerPartialZ q zp := by
  simp only [innerPartialZExpr, eOne, eRat, sub, sq, evalReal,
    AExpr_eval, qExpr_eval, zpExpr_eval, Rat.cast_one]
  rw [scaledInnerPartialZ]
  ring
@[simp] theorem outerPartialZExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (outerPartialZExpr terms shift) =
      scaledOuterPartialZ q zm := by
  simp only [outerPartialZExpr, eOne, eRat, sub, sq, evalReal,
    AExpr_eval, qExpr_eval, zmExpr_eval, Rat.cast_one]
  rw [scaledOuterPartialZ]
  ring
@[simp] theorem innerPartialQExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (innerPartialQExpr terms shift) =
      scaledInnerPartialQ q zp := by
  simp only [innerPartialQExpr, eTwo, eRat, sub, div, sq, evalReal,
    AprimeExpr_eval, innerLogArgumentExpr_eval, AExpr_eval, qExpr_eval,
    zpExpr_eval, scaledDprimeExpr_eval, Rat.cast_ofNat]
  rw [scaledInnerPartialQ]
  ring
@[simp] theorem outerPartialQExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (outerPartialQExpr terms shift) =
      scaledOuterPartialQ q zm := by
  simp only [outerPartialQExpr, eTwo, eRat, sub, div, sq, evalReal,
    AprimeExpr_eval, outerLogArgumentExpr_eval, AExpr_eval, qExpr_eval,
    zmExpr_eval, scaledDprimeExpr_eval, Rat.cast_ofNat]
  rw [scaledOuterPartialQ]
  ring
@[simp] theorem zpSlopeExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (zpSlopeExpr terms shift) =
      scaledZPlusSlopeAt q zp := by
  simp only [zpSlopeExpr, div, evalReal, innerPartialQExpr_eval,
    innerPartialZExpr_eval]
  rw [scaledZPlusSlopeAt]
  ring
@[simp] theorem zmSlopeExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (zmSlopeExpr terms shift) =
      scaledZMinusSlopeAt q zm := by
  simp only [zmSlopeExpr, div, evalReal, outerPartialQExpr_eval,
    outerPartialZExpr_eval]
  rw [scaledZMinusSlopeAt]
  ring
@[simp] theorem scaledHExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] scaledHExpr = scaledH q := by
  simp only [scaledHExpr, eTwo, eRat, div, sq, evalReal,
    onePlusQExpr_eval, Rat.cast_ofNat]
  rw [scaledH]
  ring
@[simp] theorem scaledKExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] scaledKExpr = scaledK q := by
  simp only [scaledKExpr, eTwo, eRat, div, sq, evalReal,
    qExpr_eval, onePlusQExpr_eval, Rat.cast_ofNat]
  rw [scaledK]
  ring
@[simp] theorem scaledHprimeExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] scaledHprimeExpr = scaledHprime q := by
  simp only [scaledHprimeExpr, eFour, eRat, div, cube, evalReal,
    onePlusQExpr_eval, Rat.cast_ofNat]
  rw [scaledHprime]
  ring
@[simp] theorem scaledKprimeExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] scaledKprimeExpr = scaledKprime q := by
  simp only [scaledKprimeExpr, eFour, eRat, div, cube, evalReal,
    qExpr_eval, onePlusQExpr_eval, Rat.cast_ofNat]
  rw [scaledKprime]
  ring
theorem lambdaDerivativeExpr_eval (terms shift : Nat) (q zp zm : ℝ) :
    evalReal ![q, zp, zm] (lambdaDerivativeExpr terms shift) =
      scaledLambdaDerivativeAt q zp zm := by
  simp only [lambdaDerivativeExpr, sub, div, sq, evalReal,
    scaledHprimeExpr_eval, scaledHExpr_eval, scaledKprimeExpr_eval,
    scaledKExpr_eval, zpExpr_eval, zmExpr_eval, zpSlopeExpr_eval,
    zmSlopeExpr_eval]
  rw [scaledLambdaDerivativeAt]
  ring
theorem lambdaExpr_eval (q zp zm : ℝ) :
    evalReal ![q, zp, zm] lambdaExpr = scaledLambdaExpression q zp zm := by
  simp only [lambdaExpr, sub, evalReal, scaledHExpr_eval,
    scaledKExpr_eval, zpExpr_eval, zmExpr_eval]
  rw [scaledLambdaExpression, scaledH, scaledK]
  ring
end IntervalExpr
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace IntervalExpr
def directional {n : Nat} (d : Fin n → IntervalExpr n) :
    IntervalExpr n → IntervalExpr n
  | .rat _ => .rat 0
  | .var i => d i
  | .add a b => .add (directional d a) (directional d b)
  | .neg a => .neg (directional d a)
  | .mul a b =>
      .add (.mul (directional d a) b) (.mul a (directional d b))
  | .inv a => .neg (.div (directional d a) (.sq a))
  | .log _ a => .div (directional d a) a
  | .log2Shift _ _ a => .div (directional d a) a
def RegularAt {n : Nat} (x : Fin n → ℝ) : IntervalExpr n → Prop
  | .rat _ => True
  | .var _ => True
  | .add a b => RegularAt x a ∧ RegularAt x b
  | .neg a => RegularAt x a
  | .mul a b => RegularAt x a ∧ RegularAt x b
  | .inv a => RegularAt x a ∧ evalReal x a ≠ 0
  | .log _ a => RegularAt x a ∧ evalReal x a ≠ 0
  | .log2Shift _ _ a => RegularAt x a ∧ evalReal x a ≠ 0
private theorem inv_arg_ne_zero {A J : RatInterval} {x : ℝ}
    (hx : A.Contains x) (h : A.inv? = some J) : x ≠ 0 := by
  by_cases hsign : 0 < A.lo ∨ A.hi < 0
  · rcases hsign with hlo | hhi
    · have hlo' : (0 : ℝ) < (A.lo : ℝ) := by exact_mod_cast hlo
      exact (hlo'.trans_le hx.1).ne'
    · have hhi' : (A.hi : ℝ) < 0 := by exact_mod_cast hhi
      exact (hx.2.trans_lt hhi').ne
  · simp [RatInterval.inv?, hsign] at h
private theorem log_arg_pos {terms : Nat} {A J : RatInterval} {x : ℝ}
    (hx : A.Contains x) (h : A.logDyadic? terms = some J) : 0 < x := by
  by_cases hlo : 0 < A.lo
  · have hlo' : (0 : ℝ) < (A.lo : ℝ) := by exact_mod_cast hlo
    exact hlo'.trans_le hx.1
  · simp [RatInterval.logDyadic?, RatInterval.logRangeReduced?, hlo] at h
private theorem log2Shift_arg_pos {terms shift : Nat}
    {A J : RatInterval} {x : ℝ} (hx : A.Contains x)
    (h : log2ShiftInterval terms shift A = some J) : 0 < x := by
  let p : Rat := (2 : Rat) ^ shift
  let scaled := RatInterval.mul (RatInterval.point p) A
  cases hscaled : RatInterval.logDyadic? terms scaled with
  | none => simp [log2ShiftInterval, p, scaled, hscaled] at h
  | some L =>
      cases htwo : RatInterval.logDyadic? terms (RatInterval.point 2) with
      | none => simp [log2ShiftInterval, p, scaled, hscaled, htwo] at h
      | some T =>
          have hscaledContains : scaled.Contains ((p : ℝ) * x) :=
            RatInterval.mul_contains (RatInterval.point_contains p) hx
          have hscaledLo : (0 : Rat) < scaled.lo := by
            by_cases hlo : (0 : Rat) < scaled.lo
            · exact hlo
            · simp [RatInterval.logDyadic?, RatInterval.logRangeReduced?, hlo] at hscaled
          have hprod : 0 < (p : ℝ) * x := by
            have hlo : (0 : ℝ) < (scaled.lo : ℝ) := by
              exact_mod_cast hscaledLo
            exact hlo.trans_le hscaledContains.1
          have hp : 0 < (p : ℝ) := by
            dsimp [p]
            positivity
          exact (mul_pos_iff.mp hprod).resolve_right (by
            intro hneg
            exact (not_lt_of_ge hp.le) hneg.1) |>.2
theorem regularAt_of_evalInterval {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n} {I : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (h : evalInterval X e = some I) : RegularAt x e := by
  induction e generalizing I with
  | rat r => trivial
  | var i => trivial
  | add a b iha ihb =>
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at h
      | some A =>
          cases hb : evalInterval X b with
          | none => simp [evalInterval, ha, hb] at h
          | some B => exact ⟨iha ha, ihb hb⟩
  | neg a ih =>
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at h
      | some A => exact ih ha
  | mul a b iha ihb =>
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at h
      | some A =>
          cases hb : evalInterval X b with
          | none => simp [evalInterval, ha, hb] at h
          | some B => exact ⟨iha ha, ihb hb⟩
  | inv a ih =>
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at h
      | some A =>
          have hinv : A.inv? = some I := by
            simpa [evalInterval, ha] using! h
          have hAx := (evalInterval_sound hordered hcontains a A ha).2
          exact ⟨ih ha, inv_arg_ne_zero hAx hinv⟩
  | log terms a ih =>
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at h
      | some A =>
          have hlog : A.logDyadic? terms = some I := by
            simpa [evalInterval, ha] using! h
          have hAx := (evalInterval_sound hordered hcontains a A ha).2
          exact ⟨ih ha, (log_arg_pos hAx hlog).ne'⟩
  | log2Shift terms shift a ih =>
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at h
      | some A =>
          have hlog : log2ShiftInterval terms shift A = some I := by
            simpa [evalInterval, ha] using! h
          have hAx := (evalInterval_sound hordered hcontains a A ha).2
          exact ⟨ih ha, (log2Shift_arg_pos hAx hlog).ne'⟩
theorem hasDerivAt_evalReal_directional {n : Nat}
    (d : Fin n → IntervalExpr n) (e : IntervalExpr n)
    {x : Fin n → ℝ} {curve : ℝ → Fin n → ℝ} {t : ℝ}
    (hcurve : ∀ i, HasDerivAt (fun s ↦ curve s i)
      (evalReal x (d i)) t)
    (hvalue : curve t = x) (hreg : RegularAt x e) :
    HasDerivAt (fun s ↦ evalReal (curve s) e)
      (evalReal x (directional d e)) t := by
  induction e with
  | rat r => simpa [evalReal, directional] using! hasDerivAt_const t (r : ℝ)
  | var i =>
      simpa [evalReal, directional, congrFun hvalue i] using! hcurve i
  | add a b iha ihb =>
      simpa [evalReal, directional] using!
        (iha hreg.1).add (ihb hreg.2)
  | neg a ih =>
      simpa [evalReal, directional] using! (ih hreg).neg
  | mul a b iha ihb =>
      simpa [evalReal, directional, hvalue] using!
        (iha hreg.1).mul (ihb hreg.2)
  | inv a ih =>
      have hne : evalReal (curve t) a ≠ 0 := by
        simpa [hvalue] using! hreg.2
      have hderiv := (ih hreg.1).inv hne
      convert! hderiv using 1
      simp only [evalReal, directional, div, sq]
      rw [hvalue]
      field_simp [hreg.2]
  | log terms a ih =>
      have hne : evalReal (curve t) a ≠ 0 := by
        simpa [hvalue] using! hreg.2
      have hderiv := (ih hreg.1).log hne
      simpa [evalReal, directional, div, hvalue] using! hderiv
  | log2Shift terms shift a ih =>
      have hne : evalReal (curve t) a ≠ 0 := by
        simpa [hvalue] using! hreg.2
      have hderiv := (ih hreg.1).log hne
      simpa [evalReal, directional, div, hvalue] using! hderiv
end IntervalExpr
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
private theorem ne_zero_of_contains_of_inv_some
    {D DI : RatInterval} {y : ℝ} (hy : D.Contains y)
    (hinv : D.inv? = some DI) : y ≠ 0 := by
  by_cases hs : 0 < D.lo ∨ D.hi < 0
  · intro hy0
    subst y
    rcases hs with hlo | hhi
    · have hlo' : (0 : ℝ) < (D.lo : ℝ) := by exact_mod_cast hlo
      linarith [hy.1]
    · have hhi' : (D.hi : ℝ) < 0 := by exact_mod_cast hhi
      linarith [hy.2]
  · simp [RatInterval.inv?, hs] at hinv
private theorem ne_zero_of_contains_of_div_some
    {R D Q : RatInterval} {y : ℝ} (hy : D.Contains y)
    (hdiv : R.div? D = some Q) : y ≠ 0 := by
  cases hinv : D.inv? with
  | none => simp [RatInterval.div?, hinv] at hdiv
  | some DI => exact ne_zero_of_contains_of_inv_some hy hinv
theorem intervalNewton_contains_root
    {f f' : ℝ → ℝ} {a b x : ℝ} {center : Rat}
    {R D Q : RatInterval}
    (hx : x ∈ Icc a b)
    (hc : (center : ℝ) ∈ Icc a b)
    (hroot : f x = 0)
    (hderiv : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y)
    (hR : R.Contains (f (center : ℝ)))
    (hD : ∀ y ∈ Icc a b, D.Contains (f' y))
    (hdiv : R.div? D = some Q) :
    (RatInterval.sub (RatInterval.point center) Q).Contains x := by
  let c : ℝ := (center : ℝ)
  have hc' : c ∈ Icc a b := hc
  have hex : ∃ ξ ∈ Icc a b,
      x = c - f c / f' ξ := by
    rcases lt_trichotomy c x with hcx | hcx | hxc
    · have hsegment : Icc c x ⊆ Icc a b := by
        intro y hy
        exact ⟨hc'.1.trans hy.1, hy.2.trans hx.2⟩
      have hcont : ContinuousOn f (Icc c x) := by
        intro y hy
        exact (hderiv y (hsegment hy)).continuousAt.continuousWithinAt
      have hdiff : ∀ y ∈ Ioo c x, HasDerivAt f (f' y) y := by
        intro y hy
        exact hderiv y (hsegment ⟨hy.1.le, hy.2.le⟩)
      obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope (f := f) (f' := f') hcx hcont hdiff
      have hξab : ξ ∈ Icc a b := hsegment ⟨hξ.1.le, hξ.2.le⟩
      have hdne : f' ξ ≠ 0 :=
        ne_zero_of_contains_of_div_some (hD ξ hξab) hdiv
      have hsub : x - c ≠ 0 := sub_ne_zero.mpr hcx.ne'
      have hid : x = c - f c / f' ξ := by
        rw [hroot] at hslope
        field_simp [hdne, hsub] at hslope ⊢
        nlinarith
      exact ⟨ξ, hξab, hid⟩
    · subst x
      let ξ := c
      have hξab : ξ ∈ Icc a b := hc'
      refine ⟨ξ, hξab, ?_⟩
      rw [hroot]
      simp
    · have hsegment : Icc x c ⊆ Icc a b := by
        intro y hy
        exact ⟨hx.1.trans hy.1, hy.2.trans hc'.2⟩
      have hcont : ContinuousOn f (Icc x c) := by
        intro y hy
        exact (hderiv y (hsegment hy)).continuousAt.continuousWithinAt
      have hdiff : ∀ y ∈ Ioo x c, HasDerivAt f (f' y) y := by
        intro y hy
        exact hderiv y (hsegment ⟨hy.1.le, hy.2.le⟩)
      obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope (f := f) (f' := f') hxc hcont hdiff
      have hξab : ξ ∈ Icc a b := hsegment ⟨hξ.1.le, hξ.2.le⟩
      have hdne : f' ξ ≠ 0 :=
        ne_zero_of_contains_of_div_some (hD ξ hξab) hdiv
      have hsub : c - x ≠ 0 := sub_ne_zero.mpr hxc.ne'
      have hid : x = c - f c / f' ξ := by
        rw [hroot] at hslope
        field_simp [hdne, hsub] at hslope ⊢
        nlinarith
      exact ⟨ξ, hξab, hid⟩
  obtain ⟨ξ, hξ, hid⟩ := hex
  have hquot : Q.Contains (f c / f' ξ) :=
    RatInterval.div_contains hR (hD ξ hξ) hdiv
  have hsub := RatInterval.sub_contains
    (RatInterval.point_contains center) hquot
  rw [hid]
  simpa [c] using! hsub
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open IntervalExpr
def EvalNegative {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Prop :=
  match evalInterval X e with
  | none => False
  | some I => I.hi < 0
def EvalPositive {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Prop :=
  match evalInterval X e with
  | none => False
  | some I => 0 < I.lo
instance instDecidableEvalNegative {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Decidable (EvalNegative X e) := by
  unfold EvalNegative
  cases evalInterval X e with
  | none => exact isFalse id
  | some I => exact inferInstance
instance instDecidableEvalPositive {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Decidable (EvalPositive X e) := by
  unfold EvalPositive
  cases evalInterval X e with
  | none => exact isFalse id
  | some I => exact inferInstance
theorem evalNegative_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hcert : EvalNegative X e) :
    evalReal x e < 0 := by
  cases h : evalInterval X e with
  | none => simp [EvalNegative, h] at hcert
  | some I =>
      have hhi : I.hi < 0 := by simpa [EvalNegative, h] using! hcert
      exact evalInterval_lt_zero hordered hcontains h hhi
theorem evalPositive_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hcert : EvalPositive X e) :
    0 < evalReal x e := by
  cases h : evalInterval X e with
  | none => simp [EvalPositive, h] at hcert
  | some I =>
      have hlo : 0 < I.lo := by simpa [EvalPositive, h] using! hcert
      exact evalInterval_pos hordered hcontains h hlo
structure BulkBox where
  q : RatInterval
  zp : RatInterval
  zm : RatInterval
deriving DecidableEq, Repr
namespace BulkBox
def vars (B : BulkBox) : Fin 3 → RatInterval := ![B.q, B.zp, B.zm]
def innerLowerVars (B : BulkBox) : Fin 3 → RatInterval :=
  ![B.q, RatInterval.point B.zp.lo, RatInterval.point 2]
def innerUpperVars (B : BulkBox) : Fin 3 → RatInterval :=
  ![B.q, RatInterval.point B.zp.hi, RatInterval.point 2]
def outerLowerVars (B : BulkBox) : Fin 3 → RatInterval :=
  ![B.q, RatInterval.point 1, RatInterval.point B.zm.lo]
def outerUpperVars (B : BulkBox) : Fin 3 → RatInterval :=
  ![B.q, RatInterval.point 1, RatInterval.point B.zm.hi]
def BaseCertified (terms shift : Nat) (B : BulkBox) : Prop :=
  B.q.Ordered ∧ B.zp.Ordered ∧ B.zm.Ordered ∧
  0 < B.q.lo ∧ B.q.hi < qSoftLowerRat ∧
  B.q.hi < B.zp.lo ∧ B.zp.lo < B.zp.hi ∧ B.zp.hi < 1 ∧
  1 < B.zm.lo ∧ B.zm.lo < B.zm.hi ∧
  EvalNegative B.innerLowerVars (innerResidualExpr terms shift) ∧
  EvalPositive B.innerUpperVars (innerResidualExpr terms shift) ∧
  EvalPositive B.outerLowerVars (outerResidualExpr terms shift) ∧
  EvalNegative B.outerUpperVars (outerResidualExpr terms shift)
def NegativeCertified (terms shift : Nat) (B : BulkBox) : Prop :=
  B.BaseCertified terms shift ∧
    EvalNegative B.vars (lambdaDerivativeExpr terms shift)
def PositiveCertified (terms shift : Nat) (B : BulkBox) : Prop :=
  B.BaseCertified terms shift ∧
    EvalPositive B.vars (lambdaDerivativeExpr terms shift)
instance instDecidableBaseCertified (terms shift : Nat) (B : BulkBox) :
    Decidable (B.BaseCertified terms shift) := by
  unfold BaseCertified RatInterval.Ordered
  infer_instance
instance instDecidableNegativeCertified (terms shift : Nat) (B : BulkBox) :
    Decidable (B.NegativeCertified terms shift) := by
  unfold NegativeCertified
  infer_instance
instance instDecidablePositiveCertified (terms shift : Nat) (B : BulkBox) :
    Decidable (B.PositiveCertified terms shift) := by
  unfold PositiveCertified
  infer_instance
theorem vars_ordered {terms shift : Nat} {B : BulkBox}
    (hB : B.BaseCertified terms shift) :
    ∀ i, (B.vars i).Ordered := by
  intro i
  fin_cases i
  · exact hB.1
  · exact hB.2.1
  · exact hB.2.2.1
private theorem endpointVars_ordered
    {B : BulkBox} (hq : B.q.Ordered) :
    (∀ i, (B.innerLowerVars i).Ordered) ∧
      (∀ i, (B.innerUpperVars i).Ordered) ∧
      (∀ i, (B.outerLowerVars i).Ordered) ∧
      (∀ i, (B.outerUpperVars i).Ordered) := by
  constructor
  · intro i
    fin_cases i
    · exact hq
    · exact RatInterval.point_ordered _
    · exact RatInterval.point_ordered _
  constructor
  · intro i
    fin_cases i
    · exact hq
    · exact RatInterval.point_ordered _
    · exact RatInterval.point_ordered _
  constructor
  · intro i
    fin_cases i
    · exact hq
    · exact RatInterval.point_ordered _
    · exact RatInterval.point_ordered _
  · intro i
    fin_cases i
    · exact hq
    · exact RatInterval.point_ordered _
    · exact RatInterval.point_ordered _
private theorem innerLowerVars_contains {B : BulkBox} {q : ℝ}
    (hq : B.q.Contains q) :
    ∀ i, (B.innerLowerVars i).Contains (![q, (B.zp.lo : ℝ), 2] i) := by
  intro i
  fin_cases i
  · exact hq
  · simpa [innerLowerVars] using! RatInterval.point_contains B.zp.lo
  · simpa [innerLowerVars] using! RatInterval.point_contains (2 : Rat)
private theorem innerUpperVars_contains {B : BulkBox} {q : ℝ}
    (hq : B.q.Contains q) :
    ∀ i, (B.innerUpperVars i).Contains (![q, (B.zp.hi : ℝ), 2] i) := by
  intro i
  fin_cases i
  · exact hq
  · simpa [innerUpperVars] using! RatInterval.point_contains B.zp.hi
  · simpa [innerUpperVars] using! RatInterval.point_contains (2 : Rat)
private theorem outerLowerVars_contains {B : BulkBox} {q : ℝ}
    (hq : B.q.Contains q) :
    ∀ i, (B.outerLowerVars i).Contains (![q, 1, (B.zm.lo : ℝ)] i) := by
  intro i
  fin_cases i
  · exact hq
  · simpa [outerLowerVars] using! RatInterval.point_contains (1 : Rat)
  · simpa [outerLowerVars] using! RatInterval.point_contains B.zm.lo
private theorem outerUpperVars_contains {B : BulkBox} {q : ℝ}
    (hq : B.q.Contains q) :
    ∀ i, (B.outerUpperVars i).Contains (![q, 1, (B.zm.hi : ℝ)] i) := by
  intro i
  fin_cases i
  · exact hq
  · simpa [outerUpperVars] using! RatInterval.point_contains (1 : Rat)
  · simpa [outerUpperVars] using! RatInterval.point_contains B.zm.hi
theorem roots_mem {terms shift : Nat} {B : BulkBox}
    (hB : B.BaseCertified terms shift)
    {q : ℝ} (hqB : B.q.Contains q) :
    zPlus q ∈ Ioo (B.zp.lo : ℝ) (B.zp.hi : ℝ) ∧
      zMinus q ∈ Ioo (B.zm.lo : ℝ) (B.zm.hi : ℝ) := by
  have hqlo : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hB.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hqhiSoft : (B.q.hi : ℝ) < qSoft := by
    have hrat : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
      exact_mod_cast hB.2.2.2.2.1
    exact hrat.trans qSoftLower_lt_qSoft
  have hqs : q < qSoft := hqB.2.trans_lt hqhiSoft
  have horders := endpointVars_ordered hB.1
  have hpLo : scaledInnerResidual (q, (B.zp.lo : ℝ)) < 0 := by
    have h := evalNegative_sound horders.1 (innerLowerVars_contains hqB)
      hB.2.2.2.2.2.2.2.2.2.2.1
    rwa [innerResidualExpr_eval] at h
  have hpHi : 0 < scaledInnerResidual (q, (B.zp.hi : ℝ)) := by
    have h := evalPositive_sound horders.2.1 (innerUpperVars_contains hqB)
      hB.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [innerResidualExpr_eval] at h
  have hmLo : 0 < scaledOuterResidual (q, (B.zm.lo : ℝ)) := by
    have h := evalPositive_sound horders.2.2.1 (outerLowerVars_contains hqB)
      hB.2.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [outerResidualExpr_eval] at h
  have hmHi : scaledOuterResidual (q, (B.zm.hi : ℝ)) < 0 := by
    have h := evalNegative_sound horders.2.2.2 (outerUpperVars_contains hqB)
      hB.2.2.2.2.2.2.2.2.2.2.2.2.2
    rwa [outerResidualExpr_eval] at h
  have hqzp : q < (B.zp.lo : ℝ) := by
    have hcast : (B.q.hi : ℝ) < (B.zp.lo : ℝ) := by
      exact_mod_cast hB.2.2.2.2.2.1
    exact hqB.2.trans_lt hcast
  have hzp : (B.zp.lo : ℝ) < (B.zp.hi : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.1
  have hzp1 : (B.zp.hi : ℝ) < 1 := by
    exact_mod_cast hB.2.2.2.2.2.2.2.1
  have h1zm : (1 : ℝ) < (B.zm.lo : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.2.2.1
  have hzm : (B.zm.lo : ℝ) < (B.zm.hi : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.2.2.2.1
  exact scaledRoots_mem_Ioo_of_endpoint_signs hq hqs hqzp hzp hzp1
    h1zm hzm hpLo hpHi hmLo hmHi
theorem vars_contains_roots {terms shift : Nat} {B : BulkBox}
    (hB : B.BaseCertified terms shift) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.vars i).Contains (![q, zPlus q, zMinus q] i) := by
  have hr := B.roots_mem hB hqB
  intro i
  fin_cases i
  · exact hqB
  · exact ⟨hr.1.1.le, hr.1.2.le⟩
  · exact ⟨hr.2.1.le, hr.2.2.le⟩
theorem lambdaDerivativeFormula_neg_of_certified {terms shift : Nat} {B : BulkBox}
    (hB : B.NegativeCertified terms shift) {q : ℝ}
    (hqB : B.q.Contains q) :
    LambdaDerivativeFormula q < 0 := by
  have hqlo : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hB.1.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hrat : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hB.1.2.2.2.2.1
  have hqs : q < qSoft := hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
  have h := evalNegative_sound (B.vars_ordered hB.1)
    (B.vars_contains_roots hB.1 hqB) hB.2
  rw [lambdaDerivativeExpr_eval] at h
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact h
theorem lambdaDerivativeFormula_pos_of_certified {terms shift : Nat} {B : BulkBox}
    (hB : B.PositiveCertified terms shift) {q : ℝ}
    (hqB : B.q.Contains q) :
    0 < LambdaDerivativeFormula q := by
  have hqlo : (0 : ℝ) < (B.q.lo : ℝ) := by exact_mod_cast hB.1.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hrat : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hB.1.2.2.2.2.1
  have hqs : q < qSoft := hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
  have h := evalPositive_sound (B.vars_ordered hB.1)
    (B.vars_contains_roots hB.1 hqB) hB.2
  rw [lambdaDerivativeExpr_eval] at h
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact h
end BulkBox
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open IntervalExpr
structure RootNewtonData where
  center : Rat
  tight : RatInterval
deriving DecidableEq, Repr
structure NewtonBulkBox where
  broad : BulkBox
  plus : RootNewtonData
  minus : RootNewtonData
deriving DecidableEq, Repr
namespace NewtonBulkBox
def innerCenterVars (N : NewtonBulkBox) : Fin 3 → RatInterval :=
  ![N.broad.q, RatInterval.point N.plus.center, RatInterval.point 2]
def outerCenterVars (N : NewtonBulkBox) : Fin 3 → RatInterval :=
  ![N.broad.q, RatInterval.point 1, RatInterval.point N.minus.center]
def innerNewtonImage? (terms shift : Nat) (N : NewtonBulkBox) :
    Option RatInterval := do
  let R ← evalInterval N.innerCenterVars (innerResidualExpr terms shift)
  let D ← evalInterval N.broad.vars (innerPartialZExpr terms shift)
  let Q ← R.div? D
  pure (RatInterval.sub (RatInterval.point N.plus.center) Q)
def outerNewtonImage? (terms shift : Nat) (N : NewtonBulkBox) :
    Option RatInterval := do
  let R ← evalInterval N.outerCenterVars (outerResidualExpr terms shift)
  let D ← evalInterval N.broad.vars (outerPartialZExpr terms shift)
  let Q ← R.div? D
  pure (RatInterval.sub (RatInterval.point N.minus.center) Q)
def IntervalContained (I J : RatInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi
def InnerNewtonCertified (terms shift : Nat) (N : NewtonBulkBox) : Prop :=
  N.broad.BaseCertified terms shift ∧ N.plus.tight.Ordered ∧
    N.broad.zp.lo ≤ N.plus.center ∧ N.plus.center ≤ N.broad.zp.hi ∧
    match N.innerNewtonImage? terms shift with
    | none => False
    | some I => IntervalContained I N.plus.tight
def OuterNewtonCertified (terms shift : Nat) (N : NewtonBulkBox) : Prop :=
  N.broad.BaseCertified terms shift ∧ N.minus.tight.Ordered ∧
    N.broad.zm.lo ≤ N.minus.center ∧ N.minus.center ≤ N.broad.zm.hi ∧
    match N.outerNewtonImage? terms shift with
    | none => False
    | some I => IntervalContained I N.minus.tight
def Certified (terms shift : Nat) (N : NewtonBulkBox) : Prop :=
  N.InnerNewtonCertified terms shift ∧ N.OuterNewtonCertified terms shift
private instance instDecidableIntervalContained (I J : RatInterval) :
    Decidable (IntervalContained I J) := by
  unfold IntervalContained
  infer_instance
instance instDecidableInnerNewtonCertified (terms shift : Nat)
    (N : NewtonBulkBox) : Decidable (N.InnerNewtonCertified terms shift) := by
  unfold InnerNewtonCertified
  letI := BulkBox.instDecidableBaseCertified terms shift N.broad
  letI : Decidable N.plus.tight.Ordered := by
    unfold RatInterval.Ordered
    infer_instance
  cases N.innerNewtonImage? terms shift <;> infer_instance
instance instDecidableOuterNewtonCertified (terms shift : Nat)
    (N : NewtonBulkBox) : Decidable (N.OuterNewtonCertified terms shift) := by
  unfold OuterNewtonCertified
  letI := BulkBox.instDecidableBaseCertified terms shift N.broad
  letI : Decidable N.minus.tight.Ordered := by
    unfold RatInterval.Ordered
    infer_instance
  cases N.outerNewtonImage? terms shift <;> infer_instance
instance instDecidableCertified (terms shift : Nat) (N : NewtonBulkBox) :
    Decidable (N.Certified terms shift) := by
  unfold Certified
  infer_instance
private theorem innerCenterVars_ordered {N : NewtonBulkBox}
    (hq : N.broad.q.Ordered) :
    ∀ i, (N.innerCenterVars i).Ordered := by
  intro i
  fin_cases i
  · exact hq
  · exact RatInterval.point_ordered _
  · exact RatInterval.point_ordered _
private theorem outerCenterVars_ordered {N : NewtonBulkBox}
    (hq : N.broad.q.Ordered) :
    ∀ i, (N.outerCenterVars i).Ordered := by
  intro i
  fin_cases i
  · exact hq
  · exact RatInterval.point_ordered _
  · exact RatInterval.point_ordered _
private theorem innerCenterVars_contains {N : NewtonBulkBox} {q : ℝ}
    (hq : N.broad.q.Contains q) :
    ∀ i, (N.innerCenterVars i).Contains
      (![q, (N.plus.center : ℝ), 2] i) := by
  intro i
  fin_cases i
  · exact hq
  · simpa [innerCenterVars] using! RatInterval.point_contains N.plus.center
  · simpa [innerCenterVars] using! RatInterval.point_contains (2 : Rat)
private theorem outerCenterVars_contains {N : NewtonBulkBox} {q : ℝ}
    (hq : N.broad.q.Contains q) :
    ∀ i, (N.outerCenterVars i).Contains
      (![q, 1, (N.minus.center : ℝ)] i) := by
  intro i
  fin_cases i
  · exact hq
  · simpa [outerCenterVars] using! RatInterval.point_contains (1 : Rat)
  · simpa [outerCenterVars] using! RatInterval.point_contains N.minus.center
private theorem intervalContained_contains {I J : RatInterval} {x : ℝ}
    (hIJ : IntervalContained I J) (hx : I.Contains x) : J.Contains x := by
  have hlo : (J.lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hIJ.1
  have hhi : (I.hi : ℝ) ≤ (J.hi : ℝ) := by exact_mod_cast hIJ.2
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
theorem innerNewtonImage_contains_zPlus {terms shift : Nat}
    {N : NewtonBulkBox} (hbase : N.broad.BaseCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q)
    {I : RatInterval} (himage : N.innerNewtonImage? terms shift = some I)
    (hcenterLo : N.broad.zp.lo ≤ N.plus.center)
    (hcenterHi : N.plus.center ≤ N.broad.zp.hi) :
    I.Contains (zPlus q) := by
  cases hR : evalInterval N.innerCenterVars (innerResidualExpr terms shift) with
  | none => simp [innerNewtonImage?, hR] at himage
  | some R =>
      cases hD : evalInterval N.broad.vars (innerPartialZExpr terms shift) with
      | none => simp [innerNewtonImage?, hR, hD] at himage
      | some D =>
          cases hQ : R.div? D with
          | none => simp [innerNewtonImage?, hR, hD, hQ] at himage
          | some Q =>
              have hEq : RatInterval.sub (RatInterval.point N.plus.center) Q = I := by
                simpa [innerNewtonImage?, hR, hD, hQ] using! himage
              symm at hEq
              subst I
              have hroots := N.broad.roots_mem hbase hqB
              have hqlo : (0 : ℝ) < (N.broad.q.lo : ℝ) := by
                exact_mod_cast hbase.2.2.2.1
              have hq : 0 < q := hqlo.trans_le hqB.1
              have hrat : (N.broad.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
                exact_mod_cast hbase.2.2.2.2.1
              have hqs : q < qSoft :=
                hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
              have hRcontains : R.Contains
                  (scaledInnerResidual (q, (N.plus.center : ℝ))) := by
                have hs := (evalInterval_sound
                  (innerCenterVars_ordered hbase.1)
                  (innerCenterVars_contains hqB) _ _ hR).2
                rwa [innerResidualExpr_eval] at hs
              have hDcontains : ∀ y ∈ Icc (N.broad.zp.lo : ℝ)
                  (N.broad.zp.hi : ℝ),
                  D.Contains (scaledInnerPartialZ q y) := by
                intro y hy
                have hvars : ∀ i, (N.broad.vars i).Contains
                    (![q, y, zMinus q] i) := by
                  intro i
                  fin_cases i
                  · exact hqB
                  · exact hy
                  · exact ⟨hroots.2.1.le, hroots.2.2.le⟩
                have hs := (evalInterval_sound
                  (N.broad.vars_ordered hbase) hvars _ _ hD).2
                rwa [innerPartialZExpr_eval] at hs
              have hcenter : (N.plus.center : ℝ) ∈
                  Icc (N.broad.zp.lo : ℝ) (N.broad.zp.hi : ℝ) := by
                constructor
                · exact_mod_cast hcenterLo
                · exact_mod_cast hcenterHi
              have hrootClosed : zPlus q ∈
                  Icc (N.broad.zp.lo : ℝ) (N.broad.zp.hi : ℝ) :=
                ⟨hroots.1.1.le, hroots.1.2.le⟩
              have hroot : scaledInnerResidual (q, zPlus q) = 0 := by
                rw [scaledInnerResidual_eq_scaledResidual (zPlus_lt_one hq hqs),
                  scaledResidual_zPlus hq hqs]
              have hderiv : ∀ y ∈ Icc (N.broad.zp.lo : ℝ)
                  (N.broad.zp.hi : ℝ),
                  HasDerivAt (fun z ↦ scaledInnerResidual (q, z))
                    (scaledInnerPartialZ q y) y := by
                intro y hy
                have hqzp : q < (N.broad.zp.lo : ℝ) := by
                  have hh : (N.broad.q.hi : ℝ) <
                      (N.broad.zp.lo : ℝ) := by
                    exact_mod_cast hbase.2.2.2.2.2.1
                  exact hqB.2.trans_lt hh
                have hy0 : 0 < y := hq.trans (hqzp.trans_le hy.1)
                have hq2y : q ^ 2 < y := by
                  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
                  have hq2q : q ^ 2 < q := by
                    nlinarith [mul_pos hq (sub_pos.mpr hq1)]
                  exact hq2q.trans (hqzp.trans_le hy.1)
                have hy1 : y < 1 := hy.2.trans_lt (by
                  exact_mod_cast hbase.2.2.2.2.2.2.2.1)
                exact hasDerivAt_scaledInnerResidual_right hy0 hq2y hy1
              exact intervalNewton_contains_root hrootClosed hcenter hroot
                hderiv hRcontains hDcontains hQ
theorem outerNewtonImage_contains_zMinus {terms shift : Nat}
    {N : NewtonBulkBox} (hbase : N.broad.BaseCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q)
    {I : RatInterval} (himage : N.outerNewtonImage? terms shift = some I)
    (hcenterLo : N.broad.zm.lo ≤ N.minus.center)
    (hcenterHi : N.minus.center ≤ N.broad.zm.hi) :
    I.Contains (zMinus q) := by
  cases hR : evalInterval N.outerCenterVars (outerResidualExpr terms shift) with
  | none => simp [outerNewtonImage?, hR] at himage
  | some R =>
      cases hD : evalInterval N.broad.vars (outerPartialZExpr terms shift) with
      | none => simp [outerNewtonImage?, hR, hD] at himage
      | some D =>
          cases hQ : R.div? D with
          | none => simp [outerNewtonImage?, hR, hD, hQ] at himage
          | some Q =>
              have hEq : RatInterval.sub (RatInterval.point N.minus.center) Q = I := by
                simpa [outerNewtonImage?, hR, hD, hQ] using! himage
              symm at hEq
              subst I
              have hroots := N.broad.roots_mem hbase hqB
              have hqlo : (0 : ℝ) < (N.broad.q.lo : ℝ) := by
                exact_mod_cast hbase.2.2.2.1
              have hq : 0 < q := hqlo.trans_le hqB.1
              have hrat : (N.broad.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
                exact_mod_cast hbase.2.2.2.2.1
              have hqs : q < qSoft :=
                hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
              have hRcontains : R.Contains
                  (scaledOuterResidual (q, (N.minus.center : ℝ))) := by
                have hs := (evalInterval_sound
                  (outerCenterVars_ordered hbase.1)
                  (outerCenterVars_contains hqB) _ _ hR).2
                rwa [outerResidualExpr_eval] at hs
              have hDcontains : ∀ y ∈ Icc (N.broad.zm.lo : ℝ)
                  (N.broad.zm.hi : ℝ),
                  D.Contains (scaledOuterPartialZ q y) := by
                intro y hy
                have hvars : ∀ i, (N.broad.vars i).Contains
                    (![q, zPlus q, y] i) := by
                  intro i
                  fin_cases i
                  · exact hqB
                  · exact ⟨hroots.1.1.le, hroots.1.2.le⟩
                  · exact hy
                have hs := (evalInterval_sound
                  (N.broad.vars_ordered hbase) hvars _ _ hD).2
                rwa [outerPartialZExpr_eval] at hs
              have hcenter : (N.minus.center : ℝ) ∈
                  Icc (N.broad.zm.lo : ℝ) (N.broad.zm.hi : ℝ) := by
                constructor
                · exact_mod_cast hcenterLo
                · exact_mod_cast hcenterHi
              have hrootClosed : zMinus q ∈
                  Icc (N.broad.zm.lo : ℝ) (N.broad.zm.hi : ℝ) :=
                ⟨hroots.2.1.le, hroots.2.2.le⟩
              have hroot : scaledOuterResidual (q, zMinus q) = 0 := by
                rw [scaledOuterResidual_eq_scaledResidual
                    (one_lt_zMinus hq hqs.le),
                  scaledResidual_zMinus hq hqs.le]
              have hderiv : ∀ y ∈ Icc (N.broad.zm.lo : ℝ)
                  (N.broad.zm.hi : ℝ),
                  HasDerivAt (fun z ↦ scaledOuterResidual (q, z))
                    (scaledOuterPartialZ q y) y := by
                intro y hy
                have hOneLo : (1 : ℝ) < (N.broad.zm.lo : ℝ) := by
                  exact_mod_cast hbase.2.2.2.2.2.2.2.2.1
                have hy1 : 1 < y := hOneLo.trans_le hy.1
                have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
                have hq2y : q ^ 2 < y := by
                  have hq2q : q ^ 2 < q := by
                    nlinarith [mul_pos hq (sub_pos.mpr hq1)]
                  exact hq2q.trans (hq1.trans hy1)
                exact hasDerivAt_scaledOuterResidual_right hq2y hy1
              exact intervalNewton_contains_root hrootClosed hcenter hroot
                hderiv hRcontains hDcontains hQ
theorem tight_roots_mem {terms shift : Nat} {N : NewtonBulkBox}
    (hN : N.Certified terms shift) {q : ℝ}
    (hqB : N.broad.q.Contains q) :
    N.plus.tight.Contains (zPlus q) ∧
      N.minus.tight.Contains (zMinus q) := by
  have hpMatch := hN.1.2.2.2.2
  cases hp : N.innerNewtonImage? terms shift with
  | none => simp [hp] at hpMatch
  | some IP =>
      have hpContain : IntervalContained IP N.plus.tight := by
        simpa [hp] using! hpMatch
      have hpRoot := innerNewtonImage_contains_zPlus hN.1.1 hqB hp
        hN.1.2.2.1 hN.1.2.2.2.1
      have hpTight := intervalContained_contains hpContain hpRoot
      have hmMatch := hN.2.2.2.2.2
      cases hm : N.outerNewtonImage? terms shift with
      | none => simp [hm] at hmMatch
      | some IM =>
          have hmContain : IntervalContained IM N.minus.tight := by
            simpa [hm] using! hmMatch
          have hmRoot := outerNewtonImage_contains_zMinus hN.2.1 hqB hm
            hN.2.2.2.1 hN.2.2.2.2.1
          exact ⟨hpTight, intervalContained_contains hmContain hmRoot⟩
def tightVars (N : NewtonBulkBox) : Fin 3 → RatInterval :=
  ![N.broad.q, N.plus.tight, N.minus.tight]
theorem tightVars_ordered {terms shift : Nat} {N : NewtonBulkBox}
    (hN : N.Certified terms shift) :
    ∀ i, (N.tightVars i).Ordered := by
  intro i
  fin_cases i
  · exact hN.1.1.1
  · exact hN.1.2.1
  · exact hN.2.2.1
theorem tightVars_contains_roots {terms shift : Nat} {N : NewtonBulkBox}
    (hN : N.Certified terms shift) {q : ℝ}
    (hqB : N.broad.q.Contains q) :
    ∀ i, (N.tightVars i).Contains (![q, zPlus q, zMinus q] i) := by
  have hroots := N.tight_roots_mem hN hqB
  intro i
  fin_cases i
  · exact hqB
  · exact hroots.1
  · exact hroots.2
def TightNegativeCertified (terms shift : Nat) (N : NewtonBulkBox) : Prop :=
  N.Certified terms shift ∧
    EvalNegative N.tightVars (lambdaDerivativeExpr terms shift)
def TightPositiveCertified (terms shift : Nat) (N : NewtonBulkBox) : Prop :=
  N.Certified terms shift ∧
    EvalPositive N.tightVars (lambdaDerivativeExpr terms shift)
instance instDecidableTightNegativeCertified (terms shift : Nat)
    (N : NewtonBulkBox) : Decidable (N.TightNegativeCertified terms shift) := by
  unfold TightNegativeCertified
  infer_instance
instance instDecidableTightPositiveCertified (terms shift : Nat)
    (N : NewtonBulkBox) : Decidable (N.TightPositiveCertified terms shift) := by
  unfold TightPositiveCertified
  infer_instance
theorem lambdaDerivativeFormula_neg_of_tight_certified {terms shift : Nat}
    {N : NewtonBulkBox} (hN : N.TightNegativeCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q) :
    LambdaDerivativeFormula q < 0 := by
  have hbase := hN.1.1.1
  have hqlo : (0 : ℝ) < (N.broad.q.lo : ℝ) := by
    exact_mod_cast hbase.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hrat : (N.broad.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hbase.2.2.2.2.1
  have hqs : q < qSoft :=
    hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
  have h := evalNegative_sound (N.tightVars_ordered hN.1)
    (N.tightVars_contains_roots hN.1 hqB) hN.2
  rw [lambdaDerivativeExpr_eval] at h
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact h
theorem lambdaDerivativeFormula_pos_of_tight_certified {terms shift : Nat}
    {N : NewtonBulkBox} (hN : N.TightPositiveCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q) :
    0 < LambdaDerivativeFormula q := by
  have hbase := hN.1.1.1
  have hqlo : (0 : ℝ) < (N.broad.q.lo : ℝ) := by
    exact_mod_cast hbase.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hrat : (N.broad.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hbase.2.2.2.2.1
  have hqs : q < qSoft :=
    hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
  have h := evalPositive_sound (N.tightVars_ordered hN.1)
    (N.tightVars_contains_roots hN.1 hqB) hN.2
  rw [lambdaDerivativeExpr_eval] at h
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact h
def EvalBetween {n : Nat} (lo hi : Rat) (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Prop :=
  match evalInterval X e with
  | none => False
  | some I => lo < I.lo ∧ I.hi < hi
instance instDecidableEvalBetween {n : Nat} (lo hi : Rat)
    (X : Fin n → RatInterval) (e : IntervalExpr n) :
    Decidable (EvalBetween lo hi X e) := by
  unfold EvalBetween
  cases evalInterval X e <;> infer_instance
theorem evalBetween_sound {n : Nat} {lo hi : Rat}
    {X : Fin n → RatInterval} {x : Fin n → ℝ} {e : IntervalExpr n}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hcert : EvalBetween lo hi X e) :
    (lo : ℝ) < evalReal x e ∧ evalReal x e < (hi : ℝ) := by
  cases h : evalInterval X e with
  | none => simp [EvalBetween, h] at hcert
  | some I =>
      have hcert' : lo < I.lo ∧ I.hi < hi := by
        simpa [EvalBetween, h] using! hcert
      have hbounds := (evalInterval_sound hordered hcontains _ _ h).2
      have hlo : (lo : ℝ) < (I.lo : ℝ) := by
        exact_mod_cast hcert'.1
      have hhi : (I.hi : ℝ) < (hi : ℝ) := by
        exact_mod_cast hcert'.2
      exact ⟨hlo.trans_le hbounds.1, hbounds.2.trans_lt hhi⟩
def LambdaBetweenCertified (terms shift : Nat) (lo hi : Rat)
    (N : NewtonBulkBox) : Prop :=
  N.Certified terms shift ∧ EvalBetween lo hi N.tightVars lambdaExpr
instance instDecidableLambdaBetweenCertified (terms shift : Nat)
    (lo hi : Rat) (N : NewtonBulkBox) :
    Decidable (N.LambdaBetweenCertified terms shift lo hi) := by
  unfold LambdaBetweenCertified
  infer_instance
theorem lambda_between_of_certified {terms shift : Nat} {lo hi : Rat}
    {N : NewtonBulkBox} (hN : N.LambdaBetweenCertified terms shift lo hi)
    {q : ℝ} (hqB : N.broad.q.Contains q) :
    (lo : ℝ) < Lambda q ∧ Lambda q < (hi : ℝ) := by
  have hbase := hN.1.1.1
  have hqlo : (0 : ℝ) < (N.broad.q.lo : ℝ) := by
    exact_mod_cast hbase.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hrat : (N.broad.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hbase.2.2.2.2.1
  have hqs : q < qSoft :=
    hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
  have h := evalBetween_sound (N.tightVars_ordered hN.1)
    (N.tightVars_contains_roots hN.1 hqB) hN.2
  rw [lambdaExpr_eval] at h
  rwa [Lambda_eq_scaledLambdaExpression hq hqs]
end NewtonBulkBox
end
end Erdos1038
end
section
open Filter Set
open scoped Topology
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace NewtonBulkBox
def rootDirectionExpr (terms shift : Nat) : Fin 3 → IntervalExpr 3 :=
  ![.rat 1, zpSlopeExpr terms shift, zmSlopeExpr terms shift]
def lambdaSecondExpr (terms shift : Nat) : IntervalExpr 3 :=
  directional (rootDirectionExpr terms shift)
    (lambdaDerivativeExpr terms shift)
def EvalDefined {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Prop :=
  match evalInterval X e with
  | none => False
  | some _ => True
instance instDecidableEvalDefined {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) : Decidable (EvalDefined X e) := by
  unfold EvalDefined
  cases evalInterval X e <;> infer_instance
theorem evalDefined_iff_exists {n : Nat} {X : Fin n → RatInterval}
    {e : IntervalExpr n} :
    EvalDefined X e ↔ ∃ I, evalInterval X e = some I := by
  unfold EvalDefined
  cases h : evalInterval X e with
  | none => simp
  | some I => simp only [true_iff]
              exact ⟨I, rfl⟩
def SecondPositiveCertified (terms shift : Nat) (N : NewtonBulkBox) : Prop :=
  N.Certified terms shift ∧
    EvalDefined N.tightVars (lambdaDerivativeExpr terms shift) ∧
    EvalPositive N.tightVars (lambdaSecondExpr terms shift)
instance instDecidableSecondPositiveCertified (terms shift : Nat)
    (N : NewtonBulkBox) : Decidable (N.SecondPositiveCertified terms shift) := by
  unfold SecondPositiveCertified
  infer_instance
private theorem rootDirection_hasDerivAt {terms shift : Nat} {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∀ i, HasDerivAt
      (fun r ↦ (![r, zPlus r, zMinus r] : Fin 3 → ℝ) i)
      (evalReal ![q, zPlus q, zMinus q]
        (rootDirectionExpr terms shift i)) q := by
  intro i
  fin_cases i
  · simpa [rootDirectionExpr, evalReal] using! hasDerivAt_id q
  · simpa [rootDirectionExpr, scaledZPlusSlopeAt, scaledZPlusSlope] using!
      hasDerivAt_zPlus hq hqs
  · simpa [rootDirectionExpr, scaledZMinusSlopeAt, scaledZMinusSlope] using!
      hasDerivAt_zMinus hq hqs
theorem hasDerivAt_lambdaDerivativeFormula_of_certified
    {terms shift : Nat} {N : NewtonBulkBox}
    (hN : N.SecondPositiveCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q) :
    HasDerivAt LambdaDerivativeFormula
      (evalReal ![q, zPlus q, zMinus q]
        (lambdaSecondExpr terms shift)) q := by
  have hbase := hN.1.1.1
  have hqlo : (0 : ℝ) < (N.broad.q.lo : ℝ) := by
    exact_mod_cast hbase.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hrat : (N.broad.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hbase.2.2.2.2.1
  have hqs : q < qSoft :=
    hqB.2.trans_lt (hrat.trans qSoftLower_lt_qSoft)
  obtain ⟨I, hEval⟩ := evalDefined_iff_exists.mp hN.2.1
  have hreg : RegularAt ![q, zPlus q, zMinus q]
      (lambdaDerivativeExpr terms shift) :=
    regularAt_of_evalInterval (N.tightVars_ordered hN.1)
      (N.tightVars_contains_roots hN.1 hqB) hEval
  have hscaled := hasDerivAt_evalReal_directional
    (rootDirectionExpr terms shift) (lambdaDerivativeExpr terms shift)
    (rootDirection_hasDerivAt hq hqs) rfl hreg
  have hevent : LambdaDerivativeFormula =ᶠ[nhds q]
      fun r ↦ evalReal ![r, zPlus r, zMinus r]
        (lambdaDerivativeExpr terms shift) := by
    filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr0 hrs
    rw [LambdaDerivativeFormula_eq_scaled hr0 hrs,
      scaledLambdaDerivativeFormula_eq_at, lambdaDerivativeExpr_eval]
  exact hscaled.congr_of_eventuallyEq hevent
theorem lambdaDerivativeFormula_deriv_pos_of_certified
    {terms shift : Nat} {N : NewtonBulkBox}
    (hN : N.SecondPositiveCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q) :
    0 < deriv LambdaDerivativeFormula q := by
  have hpos := evalPositive_sound (N.tightVars_ordered hN.1)
    (N.tightVars_contains_roots hN.1 hqB) hN.2.2
  exact (hasDerivAt_lambdaDerivativeFormula_of_certified hN hqB).deriv ▸ hpos
theorem lambdaDerivativeFormula_continuousAt_of_certified
    {terms shift : Nat} {N : NewtonBulkBox}
    (hN : N.SecondPositiveCertified terms shift)
    {q : ℝ} (hqB : N.broad.q.Contains q) :
    ContinuousAt LambdaDerivativeFormula q :=
  (hasDerivAt_lambdaDerivativeFormula_of_certified hN hqB).continuousAt
def SecondPositiveCoverCertified (terms shift : Nat) (finish : Rat) :
    Rat → List NewtonBulkBox → Prop
  | _, [] => False
  | start, [N] =>
      N.broad.q.lo ≤ start ∧ N.SecondPositiveCertified terms shift ∧
        finish ≤ N.broad.q.hi
  | start, N :: N' :: Ns =>
      N.broad.q.lo ≤ start ∧ N.SecondPositiveCertified terms shift ∧
        SecondPositiveCoverCertified terms shift finish N.broad.q.hi (N' :: Ns)
instance instDecidableSecondPositiveCoverCertified (terms shift : Nat)
    (finish start : Rat) (boxes : List NewtonBulkBox) :
    Decidable (SecondPositiveCoverCertified terms shift finish start boxes) := by
  induction boxes generalizing start with
  | nil => unfold SecondPositiveCoverCertified; infer_instance
  | cons N Ns ih =>
      cases Ns with
      | nil => unfold SecondPositiveCoverCertified; infer_instance
      | cons N' Ns =>
          unfold SecondPositiveCoverCertified
          letI := ih N.broad.q.hi
          infer_instance
theorem lambdaDerivativeFormula_data_of_cover {terms shift : Nat}
    {finish start : Rat} {boxes : List NewtonBulkBox}
    (hcover : SecondPositiveCoverCertified terms shift finish start boxes)
    {q : ℝ} (hq : (start : ℝ) ≤ q ∧ q ≤ (finish : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt LambdaDerivativeFormula d q := by
  induction boxes generalizing start with
  | nil =>
      simp only [SecondPositiveCoverCertified] at hcover
  | cons N Ns ih =>
      cases Ns with
      | nil =>
        simp only [SecondPositiveCoverCertified] at hcover
        have hqN : N.broad.q.Contains q := by
          constructor
          · have hlo : (N.broad.q.lo : ℝ) ≤ (start : ℝ) := by
              exact_mod_cast hcover.1
            exact hlo.trans hq.1
          · exact hq.2.trans (by exact_mod_cast hcover.2.2)
        let d := evalReal ![q, zPlus q, zMinus q]
          (lambdaSecondExpr terms shift)
        refine ⟨d, ?_, hasDerivAt_lambdaDerivativeFormula_of_certified
          hcover.2.1 hqN⟩
        exact evalPositive_sound (N.tightVars_ordered hcover.2.1.1)
          (N.tightVars_contains_roots hcover.2.1.1 hqN) hcover.2.1.2.2
      | cons N' Ns =>
        simp only [SecondPositiveCoverCertified] at hcover
        by_cases hqhi : q ≤ (N.broad.q.hi : ℝ)
        · have hqN : N.broad.q.Contains q := by
            constructor
            · have hlo : (N.broad.q.lo : ℝ) ≤ (start : ℝ) := by
                exact_mod_cast hcover.1
              exact hlo.trans hq.1
            · exact hqhi
          let d := evalReal ![q, zPlus q, zMinus q]
            (lambdaSecondExpr terms shift)
          refine ⟨d, ?_, hasDerivAt_lambdaDerivativeFormula_of_certified
            hcover.2.1 hqN⟩
          exact evalPositive_sound (N.tightVars_ordered hcover.2.1.1)
            (N.tightVars_contains_roots hcover.2.1.1 hqN) hcover.2.1.2.2
        · exact ih hcover.2.2 ⟨(lt_of_not_ge hqhi).le, hq.2⟩
theorem lambdaDerivativeFormula_deriv_pos_of_cover {terms shift : Nat}
    {finish start : Rat} {boxes : List NewtonBulkBox}
    (hcover : SecondPositiveCoverCertified terms shift finish start boxes)
    {q : ℝ} (hq : (start : ℝ) ≤ q ∧ q ≤ (finish : ℝ)) :
    0 < deriv LambdaDerivativeFormula q := by
  obtain ⟨d, hd, hderiv⟩ := lambdaDerivativeFormula_data_of_cover hcover hq
  rwa [hderiv.deriv]
theorem lambdaDerivativeFormula_continuousAt_of_cover {terms shift : Nat}
    {finish start : Rat} {boxes : List NewtonBulkBox}
    (hcover : SecondPositiveCoverCertified terms shift finish start boxes)
    {q : ℝ} (hq : (start : ℝ) ≤ q ∧ q ≤ (finish : ℝ)) :
    ContinuousAt LambdaDerivativeFormula q := by
  obtain ⟨d, hd, hderiv⟩ := lambdaDerivativeFormula_data_of_cover hcover hq
  exact hderiv.continuousAt
end NewtonBulkBox
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
namespace OneCutLocalConvexCover20
set_option maxHeartbeats 1000000 in
def localStart : Rat := 240189709838717 / 10 ^ 16
set_option maxHeartbeats 1000000 in
def localFinish : Rat := 274644706879705 / 10 ^ 16
set_option maxHeartbeats 1000000 in
def mkLocalNewton (qlo qhi zpc zmc zplo zphi zmlo zmhi : Rat) :
    NewtonBulkBox :=
  { broad := { q := ⟨qlo, qhi⟩, zp := ⟨zplo, zphi⟩, zm := ⟨zmlo, zmhi⟩ }
    plus := { center := zpc, tight := ⟨zplo, zphi⟩ }
    minus := { center := zmc, tight := ⟨zmlo, zmhi⟩ } }
set_option maxHeartbeats 1000000 in
def localBoxes : List NewtonBulkBox := [
  mkLocalNewton (240189709838717 / 10 ^ 16) (241912459690766 / 10 ^ 16)
    (4622265650832181 / 10 ^ 16) (14250894133904098 / 10 ^ 16)
    (460572 / 10 ^ 6) (463881 / 10 ^ 6)
    (1423580 / 10 ^ 6) (1426599 / 10 ^ 6),
  mkLocalNewton (241912459690766 / 10 ^ 16) (243635209542815 / 10 ^ 16)
    (4619185012490990 / 10 ^ 16) (14251086134507768 / 10 ^ 16)
    (460264 / 10 ^ 6) (463573 / 10 ^ 6)
    (1423598 / 10 ^ 6) (1426619 / 10 ^ 6),
  mkLocalNewton (243635209542815 / 10 ^ 16) (245357959394865 / 10 ^ 16)
    (4616099619645534 / 10 ^ 16) (14251286082098616 / 10 ^ 16)
    (459955 / 10 ^ 6) (463265 / 10 ^ 6)
    (1423618 / 10 ^ 6) (1426639 / 10 ^ 6),
  mkLocalNewton (245357959394865 / 10 ^ 16) (247080709246914 / 10 ^ 16)
    (4613009474654766 / 10 ^ 16) (14251493892105214 / 10 ^ 16)
    (459646 / 10 ^ 6) (462956 / 10 ^ 6)
    (1423638 / 10 ^ 6) (1426661 / 10 ^ 6),
  mkLocalNewton (247080709246914 / 10 ^ 16) (248803459098964 / 10 ^ 16)
    (4609914579760535 / 10 ^ 16) (14251709481539408 / 10 ^ 16)
    (459336 / 10 ^ 6) (462647 / 10 ^ 6)
    (1423660 / 10 ^ 6) (1426683 / 10 ^ 6),
  mkLocalNewton (248803459098964 / 10 ^ 16) (250526208951013 / 10 ^ 16)
    (4606814937089315 / 10 ^ 16) (14251932768955782 / 10 ^ 16)
    (459026 / 10 ^ 6) (462337 / 10 ^ 6)
    (1423682 / 10 ^ 6) (1426705 / 10 ^ 6),
  mkLocalNewton (250526208951013 / 10 ^ 16) (252248958803062 / 10 ^ 16)
    (4603710548653882 / 10 ^ 16) (14252163674412446 / 10 ^ 16)
    (458715 / 10 ^ 6) (462027 / 10 ^ 6)
    (1423704 / 10 ^ 6) (1426729 / 10 ^ 6),
  mkLocalNewton (252248958803062 / 10 ^ 16) (253971708655112 / 10 ^ 16)
    (4600601416354944 / 10 ^ 16) (14252402119433075 / 10 ^ 16)
    (458404 / 10 ^ 6) (461716 / 10 ^ 6)
    (1423728 / 10 ^ 6) (1426753 / 10 ^ 6),
  mkLocalNewton (253971708655112 / 10 ^ 16) (255694458507161 / 10 ^ 16)
    (4597487541982734 / 10 ^ 16) (14252648026970172 / 10 ^ 16)
    (458092 / 10 ^ 6) (461405 / 10 ^ 6)
    (1423752 / 10 ^ 6) (1426778 / 10 ^ 6),
  mkLocalNewton (255694458507161 / 10 ^ 16) (257417208359211 / 10 ^ 16)
    (4594368927218547 / 10 ^ 16) (14252901321369483 / 10 ^ 16)
    (457780 / 10 ^ 6) (461093 / 10 ^ 6)
    (1423777 / 10 ^ 6) (1426804 / 10 ^ 6),
  mkLocalNewton (257417208359211 / 10 ^ 16) (259139958211260 / 10 ^ 16)
    (4591245573636245 / 10 ^ 16) (14253161928335546 / 10 ^ 16)
    (457468 / 10 ^ 6) (460781 / 10 ^ 6)
    (1423803 / 10 ^ 6) (1426830 / 10 ^ 6),
  mkLocalNewton (259139958211260 / 10 ^ 16) (260862708063309 / 10 ^ 16)
    (4588117482703715 / 10 ^ 16) (14253429774898304 / 10 ^ 16)
    (457155 / 10 ^ 6) (460469 / 10 ^ 6)
    (1423829 / 10 ^ 6) (1426857 / 10 ^ 6),
  mkLocalNewton (260862708063309 / 10 ^ 16) (262585457915359 / 10 ^ 16)
    (4584984655784285 / 10 ^ 16) (14253704789380774 / 10 ^ 16)
    (456841 / 10 ^ 6) (460156 / 10 ^ 6)
    (1423856 / 10 ^ 6) (1426885 / 10 ^ 6),
  mkLocalNewton (262585457915359 / 10 ^ 16) (264308207767408 / 10 ^ 16)
    (4581847094138112 / 10 ^ 16) (14253986901367692 / 10 ^ 16)
    (456527 / 10 ^ 6) (459842 / 10 ^ 6)
    (1423884 / 10 ^ 6) (1426914 / 10 ^ 6),
  mkLocalNewton (264308207767408 / 10 ^ 16) (266030957619458 / 10 ^ 16)
    (4578704798923523 / 10 ^ 16) (14254276041675141 / 10 ^ 16)
    (456213 / 10 ^ 6) (459528 / 10 ^ 6)
    (1423913 / 10 ^ 6) (1426943 / 10 ^ 6),
  mkLocalNewton (266030957619458 / 10 ^ 16) (267753707471507 / 10 ^ 16)
    (4575557771198321 / 10 ^ 16) (14254572142321091 / 10 ^ 16)
    (455898 / 10 ^ 6) (459214 / 10 ^ 6)
    (1423942 / 10 ^ 6) (1426973 / 10 ^ 6),
  mkLocalNewton (267753707471507 / 10 ^ 16) (269476457323556 / 10 ^ 16)
    (4572406011921057 / 10 ^ 16) (14254875136496836 / 10 ^ 16)
    (455582 / 10 ^ 6) (458899 / 10 ^ 6)
    (1423972 / 10 ^ 6) (1427003 / 10 ^ 6),
  mkLocalNewton (269476457323556 / 10 ^ 16) (271199207175606 / 10 ^ 16)
    (4569249521952269 / 10 ^ 16) (14255184958539290 / 10 ^ 16)
    (455266 / 10 ^ 6) (458583 / 10 ^ 6)
    (1424002 / 10 ^ 6) (1427035 / 10 ^ 6),
  mkLocalNewton (271199207175606 / 10 ^ 16) (272921957027655 / 10 ^ 16)
    (4566088302055686 / 10 ^ 16) (14255501543904107 / 10 ^ 16)
    (454950 / 10 ^ 6) (458267 / 10 ^ 6)
    (1424034 / 10 ^ 6) (1427067 / 10 ^ 6),
  mkLocalNewton (272921957027655 / 10 ^ 16) (274644706879705 / 10 ^ 16)
    (4562922352899398 / 10 ^ 16) (14255824829139608 / 10 ^ 16)
    (454633 / 10 ^ 6) (457951 / 10 ^ 6)
    (1424066 / 10 ^ 6) (1427099 / 10 ^ 6)]
end OneCutLocalConvexCover20
end
end Erdos1038
end
section
namespace Erdos1038.OneCutLocalConvexCover20
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem localCoverChunk0_certified :
    NewtonBulkBox.SecondPositiveCoverCertified 80 6
      (248803459098964 / 10 ^ 16) localStart (localBoxes.take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end Erdos1038.OneCutLocalConvexCover20
end
section
namespace Erdos1038.OneCutLocalConvexCover20
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem localCoverChunk1_certified :
    NewtonBulkBox.SecondPositiveCoverCertified 80 6
      (257417208359211 / 10 ^ 16) (248803459098964 / 10 ^ 16)
      ((localBoxes.drop 5).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end Erdos1038.OneCutLocalConvexCover20
end
section
namespace Erdos1038.OneCutLocalConvexCover20
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem localCoverChunk2_certified :
    NewtonBulkBox.SecondPositiveCoverCertified 80 6
      (266030957619458 / 10 ^ 16) (257417208359211 / 10 ^ 16)
      ((localBoxes.drop 10).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end Erdos1038.OneCutLocalConvexCover20
end
section
namespace Erdos1038.OneCutLocalConvexCover20
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem localCoverChunk3_certified :
    NewtonBulkBox.SecondPositiveCoverCertified 80 6
      localFinish (266030957619458 / 10 ^ 16) (localBoxes.drop 15) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end Erdos1038.OneCutLocalConvexCover20
end
section
open Set
namespace Erdos1038
noncomputable section
namespace OneCutLocalConvexCover20
private theorem cover_mono_start {terms shift : Nat}
    {finish start start' : Rat} {boxes : List NewtonBulkBox}
    (hstart : start ≤ start')
    (hcover : NewtonBulkBox.SecondPositiveCoverCertified
      terms shift finish start boxes) :
    NewtonBulkBox.SecondPositiveCoverCertified
      terms shift finish start' boxes := by
  cases boxes with
  | nil => simp [NewtonBulkBox.SecondPositiveCoverCertified] at hcover
  | cons B Bs =>
      cases Bs with
      | nil =>
          simp only [NewtonBulkBox.SecondPositiveCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
      | cons B' Bs =>
          simp only [NewtonBulkBox.SecondPositiveCoverCertified] at hcover ⊢
          exact ⟨hcover.1.trans hstart, hcover.2⟩
private theorem cover_append {terms shift : Nat}
    {finish mid start : Rat} {left right : List NewtonBulkBox}
    (hleft : NewtonBulkBox.SecondPositiveCoverCertified
      terms shift mid start left)
    (hright : NewtonBulkBox.SecondPositiveCoverCertified
      terms shift finish mid right) :
    NewtonBulkBox.SecondPositiveCoverCertified
      terms shift finish start (left ++ right) := by
  induction left generalizing start with
  | nil =>
      simp [NewtonBulkBox.SecondPositiveCoverCertified] at hleft
  | cons B Bs ih =>
      cases Bs with
      | nil =>
          cases right with
          | nil =>
              simp [NewtonBulkBox.SecondPositiveCoverCertified] at hright
          | cons C Cs =>
              simp only [List.cons_append, List.nil_append,
                NewtonBulkBox.SecondPositiveCoverCertified] at hleft ⊢
              exact ⟨hleft.1, hleft.2.1,
                cover_mono_start hleft.2.2 hright⟩
      | cons B' Bs =>
          simp only [List.cons_append,
            NewtonBulkBox.SecondPositiveCoverCertified] at hleft ⊢
          exact ⟨hleft.1, hleft.2.1, ih hleft.2.2⟩
theorem localCover_certified :
    NewtonBulkBox.SecondPositiveCoverCertified 80 6
      localFinish localStart localBoxes := by
  have h01 := cover_append localCoverChunk0_certified
    localCoverChunk1_certified
  have h012 := cover_append h01 localCoverChunk2_certified
  have h0123 := cover_append h012 localCoverChunk3_certified
  simpa [localBoxes] using! h0123
theorem continuousOn_lambdaDerivativeFormula_local :
    ContinuousOn LambdaDerivativeFormula
      (Set.Icc (localStart : ℝ) (localFinish : ℝ)) := by
  intro q hq
  exact (NewtonBulkBox.lambdaDerivativeFormula_continuousAt_of_cover
    localCover_certified hq).continuousWithinAt
theorem strictMonoOn_lambdaDerivativeFormula_local :
    StrictMonoOn LambdaDerivativeFormula
      (Set.Icc (localStart : ℝ) (localFinish : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    continuousOn_lambdaDerivativeFormula_local
  intro q hq
  have hq' : q ∈ Icc (localStart : ℝ) (localFinish : ℝ) :=
    interior_subset hq
  exact NewtonBulkBox.lambdaDerivativeFormula_deriv_pos_of_cover
    localCover_certified hq'
end OneCutLocalConvexCover20
end
end Erdos1038
end
