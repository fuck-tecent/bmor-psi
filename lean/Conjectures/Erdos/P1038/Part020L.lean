import Conjectures.Erdos.P1038.Part019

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
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private lemma residualLog_circleIntervalRadialDensity_neg
    (density : ℝ → ℝ) (left right : ℝ) (z : (AddCircle (2 * Real.pi))) :
    circleIntervalRadialDensity density left right (-z) =
      circleIntervalRadialDensity density left right z := by
  unfold circleIntervalRadialDensity
  have hdist : dist (-z) (0 : (AddCircle (2 * Real.pi))) = dist z 0 := by
    simpa only [neg_zero] using! (dist_neg_neg z (0 : (AddCircle (2 * Real.pi))))
  rw [hdist]
private lemma residualLog_circleIntervalRadialDensity_coe
    (density : ℝ → ℝ) (left right : ℝ)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi) :
    circleIntervalRadialDensity density left right (theta : (AddCircle (2 * Real.pi))) =
      (Icc left right).indicator density theta := by
  have habs : |theta - 0| ≤ Real.pi := by
    simpa only [sub_zero, abs_of_nonneg htheta.1] using! htheta.2
  have hdist : dist (theta : (AddCircle (2 * Real.pi))) (0 : (AddCircle (2 * Real.pi))) = theta := by
    simpa only [sub_zero, abs_of_nonneg htheta.1] using!
      (addCircle_dist_coe_coe_eq_abs_sub (theta := theta) (phi := 0) habs)
  unfold circleIntervalRadialDensity
  rw [hdist]
private lemma residualLog_circleIntervalRadialDensity_neg_coe
    (density : ℝ → ℝ) (left right : ℝ)
    {theta : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi) :
    circleIntervalRadialDensity density left right
        ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
      (Icc left right).indicator density theta := by
  rw [show ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
      -((theta : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg]]
  rw [residualLog_circleIntervalRadialDensity_neg,
    residualLog_circleIntervalRadialDensity_coe density left right htheta]
private theorem residualLog_integrable_positive_square
    {F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ}
    (hF : Integrable F (volume.prod volume))
    {left right : ℝ} (hleft : 0 ≤ left)
    (hle : left ≤ right) (hright : right ≤ Real.pi) :
    Integrable
      (fun p : ℝ × ℝ ↦
        F ((p.1 : (AddCircle (2 * Real.pi))), (p.2 : (AddCircle (2 * Real.pi)))))
      ((volume.restrict (Ioc left right)).prod
        (volume.restrict (Ioc left right))) := by
  have hfundamental :
      Integrable
        (fun p : ℝ × ℝ ↦
          F ((p.1 : (AddCircle (2 * Real.pi))), (p.2 : (AddCircle (2 * Real.pi)))))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    have hmap := MeasurePreserving.prod
      (AddCircle.measurePreserving_mk (2 * Real.pi) 0)
      (AddCircle.measurePreserving_mk (2 * Real.pi) 0)
    have hpull := (hmap.integrable_comp hF.aestronglyMeasurable).2 hF
    simpa only [zero_add, Function.comp_apply, Prod.map_apply] using! hpull
  apply hfundamental.mono_measure
  rw [Measure.prod_restrict, Measure.prod_restrict]
  apply Measure.restrict_mono _ le_rfl
  apply Set.prod_mono <;> intro theta htheta
  · exact ⟨hleft.trans_lt htheta.1, by
      linarith [htheta.2, hright, Real.pi_pos]⟩
  · exact ⟨hleft.trans_lt htheta.1, by
      linarith [htheta.2, hright, Real.pi_pos]⟩
theorem intervalIntegrable_platformNormalizedAdjointDensity_mul_blockLogPotential
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    IntervalIntegrable
      (fun theta : ℝ ↦
        platformNormalizedAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          ∫ phi : ℝ in left..right,
            platformNormalizedReferenceDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|)
      volume left right := by
  let f : (AddCircle (2 * Real.pi)) → ℝ :=
    platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right
  let g : (AddCircle (2 * Real.pi)) → ℝ :=
    platformReferenceCircleDensity k a left right
  let F : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ := fun p ↦
    f p.1 * g p.2 * circleLogDeficitAt p.1 p.2
  let A : ℝ → ℝ := platformNormalizedReferenceDensity k a
  let B : ℝ → ℝ := platformNormalizedAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  let C0 : ℝ := Real.log (platformCapacity a) + 2 * Real.log 2
  let DS : ℝ × ℝ → ℝ := fun p ↦
    B p.1 * A p.2 *
      circleLogDeficitAt (p.1 : (AddCircle (2 * Real.pi))) (p.2 : (AddCircle (2 * Real.pi)))
  let DO : ℝ × ℝ → ℝ := fun p ↦
    B p.1 * A p.2 *
      circleLogDeficitAt ((-p.1 : ℝ) : (AddCircle (2 * Real.pi)))
        (p.2 : (AddCircle (2 * Real.pi)))
  let L : ℝ × ℝ → ℝ := fun p ↦
    B p.1 * A p.2 *
      Real.log |platformAngularDistance a p.1 -
        platformAngularDistance a p.2|
  let mu : Measure ℝ := volume.restrict (Ioc left right)
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have hf : Measurable f :=
    measurable_platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right
  have hg : Measurable g :=
    measurable_platformReferenceCircleDensity k a left right
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦
    (platformAdjointCircleDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hright z).1
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦
    (platformReferenceCircleDensity_mem_Icc
      hk0 ha ha2.le hthreshold hleft hright z).1
  have hfinite : circleDensityLogDeficit f g ≠ ∞ := by
    rw [circleDensityLogDeficit_comm hf hg]
    exact platformCircleDensity_logDeficit_ne_top hk0 ha ha2 hthreshold
      hxMinus hxPlus hsigmaMinus hsigmaPlus hleft hlt.le hright
  have hF : Integrable F (volume.prod volume) :=
    integrable_circleDensityLogDeficit_product_of_ne_top
      hf hg hf0 hg0 hfinite
  have hFnegative : Integrable
      (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦ F (-p.1, p.2))
        (volume.prod volume) := by
    have hmap := MeasurePreserving.prod
      (Measure.measurePreserving_neg (volume : Measure (AddCircle (2 * Real.pi))))
      (MeasurePreserving.id (volume : Measure (AddCircle (2 * Real.pi))))
    have hpull := (hmap.integrable_comp hF.aestronglyMeasurable).2 hF
    simpa only [Function.comp_apply, Prod.map_apply, id_eq] using! hpull
  have hDSpull := residualLog_integrable_positive_square
    hF hleft hlt.le hright
  have hDOpull := residualLog_integrable_positive_square
    hFnegative hleft hlt.le hright
  have hDS : Integrable DS (mu.prod mu) := by
    apply hDSpull.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hp1 : p.1 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.1.1.le, hp.1.2.trans hright⟩
    have hp2 : p.2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.2.1.le, hp.2.2.trans hright⟩
    have hpmem1 : p.1 ∈ Icc left right := ⟨hp.1.1.le, hp.1.2⟩
    have hpmem2 : p.2 ∈ Icc left right := ⟨hp.2.1.le, hp.2.2⟩
    have hfcoe : f (p.1 : (AddCircle (2 * Real.pi))) = B p.1 := by
      dsimp only [f, B, platformAdjointCircleDensity]
      rw [residualLog_circleIntervalRadialDensity_coe _ _ _ hp1,
        indicator_of_mem hpmem1]
    have hgcoe : g (p.2 : (AddCircle (2 * Real.pi))) = A p.2 := by
      dsimp only [g, A, platformReferenceCircleDensity]
      rw [residualLog_circleIntervalRadialDensity_coe _ _ _ hp2,
        indicator_of_mem hpmem2]
    dsimp only [F, DS]
    rw [hfcoe, hgcoe]
  have hDO : Integrable DO (mu.prod mu) := by
    apply hDOpull.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hp1 : p.1 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.1.1.le, hp.1.2.trans hright⟩
    have hp2 : p.2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleft.trans hp.2.1.le, hp.2.2.trans hright⟩
    have hpmem1 : p.1 ∈ Icc left right := ⟨hp.1.1.le, hp.1.2⟩
    have hpmem2 : p.2 ∈ Icc left right := ⟨hp.2.1.le, hp.2.2⟩
    have hfcoe : f (-((p.1 : ℝ) : (AddCircle (2 * Real.pi)))) = B p.1 := by
      rw [← show ((-p.1 : ℝ) : (AddCircle (2 * Real.pi))) =
        -((p.1 : ℝ) : (AddCircle (2 * Real.pi))) by simp only [AddCircle.coe_neg]]
      dsimp only [f, B, platformAdjointCircleDensity]
      rw [residualLog_circleIntervalRadialDensity_neg_coe _ _ _ hp1,
        indicator_of_mem hpmem1]
    have hgcoe : g (p.2 : (AddCircle (2 * Real.pi))) = A p.2 := by
      dsimp only [g, A, platformReferenceCircleDensity]
      rw [residualLog_circleIntervalRadialDensity_coe _ _ _ hp2,
        indicator_of_mem hpmem2]
    dsimp only [F, DO]
    rw [hfcoe, hgcoe]
    simp only [AddCircle.coe_neg]
  have hA : Integrable A mu := by
    have hAinterval :=
      (intervalIntegrable_platformNormalizedReferenceDensity
        k ha ha2.le).mono_set (by
          rw [uIcc_of_le hlt.le, uIcc_of_le Real.pi_pos.le]
          exact Icc_subset_Icc hleft hright)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le] at hAinterval
    simpa only [A, mu] using! hAinterval
  have hB : Integrable B mu := by
    have hBinterval :=
      (intervalIntegrable_platformNormalizedAdjointDensity
        (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
        hxMinus hxPlus ha2).mono_set (by
          rw [uIcc_of_le hlt.le, uIcc_of_le Real.pi_pos.le]
          exact Icc_subset_Icc hleft hright)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le] at hBinterval
    simpa only [B, mu] using! hBinterval
  have hconstant : Integrable
      (fun p : ℝ × ℝ ↦ C0 * (B p.1 * A p.2))
      (mu.prod mu) := (hB.mul_prod hA).const_mul C0
  have hfstPi : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.1 ≠ Real.pi := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst measurable_const).compl)).2
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) Real.pi]
      with theta htheta
    exact Filter.Eventually.of_forall fun _phi ↦ htheta
  have hsndPi : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.2 ≠ Real.pi := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_snd measurable_const).compl)).2
    exact Filter.Eventually.of_forall fun _theta ↦
      Measure.ae_ne (volume : Measure ℝ) Real.pi
  have hdiagonal : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).2
    filter_upwards with theta
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) theta]
      with phi hphi
    exact hphi.symm
  have hpointwise : L =ᵐ[mu.prod mu]
      fun p ↦ C0 * (B p.1 * A p.2) - DS p - DO p := by
    change L =ᵐ[
      (volume.restrict (Ioc left right)).prod
        (volume.restrict (Ioc left right))] _
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
        (measurableSet_Ioc.prod measurableSet_Ioc),
      ae_restrict_of_ae hfstPi, ae_restrict_of_ae hsndPi,
      ae_restrict_of_ae hdiagonal] with p hp hfst hsnd hne
    have hp1 : p.1 ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨hleft.trans_lt hp.1.1,
        lt_of_le_of_ne (hp.1.2.trans hright) hfst⟩
    have hp2 : p.2 ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨hleft.trans_lt hp.2.1,
        lt_of_le_of_ne (hp.2.2.trans hright) hsnd⟩
    have hkernel :=
      log_abs_platformAngularDistance_sub_eq_circleDeficits
        ha2 hp1 hp2 hne
    dsimp only [L, C0, DS, DO]
    rw [hkernel]
    ring
  have hL : Integrable L (mu.prod mu) :=
    ((hconstant.sub hDS).sub hDO).congr hpointwise.symm
  have hLsection :
      (fun theta ↦ ∫ phi, L (theta, phi) ∂mu) =ᵐ[mu]
        fun theta ↦ B theta * ∫ phi, A phi *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi| ∂mu := by
    exact Filter.Eventually.of_forall fun theta ↦ by
      calc
        (∫ phi, L (theta, phi) ∂mu) =
            ∫ phi, B theta *
              (A phi * Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|) ∂mu := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun phi ↦ by
            dsimp only [L]
            ring
        _ = B theta * ∫ phi, A phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi| ∂mu := by
          rw [integral_const_mul]
  have houter : Integrable
      (fun theta ↦ B theta * ∫ phi, A phi *
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi| ∂mu) mu :=
    hL.integral_prod_left.congr hLsection
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
  simpa only [A, B, mu, intervalIntegral.integral_of_le hlt.le] using! houter
theorem intervalIntegrable_platformAngularAdjointDensity_mul_blockLogPotentialKernel
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          ∫ phi : ℝ in left..right,
            platformAngularDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|)
      volume left right := by
  have hnormalized :=
    intervalIntegrable_platformNormalizedAdjointDensity_mul_blockLogPotential
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hleft hlt hright
  let P := platformAPi k a
  let Q := platformBPi a xMinus xPlus sigmaMinus sigmaPlus
  have hP : 0 < P := by
    exact platformAPi_pos (zero_le_one.trans hk) ha ha2.le
  have hQ : 0 < Q := by
    exact platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  have hinner (theta : ℝ) :
      (∫ phi : ℝ in left..right,
        platformNormalizedReferenceDensity k a phi *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi|) =
        (1 / P) *
          ∫ phi : ℝ in left..right,
            platformAngularDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi| := by
    unfold platformNormalizedReferenceDensity
    change (∫ phi : ℝ in left..right,
      platformAngularDensity k a phi / P *
        Real.log |platformAngularDistance a theta -
          platformAngularDistance a phi|) = _
    rw [show (fun phi : ℝ ↦
        platformAngularDensity k a phi / P *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi|) =
      fun phi ↦
        (platformAngularDensity k a phi *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi|) / P by
        funext phi
        ring,
      intervalIntegral.integral_div]
    ring
  apply (hnormalized.const_mul (Q * P)).congr
  intro theta _htheta
  change Q * P *
      (platformNormalizedAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        (∫ phi : ℝ in left..right,
          platformNormalizedReferenceDensity k a phi *
            Real.log |platformAngularDistance a theta -
              platformAngularDistance a phi|)) =
    platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta *
      ∫ phi : ℝ in left..right,
        platformAngularDensity k a phi *
          Real.log |platformAngularDistance a theta -
            platformAngularDistance a phi|
  rw [hinner]
  unfold platformNormalizedAdjointDensity
  change Q * P *
      (platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta / Q *
        ((1 / P) *
          ∫ phi : ℝ in left..right,
            platformAngularDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|)) = _
  field_simp [hP.ne', hQ.ne']
theorem intervalIntegrable_platformResidualBlockLogTangentPairingIntegrand
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (i : ι) :
    IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualBlockLogTangentLower C k a
            hk ha ha2 hthreshold i theta)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  let B := platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  let constant := residualBackgroundAt C k i - platformPotentialConstant k a -
    C.weight i
  have hleft := platformResidualBlockLeft_mem_Icc
    C k a hk ha ha2 hthreshold i
  have hright := platformResidualBlockRight_mem_Icc
    C k a hk ha ha2 hthreshold i
  have hlt : left < right :=
    platformResidualBlockLeft_lt_right C k a hk ha ha2 hthreshold i
  have hB : IntervalIntegrable B volume left right :=
    (intervalIntegrable_platformAngularAdjointDensity
      hxMinus hxPlus ha2).mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le Real.pi_pos.le]
        exact Icc_subset_Icc hleft.1 hright.2)
  have hconstant : IntervalIntegrable
      (fun theta ↦ constant * B theta) volume left right :=
    hB.const_mul constant
  have hlog :=
    intervalIntegrable_platformAngularAdjointDensity_mul_blockLogPotentialKernel
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hleft.1 hlt hright.2
  have hlogScaled : IntervalIntegrable
      (fun theta : ℝ ↦ (1 / Real.pi) *
        (B theta *
          ∫ phi : ℝ in left..right,
            platformAngularDensity k a phi *
              Real.log |platformAngularDistance a theta -
                platformAngularDistance a phi|))
      volume left right := hlog.const_mul (1 / Real.pi)
  apply (hconstant.add hlogScaled).congr
  intro theta _htheta
  dsimp only [B, constant, left, right]
  unfold platformResidualBlockLogTangentLower
    platformResidualBlockLogPotential
  ring
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def PlatformResidualMaterialFiniteJumpPairingCertificate
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) : Prop :=
  ∃ bound : ℝ → ℝ,
    IntervalIntegrable bound volume 0 Real.pi ∧
    (∀ n, AEStronglyMeasurable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta)
      (volume.restrict (uIoc (0 : ℝ) Real.pi))) ∧
    (∀ n, ∀ᵐ theta ∂volume, theta ∈ uIoc (0 : ℝ) Real.pi →
      ‖platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta‖ ≤ bound theta) ∧
    (∀ᵐ theta ∂volume, theta ∈ uIoc (0 : ℝ) Real.pi →
      Tendsto
        (fun n ↦
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              (platformResidualMaterialCosineCoefficient
                C k a hk ha ha2 hthreshold)
              (canonicalAbelParameter n) theta)
        atTop
        (nhds
          (platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformResidualPiecewiseReducedDirectionalField C k a
              hk ha ha2 hthreshold theta)))
theorem aestronglyMeasurable_platformResidualMaterialAbelHilbertPairing_canonical
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    AEStronglyMeasurable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta)
      (volume.restrict (uIoc (0 : ℝ) Real.pi)) := by
  have hB : Measurable (platformAngularAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) := by
    unfold platformAngularAdjointDensity adjointNumerator
      adjointNormalization platformCrossingScale platformAngularDistance
      platformCenter platformRadius
    fun_prop
  have hseries : Continuous
      (platformAbelHilbertSeries (platformRadius a)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold)
        (canonicalAbelParameter n)) :=
    continuous_platformAbelHilbertSeries
      (canonicalAbelParameter_isInteriorApproach.1 n)
      (platformResidualMaterialCosineCoefficient_bounded
        C k a hk ha ha2 hthreshold)
      (platformRadius a)
  exact (hB.mul hseries.measurable).aestronglyMeasurable
theorem intervalIntegrable_platformResidualReducedDirectionalPairingIntegrand_of_certificate
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hcertificate : PlatformResidualMaterialFiniteJumpPairingCertificate
      C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualPiecewiseReducedDirectionalField C k a
            hk ha ha2 hthreshold theta)
      volume 0 Real.pi := by
  rcases hcertificate with ⟨bound, hboundIntegrable, _hmeasurable,
    hbound, hpointwise⟩
  let target : ℝ → ℝ := fun theta ↦
    platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta *
      platformResidualPiecewiseReducedDirectionalField C k a
        hk ha ha2 hthreshold theta
  have htargetMeasurable : Measurable target := by
    have hB : Measurable (platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) := by
      unfold platformAngularAdjointDensity adjointNumerator
        adjointNormalization platformCrossingScale platformAngularDistance
        platformCenter platformRadius
      fun_prop
    exact hB.mul (measurable_platformResidualPiecewiseReducedDirectionalField
      C k a hk ha ha2 hthreshold)
  have hboundAll : ∀ᵐ theta ∂volume,
      ∀ n, theta ∈ uIoc (0 : ℝ) Real.pi →
        ‖platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              (platformResidualMaterialCosineCoefficient
                C k a hk ha ha2 hthreshold)
              (canonicalAbelParameter n) theta‖ ≤ bound theta :=
    ae_all_iff.2 hbound
  have htargetBound : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi → ‖target theta‖ ≤ bound theta := by
    filter_upwards [hpointwise, hboundAll] with theta hlimit hle
    intro htheta
    exact le_of_tendsto
      (tendsto_norm.comp (hlimit htheta))
      (Eventually.of_forall fun n ↦ hle n htheta)
  have htargetBoundRestrict :
      (fun theta ↦ ‖target theta‖) ≤ᵐ[
        volume.restrict (uIoc (0 : ℝ) Real.pi)] bound := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae htargetBound] with theta htheta hle
    exact hle htheta
  exact hboundIntegrable.mono_fun'
    htargetMeasurable.aestronglyMeasurable htargetBoundRestrict
theorem platformResidualPairingIntegrable_of_lower_and_finiteJumpCertificate
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hlower : ∀ i, IntervalIntegrable
      (fun theta : ℝ ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualBlockLogTangentLower C k a
            hk ha ha2 hthreshold i theta)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hcertificate : PlatformResidualMaterialFiniteJumpPairingCertificate
      C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    PlatformResidualPairingIntegrable C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  exact ⟨hlower,
    intervalIntegrable_platformResidualReducedDirectionalPairingIntegrand_of_certificate
      C k a hk ha ha2 hthreshold hcertificate⟩
theorem platformResidualPairingIntegrable_of_finiteJumpCertificate
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcertificate : PlatformResidualMaterialFiniteJumpPairingCertificate
      C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    PlatformResidualPairingIntegrable C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  apply platformResidualPairingIntegrable_of_lower_and_finiteJumpCertificate
    C k a hk ha ha2 hthreshold
  · intro i
    exact intervalIntegrable_platformResidualBlockLogTangentPairingIntegrand
      C hk ha ha2 hthreshold hxMinus hxPlus
        hsigmaMinus hsigmaPlus i
  · exact hcertificate
theorem tendsto_platformResidualMaterialAbelHilbertPairing_canonical
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) :
    Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              (platformResidualMaterialCosineCoefficient
                C k a hk ha ha2 hthreshold)
              (canonicalAbelParameter n) theta))
      atTop
      (nhds
        (platformBoundaryExteriorVariation a xMinus xPlus
            sigmaMinus sigmaPlus
            (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold) +
          endpointAdjointGamma (platformRadius a)
              sigmaMinus sigmaPlus (platformRho a xMinus)
                (platformRho a xPlus) *
            platformResidualMaterialField C k a hk ha ha2
              hthreshold Real.pi)) := by
  exact tendsto_platformAdjointPairing_of_exterior_endpoint_abel_limits
    hxMinus hxPlus ha2
    (platformResidualMaterialCosineCoefficient_bounded
      C k a hk ha ha2 hthreshold)
    (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
    canonicalAbelParameter_isInteriorApproach
    (tendsto_platformAbelExteriorVariation_boundary
      hxMinus hxPlus ha2
      (platformResidualMaterialCosineCoefficient_bounded
        C k a hk ha ha2 hthreshold)
      (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
      canonicalAbelParameter_isInteriorApproach)
    (tendsto_platformResidualMaterialAbelEndpoint_canonical
      C k a hk ha ha2 hthreshold)
theorem tendsto_platformResidualMaterialAbelHilbertPairing_canonical_to_reducedPairing
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hcertificate : PlatformResidualMaterialFiniteJumpPairingCertificate
      C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              (platformResidualMaterialCosineCoefficient
                C k a hk ha ha2 hthreshold)
              (canonicalAbelParameter n) theta))
      atTop
      (nhds (platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold)) := by
  rcases hcertificate with ⟨bound, hboundIntegrable, hmeasurable,
    hbound, hpointwise⟩
  have hintegral :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n theta ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta)
      (f := fun theta ↦
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualPiecewiseReducedDirectionalField C k a
            hk ha ha2 hthreshold theta)
      bound (Eventually.of_forall hmeasurable)
      (Eventually.of_forall hbound) hboundIntegrable hpointwise
  have hscale := (tendsto_const_nhds.mul hintegral :
    Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              (platformResidualMaterialCosineCoefficient
                C k a hk ha ha2 hthreshold)
              (canonicalAbelParameter n) theta))
      atTop
      (nhds ((1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformResidualPiecewiseReducedDirectionalField C k a
              hk ha ha2 hthreshold theta))))
  simpa only [platformResidualReducedDirectionalPairing] using! hscale
theorem platformResidualReducedDirectionalPairing_eq_boundaryExterior_add_endpoint
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hcertificate : PlatformResidualMaterialFiniteJumpPairingCertificate
      C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold) :
    platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold =
      platformBoundaryExteriorVariation a xMinus xPlus
          sigmaMinus sigmaPlus
          (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
          (platformResidualMaterialCosineCoefficient
            C k a hk ha ha2 hthreshold) +
        endpointAdjointGamma (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) *
          platformResidualMaterialField C k a hk ha ha2
            hthreshold Real.pi := by
  exact tendsto_nhds_unique
    (tendsto_platformResidualMaterialAbelHilbertPairing_canonical_to_reducedPairing
      C k a hk ha ha2 hthreshold hcertificate)
    (tendsto_platformResidualMaterialAbelHilbertPairing_canonical
      C k a hk ha ha2 hthreshold hxMinus hxPlus)
theorem tendsto_platformResidualMaterialAbelHilbertPairing_canonical_of_weakIdentity
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hweak :
      platformResidualReducedDirectionalPairing C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold =
        platformBoundaryExteriorVariation a xMinus xPlus
            sigmaMinus sigmaPlus
            (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold) +
          endpointAdjointGamma (platformRadius a)
              sigmaMinus sigmaPlus (platformRho a xMinus)
                (platformRho a xPlus) *
            platformResidualMaterialField C k a hk ha ha2
              hthreshold Real.pi) :
    Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              (platformResidualMaterialCosineCoefficient
                C k a hk ha ha2 hthreshold)
              (canonicalAbelParameter n) theta))
      atTop
      (nhds (platformResidualReducedDirectionalPairing C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold)) := by
  rw [hweak]
  exact tendsto_platformResidualMaterialAbelHilbertPairing_canonical
    C k a hk ha ha2 hthreshold hxMinus hxPlus
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
theorem platformEffectiveConstant_calibration
    {ell k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hmass : platformAdjointMass a xMinus xPlus
      sigmaMinus sigmaPlus ≠ 0) :
    (xPlus - xMinus) +
        (platformEffectiveConstant ell k a xMinus xPlus
            sigmaMinus sigmaPlus - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = ell := by
  unfold platformEffectiveConstant
  field_simp [hmass]
  ring
theorem platformEffectiveConstant_calibration_of_pos
    {ell k a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    (xPlus - xMinus) +
        (platformEffectiveConstant ell k a xMinus xPlus
            sigmaMinus sigmaPlus - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = ell := by
  apply platformEffectiveConstant_calibration
  exact (platformAdjointMass_pos hxMinus hxPlus
    hsigmaMinus hsigmaPlus ha2).ne'
theorem orderedResidual_functional_strict_of_affineEffectiveCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformAffineCalibration k a xMinus xPlus
      sigmaMinus sigmaPlus
      (platformEffectiveConstant L k a xMinus xPlus
        sigmaMinus sigmaPlus))
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  apply orderedResidual_functional_strict_of_affineCalibration C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus hcert
  · exact platformEffectiveConstant_calibration_of_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  · exact hsupport
theorem orderedResidual_functional_strict_of_constantEffectiveCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformConstantEdgeCalibration k a xMinus xPlus
      sigmaMinus sigmaPlus
      (platformEffectiveConstant L k a xMinus xPlus
        sigmaMinus sigmaPlus))
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  apply orderedResidual_functional_strict_of_constantEdgeCalibration C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus hcert
  · exact platformEffectiveConstant_calibration_of_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  · exact hsupport
theorem orderedResidual_functional_strict_of_terminalEffectiveCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformTerminalCalibration k a xMinus xPlus
      sigmaMinus sigmaPlus
      (platformEffectiveConstant L k a xMinus xPlus
        sigmaMinus sigmaPlus))
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  apply orderedResidual_functional_strict_of_terminalCalibration C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus hcert
  · exact platformEffectiveConstant_calibration_of_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  · exact hsupport
def PlatformEffectiveCalibration
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : Prop :=
  PlatformAffineCalibration k a xMinus xPlus sigmaMinus sigmaPlus
      (platformEffectiveConstant L k a xMinus xPlus
        sigmaMinus sigmaPlus) ∨
    PlatformConstantEdgeCalibration k a xMinus xPlus
      sigmaMinus sigmaPlus
      (platformEffectiveConstant L k a xMinus xPlus
        sigmaMinus sigmaPlus) ∨
    PlatformTerminalCalibration k a xMinus xPlus sigmaMinus sigmaPlus
      (platformEffectiveConstant L k a xMinus xPlus
        sigmaMinus sigmaPlus)
theorem orderedResidual_functional_strict_of_effectiveCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformEffectiveCalibration k a xMinus xPlus
      sigmaMinus sigmaPlus)
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  rcases hcert with hcert | hcert | hcert
  · exact orderedResidual_functional_strict_of_affineEffectiveCalibration C
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hcert hsupport
  · exact orderedResidual_functional_strict_of_constantEffectiveCalibration C
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hcert hsupport
  · exact orderedResidual_functional_strict_of_terminalEffectiveCalibration C
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hcert hsupport
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
theorem PlatformExplicitExteriorCrossingCertificate.effectiveCalibration_toCanonical
    {k a xMinus xPlus : ℝ}
    (hcrossing : PlatformExplicitExteriorCrossingCertificate
      k a xMinus xPlus)
    (C : ResidualConfiguration iota)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hcalibration : PlatformEffectiveCalibration k a xMinus xPlus
      (-1 / platformExteriorWx k a xMinus)
      (1 / platformExteriorWx k a xPlus)) :
    PlatformEffectiveCalibration k a xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight C k a
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight C k a
        hk ha ha2 hthreshold xPlus) := by
  have hminus :
      platformReferenceNegativeCrossingAdjointWeight C k a
          hk ha ha2 hthreshold xMinus =
        -1 / platformExteriorWx k a xMinus :=
    platformReferenceNegativeCrossingAdjointWeight_eq_neg_one_div_platformExteriorWx
      C k a hk ha ha2 hthreshold
        (hcrossing.xMinus_neg.trans ha) hcrossing.xMinus_neg.ne
  have hplus :
      platformReferencePositiveCrossingAdjointWeight C k a
          hk ha ha2 hthreshold xPlus =
        1 / platformExteriorWx k a xPlus :=
    platformReferencePositiveCrossingAdjointWeight_eq_one_div_platformExteriorWx
      C k a hk ha ha2 hthreshold hcrossing.xPlus_lt_platform
        hcrossing.xPlus_pos.ne'
  simpa only [hminus, hplus] using! hcalibration
end
end Erdos1038
end
section
open Set Polynomial
namespace Erdos1038
noncomputable section
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_finiteJumpMaterialCrossings
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxPlusS : xPlus < s) (hs : 0 < s) (hsa : s < platformA)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hsigmaMinus : 0 <
      platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
    (hsigmaPlus : 0 <
      platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
    (hfiniteJump : PlatformResidualMaterialFiniteJumpPairingCertificate
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold (xPlus - xMinus)
      (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let sigmaMinus := platformReferenceNegativeCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xMinus
  let sigmaPlus := platformReferencePositiveCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xPlus
  have hintegrable : PlatformResidualPairingIntegrable C k platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold :=
    platformResidualPairingIntegrable_of_finiteJumpCertificate
      C k platformA hk ha ha2 hthreshold
      (lt_trans hminus.1 ha) hplus.2.1
      (by simpa only [C, k, sigmaMinus] using! hsigmaMinus)
      (by simpa only [C, k, sigmaPlus] using! hsigmaPlus)
      (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hfiniteJump)
  have hblocksReduced :
      (∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
        platformResidualReducedDirectionalPairing C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
    simpa only [C, k, sigmaMinus, sigmaPlus] using!
      h.normalized_sum_platformResidualTangentBlockTerm_le_reducedFieldPairing
        hres hk ha ha2 hthreshold (lt_trans hminus.1 ha) hplus.2.1
          (by simpa only [C, k, sigmaMinus] using! hsigmaMinus)
          (by simpa only [C, k, sigmaPlus] using! hsigmaPlus)
          (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hintegrable)
  have hweak :=
    platformResidualReducedDirectionalPairing_eq_boundaryExterior_add_endpoint
      C k platformA hk ha ha2 hthreshold
      (lt_trans hminus.1 ha) hplus.2.1
      (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hfiniteJump)
  have hBlockPairing :
      (∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) ≤
        platformBoundaryExteriorVariation platformA xMinus xPlus
            sigmaMinus sigmaPlus
            (platformResidualMaterialMean C k platformA
              hk ha ha2 hthreshold)
            (platformResidualMaterialCosineCoefficient C k platformA
              hk ha ha2 hthreshold) +
          endpointAdjointGamma (platformRadius platformA)
              sigmaMinus sigmaPlus (platformRho platformA xMinus)
                (platformRho platformA xPlus) *
            platformResidualMaterialField C k platformA
              hk ha ha2 hthreshold Real.pi := by
    rw [← hweak]
    exact hblocksReduced
  apply h.normalized_platformResidualSupportingBound_of_canonicalMaterialCrossingVelocity_endpoint
    hres hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier
      hminus hplus hminusDerivative hplusDerivative
      hsigmaMinus.le hsigmaPlus.le
  simpa only [C, k, sigmaMinus, sigmaPlus] using! hBlockPairing
theorem normalized_platformResidualSupportingBound_of_finiteJumpLocalCrossings
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hsigmaMinus : 0 <
      platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
    (hsigmaPlus : 0 <
      platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
    (hfiniteJump : PlatformResidualMaterialFiniteJumpPairingCertificate
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold (xPlus - xMinus)
      (normalizedMainComponentWidth h) := by
  obtain ⟨s, hxPlusS, _hsPlatform, hsa, hbarrier⟩ :=
    hplus.2.2.2 platformA hplus.2.1
  exact h.normalized_platformResidualSupportingBound_of_finiteJumpMaterialCrossings
    hres hk ha ha1 ha2 hthreshold hxPlusS
      (hplus.1.trans hxPlusS) hsa hbarrier hminus hplus
      hminusDerivative hplusDerivative hsigmaMinus hsigmaPlus hfiniteJump
theorem normalized_functional_strict_of_finiteJumpMaterialCrossings
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hxPlusS : xPlus < s) (hs : 0 < s) (hsa : s < platformA)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hsigmaMinus : 0 <
      platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
    (hsigmaPlus : 0 <
      platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
    (hcalibration : PlatformEffectiveCalibration
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus))
    (hfiniteJump : PlatformResidualMaterialFiniteJumpPairingCertificate
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold) :
    L < normalizedMainComponentWidth h +
      2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let sigmaMinus := platformReferenceNegativeCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xMinus
  let sigmaPlus := platformReferencePositiveCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xPlus
  have hsupport :=
    h.normalized_platformResidualSupportingBound_of_finiteJumpMaterialCrossings
      hres hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier
        hminus hplus hminusDerivative hplusDerivative
        hsigmaMinus hsigmaPlus hfiniteJump
  exact orderedResidual_functional_strict_of_effectiveCalibration C
    hk ha ha2 hthreshold (lt_trans hminus.1 ha) hplus.2.1
      (by simpa only [C, k, sigmaMinus] using! hsigmaMinus)
      (by simpa only [C, k, sigmaPlus] using! hsigmaPlus)
      (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hcalibration)
      (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hsupport)
theorem normalized_functional_strict_of_finiteJumpLocalCrossings
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold) platformA xPlus)
    (hminusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative :
      platformReferenceExteriorPotentialXDerivativeLimit
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus ≠ 0)
    (hsigmaMinus : 0 <
      platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
    (hsigmaPlus : 0 <
      platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
    (hcalibration : PlatformEffectiveCalibration
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus))
    (hfiniteJump : PlatformResidualMaterialFiniteJumpPairingCertificate
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold) :
    L < normalizedMainComponentWidth h +
      2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  let sigmaMinus := platformReferenceNegativeCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xMinus
  let sigmaPlus := platformReferencePositiveCrossingAdjointWeight
    C k platformA hk ha ha2 hthreshold xPlus
  have hsupport :=
    h.normalized_platformResidualSupportingBound_of_finiteJumpLocalCrossings
      hres hk ha ha1 ha2 hthreshold hminus hplus
        hminusDerivative hplusDerivative hsigmaMinus hsigmaPlus hfiniteJump
  exact orderedResidual_functional_strict_of_effectiveCalibration C
    hk ha ha2 hthreshold (lt_trans hminus.1 ha) hplus.2.1
      (by simpa only [C, k, sigmaMinus] using! hsigmaMinus)
      (by simpa only [C, k, sigmaPlus] using! hsigmaPlus)
      (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hcalibration)
      (by simpa only [C, k, sigmaMinus, sigmaPlus] using! hsupport)
theorem normalized_functional_strict_of_finiteJumpCanonicalCrossingData
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hcrossing : PlatformCanonicalExteriorCrossingData
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      hk ha ha2 hthreshold xMinus xPlus)
    (hcalibration : PlatformEffectiveCalibration
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus))
    (hfiniteJump : PlatformResidualMaterialFiniteJumpPairingCertificate
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold) :
    L < normalizedMainComponentWidth h +
      2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  exact h.normalized_functional_strict_of_finiteJumpLocalCrossings
    hres hk ha ha1 ha2 hthreshold hcrossing.negativeCrossing
      hcrossing.positiveCrossing hcrossing.negativeDerivative_ne
      hcrossing.positiveDerivative_ne hcrossing.negativeWeight_pos
      hcrossing.positiveWeight_pos hcalibration hfiniteJump
theorem normalized_functional_strict_of_finiteJumpExplicitCrossing
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha1 : 1 ≤ platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hcrossing : PlatformExplicitExteriorCrossingCertificate
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus)
    (hcalibration : PlatformEffectiveCalibration
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (-1 / platformExteriorWx (normalizedEndpointResidualRatio h)
        platformA xMinus)
      (1 / platformExteriorWx (normalizedEndpointResidualRatio h)
        platformA xPlus))
    (hfiniteJump : PlatformResidualMaterialFiniteJumpPairingCertificate
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA xMinus xPlus
      (platformReferenceNegativeCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xMinus)
      (platformReferencePositiveCrossingAdjointWeight
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold xPlus)
      hk ha ha2 hthreshold) :
    L < normalizedMainComponentWidth h +
      2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) := by
  let C := h.normalizedResidualConfiguration hres
  have hcanonical := hcrossing.toCanonical C hk ha ha2 hthreshold
  have hcanonicalCalibration :=
    hcrossing.effectiveCalibration_toCanonical C hk ha ha2 hthreshold
      hcalibration
  exact h.normalized_functional_strict_of_finiteJumpCanonicalCrossingData
    hres hk ha ha1 ha2 hthreshold hcanonical
      hcanonicalCalibration hfiniteJump
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open Set Polynomial
namespace Erdos1038
noncomputable section
theorem empiricalRootMean_atomizedPolynomial {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    empiricalRootMean (atomizedPolynomial f) = empiricalRootMean f := by
  rw [empiricalRootMean, empiricalRootMean, roots_atomizedPolynomial,
    sum_atomizedRootMultiset, natDegree_atomizedPolynomial_eq hf]
theorem atomizedPolynomial_componentAtomized {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    IsComponentAtomized (atomizedPolynomial f) := by
  intro r s hr hs hcomponents
  rw [roots_atomizedPolynomial] at hr hs
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hs
  let p := atomizedPolynomial f
  have hru : componentBarycenter f u ∈ p.roots := by
    change componentBarycenter f u ∈ (atomizedPolynomial f).roots
    rw [roots_atomizedPolynomial]
    exact Multiset.mem_map.mpr ⟨u, hu, rfl⟩
  have hrv : componentBarycenter f v ∈ p.roots := by
    change componentBarycenter f v ∈ (atomizedPolynomial f).roots
    rw [roots_atomizedPolynomial]
    exact Multiset.mem_map.mpr ⟨v, hv, rfl⟩
  have hsubu : componentBarycenter f u ∈ sublevelSet p :=
    root_mem_sublevelSet hru
  have hsubv : componentBarycenter f v ∈ sublevelSet p :=
    root_mem_sublevelSet hrv
  have hvnew : componentBarycenter f v ∈
      sublevelComponent p (componentBarycenter f u) := by
    rw [hcomponents]
    exact mem_connectedComponentIn hsubv
  have hconnected : IsConnected
      (sublevelComponent p (componentBarycenter f u)) :=
    isConnected_connectedComponentIn_iff.mpr hsubu
  have hsubsetOld : sublevelComponent p (componentBarycenter f u) ⊆
      sublevelSet f :=
    (connectedComponentIn_subset _ _).trans
      (sublevelSet_atomized_subset hf)
  have hintoOld : sublevelComponent p (componentBarycenter f u) ⊆
      sublevelComponent f (componentBarycenter f u) :=
    hconnected.isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hsubu) hsubsetOld
  have hvold : componentBarycenter f v ∈
      sublevelComponent f (componentBarycenter f u) := hintoOld hvnew
  have holdComponents :
      sublevelComponent f (componentBarycenter f u) =
        sublevelComponent f (componentBarycenter f v) :=
    connectedComponentIn_eq hvold
  have huv : sublevelComponent f u = sublevelComponent f v := by
    rw [sublevelComponent_componentBarycenter hf hu,
      sublevelComponent_componentBarycenter hf hv] at holdComponents
    exact holdComponents
  exact componentBarycenter_eq_of_component_eq huv
def EndpointNormalizationHypotheses.ofOrientedAtomization
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hmean : empiricalRootMean f ≤ 0) :
    EndpointNormalizationHypotheses (atomizedPolynomial f) where
  admissible := isAdmissible_atomizedPolynomial hf
  componentAtomized := atomizedPolynomial_componentAtomized hf
  mean_nonpos := by
    rw [empiricalRootMean_atomizedPolynomial hf]
    exact hmean
theorem exists_endpointNormalization_le_of_admissible
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    ∃ g : Polynomial ℝ, Nonempty (EndpointNormalizationHypotheses g) ∧
      sublevelVolume g ≤ sublevelVolume f := by
  obtain ⟨g, _, hg, hgmean, hgvolume, _⟩ :=
    exists_oriented_admissible_same_sublevelVolume hf
  let h : EndpointNormalizationHypotheses (atomizedPolynomial g) :=
    EndpointNormalizationHypotheses.ofOrientedAtomization hg hgmean
  refine ⟨atomizedPolynomial g, ⟨h⟩, ?_⟩
  exact (sublevelVolume_atomized_le hg).trans_eq hgvolume
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
theorem sublevelSet_X_add_one_pow {n : ℕ} (hn : 0 < n) :
    sublevelSet ((X + 1 : Polynomial ℝ) ^ n) = Ioo (-2 : ℝ) 0 := by
  ext x
  change |((X + 1 : Polynomial ℝ) ^ n).eval x| < 1 ↔
    -2 < x ∧ x < 0
  simp only [eval_pow, eval_add, eval_X, eval_one, abs_pow]
  rw [pow_lt_one_iff_of_nonneg (abs_nonneg _) (Nat.ne_of_gt hn), abs_lt]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith
theorem sublevelVolume_X_add_one_pow {n : ℕ} (hn : 0 < n) :
    sublevelVolume ((X + 1 : Polynomial ℝ) ^ n) = ENNReal.ofReal 2 := by
  rw [sublevelVolume, sublevelSet_X_add_one_pow hn, Real.volume_Ioo]
  norm_num
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
lemma endpointMultiplicity_eq_natDegree_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    endpointMultiplicity h.normalizedPolynomial =
      h.normalizedPolynomial.natDegree := by
  have htotal := h.endpointMultiplicity_add_residual_card
  rw [hres, Multiset.card_zero, add_zero] at htotal
  exact htotal
lemma normalized_roots_eq_replicate_endpoint_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    h.normalizedPolynomial.roots =
      Multiset.replicate (endpointMultiplicity h.normalizedPolynomial)
        (-1 : ℝ) := by
  have hsplit := replicate_endpoint_add_residual h.normalizedPolynomial
  rw [hres, add_zero] at hsplit
  exact hsplit.symm
theorem normalizedPolynomial_eq_endpointPower_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    h.normalizedPolynomial =
      (X + 1 : Polynomial ℝ) ^
        endpointMultiplicity h.normalizedPolynomial := by
  have hroots :=
    h.normalized_roots_eq_replicate_endpoint_of_residual_eq_zero hres
  calc
    h.normalizedPolynomial =
        (h.normalizedPolynomial.roots.map fun r ↦ X - C r).prod :=
      h.normalized_admissible.splits.eq_prod_roots_of_monic
        h.normalized_admissible.monic
    _ = (X + 1 : Polynomial ℝ) ^
        endpointMultiplicity h.normalizedPolynomial := by
      rw [hroots]
      simp
theorem normalizedPolynomial_eq_natDegreePower_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    h.normalizedPolynomial =
      (X + 1 : Polynomial ℝ) ^ h.normalizedPolynomial.natDegree := by
  calc
    h.normalizedPolynomial =
        (X + 1 : Polynomial ℝ) ^
          endpointMultiplicity h.normalizedPolynomial :=
      h.normalizedPolynomial_eq_endpointPower_of_residual_eq_zero hres
    _ = (X + 1 : Polynomial ℝ) ^ h.normalizedPolynomial.natDegree := by
      rw [h.endpointMultiplicity_eq_natDegree_of_residual_eq_zero hres]
theorem exists_pos_normalizedPolynomial_eq_endpointPower_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    ∃ n : ℕ, 0 < n ∧
      h.normalizedPolynomial = (X + 1 : Polynomial ℝ) ^ n :=
  ⟨endpointMultiplicity h.normalizedPolynomial,
    h.endpointMultiplicity_pos,
    h.normalizedPolynomial_eq_endpointPower_of_residual_eq_zero hres⟩
theorem normalized_sublevelSet_eq_Ioo_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    sublevelSet h.normalizedPolynomial = Ioo (-2 : ℝ) 0 := by
  calc
    sublevelSet h.normalizedPolynomial =
        sublevelSet ((X + 1 : Polynomial ℝ) ^
          endpointMultiplicity h.normalizedPolynomial) :=
      congrArg sublevelSet
        (h.normalizedPolynomial_eq_endpointPower_of_residual_eq_zero hres)
    _ = Ioo (-2 : ℝ) 0 :=
      sublevelSet_X_add_one_pow h.endpointMultiplicity_pos
theorem normalized_sublevelVolume_eq_two_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    sublevelVolume h.normalizedPolynomial = ENNReal.ofReal 2 := by
  calc
    sublevelVolume h.normalizedPolynomial =
        sublevelVolume ((X + 1 : Polynomial ℝ) ^
          endpointMultiplicity h.normalizedPolynomial) :=
      congrArg sublevelVolume
        (h.normalizedPolynomial_eq_endpointPower_of_residual_eq_zero hres)
    _ = ENNReal.ofReal 2 :=
      sublevelVolume_X_add_one_pow h.endpointMultiplicity_pos
theorem sublevelVolume_eq_two_of_residual_eq_zero
    (hres : endpointResidualRoots h.normalizedPolynomial = 0) :
    sublevelVolume f = ENNReal.ofReal 2 := by
  calc
    sublevelVolume f = sublevelVolume h.normalizedPolynomial :=
      h.normalized_sublevelVolume.symm
    _ = ENNReal.ofReal 2 :=
      h.normalized_sublevelVolume_eq_two_of_residual_eq_zero hres
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open scoped ENNReal
open Polynomial
namespace Erdos1038
noncomputable section
theorem admissible_low_or_high_endpoint_split {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    ENNReal.ofReal 2 ≤ sublevelVolume f ∨
      ∃ g : Polynomial ℝ, ∃ h : EndpointNormalizationHypotheses g,
        sublevelVolume g ≤ sublevelVolume f ∧
          endpointResidualRoots h.normalizedPolynomial ≠ 0 ∧
          29 / 20 < normalizedEndpointResidualRatio h := by
  obtain ⟨g, ⟨h⟩, hvolume⟩ :=
    exists_endpointNormalization_le_of_admissible hf
  by_cases hreszero : endpointResidualRoots h.normalizedPolynomial = 0
  · left
    rw [← h.sublevelVolume_eq_two_of_residual_eq_zero hreszero]
    exact hvolume
  · rcases le_or_gt (normalizedEndpointResidualRatio h) (29 / 20) with
      hk | hk
    · left
      exact (h.ofReal_two_lt_sublevelVolume_of_lowK hreszero hk).le.trans
        hvolume
    · exact Or.inr ⟨g, h, hvolume, hreszero, hk⟩
theorem exists_high_endpointNormalization_of_sublevelVolume_lt_two
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hsmall : sublevelVolume f < ENNReal.ofReal 2) :
    ∃ g : Polynomial ℝ, ∃ h : EndpointNormalizationHypotheses g,
      sublevelVolume g ≤ sublevelVolume f ∧
        endpointResidualRoots h.normalizedPolynomial ≠ 0 ∧
        29 / 20 < normalizedEndpointResidualRatio h := by
  rcases admissible_low_or_high_endpoint_split hf with htwo | hhigh
  · exact False.elim (not_lt_of_ge htwo hsmall)
  · exact hhigh
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def extremalPolynomial (m : ℕ) : Polynomial ℝ := (X ^ 2 - 1) ^ m
theorem extremalBase_monic : (X ^ 2 - 1 : Polynomial ℝ).Monic := by
  simpa using!
    Polynomial.monic_X_pow_sub_C (1 : ℝ) (by norm_num : (2 : ℕ) ≠ 0)
theorem extremalBase_factor :
    (X ^ 2 - 1 : Polynomial ℝ) = (X - C (-1)) * (X - C 1) := by
  norm_num
  ring
theorem extremalBase_splits : (X ^ 2 - 1 : Polynomial ℝ).Splits := by
  rw [extremalBase_factor]
  exact (Polynomial.Splits.X_sub_C (-1)).mul
    (Polynomial.Splits.X_sub_C 1)
theorem extremalPolynomial_monic (m : ℕ) : (extremalPolynomial m).Monic :=
  extremalBase_monic.pow m
theorem extremalPolynomial_ne_one {m : ℕ} (hm : 0 < m) :
    extremalPolynomial m ≠ 1 := by
  intro heq
  have hbasedegree : (X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by
    simpa using!
      (Polynomial.natDegree_X_pow_sub_C (R := ℝ) (n := 2) (a := 1))
  have hdegree : (extremalPolynomial m).natDegree = m * 2 := by
    rw [extremalPolynomial, extremalBase_monic.natDegree_pow, hbasedegree]
  have hzero : (extremalPolynomial m).natDegree = 0 := by
    rw [heq]
    simp
  omega
theorem extremalPolynomial_splits (m : ℕ) :
    (extremalPolynomial m).Splits :=
  extremalBase_splits.pow m
theorem extremalPolynomial_root_mem {m : ℕ} {r : ℝ}
    (hr : r ∈ (extremalPolynomial m).roots) : r ∈ Set.Icc (-1 : ℝ) 1 := by
  have hprod :
      (X - C (-1) : Polynomial ℝ) * (X - C 1) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C (-1 : ℝ)).ne_zero
      (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  rw [extremalPolynomial, extremalBase_factor, Polynomial.roots_pow,
    Polynomial.roots_mul hprod, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C] at hr
  simp at hr
  rcases hr with ⟨_, hr | hr⟩ <;> simp [hr]
theorem extremalPolynomial_admissible {m : ℕ} (hm : 0 < m) :
    IsAdmissible (extremalPolynomial m) := by
  refine ⟨extremalPolynomial_monic m, extremalPolynomial_ne_one hm, ?_⟩
  have hfilter :
      (extremalPolynomial m).roots.filter
          (fun x => x ∈ Set.Icc (-1 : ℝ) 1) =
        (extremalPolynomial m).roots := by
    exact Multiset.filter_eq_self.mpr fun _ hr =>
      extremalPolynomial_root_mem hr
  rw [hfilter]
  exact (extremalPolynomial_splits m).natDegree_eq_card_roots.symm
theorem extremalPolynomial_eval (m : ℕ) (x : ℝ) :
    (extremalPolynomial m).eval x = (x ^ 2 - 1) ^ m := by
  simp [extremalPolynomial]
theorem mem_sublevel_extremal_iff {m : ℕ} (hm : 0 < m) (x : ℝ) :
    x ∈ sublevelSet (extremalPolynomial m) ↔ |x ^ 2 - 1| < 1 := by
  rw [sublevelSet, Set.mem_ofPred_eq, extremalPolynomial_eval, abs_pow]
  exact pow_lt_one_iff_of_nonneg (abs_nonneg _) (Nat.ne_of_gt hm)
theorem abs_sq_sub_one_lt_one_iff (x : ℝ) :
    |x ^ 2 - 1| < 1 ↔
      x ∈ Ioo (-Real.sqrt 2) 0 ∪ Ioo 0 (Real.sqrt 2) := by
  rw [abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hx2pos : 0 < x ^ 2 := by linarith
    have hxne : x ≠ 0 := by nlinarith
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have habs : |x| < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg x) (le_of_lt hsqrt)]
      rw [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    rw [abs_lt] at habs
    rcases lt_or_gt_of_ne hxne with hx | hx
    · exact Or.inl ⟨habs.1, hx⟩
    · exact Or.inr ⟨hx, habs.2⟩
  · rintro (hx | hx)
    · rcases hx with ⟨hxlo, hxhi⟩
      have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have habs : |x| < Real.sqrt 2 := (abs_lt).2 ⟨hxlo, by linarith⟩
      have hsq : x ^ 2 < (Real.sqrt 2) ^ 2 :=
        (sq_lt_sq).2 (by
          simpa [abs_of_nonneg (le_of_lt hsqrt)] using! habs)
      have hx2lt : x ^ 2 < 2 := by
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using! hsq
      constructor <;> nlinarith [sq_pos_of_neg hxhi]
    · rcases hx with ⟨hxlo, hxhi⟩
      have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have habs : |x| < Real.sqrt 2 := (abs_lt).2 ⟨by linarith, hxhi⟩
      have hsq : x ^ 2 < (Real.sqrt 2) ^ 2 :=
        (sq_lt_sq).2 (by
          simpa [abs_of_nonneg (le_of_lt hsqrt)] using! habs)
      have hx2lt : x ^ 2 < 2 := by
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using! hsq
      constructor <;> nlinarith [sq_pos_of_pos hxlo]
theorem sublevelSet_extremal {m : ℕ} (hm : 0 < m) :
    sublevelSet (extremalPolynomial m) =
      Ioo (-Real.sqrt 2) 0 ∪ Ioo 0 (Real.sqrt 2) := by
  ext x
  rw [mem_sublevel_extremal_iff hm, abs_sq_sub_one_lt_one_iff]
theorem sublevelVolume_extremal {m : ℕ} (hm : 0 < m) :
    sublevelVolume (extremalPolynomial m) =
      ENNReal.ofReal (2 * Real.sqrt 2) := by
  rw [sublevelVolume, sublevelSet_extremal hm]
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hd :
      Disjoint (Ioo (-Real.sqrt 2) 0) (Ioo 0 (Real.sqrt 2)) := by
    rw [Set.Ioo_disjoint_Ioo]
    simp [hsqrt]
  rw [MeasureTheory.measure_union hd measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo]
  rw [show (0 : ℝ) - -Real.sqrt 2 = Real.sqrt 2 by ring,
    show Real.sqrt 2 - 0 = Real.sqrt 2 by ring]
  rw [← ENNReal.ofReal_add hsqrt hsqrt]
  congr 1
  ring
theorem extremalPolynomial_attains (m : ℕ) (hm : 0 < m) :
    IsAdmissible ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) ∧
      sublevelVolume ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) =
        ENNReal.ofReal (2 * Real.sqrt 2) := by
  change IsAdmissible (extremalPolynomial m) ∧
    sublevelVolume (extremalPolynomial m) =
      ENNReal.ofReal (2 * Real.sqrt 2)
  exact ⟨extremalPolynomial_admissible hm, sublevelVolume_extremal hm⟩
theorem proposedSupremum_le_supremumLength :
    ENNReal.ofReal (2 * Real.sqrt 2) ≤ supremumLength := by
  let f : AdmissiblePolynomial :=
    ⟨extremalPolynomial 1, extremalPolynomial_admissible (by decide)⟩
  have hle : sublevelVolume f.1 ≤ supremumLength := by
    exact le_iSup (fun g : AdmissiblePolynomial => sublevelVolume g.1) f
  rw [show f.1 = extremalPolynomial 1 by rfl,
    sublevelVolume_extremal (by decide)] at hle
  exact hle
end
end Erdos1038
end
section
open scoped ENNReal
open Filter MeasureTheory Polynomial Topology
namespace Erdos1038
noncomputable section
theorem lowerBound_le_infimumLength {c : ℝ≥0∞}
    (h : ∀ f : Polynomial ℝ, IsAdmissible f → c ≤ sublevelVolume f) :
    c ≤ infimumLength := by
  rw [infimumLength]
  exact le_iInf fun f ↦ h f.1 f.2
theorem infimumLength_le_sublevelVolume {f : Polynomial ℝ}
    (hf : IsAdmissible f) : infimumLength ≤ sublevelVolume f := by
  let g : AdmissiblePolynomial := ⟨f, hf⟩
  exact iInf_le (fun p : AdmissiblePolynomial ↦ sublevelVolume p.1) g
theorem infimumLength_le_of_tendsto
    (f : ℕ → AdmissiblePolynomial) {c : ℝ≥0∞}
    (hlim : Tendsto (fun n ↦ sublevelVolume (f n).1) atTop (𝓝 c)) :
    infimumLength ≤ c := by
  exact ge_of_tendsto' hlim fun n ↦ infimumLength_le_sublevelVolume (f n).2
theorem infimumLength_eq_of_lower_and_tendsto
    (f : ℕ → AdmissiblePolynomial) {c : ℝ≥0∞}
    (hlower : ∀ g : Polynomial ℝ, IsAdmissible g → c ≤ sublevelVolume g)
    (hlim : Tendsto (fun n ↦ sublevelVolume (f n).1) atTop (𝓝 c)) :
    infimumLength = c := by
  exact le_antisymm (infimumLength_le_of_tendsto f hlim)
    (lowerBound_le_infimumLength hlower)
theorem supremumLength_le_upperBound {c : ℝ≥0∞}
    (h : ∀ f : Polynomial ℝ, IsAdmissible f → sublevelVolume f ≤ c) :
    supremumLength ≤ c := by
  rw [supremumLength]
  exact iSup_le fun f ↦ h f.1 f.2
theorem supremumLength_eq_proposed
    (hupper : ∀ f : Polynomial ℝ, IsAdmissible f →
      sublevelVolume f ≤ ENNReal.ofReal (2 * Real.sqrt 2)) :
    supremumLength = ENNReal.ofReal (2 * Real.sqrt 2) := by
  exact le_antisymm (supremumLength_le_upperBound hupper)
    proposedSupremum_le_supremumLength
end
end Erdos1038
end
section
open scoped ENNReal
open Filter Polynomial Topology
namespace Erdos1038
noncomputable section
def SharpLowerContent : Prop :=
  (∀ f : Polynomial ℝ, IsAdmissible f →
      ENNReal.ofReal L < sublevelVolume f) ∧
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop
        (𝓝 (ENNReal.ofReal L))
theorem mainTheorem_lower_clauses_of_sharpLowerContent
    (h : SharpLowerContent) :
    infimumLength = ENNReal.ofReal L ∧
      ∀ f : Polynomial ℝ, IsAdmissible f →
        ENNReal.ofReal L < sublevelVolume f := by
  obtain ⟨hstrict, f, hlim⟩ := h
  refine ⟨infimumLength_eq_of_lower_and_tendsto f ?_ hlim, hstrict⟩
  intro g hg
  exact (hstrict g hg).le
end
end Erdos1038
end
section
open scoped ENNReal
open Polynomial
namespace Erdos1038
noncomputable section
def HighKEndpointStrictLowerBound : Prop :=
  ∀ (g : Polynomial ℝ) (h : EndpointNormalizationHypotheses g),
    endpointResidualRoots h.normalizedPolynomial ≠ 0 →
      29 / 20 < normalizedEndpointResidualRatio h →
        ENNReal.ofReal L < sublevelVolume g
theorem strict_lower_of_highKEndpointStrictLowerBound
    (hLtwo : L < 2) (hhigh : HighKEndpointStrictLowerBound) :
    ∀ f : Polynomial ℝ, IsAdmissible f →
      ENNReal.ofReal L < sublevelVolume f := by
  intro f hf
  have hOfRealTwo : ENNReal.ofReal L < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2 hLtwo
  rcases admissible_low_or_high_endpoint_split hf with hlow | hhighCase
  · exact hOfRealTwo.trans_le hlow
  · rcases hhighCase with ⟨g, h, hvolume, hresidual, hratio⟩
    exact (hhigh g h hresidual hratio).trans_le hvolume
theorem sharpLowerContent_of_highKEndpointStrictLowerBound
    (hLtwo : L < 2) (hhigh : HighKEndpointStrictLowerBound)
    (hrecovery : ∃ f : ℕ → AdmissiblePolynomial,
      Filter.Tendsto (fun n ↦ sublevelVolume (f n).1) Filter.atTop
        (nhds (ENNReal.ofReal L))) :
    SharpLowerContent := by
  exact ⟨strict_lower_of_highKEndpointStrictLowerBound hLtwo hhigh,
    hrecovery⟩
theorem mainTheorem_lower_clauses_of_highKEndpointStrictLowerBound
    (hLtwo : L < 2) (hhigh : HighKEndpointStrictLowerBound)
    (hrecovery : ∃ f : ℕ → AdmissiblePolynomial,
      Filter.Tendsto (fun n ↦ sublevelVolume (f n).1) Filter.atTop
        (nhds (ENNReal.ofReal L))) :
    infimumLength = ENNReal.ofReal L ∧
      ∀ f : Polynomial ℝ, IsAdmissible f →
        ENNReal.ofReal L < sublevelVolume f := by
  apply mainTheorem_lower_clauses_of_sharpLowerContent
  exact sharpLowerContent_of_highKEndpointStrictLowerBound
    hLtwo hhigh hrecovery
end
end Erdos1038
end
section
open scoped ENNReal BigOperators
open Polynomial
namespace Erdos1038
noncomputable section
def HighKNormalizedFunctionalStrictLowerBound : Prop :=
  ∀ (g : Polynomial ℝ) (h : EndpointNormalizationHypotheses g),
    ∀ hres : endpointResidualRoots h.normalizedPolynomial ≠ 0,
      29 / 20 < normalizedEndpointResidualRatio h →
        L < normalizedMainComponentWidth h +
          2 * residualRadiusSum (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h)
theorem highKEndpointStrictLowerBound_of_normalizedFunctional
    (hfunctional : HighKNormalizedFunctionalStrictLowerBound) :
    HighKEndpointStrictLowerBound := by
  intro g h hres hk
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hstrict : L < normalizedMainComponentWidth h +
      2 * residualRadiusSum C k := by
    simpa only [C, k] using! hfunctional g h hres hk
  have hradiusSum : 0 ≤ residualRadiusSum C k := by
    exact Finset.sum_nonneg fun i _ ↦ (residualRadius_pos C k i).le
  have hfunctionalPos : 0 < normalizedMainComponentWidth h +
      2 * residualRadiusSum C k :=
    show _ from add_pos_of_pos_of_nonneg h.normalizedMainComponentWidth_pos
      (mul_nonneg (by norm_num) hradiusSum)
  have hofReal : ENNReal.ofReal L <
      ENNReal.ofReal (normalizedMainComponentWidth h +
        2 * residualRadiusSum C k) :=
    (ENNReal.ofReal_lt_ofReal_iff hfunctionalPos).2 hstrict
  exact hofReal.trans_le
    (h.ofReal_mainWidth_add_twice_radiusSum_le_sublevelVolume hres)
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def MainTheorem : Prop :=
  (∃! q : ℝ, IsSoftRoot q) ∧
  IsSoftRoot qSoft ∧
  (123630684649383 / 10 ^ 15 : ℝ) < qSoft ∧
  qSoft < (123630684649384 / 10 ^ 15 : ℝ) ∧
  (∀ q ∈ Set.Ioc 0 qSoft,
      (∃! u : ℝ, q⁻¹ < u ∧ exteriorEquation q u) ∧
      (q = qSoft → uPlus q = 1) ∧
      (q < qSoft →
        ∃! u : ℝ, 1 < u ∧ u < q⁻¹ ∧ exteriorEquation q u)) ∧
  (∃! q : ℝ, IsLambdaMinimizer q) ∧
  IsLambdaMinimizer qStar ∧
  (25715536866527 / 10 ^ 15 : ℝ) < qStar ∧
  qStar < (25715536866528 / 10 ^ 15 : ℝ) ∧
  (1834430475762661 / 10 ^ 15 : ℝ) < L ∧
  L < (1834430475762662 / 10 ^ 15 : ℝ) ∧
  infimumLength = ENNReal.ofReal L ∧
  supremumLength = ENNReal.ofReal (2 * Real.sqrt 2) ∧
  (∀ f : Polynomial ℝ, IsAdmissible f →
      ENNReal.ofReal L < sublevelVolume f) ∧
  (∀ m : ℕ, 0 < m →
      IsAdmissible ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) ∧
      sublevelVolume ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) =
        ENNReal.ofReal (2 * Real.sqrt 2)) ∧
  (∀ f : Polynomial ℝ, IsAdmissible f →
      (sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
        ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m))
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := by
  norm_num
theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]
theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]
theorem sqrt_two_lt_ten_sevenths : Real.sqrt 2 < 10 / 7 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]
theorem eleven_eighths_lt_sqrt_two : (11 / 8 : ℝ) < Real.sqrt 2 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]
theorem qCeiling_eq_sq : qCeiling = (Real.sqrt 2 - 1) ^ 2 := by
  rw [qCeiling]
  nlinarith [sqrt_two_sq]
theorem qCeiling_pos : 0 < qCeiling := by
  rw [qCeiling_eq_sq]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr one_lt_sqrt_two.ne')
theorem qCeiling_lt_one : qCeiling < 1 := by
  rw [qCeiling]
  nlinarith [one_lt_sqrt_two]
theorem qCeiling_lt_one_fourth : qCeiling < 1 / 4 := by
  rw [qCeiling]
  nlinarith [eleven_eighths_lt_sqrt_two]
theorem qCeiling_mem_Ioo : qCeiling ∈ Ioo (0 : ℝ) 1 :=
  ⟨qCeiling_pos, qCeiling_lt_one⟩
theorem one_seventh_lt_qCeiling : (1 / 7 : ℝ) < qCeiling := by
  rw [qCeiling]
  nlinarith [sqrt_two_lt_ten_sevenths]
theorem one_ninth_lt_qCeiling : (1 / 9 : ℝ) < qCeiling := by
  exact (by norm_num : (1 / 9 : ℝ) < 1 / 7) |>.trans one_seventh_lt_qCeiling
theorem mem_Ioo_zero_qCeiling_imp_lt_one {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : q < 1 :=
  hq.2.trans qCeiling_lt_one
theorem one_add_pos {q : ℝ} (hq : 0 < q) : 0 < 1 + q := by
  linarith
theorem H_eq_q_mul (q : ℝ) : H q = q * (2 / (1 + q) ^ 2) := by
  rw [H]
  ring
theorem one_sub_s (q : ℝ) (hq : q ≠ -1) : 1 - s q = 2 * q / (1 + q) := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  rw [s]
  field_simp [hden]
  ring
theorem one_add_s (q : ℝ) (hq : q ≠ -1) : 1 + s q = 2 / (1 + q) := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  rw [s]
  field_simp [hden]
  ring
theorem one_sub_s_sq (q : ℝ) (hq : q ≠ -1) : 1 - (s q) ^ 2 = 2 * H q := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  rw [s, H]
  field_simp [hden]
  ring
theorem H_eq_half_one_sub_s_sq (q : ℝ) (hq : q ≠ -1) :
    H q = (1 - (s q) ^ 2) / 2 := by
  nlinarith [one_sub_s_sq q hq]
theorem H_pos {q : ℝ} (hq : 0 < q) : 0 < H q := by
  rw [H]
  positivity
theorem H_lt_one {q : ℝ} (hq : 0 < q) : H q < 1 := by
  rw [H]
  have hden : 0 < (1 + q) ^ 2 := sq_pos_of_pos (one_add_pos hq)
  rw [div_lt_iff₀ hden]
  nlinarith [sq_nonneg (q - 1)]
theorem H_lt_one_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : H q < 1 :=
  H_lt_one hq.1
theorem H_mem_Ioo {q : ℝ} (hq : 0 < q) : H q ∈ Ioo (0 : ℝ) 1 :=
  ⟨H_pos hq, H_lt_one hq⟩
theorem H_mem_Ioo_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) :
    H q ∈ Ioo (0 : ℝ) 1 :=
  H_mem_Ioo hq.1
theorem H_lt_half {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : H q < 1 / 2 := by
  rw [H]
  have hden : 0 < (1 + q) ^ 2 := sq_pos_of_pos (one_add_pos hq)
  rw [div_lt_iff₀ hden]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.ne)]
theorem q_lt_H_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : q < H q := by
  rw [H]
  have hq_fourth : q < 1 / 4 := hq.2.trans qCeiling_lt_one_fourth
  have hden : 0 < (1 + q) ^ 2 := sq_pos_of_pos (one_add_pos hq.1)
  rw [lt_div_iff₀ hden]
  have hprod : 0 < q * (1 / 4 - q) := mul_pos hq.1 (sub_pos.mpr hq_fourth)
  have hsquare : (1 + q) ^ 2 < 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hsquare hq.1]
theorem s_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 0 < s q := by
  rw [s]
  exact div_pos (sub_pos.mpr hq1) (one_add_pos hq)
theorem s_lt_one {q : ℝ} (hq : 0 < q) : s q < 1 := by
  rw [s]
  have hden : 0 < 1 + q := one_add_pos hq
  rw [div_lt_iff₀ hden]
  linarith
theorem s_mem_Ioo {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : s q ∈ Ioo (0 : ℝ) 1 :=
  ⟨s_pos hq hq1, s_lt_one hq⟩
theorem s_mem_Ioo_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : s q ∈ Ioo (0 : ℝ) 1 :=
  s_mem_Ioo hq.1 (mem_Ioo_zero_qCeiling_imp_lt_one hq)
theorem log_q_neg {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : Real.log q < 0 :=
  Real.log_neg hq hq1
theorem log_q_neg_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : Real.log q < 0 :=
  log_q_neg hq.1 (mem_Ioo_zero_qCeiling_imp_lt_one hq)
theorem log_q_ne_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : Real.log q ≠ 0 :=
  (log_q_neg hq hq1).ne
theorem log_q_ne_zero_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) :
    Real.log q ≠ 0 :=
  (log_q_neg_of_mem_Ioo hq).ne
theorem log_H_neg {q : ℝ} (hq : 0 < q) : Real.log (H q) < 0 :=
  Real.log_neg (H_pos hq) (H_lt_one hq)
theorem log_H_neg_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) :
    Real.log (H q) < 0 :=
  log_H_neg hq.1
theorem log_q_lt_log_H_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) :
    Real.log q < Real.log (H q) :=
  Real.log_lt_log hq.1 (q_lt_H_of_mem_Ioo hq)
theorem A_pos_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : 0 < A q := by
  rw [A]
  exact div_pos_of_neg_of_neg (log_H_neg_of_mem_Ioo hq) (log_q_neg_of_mem_Ioo hq)
theorem A_lt_one_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) : A q < 1 := by
  rw [A, div_lt_one_of_neg (log_q_neg_of_mem_Ioo hq)]
  exact log_q_lt_log_H_of_mem_Ioo hq
theorem A_mem_Ioo_of_mem_Ioo {q : ℝ} (hq : q ∈ Ioo 0 qCeiling) :
    A q ∈ Ioo (0 : ℝ) 1 :=
  ⟨A_pos_of_mem_Ioo hq, A_lt_one_of_mem_Ioo hq⟩
theorem log_H_decomposition {q : ℝ} (hq : 0 < q) :
    Real.log (H q) = Real.log q + Real.log (2 / (1 + q) ^ 2) := by
  rw [H_eq_q_mul, Real.log_mul hq.ne']
  have hden : 0 < (1 + q) ^ 2 := sq_pos_of_pos (one_add_pos hq)
  exact (div_pos (by norm_num) hden).ne'
def softFunction (q : ℝ) : ℝ :=
  (1 + q) * Real.log (2 / (1 + q) ^ 2) + 2 * q * Real.log q
theorem hasDerivAt_log_two_div_one_add_sq {q : ℝ} (hq : q ≠ -1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (2 / (1 + x) ^ 2)) (-2 / (1 + q)) q := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 q := by
    convert! (hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q) using 1
    all_goals simp
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + q)) q := by
    convert! hadd.pow 2 using 1
    all_goals ring
  have hquot :
      HasDerivAt (fun x : ℝ ↦ 2 / (1 + x) ^ 2)
        (-4 * (1 + q) / ((1 + q) ^ 2) ^ 2) q := by
    convert! (hasDerivAt_const q (2 : ℝ)).div hpow (pow_ne_zero 2 hden) using 1
    all_goals ring
  have harg : 2 / (1 + q) ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hden)
  convert! hquot.log harg using 1
  field_simp [hden]
  ring
theorem softFunction_hasDerivAt {q : ℝ} (hq : 0 < q) :
    HasDerivAt softFunction
      (Real.log (2 / (1 + q) ^ 2) + 2 * Real.log q) q := by
  have hq_neg_one : q ≠ -1 := by linarith
  have hden : 1 + q ≠ 0 := by linarith
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 q := by
    convert! (hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q) using 1
    all_goals simp
  have hfirst := hadd.mul (hasDerivAt_log_two_div_one_add_sq hq_neg_one)
  have hsecond := (Real.hasDerivAt_mul_log hq.ne').const_mul 2
  convert! hfirst.add hsecond using 1
  · funext x
    rw [softFunction]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · field_simp [hden]
    ring
theorem softFunction_deriv {q : ℝ} (hq : 0 < q) :
    deriv softFunction q = Real.log (2 / (1 + q) ^ 2) + 2 * Real.log q :=
  (softFunction_hasDerivAt hq).deriv
theorem softFunction_deriv_eq_log {q : ℝ} (hq : 0 < q) :
    deriv softFunction q = Real.log (2 * q ^ 2 / (1 + q) ^ 2) := by
  rw [softFunction_deriv hq]
  have hden : (1 + q) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hq_sq : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne'
  calc
    Real.log (2 / (1 + q) ^ 2) + 2 * Real.log q =
        (Real.log 2 - Real.log ((1 + q) ^ 2)) + 2 * Real.log q := by
          rw [Real.log_div (by norm_num) hden]
    _ = (Real.log 2 + Real.log (q ^ 2)) - Real.log ((1 + q) ^ 2) := by
          rw [Real.log_pow]
          norm_num
          ring
    _ = Real.log (2 * q ^ 2) - Real.log ((1 + q) ^ 2) := by
          rw [Real.log_mul (by norm_num) hq_sq]
    _ = Real.log (2 * q ^ 2 / (1 + q) ^ 2) := by
          rw [Real.log_div (mul_ne_zero (by norm_num) hq_sq) hden]
theorem softFunction_deriv_neg {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    deriv softFunction q < 0 := by
  rw [softFunction_deriv_eq_log hq]
  have hden : 0 < (1 + q) ^ 2 := sq_pos_of_pos (one_add_pos hq)
  have hprod : 0 < q * (1 - q) := mul_pos hq (sub_pos.mpr hq1)
  have hratio_lt : 2 * q ^ 2 / (1 + q) ^ 2 < 1 := by
    rw [div_lt_one hden]
    nlinarith
  exact Real.log_neg (by positivity) hratio_lt
theorem softFunction_continuousOn_Ioo_zero_one :
    ContinuousOn softFunction (Ioo (0 : ℝ) 1) := by
  intro q hq
  exact (softFunction_hasDerivAt hq.1).continuousAt.continuousWithinAt
theorem softFunction_strictAntiOn_Ioo_zero_one :
    StrictAntiOn softFunction (Ioo (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1) softFunction_continuousOn_Ioo_zero_one
  rw [interior_Ioo]
  intro q hq
  exact softFunction_deriv_neg hq.1 hq.2
theorem softFunction_continuousOn_Ioo_zero_qCeiling :
    ContinuousOn softFunction (Ioo (0 : ℝ) qCeiling) :=
  softFunction_continuousOn_Ioo_zero_one.mono fun _ hq ↦
    ⟨hq.1, mem_Ioo_zero_qCeiling_imp_lt_one hq⟩
theorem softFunction_strictAntiOn_Ioo_zero_qCeiling :
    StrictAntiOn softFunction (Ioo (0 : ℝ) qCeiling) :=
  softFunction_strictAntiOn_Ioo_zero_one.mono fun _ hq ↦
    ⟨hq.1, mem_Ioo_zero_qCeiling_imp_lt_one hq⟩
theorem softFunction_one_ninth_pos : 0 < softFunction (1 / 9) := by
  have harg : (1 : ℝ) < (81 / 50 : ℝ) ^ 5 / 9 := by norm_num
  have hlog : 0 < Real.log ((81 / 50 : ℝ) ^ 5 / 9) := Real.log_pos harg
  have hid :
      Real.log ((81 / 50 : ℝ) ^ 5 / 9) =
        5 * Real.log (81 / 50) + Real.log (1 / 9) := by
    rw [Real.log_div (x := (81 / 50 : ℝ) ^ 5) (y := 9)
      (pow_ne_zero 5 (by norm_num)) (by norm_num), Real.log_pow,
      Real.log_div (x := (81 : ℝ)) (y := 50) (by norm_num) (by norm_num),
      Real.log_div (x := (1 : ℝ)) (y := 9) (by norm_num) (by norm_num), Real.log_one]
    norm_num
    ring
  rw [hid] at hlog
  norm_num [softFunction]
  nlinarith
theorem softFunction_one_seventh_neg : softFunction (1 / 7) < 0 := by
  have harg_pos : 0 < (49 / 32 : ℝ) ^ 4 / 7 := by positivity
  have harg_lt : (49 / 32 : ℝ) ^ 4 / 7 < 1 := by norm_num
  have hlog : Real.log ((49 / 32 : ℝ) ^ 4 / 7) < 0 :=
    Real.log_neg harg_pos harg_lt
  have hid :
      Real.log ((49 / 32 : ℝ) ^ 4 / 7) =
        4 * Real.log (49 / 32) + Real.log (1 / 7) := by
    rw [Real.log_div (x := (49 / 32 : ℝ) ^ 4) (y := 7)
      (pow_ne_zero 4 (by norm_num)) (by norm_num), Real.log_pow,
      Real.log_div (x := (49 : ℝ)) (y := 32) (by norm_num) (by norm_num),
      Real.log_div (x := (1 : ℝ)) (y := 7) (by norm_num) (by norm_num), Real.log_one]
    norm_num
    ring
  rw [hid] at hlog
  norm_num [softFunction]
  nlinarith
theorem softFunction_eq_mul_A_sub_s {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    softFunction q = (1 + q) * Real.log q * (A q - s q) := by
  have hlog : Real.log q ≠ 0 := log_q_ne_zero hq hq1
  have hden : 1 + q ≠ 0 := by linarith
  rw [softFunction, A, s, log_H_decomposition hq]
  field_simp [hlog, hden]
  ring
theorem A_eq_s_iff_softFunction_eq_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    A q = s q ↔ softFunction q = 0 := by
  rw [softFunction_eq_mul_A_sub_s hq hq1]
  have hcoeff : (1 + q) * Real.log q ≠ 0 :=
    mul_ne_zero (by linarith) (log_q_ne_zero hq hq1)
  constructor
  · intro h
    rw [h, sub_self, mul_zero]
  · intro h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hcoeff)
theorem A_le_s_iff_softFunction_nonneg {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    A q ≤ s q ↔ 0 ≤ softFunction q := by
  rw [softFunction_eq_mul_A_sub_s hq hq1]
  have hcoeff : (1 + q) * Real.log q < 0 :=
    mul_neg_of_pos_of_neg (one_add_pos hq) (log_q_neg hq hq1)
  constructor
  · intro h
    exact mul_nonneg_of_nonpos_of_nonpos hcoeff.le (sub_nonpos.mpr h)
  · intro h
    by_contra hle
    have hsub : 0 < A q - s q := sub_pos.mpr (lt_of_not_ge hle)
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hcoeff hsub)
theorem A_lt_s_iff_softFunction_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    A q < s q ↔ 0 < softFunction q := by
  rw [softFunction_eq_mul_A_sub_s hq hq1]
  have hcoeff : (1 + q) * Real.log q < 0 :=
    mul_neg_of_pos_of_neg (one_add_pos hq) (log_q_neg hq hq1)
  constructor
  · intro h
    exact mul_pos_of_neg_of_neg hcoeff (sub_neg.mpr h)
  · intro h
    by_contra hlt
    have hsub : 0 ≤ A q - s q := sub_nonneg.mpr (not_lt.mp hlt)
    exact (not_le_of_gt h) (mul_nonpos_of_nonpos_of_nonneg hcoeff.le hsub)
theorem exists_softFunction_root_in_one_ninth_one_seventh :
    ∃ q ∈ Ioo (1 / 9 : ℝ) (1 / 7), softFunction q = 0 := by
  have hab : (1 / 9 : ℝ) ≤ 1 / 7 := by norm_num
  have hcont : ContinuousOn softFunction (Icc (1 / 9 : ℝ) (1 / 7)) :=
    softFunction_continuousOn_Ioo_zero_one.mono fun x hx ↦ by
      constructor <;> norm_num at hx ⊢ <;> linarith
  have hzero :
      (0 : ℝ) ∈ Icc (softFunction (1 / 7)) (softFunction (1 / 9)) :=
    ⟨softFunction_one_seventh_neg.le, softFunction_one_ninth_pos.le⟩
  obtain ⟨q, hq, hqzero⟩ := intermediate_value_Icc' hab hcont hzero
  have hq_ne_left : q ≠ (1 / 9 : ℝ) := by
    intro h
    subst q
    linarith [softFunction_one_ninth_pos]
  have hq_ne_right : q ≠ (1 / 7 : ℝ) := by
    intro h
    subst q
    linarith [softFunction_one_seventh_neg]
  exact ⟨q, ⟨lt_of_le_of_ne hq.1 hq_ne_left.symm, lt_of_le_of_ne hq.2 hq_ne_right⟩,
    hqzero⟩
theorem exists_softFunction_root :
    ∃ q ∈ Ioo (0 : ℝ) qCeiling, softFunction q = 0 := by
  obtain ⟨q, hq, hzero⟩ := exists_softFunction_root_in_one_ninth_one_seventh
  exact ⟨q, ⟨(by exact (by norm_num : (0 : ℝ) < 1 / 9) |>.trans hq.1),
    hq.2.trans one_seventh_lt_qCeiling⟩, hzero⟩
theorem existsUnique_softFunction_root :
    ∃! q : ℝ, q ∈ Ioo 0 qCeiling ∧ softFunction q = 0 := by
  obtain ⟨q, hq, hzero⟩ := exists_softFunction_root
  refine ⟨q, ⟨hq, hzero⟩, ?_⟩
  intro r hr
  exact (softFunction_strictAntiOn_Ioo_zero_qCeiling.injOn hq hr.1
    (hzero.trans hr.2.symm)).symm
theorem isSoftRoot_iff_softFunction_root {q : ℝ} :
    IsSoftRoot q ↔ q ∈ Ioo 0 qCeiling ∧ softFunction q = 0 := by
  constructor
  · intro h
    exact ⟨h.1,
      (A_eq_s_iff_softFunction_eq_zero h.1.1
        (mem_Ioo_zero_qCeiling_imp_lt_one h.1)).mp h.2⟩
  · intro h
    exact ⟨h.1,
      (A_eq_s_iff_softFunction_eq_zero h.1.1
        (mem_Ioo_zero_qCeiling_imp_lt_one h.1)).mpr h.2⟩
theorem existsUnique_isSoftRoot : ∃! q : ℝ, IsSoftRoot q := by
  obtain ⟨q, hq, huniq⟩ := existsUnique_softFunction_root
  refine ⟨q, isSoftRoot_iff_softFunction_root.mpr hq, ?_⟩
  intro r hr
  exact huniq r (isSoftRoot_iff_softFunction_root.mp hr)
theorem isSoftRoot_qSoft : IsSoftRoot qSoft := by
  obtain ⟨q, hq, huniq⟩ := existsUnique_isSoftRoot
  have hset : {r : ℝ | IsSoftRoot r} = {q} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · exact huniq r
    · rintro rfl
      exact hq
  have hqSoft : qSoft = q := by
    rw [qSoft, hset]
    exact csInf_singleton q
  rwa [hqSoft]
theorem qSoft_mem_Ioo : qSoft ∈ Ioo (0 : ℝ) qCeiling :=
  isSoftRoot_qSoft.1
theorem A_qSoft_eq_s_qSoft : A qSoft = s qSoft :=
  isSoftRoot_qSoft.2
theorem softFunction_qSoft_eq_zero : softFunction qSoft = 0 :=
  (isSoftRoot_iff_softFunction_root.mp isSoftRoot_qSoft).2
theorem isSoftRoot_eq_qSoft {q : ℝ} (hq : IsSoftRoot q) : q = qSoft := by
  have hq' := isSoftRoot_iff_softFunction_root.mp hq
  exact softFunction_strictAntiOn_Ioo_zero_qCeiling.injOn hq'.1 qSoft_mem_Ioo
    (hq'.2.trans softFunction_qSoft_eq_zero.symm)
theorem qSoft_mem_Ioo_one_ninth_one_seventh :
    qSoft ∈ Ioo (1 / 9 : ℝ) (1 / 7) := by
  obtain ⟨q, hq, hzero⟩ := exists_softFunction_root_in_one_ninth_one_seventh
  have hq_domain : q ∈ Ioo (0 : ℝ) qCeiling :=
    ⟨(by exact (by norm_num : (0 : ℝ) < 1 / 9) |>.trans hq.1),
      hq.2.trans one_seventh_lt_qCeiling⟩
  have heq : q = qSoft :=
    softFunction_strictAntiOn_Ioo_zero_qCeiling.injOn hq_domain qSoft_mem_Ioo
      (hzero.trans softFunction_qSoft_eq_zero.symm)
  rwa [← heq]
theorem A_qSoft_mem_Ioo : A qSoft ∈ Ioo (0 : ℝ) 1 :=
  A_mem_Ioo_of_mem_Ioo qSoft_mem_Ioo
theorem s_qSoft_mem_Ioo : s qSoft ∈ Ioo (0 : ℝ) 1 :=
  s_mem_Ioo_of_mem_Ioo qSoft_mem_Ioo
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
set_option maxRecDepth 100000 in
def qSoftLowerRat : Rat := 123630684649383 / 1000000000000000
set_option maxRecDepth 100000 in
def qSoftUpperRat : Rat := 123630684649384 / 1000000000000000
set_option maxRecDepth 100000 in
def softDRat (q : Rat) : Rat := 2 / (1 + q) ^ 2
set_option maxRecDepth 100000 in
def atanhParameterRat (r : Rat) : Rat := (r - 1) / (r + 1)
set_option maxRecDepth 100000 in
theorem qSoftLower_rat_certificate :
    (0 : Rat) <
      (1 + qSoftLowerRat) *
          atanhLowerRat 100
            (atanhParameterRat (softDRat qSoftLowerRat)) -
        2 * qSoftLowerRat *
          atanhUpperRat 100
            (atanhParameterRat (1 / qSoftLowerRat)) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem qSoftUpper_rat_certificate :
    (1 + qSoftUpperRat) *
          atanhUpperRat 100
            (atanhParameterRat (softDRat qSoftUpperRat)) -
        2 * qSoftUpperRat *
          atanhLowerRat 100
            (atanhParameterRat (1 / qSoftUpperRat)) <
      (0 : Rat) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem softFunction_qSoftLower_pos :
    0 < softFunction (qSoftLowerRat : ℝ) := by
  let q : Rat := qSoftLowerRat
  let d : Rat := softDRat q
  let rd : Rat := atanhParameterRat d
  let iq : Rat := 1 / q
  let rq : Rat := atanhParameterRat iq
  have hdlo :
      ((atanhLowerRat 100 rd : Rat) : ℝ) ≤ Real.log (d : ℝ) := by
    apply log_lower_bound_of_rat d rd 100
    · norm_num [rd, atanhParameterRat, d, softDRat, q, qSoftLowerRat]
    · norm_num [rd, atanhParameterRat, d, softDRat, q, qSoftLowerRat]
    · norm_num [rd, atanhParameterRat, d, softDRat, q, qSoftLowerRat]
  have hqhi :
      Real.log (iq : ℝ) ≤ ((atanhUpperRat 100 rq : Rat) : ℝ) := by
    apply log_upper_bound_of_rat iq rq 100
    · norm_num [rq, atanhParameterRat, iq, q, qSoftLowerRat]
    · norm_num [rq, atanhParameterRat, iq, q, qSoftLowerRat]
    · norm_num [rq, atanhParameterRat, iq, q, qSoftLowerRat]
  have hratReal :
      (0 : ℝ) <
        (1 + (q : ℝ)) * ((atanhLowerRat 100 rd : Rat) : ℝ) -
          2 * (q : ℝ) * ((atanhUpperRat 100 rq : Rat) : ℝ) := by
    exact_mod_cast qSoftLower_rat_certificate
  have hcomb :
      0 < (1 + (q : ℝ)) * Real.log (d : ℝ) -
        2 * (q : ℝ) * Real.log (iq : ℝ) := by
    nlinarith [show (0 : ℝ) < (q : ℝ) by
      norm_num [q, qSoftLowerRat]]
  have hrewrite :
      softFunction (q : ℝ) =
        (1 + (q : ℝ)) * Real.log (d : ℝ) -
          2 * (q : ℝ) * Real.log (iq : ℝ) := by
    rw [softFunction]
    have hd : (d : ℝ) = 2 / (1 + (q : ℝ)) ^ 2 := by
      norm_num [d, softDRat]
    rw [hd]
    have hiq : (iq : ℝ) = (q : ℝ)⁻¹ := by
      norm_num [iq]
    rw [hiq, Real.log_inv]
    ring
  change 0 < softFunction (q : ℝ)
  rwa [hrewrite]
set_option maxRecDepth 100000 in
theorem softFunction_qSoftUpper_neg :
    softFunction (qSoftUpperRat : ℝ) < 0 := by
  let q : Rat := qSoftUpperRat
  let d : Rat := softDRat q
  let rd : Rat := atanhParameterRat d
  let iq : Rat := 1 / q
  let rq : Rat := atanhParameterRat iq
  have hdhi :
      Real.log (d : ℝ) ≤ ((atanhUpperRat 100 rd : Rat) : ℝ) := by
    apply log_upper_bound_of_rat d rd 100
    · norm_num [rd, atanhParameterRat, d, softDRat, q, qSoftUpperRat]
    · norm_num [rd, atanhParameterRat, d, softDRat, q, qSoftUpperRat]
    · norm_num [rd, atanhParameterRat, d, softDRat, q, qSoftUpperRat]
  have hqlo :
      ((atanhLowerRat 100 rq : Rat) : ℝ) ≤ Real.log (iq : ℝ) := by
    apply log_lower_bound_of_rat iq rq 100
    · norm_num [rq, atanhParameterRat, iq, q, qSoftUpperRat]
    · norm_num [rq, atanhParameterRat, iq, q, qSoftUpperRat]
    · norm_num [rq, atanhParameterRat, iq, q, qSoftUpperRat]
  have hratReal :
      (1 + (q : ℝ)) * ((atanhUpperRat 100 rd : Rat) : ℝ) -
          2 * (q : ℝ) * ((atanhLowerRat 100 rq : Rat) : ℝ) <
        (0 : ℝ) := by
    exact_mod_cast qSoftUpper_rat_certificate
  have hcomb :
      (1 + (q : ℝ)) * Real.log (d : ℝ) -
          2 * (q : ℝ) * Real.log (iq : ℝ) <
        0 := by
    nlinarith [show (0 : ℝ) < (q : ℝ) by
      norm_num [q, qSoftUpperRat]]
  have hrewrite :
      softFunction (q : ℝ) =
        (1 + (q : ℝ)) * Real.log (d : ℝ) -
          2 * (q : ℝ) * Real.log (iq : ℝ) := by
    rw [softFunction]
    have hd : (d : ℝ) = 2 / (1 + (q : ℝ)) ^ 2 := by
      norm_num [d, softDRat]
    rw [hd]
    have hiq : (iq : ℝ) = (q : ℝ)⁻¹ := by
      norm_num [iq]
    rw [hiq, Real.log_inv]
    ring
  change softFunction (q : ℝ) < 0
  rwa [hrewrite]
set_option maxRecDepth 100000 in
theorem qSoftLower_mem_domain :
    (qSoftLowerRat : ℝ) ∈ Set.Ioo 0 qCeiling := by
  constructor
  · norm_num [qSoftLowerRat]
  · exact (by norm_num [qSoftLowerRat] :
      (qSoftLowerRat : ℝ) < 1 / 7).trans one_seventh_lt_qCeiling
set_option maxRecDepth 100000 in
theorem qSoftUpper_mem_domain :
    (qSoftUpperRat : ℝ) ∈ Set.Ioo 0 qCeiling := by
  constructor
  · norm_num [qSoftUpperRat]
  · exact (by norm_num [qSoftUpperRat] :
      (qSoftUpperRat : ℝ) < 1 / 7).trans one_seventh_lt_qCeiling
set_option maxRecDepth 100000 in
theorem qSoftLower_lt_qSoft : (qSoftLowerRat : ℝ) < qSoft := by
  by_contra h
  have hle : qSoft ≤ (qSoftLowerRat : ℝ) := le_of_not_gt h
  rcases hle.eq_or_lt with heq | hlt
  · have hpos := softFunction_qSoftLower_pos
    rw [← heq] at hpos
    linarith [softFunction_qSoft_eq_zero]
  · have hanti := softFunction_strictAntiOn_Ioo_zero_qCeiling
      qSoft_mem_Ioo qSoftLower_mem_domain hlt
    linarith [softFunction_qSoft_eq_zero, softFunction_qSoftLower_pos]
set_option maxRecDepth 100000 in
theorem qSoft_lt_qSoftUpper : qSoft < (qSoftUpperRat : ℝ) := by
  by_contra h
  have hle : (qSoftUpperRat : ℝ) ≤ qSoft := le_of_not_gt h
  rcases hle.eq_or_lt with heq | hlt
  · have hneg := softFunction_qSoftUpper_neg
    rw [heq] at hneg
    linarith [softFunction_qSoft_eq_zero]
  · have hanti := softFunction_strictAntiOn_Ioo_zero_qCeiling
      qSoftUpper_mem_domain qSoft_mem_Ioo hlt
    linarith [softFunction_qSoft_eq_zero, softFunction_qSoftUpper_neg]
set_option maxRecDepth 100000 in
theorem qSoft_decimal_enclosure :
    (123630684649383 / 10 ^ 15 : ℝ) < qSoft ∧
      qSoft < (123630684649384 / 10 ^ 15 : ℝ) := by
  constructor
  · convert! qSoftLower_lt_qSoft using 1
    norm_num [qSoftLowerRat]
  · convert! qSoft_lt_qSoftUpper using 1
    norm_num [qSoftUpperRat]
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
theorem mainTheorem_softEdge_clause :
    (∃! q : ℝ, IsSoftRoot q) ∧
      IsSoftRoot qSoft ∧
      (123630684649383 / 10 ^ 15 : ℝ) < qSoft ∧
      qSoft < (123630684649384 / 10 ^ 15 : ℝ) := by
  exact ⟨existsUnique_isSoftRoot, isSoftRoot_qSoft,
    qSoft_decimal_enclosure.1, qSoft_decimal_enclosure.2⟩
end
end Erdos1038
end
