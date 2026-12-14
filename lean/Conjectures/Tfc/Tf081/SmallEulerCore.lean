import Conjectures.Tfc.Tf086SmoothTests.Upstream.Energy

/- SPDX-License-Identifier: Apache-2.0
Adapted from TF082.compact_derivative and TF082.stationary_formula by kamyururi
and mili-ux in Conjectures.Tfc.Tf086SmoothTests.Upstream.Energy.
The test need not be smooth or compactly supported. -/
namespace TF085
open Tf086LocalProof TF082 MeasureTheory Filter Set Topology
open TF086transfer (step)

lemma right_sign {F : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt F a 0)
    (hm : ∀ᶠ r in 𝓝[>] (0:ℝ), F r ≤ F 0) : a ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [hm,self_mem_nhdsWithin] with r hr hr'
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (le_of_lt hr')

lemma unrestricted {f g : X → ℝ} (hf : valid f) (hg : valid g)
    {W G : ℝ → ℝ} (hw : Measurable W) (hm : Measurable G)
    (hd : ∀ y, HasDerivAt W (G y) y)
    (hi : Integrable (fun x => W (f x)) volume)
    {B : X → ℝ} (hB : Integrable B volume)
    (hb : ∀ᵐ x ∂volume, ∀ r : ℝ, |r| < 1 → |G (f x + r*g x)*g x| ≤ B x) :
    Integrable (fun x => G (f x)*g x) volume ∧
    HasDerivAt (fun r => ∫ x, W (f x + r * g x)) (∫ x, G (f x)*g x) 0 := by
  let F := fun (r : ℝ) (x : X) => W (f x + r * g x)
  let D := fun (r : ℝ) (x : X) => G (f x + r * g x) * g x
  have hfg (r : ℝ) : AEMeasurable (fun x => f x + r*g x) volume :=
    hf.1.add (aemeasurable_const.mul hg.1)
  have hfm (r : ℝ) : AEStronglyMeasurable (F r) volume :=
    (hw.comp_aemeasurable (hfg r)).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (D 0) volume :=
    ((hm.comp_aemeasurable (hfg 0)).mul hg.1).aestronglyMeasurable
  have hfi : Integrable (F 0) volume := by simpa only [F, zero_mul, add_zero] using hi
  have bound : ∀ᵐ x ∂volume, ∀ r ∈ Ioo (-1:ℝ) 1, ‖D r x‖ ≤ B x := by
    filter_upwards [hb] with x hx
    intro r hr
    rw [Real.norm_eq_abs]
    exact hx r (abs_lt.mpr hr)
  have diff : ∀ᵐ x ∂volume, ∀ r ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun q => F q x) (D r x) r := by
    filter_upwards with x
    intro r _
    have h1 : HasDerivAt (fun q : ℝ => f x + q * g x) (g x) r := by
      simpa using ((hasDerivAt_id' r).mul_const (g x)).const_add (f x)
    exact (hd _).comp r h1
  have out := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (.of_forall hfm) hfi hdm bound hB diff
  simpa only [F,D,zero_mul,add_zero] using out

lemma unscaled {κ t : ℝ} {f g : X → ℝ} (hf : valid f) (hg : valid g)
    (hm : ∀ h, valid h → J κ h - t*M h/2 ≤ J κ f - t*M f/2)
    (hE : HasDerivAt (fun r => Ent (step f g r))
      (2*(∫ x, f x*g x*Real.log (f x)) + ∫ x, f x*g x) 0)
    (hM : HasDerivAt (fun r => M (step f g r))
      (2 * ∫ x, f x*g x*((Real.log (f x))^2+Real.log (f x))) 0)
    (hv : ∀ r : ℝ, 0 < r → r < 1 → Integrable (fun x => mom (step f g r x)) volume) :
    (J κ (fun x => f x+g x)-J κ (fun x => f x-g x))/4 ≤
    (J κ f-t*M f/2)*(∫ x, f x*g x) - (2/3)*(∫ x, f x*g x*Real.log (f x)) +
      t/2*(∫ x, f x*g x*(Real.log (f x)^2 + Real.log (f x))) := by
  have ef := ((TF086transfer.adm_iff f).mpr hf).1
  have eg := ((TF086transfer.adm_iff g).mpr hg).1
  obtain ⟨hb,hj⟩ := TF086transfer.step_derivs ef eg κ
  have hz : step f g 0 = f := by ext; simp [step]
  have hA : A (step f g 0) = 1 := by rw [hz]; exact hf.2.2.2.2.1
  have hE0 : Ent (step f g 0) = 0 := by rw [hz]; exact hf.2.2.2.2.2.1
  have hd := TF082ScalarEuler.normalized_deriv (t:=t) (B := fun r => A (step f g r))
    (E := fun r => Ent (step f g r)) (J := fun r => J κ (step f g r))
    (M := fun r => M (step f g r)) hA hE0 hb hE hj hM
  have hmax := right_sign hd
  have hu : (2*((J κ (fun x => f x+g x)-J κ (fun x => f x-g x))/4)) -
      (J κ (step f g 0)-t*M (step f g 0)/2+1/3)*(2*∫ x, f x*g x) +
      (2/3)*(2*(∫ x, f x*g x*Real.log (f x)) + ∫ x, f x*g x) -
      t*(2 * ∫ x, f x*g x*((Real.log (f x))^2+Real.log (f x)))/2 ≤ 0 := by
    apply hmax
    have hp := hb.continuousAt.eventually (lt_mem_nhds (show 0 < A (step f g 0) by rw [hA]; norm_num))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with r hr hpr hr1
    have hpos : 0 < r := hr
    have hn : ∀ᵐ x ∂volume, 0 ≤ step f g r x := by
      filter_upwards [hf.2.1,hg.2.1] with x hx hy
      exact add_nonneg hx (mul_nonneg hpos.le hy)
    obtain ⟨h,hh,heq⟩ := normalize_value κ t (TF086transfer.step_space ef eg r)
      hn (hv r hpos hr1) hpr
    unfold TF082ScalarEuler.normalized
    rw [← heq]
    simp only [hA,hE0,Real.log_one,div_one,mul_zero,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [hz]
    linarith only [hm h hh]
  rw [hz] at hu
  linarith only [hu]

end TF085
