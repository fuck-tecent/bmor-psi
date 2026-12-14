import Conjectures.Tfc.Tf081.SmallEulerCombine
import Conjectures.Tfc.Tf081.SmallLogBound

/- SPDX-License-Identifier: Apache-2.0
The entropy and moment variations adapt TF082.moment_variations by kamyururi
and mili-ux in Conjectures.Tfc.Tf086SmoothTests.Upstream.Energy.
Here the comparison directions are the maximizers themselves. -/
namespace TF085
open Tf086LocalProof TF082 MeasureTheory Filter Set Topology
open TF086transfer (step)

private lemma log_dom {u v y : ℝ} (hu : 0≤u) (hv : 0≤v) (hy : |y| ≤ u+v) :
    let B := 200 * (u^2 + v^2 + (u*Real.log u)^2 + (v*Real.log v)^2)
    |y*(2*Real.log y+1)*v| ≤ B ∧ |2*y*((Real.log y)^2+Real.log y)*v| ≤ B ∧
    |mom y| ≤ B := by
  intro B
  have h := TF85.logBound hu hv hy
  have h' := TF85.logBound hv hu (hy.trans_eq (add_comm _ _))
  unfold B
  refine ⟨?_,?_,?_⟩
  · rw [show y*(2*Real.log y+1)*v=2*(y*v*Real.log y)+y*v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h,abs_nonneg (y*v),abs_nonneg (y*v*(Real.log y)^2)]
  · rw [show 2*y*((Real.log y)^2+Real.log y)*v=2*(y*v*(Real.log y)^2+y*v*Real.log y) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h,abs_nonneg (y*v),abs_add_le (y*v*(Real.log y)^2) (y*v*Real.log y)]
  · have h₀ : |mom y| ≤ |y*u*(Real.log y)^2| + |y*v*(Real.log y)^2| := by
      rw [mom,mul_pow,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg (sq_nonneg (Real.log y)),
        abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (sq_nonneg (Real.log y)),←add_mul,←mul_add]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [←sq,sq_abs] using mul_le_mul_of_nonneg_left hy (abs_nonneg y)
    linarith only [h,h',h₀,abs_nonneg (y*u),abs_nonneg (y*u*Real.log y),
      abs_nonneg (y*v),abs_nonneg (y*v*Real.log y)]

set_option maxHeartbeats 1200000 in
lemma cross_max {κ t a : ℝ} {f g : X → ℝ} (hf : valid f) (hg : valid g)
    (hm : ∀ h, valid h → J κ h - t*M h/2 ≤ J κ f - t*M f/2)
    (ha : a=J κ f-t*M f/2) :
    Integrable (fun x => Φ a t (f x)*g x) volume ∧
    (J κ (fun x => f x+g x)-J κ (fun x => f x-g x))/4 ≤ ∫ x, Φ a t (f x)*g x := by
  let B (x : X) := 200 * (f x^2+g x^2+mom (f x)+mom (g x))
  have hfi := (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mp hf.mem
  have hgi := (memLp_two_iff_integrable_sq hg.1.aestronglyMeasurable).mp hg.mem
  have hB : Integrable B volume :=
    (((hfi.add hgi).add hf.2.2.2.2.2.2).add hg.2.2.2.2.2.2).const_mul _
  have dom : ∀ᵐ x ∂volume, ∀ r : ℝ, |r| < 1 →
      let y := f x+r*g x
      |y*(2*Real.log y+1)*g x| ≤ B x ∧ |2*y*((Real.log y)^2+Real.log y)*g x| ≤ B x ∧
      |mom y| ≤ B x := by
    filter_upwards [hf.2.1,hg.2.1] with x hx hy
    intro r hr
    apply log_dom hx hy
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hx,abs_mul,abs_of_nonneg hy]
    exact add_le_add_right (mul_le_of_le_one_left hy hr.le) _
  have he : Integrable (fun x => ent (f x)) volume := by
    simpa using (ent_integral hf zero_lt_one).1
  obtain ⟨_,he'⟩ := unrestricted hf hg (W:=ent) (by unfold ent; fun_prop)
    (G:=fun y => y*(2*Real.log y+1)) (by fun_prop) TF85.dEnt he hB
    (dom.mono fun _ h r hr => (h r hr).1)
  obtain ⟨hmi,hm'⟩ := unrestricted hf hg (W:=mom) (by unfold mom; fun_prop)
    (G:=fun y => 2*y*((Real.log y)^2+Real.log y)) (by fun_prop) TF85.dMom hf.2.2.2.2.2.2 hB
    (dom.mono fun _ h r hr => (h r hr).2.1)
  have hfg : Integrable (fun x => f x*g x) volume := hf.mem.integrable_mul hg.mem
  have hfl : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  have hl : Integrable (fun x => f x*g x*Real.log (f x)) volume :=
    (hfl.integrable_mul hg.mem).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hq : Integrable (fun x => f x*g x*Real.log (f x)^2) volume :=
    ((hmi.const_mul (1/2)).sub hl).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  obtain ⟨hi,eq⟩ := pair_eval a t hfg hl hq
  refine ⟨hi,?_⟩
  rw [←eq,ha]
  apply unscaled hf hg hm
  · rw [←integral_const_mul,←integral_add (hl.const_mul 2) hfg]
    convert he' using 1
    · rfl
    · apply integral_congr_ae
      filter_upwards with x
      ring
  · rw [←integral_const_mul]
    convert hm' using 1
    · rfl
    · apply integral_congr_ae
      filter_upwards with x
      ring
  · intro r hr hr1
    have hfg' : AEMeasurable (step f g r) volume := hf.1.add (aemeasurable_const.mul hg.1)
    refine hB.mono' ((show Measurable mom by unfold mom; fun_prop).comp_aemeasurable hfg').aestronglyMeasurable ?_
    filter_upwards [dom] with x hx
    rw [Real.norm_eq_abs]
    exact (hx r (by rwa [abs_of_pos hr])).2.2

theorem euler_diff {κ t A₀ : ℝ} {f g : X → ℝ} (hf : valid f) (hg : valid g)
    (hmf : ∀ h, valid h → J κ h - t*M h/2 ≤ J κ f - t*M f/2)
    (hmg : ∀ h, valid h → J κ h - t*M h/2 ≤ J κ g - t*M g/2)
    (hA : A₀ = J κ f - t*M f/2) :
    Integrable (fun x => sec A₀ t (f x) (g x)*(f x-g x)^2) volume ∧
    (∫ x, sec A₀ t (f x) (g x)*(f x-g x)^2) ≤ J κ (fun x => f x - g x) := by
  have hB := hA.trans (le_antisymm (hmg f hf) (hmf g hg))
  exact combine hf hg hA hB (cross_max hf hg hmf hA) (cross_max hg hf hmg hB)

end TF085
