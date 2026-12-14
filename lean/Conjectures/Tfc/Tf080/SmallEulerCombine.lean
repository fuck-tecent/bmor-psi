import Conjectures.Tfc.Tf080.SmallEulerCore
import Conjectures.Tfc.Tf080.SmallSecantBase

/- SPDX-License-Identifier: Apache-2.0
The moment pairing follows TF082.euler_moment in
Conjectures.Tfc.Tf086SmoothTests.Upstream.Energy by kamyururi and mili-ux. -/
namespace TF085
open Tf086LocalProof TF082 MeasureTheory Filter Set Topology
open TF086transfer (step)

lemma pair_eval {f g : X → ℝ} (a t : ℝ)
    (hi : Integrable (fun x => f x*g x) volume)
    (hl : Integrable (fun x => f x*g x*Real.log (f x)) volume)
    (hq : Integrable (fun x => f x*g x*Real.log (f x)^2) volume) :
    Integrable (fun x => Φ a t (f x)*g x) volume ∧
    a*(∫ x, f x*g x) - (2/3)*(∫ x, f x*g x*Real.log (f x)) +
      t/2*(∫ x, f x*g x*(Real.log (f x)^2 + Real.log (f x))) =
      ∫ x, Φ a t (f x)*g x := by
  refine ⟨?_,(euler_moment f g a t hi hl hq).trans ?_⟩
  · apply (((hi.const_mul a).sub (hl.const_mul (2/3))).add ((hq.add hl).const_mul (t/2))).congr
    filter_upwards with x
    simp only [Φ,Pi.add_apply,Pi.sub_apply]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    unfold Φ
    ring

lemma diagonal {κ t a : ℝ} {f : X → ℝ} (hf : valid f) (ha : a=J κ f-t*M f/2) :
    Integrable (fun x => Φ a t (f x)*f x) volume ∧ (∫ x, Φ a t (f x)*f x) = J κ f := by
  have hi : Integrable (fun x => (f x)^2) volume :=
    (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mp hf.mem
  have hl : Integrable (fun x => (f x)^2*Real.log (f x)) volume := by
    simpa [ent] using (ent_integral hf zero_lt_one).1
  have hq : Integrable (fun x => (f x*Real.log (f x))^2) volume := hf.2.2.2.2.2.2
  have hh := ((hi.const_mul a).sub (hl.const_mul (2/3))).add ((hq.add hl).const_mul (t/2))
  have heq : (fun x => Φ a t (f x)*f x) = (fun x => a*(f x)^2-(2/3)*((f x)^2*Real.log (f x))+
      t/2*((f x*Real.log (f x))^2 + (f x)^2*Real.log (f x))) := by
    funext x; unfold Φ; ring
  rw [heq]
  refine ⟨hh,?_⟩
  have hq' : Integrable (fun x => (f x*Real.log (f x))^2 + (f x)^2*Real.log (f x)) volume :=
    hq.add hl
  have hsub : Integrable (fun x => a*(f x)^2-(2/3)*((f x)^2*Real.log (f x))) volume :=
    (hi.const_mul a).sub (hl.const_mul (2/3))
  rw [integral_add hsub (hq'.const_mul (t/2)),
    integral_sub (hi.const_mul a) (hl.const_mul (2/3)),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add hq hl]
  change a*A f-(2/3)*Ent f + t/2*(M f + Ent f) = J κ f
  rw [hf.2.2.2.2.1,hf.2.2.2.2.2.1,ha]
  ring

lemma combine {κ t a : ℝ} {f g : X → ℝ} (hf : valid f) (hg : valid g)
    (ha : a=J κ f-t*M f/2) (hb : a=J κ g-t*M g/2)
    (hfg : Integrable (fun x => Φ a t (f x)*g x) volume ∧
      (J κ (fun x => f x+g x)-J κ (fun x => f x-g x))/4 ≤ ∫ x, Φ a t (f x)*g x)
    (hgf : Integrable (fun x => Φ a t (g x)*f x) volume ∧
      (J κ (fun x => g x+f x)-J κ (fun x => g x-f x))/4 ≤ ∫ x, Φ a t (g x)*f x) :
    Integrable (fun x => sec a t (f x) (g x)*(f x-g x)^2) volume ∧
    (∫ x, sec a t (f x) (g x)*(f x-g x)^2) ≤ J κ (fun x => f x - g x) := by
  obtain ⟨hff,eff⟩ := diagonal hf ha
  obtain ⟨hgg,egg⟩ := diagonal hg hb
  have eq : (fun x => sec a t (f x) (g x)*(f x-g x)^2) =
      (fun x => (Φ a t (f x)*f x+Φ a t (g x)*g x)-(Φ a t (f x)*g x+Φ a t (g x)*f x)) := by
    funext x
    rw [sq,←mul_assoc,sec_mul]
    ring
  rw [eq]
  have hi : Integrable (fun x => Φ a t (f x)*f x+Φ a t (g x)*g x) volume := hff.add hgg
  have hj : Integrable (fun x => Φ a t (f x)*g x+Φ a t (g x)*f x) volume := hfg.1.add hgf.1
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_add hff hgg,integral_add hfg.1 hgf.1,eff,egg]
  have par (u v : X → ℝ) (hu : valid u) (hv : valid v) :
      J κ (fun x => u x+v x)+J κ (fun x => u x-v x) = 2*(J κ u+J κ v) := by
    obtain ⟨j,h⟩ := TF086transfer.variation_J ((TF086transfer.adm_iff u).mpr hu).1
      ((TF086transfer.adm_iff v).mpr hv).1 κ
    rw [show (fun x => u x+v x)=step u v 1 by ext; simp [step],
      show (fun x => u x-v x)=step u v (-1) by ext; simp [step,sub_eq_add_neg],
      h,h]
    ring
  have hp := par g f hg hf
  have hc := hgf.2
  rw [show (fun x => g x+f x)=(fun x => f x+g x) by ext; exact add_comm _ _] at hp hc
  linarith only [par f g hf hg,hp,hc,hfg.2]

end TF085
