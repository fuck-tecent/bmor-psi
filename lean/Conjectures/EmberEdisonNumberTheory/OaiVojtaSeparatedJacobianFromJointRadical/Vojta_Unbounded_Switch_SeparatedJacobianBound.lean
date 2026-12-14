import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFiniteSupport.Unbounded_LinearForms_JointRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeneratedJacobianTransport.Unbounded_Switch_AsymptoticBounds
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Unbounded_Transfer_JacobianInequalities
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_PlaceSums
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_LocalSteps
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_SeparatedChart
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_AsymptoticJointRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaSeparatedJacobianFromJointRadical.Vojta_Unbounded_Switch_RadicalOutsideAdmissiblePlaces

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Separated Stage OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
open Real (log)

private lemma collect {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    {S : Finset (Place K)} {C : Error} {z : ι → K} {e : K} {a : Place K → K}
    (hC : 0 ≤ C) (hz : Gauge.Light (LinearForms.jointRad z))
    (ha : ∀ v : Place K, log (v.abv (a v)) + log (v.abv e) ≤
      C v.base + ∑ i, log (max (v.abv (z i)) 1))
    (ho : ∀ v ∉ S, log (v.abv e) + LinearForms.jointRad z v ≤ 0) :
    (∑ v ∈ S, v.weight * (log (v.abv (a v)) - ArithmeticJacobian.step v)) +
      Gauge.mean (LinearForms.jointRad z) ≤
      (∑ᶠ b, C b) + ∑ i, height (z i) := by
  classical
  let f (v : Place K) := if v ∈ S then log (v.abv (a v)) - ArithmeticJacobian.step v else 0
  have hf : Gauge.HasMean f (∑ v ∈ S, v.weight * (log (v.abv (a v)) - ArithmeticJacobian.step v)) := by
    have h (v) (hv : v ∉ S) : f v = 0 := ite_eq_right hv
    convert hasMean_of_support h using 1
    exact Finset.sum_congr rfl (fun v hv => by rw [show f v = _ from ite_eq_left hv])
  have he : Gauge.HasMean (fun v : Place K => log (v.abv e)) 0 :=
    Gauge.hasMean_log e
  have hl := (hf.add he).add hz.hasMean
  rw [add_zero] at hl
  refine hl.le ((hasMean_base K C).add
    (Gauge.hasMean_sum (fun i _ => hasMean_log_one (z i)))) (fun v => ?_)
  dsimp only [f]
  split_ifs with hv
  · linarith only [ha v, rad_le z v]
  · rw [zero_add]
    exact (ho v hv).trans (add_nonneg (hC _)
      (Finset.sum_nonneg fun i _ => Real.log_nonneg (le_max_right _ _)))

 
theorem separatedJacobianBound (hj : LinearForms.JointRadicalBound) (s : Stage)
    (hc : NegligibleFieldCost s.u s.H s.F) : s.SeparatedJacobianBound := by
  intro ι _ _ x hx J hsep S hS ε hε
  obtain ⟨z, e, h⟩ := exists_linkage hx hsep
  obtain ⟨C, hC, ha⟩ := chart_bound h
  filter_upwards [
    ha, outside_bound h hS, eventually_light h.independent,
    joint_bound hj hc h.independent (half_pos hε),
    s.tends.eventually (eventually_ge_atTop ((∑ᶠ b, C b) / (ε / 2)))]
    with t ha' ho hz ht he j hj'
  have hcollect := collect (a := fun v => s.ev (j v) t) hC hz (fun v => ha' v _ (hj' v)) ho
  rw [div_le_iff₀' (half_pos hε)] at he
  linarith only [hcollect, ht, he]

end OAI.NumberTheory.Vojta.Unbounded.Switch
