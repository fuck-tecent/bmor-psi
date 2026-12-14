import Conjectures.Tfc.Tf086SmoothTests.Change
import Conjectures.Tfc.Tf086SmoothTests.Angular
import Conjectures.Tfc.Tf086SmoothTests.Split
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Set Filter Topology Real Metric
open Tf086LocalProof TF086compact
noncomputable section
namespace Tf086Main

def radial (r : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  (4*Real.pi) * (Real.exp u)^3 * shell r (Real.exp u) * F (Real.exp u)

theorem shell_change (x : X3) (hx : x ≠ 0) (F : ℝ → ℝ)
    (hm : Measurable F) (hp : ∀ s, 0 < s → 0 ≤ F s)
    (hi : Integrable (fun y : X3 => F ‖y‖ / ‖x-y‖^3) volume) :
    Integrable (radial ‖x‖ F) volume ∧
      (∫ y : X3, F ‖y‖ / ‖x-y‖^3) = ∫ u, radial ‖x‖ F u := by
  obtain ⟨e,he,hcoord⟩ := split x
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let g := fun (u s : ℝ) => F s / Real.sqrt (sqd r s u)^3
  have hgm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g sqd
    fun_prop
  have hgp : ∀ u s, 0 < s → 0 ≤ g u s := by
    intro u s hs
    exact div_nonneg (hp s hs) (by positivity)
  have hcomp : (fun z => F ‖e z‖ / ‖x-e z‖^3) = planeFn g := by
    funext z
    rw [(hcoord z.1 z.2).1, (hcoord z.1 z.2).2]
    rfl
  have hplane : Integrable (planeFn g) (volume.prod volume) := by
    rw [← hcomp]
    exact he.integrable_comp_of_integrable hi
  obtain ⟨hout,hout'⟩ := stripChange g hgm hgp hplane
  let A := fun s : ℝ => 2*s^2 * shell r s * F s
  have hA : (fun s => ∫ u, outer g (u,s)) =ᵐ[volume] (Ioi 0).indicator A := by
    filter_upwards [volume.ae_ne r] with s hs
    change (∫ u, outer g (u,s)) = _
    by_cases hsp : 0 < s
    · rw [indicator_of_mem (mem_Ioi.mpr hsp)]
      have hh : (fun u => outer g (u,s)) = (Ioo (-s) s).indicator
          (fun u => (s * F s) * (1 / Real.sqrt (sqd r s u)^3)) := by
        funext u
        simp only [outer,indicator,mem_Ioo,g,abs_lt]
        split_ifs <;> ring
      rw [hh, integral_indicator measurableSet_Ioo, integral_const_mul, angular r s hr hsp (Ne.symm hs)]
      unfold A
      ring
    · rw [indicator_of_notMem (show s ∉ Ioi 0 from hsp)]
      have hh : (fun u => outer g (u,s)) = fun _ => 0 := by
        funext u
        exact ite_eq_right (not_lt.mpr (le_trans (not_lt.mp hsp) (abs_nonneg u)))
      rw [hh,integral_zero]
  have hAi : IntegrableOn A (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp (hout.integral_prod_right.congr hA)
  have hfin : radial r F = fun u => 2*Real.pi * (Real.exp u • A (Real.exp u)) := by
    funext u
    simp only [radial,A,smul_eq_mul]
    ring
  change Integrable (radial r F) volume ∧ _ = ∫ u, radial r F u
  rw [hfin]
  refine ⟨((integrable_comp_exp A).mpr hAi).const_mul _, ?_⟩
  rw [← he.integral_comp' (fun y : X3 => F ‖y‖ / ‖x-y‖^3), hcomp,Measure.volume_eq_prod,hout',
    integral_prod_symm _ hout, integral_congr_ae hA, integral_indicator measurableSet_Ioi,
    integral_const_mul, integral_comp_exp]
end Tf086Main

