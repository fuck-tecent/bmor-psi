import Conjectures.Tfc.Tf086SmoothTests.LogWeight
import Conjectures.Tfc.Tf086SmoothTests.Transport
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open MeasureTheory Filter Set Real
open Tf086LocalProof TF082 TF086compact
open TF086transfer (Espace)
open DotSpherical (mellinConst)

namespace Tf086Main
noncomputable section

def charge (A τ v : ℝ) := A - (2/3)*(Real.log v+1) +
  (τ/2)*((Real.log v)^2 + 3*Real.log v+1)

theorem potential (A τ : ℝ) (f h : X → ℝ) (fr hr : ℝ → ℝ) (hh : Espace h)
    (hf : ∀ᵐ x, f x = fr ‖x‖) (hg : AntitoneOn fr (Set.Ici 0))
    (hrep : ∀ᵐ x, h x = hr ‖x‖) (_hm : Measurable hr)
    (hq : Integrable (fun x => |charge A τ (f x)| * (h x)^2) volume) :
    Measurable (pot mellinConst A τ (logs fr)) ∧
    Integrable (fun t => |pot mellinConst A τ (logs fr) t| * ampl hr t ^ 2) volume ∧
    (∫ t, pot mellinConst A τ (logs fr) t * ampl hr t ^ 2) =
      mellinConst * (∫ x, h x ^ 2) - 2 * (∫ x, Real.log ‖x‖ * h x ^ 2) +
        2 * (∫ x, charge A τ (f x) * h x ^ 2) := by
  have hfr : Antitone (fun r => fr (max r 0)) := fun _ _ hle =>
    hg (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max_right _ hle)
  have hfexp : Measurable (fun t => fr (Real.exp t)) := by
    simpa only [Function.comp_def,max_eq_left (Real.exp_pos _).le] using
      hfr.measurable.comp Real.measurable_exp
  have hchar : Measurable (charge A τ) := by unfold charge; fun_prop
  have hp : Measurable (pot mellinConst A τ (logs fr)) :=
    (measurable_const.sub (measurable_const.mul measurable_id)).add
      (measurable_const.mul (hchar.comp hfexp))
  have hfm : AEStronglyMeasurable f volume := by
    refine (hfr.measurable.comp (measurable_norm : Measurable (fun x : X => ‖x‖))).aestronglyMeasurable.congr ?_
    filter_upwards [hf] with x hx
    simp only [Function.comp_def,max_eq_left (norm_nonneg x),hx]
  have hi := hh.1.integrable_sq
  have hqi : Integrable (fun x => charge A τ (f x) * h x ^ 2) volume := by
    refine hq.mono' ((hchar.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    exact .of_forall fun x => by
      simp only [norm_mul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h x)),le_refl]
  have hlog : Integrable (fun x => Real.log ‖x‖ * h x ^ 2) volume := by
    have hl : Measurable (fun x : X => Real.log ‖x‖) := by fun_prop
    refine (logWeight hh).mono' (hl.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    exact .of_forall fun x => by
      simp only [norm_mul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h x)),le_refl]
  let q : ℝ → ℝ := fun r => mellinConst - 2*Real.log r + 2*charge A τ (fr r)
  have ht (t : ℝ) : q (Real.exp t) = pot mellinConst A τ (logs fr) t := by
    simp only [q, Real.log_exp,pot,logs,charge]
  have he : (fun x : X => q ‖x‖ * h x ^ 2) =ᵐ[volume] (fun x =>
      mellinConst * h x ^ 2 - 2 * (Real.log ‖x‖ * h x ^ 2) +
        2 * (charge A τ (f x) * h x ^ 2)) := by
    filter_upwards [hf] with x hx
    unfold q
    rw [hx]
    ring
  have ha : Integrable (fun x => mellinConst * h x ^ 2 - 2 * (Real.log ‖x‖ * h x ^ 2)) volume :=
    (hi.const_mul mellinConst).sub (hlog.const_mul 2)
  have hb := hqi.const_mul 2
  obtain ⟨heq,hint⟩ := weighted h hr q hrep
  simp_rw [ht] at heq hint
  refine ⟨hp,?_,?_⟩
  · have hnorm := (hint ((ha.add hb).congr he.symm)).norm
    simpa only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (ampl hr _))] using hnorm
  · rw [heq,integral_congr_ae he,integral_add ha hb,
      integral_sub (hi.const_mul mellinConst) (hlog.const_mul 2),
      integral_const_mul,integral_const_mul,integral_const_mul]

end
end Tf086Main
