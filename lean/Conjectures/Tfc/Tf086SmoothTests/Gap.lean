import Conjectures.Tfc.Tf086SmoothTests.Upstream.Newton
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

/-
SPDX-License-Identifier: Apache-2.0
Based on the Newton argument of KamyuRuri in Tf086Part03SmoothTests.lean.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
License: https://www.apache.org/licenses/LICENSE-2.0
Modified by mili-ux. We take an absolute-value Borel version after dilation
and transfer the two integrals directly in the proof of the exclusion.
-/

open MeasureTheory Filter
open Tf086LocalProof Tf086LocalProof.DotSpherical Tf086LocalProof.TF082
noncomputable section
namespace Tf086Main

theorem no_counter :
    ∃ b : ℝ, 0 < b ∧ ∀ τ : ℝ, 0 < τ → τ < b → ¬ physicalCounter τ := by
  apply no_small_counter_of_gap
  intro f R hf hR
  let d := ScoutNewtonPure.dilation R f
  have hd : MemLp d 2 volume := ScoutNewtonPure.dilation_mem hR hf.mem
  let j := fun x => |hd.aemeasurable.mk d x|
  have hj : Measurable j := hd.aemeasurable.measurable_mk.abs
  have hrep : d =ᵐ[volume] j := by
    filter_upwards [hd.aemeasurable.ae_eq_mk, ScoutNewtonPure.dilation_nonneg hR hf.2.1]
      with x hx hx0
    exact (abs_of_nonneg (show 0 ≤ d x from hx0)).symm.trans (congrArg abs hx)
  have hj2 : (∫ x, j x ^ 2) = 1 := by
    calc
      _ = ∫ x, d x ^ 2 := integral_congr_ae (hrep.symm.mono fun x hx => congrArg (· ^ 2) hx)
      _ = 1 := (ScoutNewtonPure.dilation_norm_sq hR f).trans hf.2.2.2.2.1
  have hbd := (newton_unit_gap_measurable (hd.ae_eq hrep) hj (fun _ => abs_nonneg _) hj2).2
  have hu : (∫ x, (d x - unitBubble x)^2) = ∫ x, (j x - unitBubble x)^2 := by
    apply integral_congr_ae
    filter_upwards [hrep] with x hx using congrArg (fun v => (v - unitBubble x)^2) hx
  have hv :
      (∫ z : X × X, ScoutNewtonPure.T z.1 z.2 * d z.1 * d z.2 ∂((volume : Measure X).prod volume)) =
      (∫ z : X × X, ScoutNewtonPure.T z.1 z.2 * j z.1 * j z.2 ∂((volume : Measure X).prod volume)) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrep,
      Measure.quasiMeasurePreserving_snd.ae hrep] with z ha hb
    rw [ha, hb]
  rw [← hv, ← hu] at hbd
  rw [ScoutNewtonPure.trace_scale hR]
  exact le_sub_comm.mp hbd

end Tf086Main
