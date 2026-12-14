import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open MeasureTheory Filter Set Metric
open Tf086LocalProof.TF086compact
open Tf086LocalProof.TF086transfer (X Espace)
noncomputable section
namespace Tf086Main

theorem weighted (h : X → ℝ) (hr q : ℝ → ℝ) (hrep : ∀ᵐ x, h x = hr ‖x‖) :
    (∫ t, q (Real.exp t) * ampl hr t ^ 2) = (∫ x : X, q ‖x‖ * h x ^ 2) ∧
    (Integrable (fun x : X => q ‖x‖ * h x ^ 2) volume →
      Integrable (fun t => q (Real.exp t) * ampl hr t ^ 2) volume) := by
  let u := fun r : ℝ => q r * hr r ^ 2
  have he : (fun x : X => q ‖x‖ * h x ^ 2) =ᵐ[volume] (fun x => u ‖x‖) := by
    filter_upwards [hrep] with x hx
    simp only [hx, u]
  have ht : (fun t => q (Real.exp t) * ampl hr t ^ 2) =
      (fun t => (4 * Real.pi) * Real.exp t ^ 3 * u (Real.exp t)) := by
    funext t
    rw [ampl_sq]
    unfold u
    ring
  obtain ⟨h1,h2⟩ := polar3 u
  constructor
  · rw [ht, integral_congr_ae he]
    exact h1.symm
  · rw [ht, integrable_congr he]
    exact h2

theorem radial_pair (h : X → ℝ) (hr fr W : ℝ → ℝ)
    (hrep : ∀ᵐ x, h x = hr ‖x‖) :
    (∫ t, ampl fr t * W (Real.exp t) * ampl hr t) =
    ∫ x : X, fr ‖x‖ * W ‖x‖ * h x := by
  let u := fun r => fr r * W r * hr r
  have he : (fun x : X => fr ‖x‖ * W ‖x‖ * h x) =ᵐ[volume] (fun x => u ‖x‖) := by
    filter_upwards [hrep] with x hx
    simp only [hx,u]
  rw [integral_congr_ae he, (polar3 u).1]
  apply integral_congr_ae
  filter_upwards with t
  have hf : (Real.sqrt (4*Real.pi) * Real.exp (3/2*t))^2 =
      4 * Real.pi * Real.exp t ^ 3 := by
    simpa only [ampl, mul_one, one_pow] using ampl_sq (fun _ => 1) t
  rw [← hf]
  unfold ampl u
  ring

theorem transport (h : X → ℝ) (hr fr : ℝ → ℝ) (hh : Espace h)
    (hrm : Measurable hr) (hrep : ∀ᵐ x, h x = hr ‖x‖) :
    MemLp (ampl hr) 2 volume ∧
    ((ampl hr =ᵐ[volume] fun _ => 0) → h =ᵐ[volume] fun _ => 0) ∧
    (∫ t, ampl fr t * ampl hr t) = (∫ x : X, fr ‖x‖ * h x) ∧
    (∫ t, ampl fr t * (2 * logs fr t + 1) * ampl hr t) =
      (∫ x : X, fr ‖x‖ * (2 * Real.log (fr ‖x‖) + 1) * h x) := by
  obtain ⟨he,hi⟩ := weighted h hr (fun _ => 1) hrep
  simp only [one_mul] at he hi
  have hm : Measurable (ampl hr) := by unfold ampl; fun_prop
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hi hh.1.integrable_sq),
    ?_, ?_, radial_pair h hr fr (fun r => 2 * Real.log (fr r) + 1) hrep⟩
  · intro hz
    have hzero : (∫ x, h x ^ 2) = 0 := by
      rw [← he]
      calc
        _ = ∫ _ : ℝ, (0:ℝ) := by
          apply integral_congr_ae
          filter_upwards [hz] with t ht
          simp [ht]
        _ = 0 := by simp
    have heq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (h x))
      hh.1.integrable_sq).mp hzero
    filter_upwards [heq] with x hx
    exact sq_eq_zero_iff.mp hx
  · simpa only [mul_one] using radial_pair h hr fr (fun _ => 1) hrep

end Tf086Main
