import Conjectures.Tfc.Tf081.MellinAngular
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
open Tf086Main
namespace TF081
-- Adapted from Tf086Main.shell_change to a signed weight and arbitrary exponent.

def shellM (α r : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  2*Real.pi * (Real.exp u)^2 * F (Real.exp u) *
    ((|r-Real.exp u|^(α-1) - (r+Real.exp u)^(α-1))/(r*(1-α)))

theorem shell80 {α : ℝ} (ha : α < 1) (x : X3) (hx : x ≠ 0) (F : ℝ → ℝ)
    (hm : Measurable F)
    (hi : Integrable (fun y : X3 => F ‖y‖ * ‖x-y‖^(α-3)) volume) :
    Integrable (shellM α ‖x‖ F) volume ∧
      (∫ y : X3, F ‖y‖ * ‖x-y‖^(α-3)) = ∫ u, shellM α ‖x‖ F u := by
  obtain ⟨e,he,hcoord⟩ := split x
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let g := fun (u s : ℝ) => F s * Real.sqrt (sqd r s u)^(α-3)
  have hgm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g sqd
    fun_prop
  have hcomp : (fun z => F ‖e z‖ * ‖x-e z‖^(α-3)) = planeFn g := by
    funext z
    rw [(hcoord z.1 z.2).1, (hcoord z.1 z.2).2]
    rfl
  have hplane : Integrable (planeFn g) (volume.prod volume) := by
    rw [← hcomp]
    exact he.integrable_comp_of_integrable hi
  obtain ⟨hout,hout'⟩ := signedStrip g hgm hplane
  let A := fun s : ℝ => s * F s * ((|r-s|^(α-1) - (r+s)^(α-1))/(r*(1-α)))
  have hA : (fun s => ∫ u, outer g (u,s)) =ᵐ[volume] (Ioi 0).indicator A := by
    filter_upwards [volume.ae_ne r] with s hs
    by_cases hsp : 0 < s
    · rw [indicator_of_mem (mem_Ioi.mpr hsp)]
      have hh : (fun u => outer g (u,s)) = (Ioo (-s) s).indicator
          (fun u => (s * F s) * (Real.sqrt (sqd r s u)^(α-3))) := by
        funext u
        simp only [outer,indicator,mem_Ioo,g,abs_lt]
        split_ifs <;> ring
      rw [hh, integral_indicator measurableSet_Ioo, integral_const_mul, angular80 ha r s hr hsp (Ne.symm hs)]
    · rw [indicator_of_notMem (show s ∉ Ioi 0 from hsp)]
      have hh : (fun u => outer g (u,s)) = fun _ => 0 := by
        funext u
        exact ite_eq_right (not_lt.mpr (le_trans (not_lt.mp hsp) (abs_nonneg u)))
      rw [hh,integral_zero]
  have hAi : IntegrableOn A (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp (hout.integral_prod_right.congr hA)
  have hfin : shellM α r F = fun u => 2*Real.pi * (Real.exp u • A (Real.exp u)) := by
    funext u
    simp only [shellM,A,smul_eq_mul]
    ring
  change Integrable (shellM α r F) volume ∧ _ = ∫ u, shellM α r F u
  rw [hfin]
  refine ⟨((integrable_comp_exp A).mpr hAi).const_mul _, ?_⟩
  rw [← he.integral_comp' (fun y : X3 => F ‖y‖ * ‖x-y‖^(α-3)), hcomp,Measure.volume_eq_prod,hout',
    integral_prod_symm _ hout, integral_congr_ae hA, integral_indicator measurableSet_Ioi,
    integral_const_mul, integral_comp_exp]
end TF081


open Tf086LocalProof TF086compact
namespace TF081
theorem rows80 {α : ℝ} (ha : α < 1) (F : ℝ → ℝ → ℝ)
    (hm : ∀ r, Measurable (F r))
    (hi : Integrable (fun z : X3 × X3 => F ‖z.1‖ ‖z.2‖ * ‖z.1-z.2‖^(α-3)) (volume.prod volume))
    (W : ℝ × ℝ → ℝ)
    (hw : ∀ t u, t ≠ u → W (t,u) = 4*Real.pi * Real.exp t ^ 3 * shellM α (Real.exp t) (F (Real.exp t)) u) :
    (∀ᵐ t : ℝ, Integrable (fun u => W (t,u)) volume) ∧
    Integrable (fun t => ∫ u, W (t,u)) volume ∧
    (∫ z : X3 × X3, F ‖z.1‖ ‖z.2‖ * ‖z.1-z.2‖^(α-3) ∂volume.prod volume) =
      ∫ t, ∫ u, W (t,u) := by
  let j := fun r => shellM α r (F r)
  let J := fun r => ∫ u, j r u
  have hchange : ∀ᵐ x : X3, Integrable (j ‖x‖) volume ∧
      (∫ y : X3, F ‖x‖ ‖y‖ * ‖x-y‖^(α-3)) = J ‖x‖ := by
    filter_upwards [hi.prod_right_ae,volume.ae_ne (0:X3)] with x hx hn
    exact shell80 ha x hn _ (hm _) hx
  have htrans := polar_ae (fun r => Integrable (j r) volume) (hchange.mono fun _ h => h.1)
  have hfun (t : ℝ) : (fun u => W (t,u)) =ᵐ[volume]
      (fun u => 4*Real.pi * Real.exp t ^ 3 * j (Real.exp t) u) :=
    (volume.ae_ne t).mono fun u hu => hw t u (Ne.symm hu)
  have he (t : ℝ) : (∫ u, W (t,u)) = 4*Real.pi * Real.exp t ^ 3 * J (Real.exp t) := by
    rw [integral_congr_ae (hfun t), integral_const_mul]
  have hJ : Integrable (fun x : X3 => J ‖x‖) volume :=
    hi.integral_prod_left.congr (hchange.mono fun _ h => h.2)
  refine ⟨?_, ((polar3 J).2 hJ).congr (.of_forall fun t => (he t).symm), ?_⟩
  · filter_upwards [htrans] with t ht
    exact (ht.const_mul _).congr (hfun t).symm
  rw [integral_prod _ hi, integral_congr_ae (hchange.mono fun _ h => h.2), (polar3 J).1]
  exact integral_congr_ae (.of_forall fun t => (he t).symm)
end TF081
