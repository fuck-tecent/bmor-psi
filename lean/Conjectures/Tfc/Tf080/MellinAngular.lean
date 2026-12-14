import Conjectures.Tfc.Tf086SmoothTests.Double
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Set Filter Topology Real
noncomputable section
-- Adapts Tf086Main.angular and stripChange to Riesz powers and signed factors.
namespace TF080
open Tf086Main
theorem angular80 {α : ℝ} (ha : α < 1)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    (∫ u in Ioo (-s) s, Real.sqrt (sqd r s u)^(α-3)) =
      (|r-s|^(α-1) - (r+s)^(α-1))/(r*(1-α)) := by
  have h : ∀ u ∈ Icc (-s) s, 0 < sqd r s u := by
    intro u hu
    unfold sqd
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hu.2), sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  let F := fun u => Real.sqrt (sqd r s u)^(α-1) / (r*(1-α))
  have hd : ∀ u ∈ Icc (-s) s, HasDerivAt F (Real.sqrt (sqd r s u)^(α-3)) u := by
    intro u hu
    have d : HasDerivAt (sqd r s) (-(2*r)) u := by
      apply (((hasDerivAt_id' u).const_mul (2*r)).const_sub (r^2+s^2)).congr_deriv
      ring
    have hv := Real.sqrt_pos.mpr (h u hu)
    have dm := (d.sqrt (h u hu).ne').rpow_const (p:=α-1) (.inl hv.ne')
    apply (dm.div_const (r*(1-α))).congr_deriv
    rw [show α-1-1=α-3+1 by ring, Real.rpow_add_one hv.ne']
    have hne' := sub_pos.mpr ha
    field_simp
    ring
  have hc : ContinuousOn (fun u => Real.sqrt (sqd r s u)^(α-3)) (Icc (-s) s) := by
    refine ContinuousOn.rpow_const (ContinuousOn.sqrt ?_) ?_
    · unfold sqd
      fun_prop
    · exact fun u hu => Or.inl (Real.sqrt_pos.mpr (h u hu)).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -s ≤ s),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hd u (by rwa [uIcc_of_le (by linarith : -s ≤ s)] at hu))
      (hc.intervalIntegrable_of_Icc (by linarith))]
  simp only [F,sqd]
  rw [show r^2+s^2 - 2*r*s = (r-s)^2 by ring,
    show r^2+s^2 - 2*r*(-s) = (r+s)^2 by ring, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (by linarith : 0 ≤ r+s), sub_div]

theorem signedStrip (g : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry g))
    (hi : Integrable (planeFn g) (volume.prod volume)) :
    Integrable (outer g) (volume.prod volume) ∧
    (∫ z, planeFn g z ∂volume.prod volume) =
      2*Real.pi * (∫ z, outer g z ∂volume.prod volume) := by
  have ho : Measurable (outer g) := by
    exact Measurable.ite (measurableSet_lt measurable_fst.abs measurable_snd)
      (measurable_snd.mul hm) measurable_const
  have htot : Integrable (outer g) (volume.prod volume) := by
    have hi' : Integrable (planeFn fun u s => |g u s|) (volume.prod volume) := hi.abs
    have ht := (stripChange (fun u s => |g u s|) hm.abs (fun _ _ _ => abs_nonneg _) hi').1
    refine ht.mono' ho.aestronglyMeasurable (.of_forall ?_)
    rintro ⟨u,s⟩
    simp only [outer,Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_mul, abs_of_pos (lt_of_le_of_lt (abs_nonneg u) h)]
    · simp
  have he : ∀ᵐ u : ℝ, Integrable (fun s => outer g (u,s)) volume ∧
      (∫ v : Plane, planeFn g (u,v)) = 2*Real.pi * (∫ s, outer g (u,s)) := by
    filter_upwards [hi.prod_right_ae] with u hu
    have hh := strip u (g u) hu
    have eq : (fun s => outer g (u,s)) =
        (Ioi |u|).indicator (fun s => s*g u s) := by
      funext s
      simp [outer,indicator]
    rw [eq, integral_indicator measurableSet_Ioi]
    exact ⟨hh.1.integrable_indicator measurableSet_Ioi,hh.2⟩
  refine ⟨htot,?_⟩
  rw [integral_prod _ hi,integral_prod _ htot,← integral_const_mul]
  exact integral_congr_ae (he.mono fun _ hx => hx.2)
end TF080
