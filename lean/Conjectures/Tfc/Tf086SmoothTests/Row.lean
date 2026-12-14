import Conjectures.Tfc.Tf086SmoothTests.LogWeight
import Conjectures.Tfc.Tf086SmoothTests.RowBounds
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open MeasureTheory Filter Set Metric Function Real
open Tf086LocalProof TF082
open TF086transfer (Espace μ near near_nn)
open scoped ENNReal

namespace Tf086Main
noncomputable section

def row (x y : X) : ℝ :=
  ((‖x‖ / ‖y‖) ^ (3/2:ℝ) - if ‖x-y‖ < 1 then 1 else 0) / ‖x-y‖ ^ 3

def coreRow (x y : X) : ℝ :=
  ((‖x‖ / ‖y‖) ^ (3/2:ℝ) - if ‖x-y‖ < ‖x‖ then 1 else 0) / ‖x-y‖ ^ 3

lemma fix_direction {u e : X} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (g : ℝ → ℝ) :
    (∫ y, g (rowOne u y)) = ∫ y, g (rowOne e y) := by
  let T : X ≃ₗᵢ[ℝ] X := (Submodule.span ℝ ({u-e} : Set X))ᗮ.reflection
  have ht : T u = e := Submodule.reflection_sub (hu.trans he.symm)
  calc
    _ = ∫ y, g (rowOne e (T y)) := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        rw [← ht]
        simp only [rowOne,← map_sub,T.norm_map]
    _ = _ := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun y => g (rowOne e y))

lemma core_transfer {x : X} (hx : 0 < ‖x‖) (y : X) :
    coreRow x (‖x‖ • y) = (‖x‖^3)⁻¹ * rowOne (‖x‖⁻¹ • x) y := by
  have he : x - ‖x‖ • y = ‖x‖ • (‖x‖⁻¹ • x - y) := by
    rw [smul_sub,smul_inv_smul₀ hx.ne']
  rw [coreRow, rowOne, he, norm_smul, norm_smul, Real.norm_of_nonneg hx.le]
  simp only [mul_lt_iff_lt_one_right hx]
  rw [show ‖x‖/(‖x‖*‖y‖) = 1/‖y‖ by
      simpa only [mul_one] using mul_div_mul_left (1:ℝ) ‖y‖ hx.ne']
  rw [mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma core_int {x : X} (hx : 0 < ‖x‖) : Integrable (coreRow x) volume := by
  apply (integrable_comp_smul_iff volume _ hx.ne').mp
  simp_rw [core_transfer hx]
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  exact (rowOne_int _ hu).const_mul _

lemma core_eval {x e : X} (hx : 0 < ‖x‖) (he : ‖e‖ = 1) (g : ℝ → ℝ)
    (hg : ∀ c a : ℝ, 0 < c → g (c * a) = c * g a) :
    (∫ y, g (coreRow x y)) = ∫ y, g (rowOne e y) := by
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  apply mul_left_cancel₀ (by positivity : (‖x‖^3)⁻¹ ≠ 0)
  rw [← swap_scale hx (fun z => g (coreRow x z)), ← fix_direction hu he g, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [core_transfer hx, hg _ _ (by positivity)])

def rowLayer (a b : ℝ) (z : X) : ℝ :=
  ((if ‖z‖ < b then 1 else 0) - (if ‖z‖ < a then 1 else 0)) / ‖z‖^3

theorem rowLayer_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (rowLayer a b) volume ∧
    (∫ z, rowLayer a b z) = σ * (Real.log b - Real.log a) ∧
    (∫ z, ‖rowLayer a b z‖) = σ * |Real.log b - Real.log a| := by
  have h : rowLayer a b =ᵐ[volume] layer a b := by
    filter_upwards [sphere_ae b] with z hz
    unfold rowLayer layer
    simp only [Set.indicator,mem_Icc]
    by_cases h₁ : ‖z‖ < a
    · simp [h₁,h₁.trans_le hab,not_le.mpr h₁]
    by_cases h₂ : ‖z‖ < b
    · simp [h₁,h₂,le_of_not_gt h₁,h₂.le]
    · simp [h₁,h₂,not_le.mpr ((le_of_not_gt h₂).lt_of_ne hz.symm)]
  obtain ⟨hi,he⟩ := layer_int ha hab
  refine ⟨hi.congr h.symm,(integral_congr_ae h).trans he,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)), ← he]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz, Real.norm_of_nonneg]
  simp only [layer, Set.indicator]
  split_ifs <;> positivity

theorem rowLayer_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (rowLayer a b) volume ∧
    (∫ z, rowLayer a b z) = σ * (Real.log b - Real.log a) ∧
    (∫ z, ‖rowLayer a b z‖) = σ * |Real.log b - Real.log a| := by
  rcases le_total a b with h|h
  · exact rowLayer_le ha h
  obtain ⟨hi,he,hn⟩ := rowLayer_le hb h
  have hneg : rowLayer a b = -rowLayer b a := by ext z; simp only [rowLayer,Pi.neg_apply]; ring
  rw [hneg]
  refine ⟨hi.neg,?_,?_⟩
  · simp only [Pi.neg_apply,integral_neg,he]
    ring
  · simp only [Pi.neg_apply,norm_neg,hn,abs_sub_comm (Real.log a) (Real.log b)]

lemma rowFiber {x e : X} (hx : 0 < ‖x‖) (he : ‖e‖ = 1) :
    Integrable (row x) volume ∧
    (∫ y, row x y) = (∫ y, rowOne e y) + σ * Real.log ‖x‖ ∧
    (∫ y, ‖row x y‖) ≤ (∫ y, ‖rowOne e y‖) + σ * |Real.log ‖x‖| := by
  have hc := core_int hx
  obtain ⟨hl,hlv,hln⟩ := rowLayer_int (by norm_num : (0:ℝ) < 1) hx
  have hh := hl.comp_sub_left x
  have heq : row x = fun y => coreRow x y + rowLayer 1 ‖x‖ (x-y) := by
    funext y
    unfold row coreRow rowLayer
    ring
  rw [heq]
  refine ⟨hc.add hh,?_,?_⟩
  · rw [integral_add hc hh,integral_sub_left_eq_self _ volume x,hlv, Real.log_one,sub_zero]
    exact congrArg (· + σ * Real.log ‖x‖) (core_eval hx he (fun a => a) (by intros; rfl))
  · have hn := core_eval hx he (fun a => ‖a‖) (by
      intro c a hc'
      rw [norm_mul, Real.norm_of_nonneg hc'.le])
    refine le_trans (integral_mono (hc.add hh).norm (hc.norm.add hh.norm)
      (fun y => norm_add_le _ _)) ?_
    simp only [Pi.add_apply]
    rw [integral_add hc.norm hh.norm, hn,
      integral_sub_left_eq_self (fun z => ‖rowLayer 1 ‖x‖ z‖) volume x, hln,Real.log_one,sub_zero]

lemma row_int {h : X → ℝ} (hh : Espace h) {e : X} (he : ‖e‖ = 1) :
    Integrable (fun z : X × X => row z.1 z.2 * h z.1 ^ 2) μ := by
  have ha : Measurable (fun z : X × X => (‖z.1‖ / ‖z.2‖) ^ (3/2:ℝ)) := by fun_prop
  have hb : Measurable (fun z : X × X => if ‖z.1-z.2‖ < 1 then (1:ℝ) else 0) :=
    Measurable.ite (by measurability) measurable_const measurable_const
  have hc : Measurable (fun z : X × X => ‖z.1-z.2‖ ^ 3) := by fun_prop
  have hm : AEStronglyMeasurable (fun z : X × X => row z.1 z.2 * h z.1 ^ 2) μ :=
    ((ha.sub hb).div hc).aestronglyMeasurable.mul hh.1.integrable_sq.aestronglyMeasurable.comp_fst
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [sphere_ae 0] with x hx
    exact (rowFiber ((norm_nonneg x).lt_of_ne hx.symm) he).1.mul_const _
  · refine ((hh.1.integrable_sq.const_mul (∫ y, ‖rowOne e y‖)).add
        ((logWeight hh).const_mul σ)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [sphere_ae 0] with x hx
    have hle := (rowFiber ((norm_nonneg x).lt_of_ne hx.symm) he).2.2
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg _), integral_mul_const,Pi.add_apply]
    exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (le_of_eq (by ring))

theorem row_formula : ∃ C : ℝ, ∀ h : X → ℝ, Espace h →
    Integrable (fun z : X × X => row z.1 z.2 * h z.1 ^ 2) μ ∧
    (∫ z : X × X, row z.1 z.2 * h z.1 ^ 2 ∂μ) = σ * ∫ x, (Real.log ‖x‖ + C) * h x ^ 2 := by
  let e : X := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hσ : 0 < σ := by unfold σ; positivity
  refine ⟨(∫ y, rowOne e y)/σ, fun h hh => ⟨row_int hh he,?_⟩⟩
  rw [integral_prod _ (row_int hh he), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [sphere_ae 0] with x hx
  rw [integral_mul_const,(rowFiber ((norm_nonneg x).lt_of_ne hx.symm) he).2.1]
  field_simp
  ring

end
end Tf086Main
