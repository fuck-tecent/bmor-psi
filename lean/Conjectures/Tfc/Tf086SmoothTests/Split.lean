import Mathlib
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Tf086Main

theorem split (x : (EuclideanSpace ℝ (Fin 3))) : ∃ e : (ℝ × (EuclideanSpace ℝ (Fin 2))) ≃ᵐ (EuclideanSpace ℝ (Fin 3)), MeasurePreserving e volume volume ∧
    ∀ (u : ℝ) (v : (EuclideanSpace ℝ (Fin 2))), ‖e (u,v)‖ = Real.sqrt (u^2+‖v‖^2) ∧
    ‖x-e (u,v)‖ = Real.sqrt (‖x‖^2+(Real.sqrt (u^2+‖v‖^2))^2-2*‖x‖*u) := by
  have hd : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × (EuclideanSpace ℝ (Fin 2)))).finrank_eq]
    simp
  have he : Nonempty ((WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) := by
    have t := (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).repr
    rw [hd] at t
    exact ⟨t⟩
  obtain ⟨F⟩ := he
  let a : (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) := WithLp.toLp 2 (‖x‖, (0:(EuclideanSpace ℝ (Fin 2))))
  let R := Submodule.reflection (ℝ ∙ (F a - x))ᗮ
  let G := F.trans R
  have hG : G a = x := by
    change R (F a) = x
    apply Submodule.reflection_sub
    rw [F.norm_map, WithLp.prod_norm_eq_of_L2]
    simp [a]
  let E := (MeasurableEquiv.toLp 2 (ℝ × (EuclideanSpace ℝ (Fin 2)))).trans G.toMeasurableEquiv
  refine ⟨E, G.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))), ?_⟩
  intro u v
  let z : (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) := WithLp.toLp 2 (u,v)
  change ‖G z‖ = _ ∧ ‖x - G z‖ = _
  constructor
  · rw [G.norm_map, WithLp.prod_norm_eq_of_L2]
    simp [z, Real.norm_eq_abs, sq_abs]
  · have hh : x - G z = G (a - z) := by rw [map_sub, hG]
    rw [hh, G.norm_map, WithLp.prod_norm_eq_of_L2,
      Real.sq_sqrt (by positivity)]
    congr 1
    change ‖‖x‖ - u‖^2 + ‖(0 : (EuclideanSpace ℝ (Fin 2))) - v‖^2 = _
    rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
    ring

end Tf086Main
