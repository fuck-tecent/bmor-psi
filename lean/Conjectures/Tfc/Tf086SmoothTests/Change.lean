import Conjectures.Tfc.Tf086SmoothTests.Strip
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
noncomputable section
namespace Tf086Main

def planeFn (g : ℝ → ℝ → ℝ) (z : ℝ × Plane) : ℝ :=
  g z.1 (Real.sqrt (z.1^2 + ‖z.2‖^2))

def outer (g : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.1| < z.2 then z.2 * g z.1 z.2 else 0

theorem stripChange (g : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry g))
    (hp : ∀ u s, 0 < s → 0 ≤ g u s)
    (hi : Integrable (planeFn g) (volume.prod volume)) :
    Integrable (outer g) (volume.prod volume) ∧
    (∫ z, planeFn g z ∂volume.prod volume) =
      2*Real.pi * (∫ z, outer g z ∂volume.prod volume) := by
  have ho : Measurable (outer g) := by
    exact Measurable.ite (measurableSet_lt measurable_fst.abs measurable_snd)
      (measurable_snd.mul hm) measurable_const
  have hn : ∀ u s, 0 ≤ outer g (u,s) := by
    intro u s
    unfold outer
    dsimp
    split_ifs with h
    · have hh := lt_of_le_of_lt (abs_nonneg u) h
      exact mul_nonneg hh.le (hp _ _ hh)
    · exact le_rfl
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
  have htot : Integrable (outer g) (volume.prod volume) := by
    apply (integrable_prod_iff ho.aestronglyMeasurable).mpr
    refine ⟨he.mono fun _ hx => hx.1, ?_⟩
    apply (hi.integral_prod_left.div_const (2*Real.pi)).congr
    filter_upwards [he] with u hu
    rw [hu.2,mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
    exact integral_congr_ae (.of_forall fun s => (Real.norm_of_nonneg (hn u s)).symm)
  refine ⟨htot,?_⟩
  rw [integral_prod _ hi,integral_prod _ htot,← integral_const_mul]
  exact integral_congr_ae (he.mono fun _ hx => hx.2)
end Tf086Main
