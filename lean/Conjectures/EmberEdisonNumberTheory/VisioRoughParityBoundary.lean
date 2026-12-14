import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.VisioRoughParityBoundary.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/WeightedSieveDualsAndRoughChowla.lean#L91-L124
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioRoughParityBoundary :
    (∀ {α : Type} (s : Finset α) (w : α → ℝ) (Ω : α → ℕ),
  let P := fun k : ℕ => ∑ x ∈ s, if Ω x = k then w x else 0
  let M := ∑ x ∈ s, w x
  let L := ∑ x ∈ s, (-1 : ℝ) ^ (Ω x) * w x
  ((∀ x ∈ s, 1 ≤ Ω x ∧ Ω x ≤ 4) →
    2 * P 1 + 2 * P 3 = M - L ∧
    (∀ c₀ c₃ : ℝ, P 3 ≤ c₃ * M → L ≤ c₀ * M → c₀ + 2 * c₃ < 1 → 0 < M → 0 < P 1)) ∧
  ((∀ x ∈ s, 1 ≤ Ω x ∧ Ω x ≤ 2) → 2 * P 1 = M - L)) := by
  intro α s w Ω P M L
  constructor
  · intro hΩ
    refine ⟨SieveParity.WeightedSieveDualsAndRoughChowla.rough_u0_exact_liouville_bridge_le4 s w Ω hΩ, ?_⟩
    intro c₀ c₃ hP hL hc hM
    exact SieveParity.WeightedSieveDualsAndRoughChowla.rough_u0_exact_liouville_bridge s w Ω c₀ c₃ hΩ hP hL hc hM
  · exact SieveParity.WeightedSieveDualsAndRoughChowla.rough_u0_exact_liouville_bridge_le2 s w Ω
