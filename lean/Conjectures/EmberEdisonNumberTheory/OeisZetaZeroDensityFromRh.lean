import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisZetaZeroDensityFromRh.Density

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/density_hypothesis/DensityFromRH.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisZetaZeroDensityFromRh : (RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε)) := by
  intro rh ε hε
  obtain ⟨C, hC, h⟩ := DensityFromRH.density_hypothesis_of_RH rh ε hε
  refine ⟨C, hC, fun σ T hlo hhi hT => ?_⟩
  let region : Set ℂ := {s | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  let multiplicity := analyticOrderNatAt riemannZeta
  have hbound := h σ T hlo hhi hT
  change ((∑ᶠ s ∈ region, multiplicity s : ℕ) : ℝ) ≤ _ at hbound
  change (∑ᶠ s ∈ region, (multiplicity s : ℝ)) ≤ _
  have hcast : ((∑ᶠ s ∈ region, multiplicity s : ℕ) : ℝ) =
      (∑ᶠ s ∈ region, (multiplicity s : ℝ)) := by
    simp only [finsum_mem_def]
    have hinj : Function.Injective (Nat.castAddMonoidHom ℝ) := Nat.cast_injective
    have hmap := (Nat.castAddMonoidHom ℝ).map_finsum_of_injective hinj
      (region.indicator multiplicity)
    change ((∑ᶠ s, region.indicator multiplicity s : ℕ) : ℝ) =
      (∑ᶠ s, (region.indicator multiplicity s : ℕ) : ℝ) at hmap
    rw [hmap]
    apply finsum_congr
    intro s
    by_cases hs : s ∈ region <;> simp [Set.indicator, hs]
  exact hcast ▸ hbound
