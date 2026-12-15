import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.TriangleLogSaving.B02a : (∀ F : ℝ → ℝ, Continuous F → Monotone F → F 2 = 0 → (∀ y : ℝ, ∃ x, y ≤ F x) →
 ∃ p : ℕ → ℝ, StrictMono p ∧ 2 ≤ p 0 ∧ ∀ j : ℕ, F (p j) = (j : ℝ) + 1/2) := by
  intro F hc hm hz hu
  have h : ∀ j : ℕ, ∃ x, 2 ≤ x ∧ F x = (j : ℝ) + 1/2 := by
    intro j
    obtain ⟨b, hb⟩ := hu ((j : ℝ) + 1/2)
    have hj : F 2 < (j : ℝ) + 1/2 := by rw [hz]; positivity
    have hle : 2 ≤ b := le_of_not_gt (fun h => hj.not_ge (hb.trans (hm h.le)))
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hle hc.continuousOn
      (show (j : ℝ) + 1/2 ∈ Set.Icc (F 2) (F b) from ⟨hj.le, hb⟩)
    exact ⟨x, hx.1, he⟩
  choose p hp he using h
  refine ⟨p, ?_, hp 0, he⟩
  intro i j hij
  apply lt_of_not_ge
  intro hji
  have ht := hm hji
  rw [he, he] at ht
  linarith [show (i : ℝ) < j by exact_mod_cast hij]
