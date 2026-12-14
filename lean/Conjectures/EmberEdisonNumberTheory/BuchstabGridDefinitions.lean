import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.GridDefinitions
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.Monotonicity
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.BuchstabW

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions :
    (let c := 2 * Real.exp Real.eulerMascheroniConstant
(3562140 / 1000000 : ℝ) ≤ c ∧ c ≤ (3562150 / 1000000 : ℝ) ∧
(∀ s : ℝ, 0 < s → s ≤ 3 → 0 < c / s)) := by
  intro c
  have hc := OnePlusA.Numerics.cBuchstab_bounds
  change (3562140 / 1000000 : ℝ) ≤ c ∧ c ≤ (3562150 / 1000000 : ℝ) at hc
  refine ⟨hc.1, hc.2, ?_⟩
  intro s hs _
  exact div_pos (lt_of_lt_of_le (by norm_num) hc.1) hs
