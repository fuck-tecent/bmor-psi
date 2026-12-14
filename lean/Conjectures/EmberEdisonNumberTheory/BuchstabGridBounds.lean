import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions
import Conjectures.EmberEdisonNumberTheory.BuchstabGridBounds.CellBounds

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabGridBounds :
    ((∀ (i : ℕ) (s : ℝ), 0 < i → i < OnePlusA.Numerics.gridN → OnePlusA.Numerics.gridS i ≤ s → s ≤ OnePlusA.Numerics.gridS (i + 1) →
  (OnePlusA.Numerics.FCellLoNat i : ℝ) / (OnePlusA.Numerics.scaleS : ℝ) ≤ OnePlusA.buchstabF OnePlusA.cBuchstab s ∧
  OnePlusA.buchstabF OnePlusA.cBuchstab s ≤ (OnePlusA.Numerics.FCellHiNat i : ℝ) / (OnePlusA.Numerics.scaleS : ℝ)) ∧
(∀ (i : ℕ) (s : ℝ), 0 < i → i < OnePlusA.Numerics.gridN → OnePlusA.Numerics.gridS i ≤ s → s ≤ OnePlusA.Numerics.gridS (i + 1) →
  (OnePlusA.Numerics.fCellLoNat i : ℝ) / (OnePlusA.Numerics.scaleS : ℝ) ≤ OnePlusA.buchstabf OnePlusA.cBuchstab s ∧
  OnePlusA.buchstabf OnePlusA.cBuchstab s ≤ (OnePlusA.Numerics.fCellHiNat i : ℝ) / (OnePlusA.Numerics.scaleS : ℝ)) ∧
(∀ (i : ℕ) (u : ℝ), OnePlusA.Numerics.gridM ≤ i → i < OnePlusA.Numerics.gridN → OnePlusA.Numerics.gridS i ≤ u → u ≤ OnePlusA.Numerics.gridS (i + 1) → 1 < u →
  (OnePlusA.Numerics.wCellLoNat i : ℝ) / (OnePlusA.Numerics.scaleS : ℝ) ≤ OnePlusA.buchstabW u ∧
  OnePlusA.buchstabW u ≤ (OnePlusA.Numerics.wCellHiNat i : ℝ) / (OnePlusA.Numerics.scaleS : ℝ)) ∧
(∀ s : ℝ, 9 ≤ s → OnePlusA.buchstabF OnePlusA.cBuchstab s ≤ (1000148 / 1000000 : ℝ)) ∧
(∀ s : ℝ, 9 ≤ s → (999882 / 1000000 : ℝ) ≤ OnePlusA.buchstabf OnePlusA.cBuchstab s) ∧
(∀ u : ℝ, 8 ≤ u → (561053 / 1000000 : ℝ) ≤ OnePlusA.buchstabW u ∧
  OnePlusA.buchstabW u ≤ (561867 / 1000000 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s hi hiN hs1 hs2
    exact OnePlusA.Numerics.FCell_sound hi hiN hs1 hs2
  · intro i s hi hiN hs1 hs2
    exact OnePlusA.Numerics.fCell_sound hi hiN hs1 hs2
  · intro i u hi hiN hu1 hu2 hgt1
    exact OnePlusA.Numerics.wCell_sound hi hiN hu1 hu2 hgt1
  · exact fun _ hs => OnePlusA.Numerics.F_tail_nine hs
  · exact fun _ hs => OnePlusA.Numerics.f_tail_nine hs
  · exact fun _ hu => OnePlusA.Numerics.buchstabW_tail_eight hu
