import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveGridIntegralTransfer

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/paper/landau_lpf_1_323.tex#L942
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveActiveCellIntegral : ((by
  exact ∀ (n b steps : ℕ) (active : Finset ℕ) (H : ℝ → ℝ), 0 < n →
    (∀ i ∈ active, i < n) →
    let a : ℝ := 7 / 6
    let h : ℝ := 1 / (12 * (n : ℝ))
    IntervalIntegrable (fun α : ℝ => max 0 (4 * α - H α)) MeasureTheory.volume a (a + (n : ℝ) * h) →
    (∀ i ∈ active, ∀ α ∈ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
      ((Landau.recursiveCellData n b steps i).saving : ℝ) / 10^12 ≤ max 0 (4 * α - H α)) →
    h * ((∑ i ∈ active, ((Landau.recursiveCellData n b steps i).saving : ℝ)) / 10^12) ≤
      ∫ α in a..(a + (n : ℝ) * h), max 0 (4 * α - H α))) := by
  intro n b steps active H hn hactive a h hint hlo
  classical
  let saving (i : ℕ) := (Landau.recursiveCellData n b steps i).saving
  let w (i : ℕ) : ℕ := if i ∈ active then saving i else 0
  have hw : ∀ i : ℕ, i < n → ∀ α ∈ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
      (w i : ℝ) / 10^12 ≤ max 0 (4 * α - H α) := by
    intro i _ α hα
    by_cases hi : i ∈ active
    · simpa only [w, if_pos hi, saving] using hlo i hi α hα
    · simpa only [w, if_neg hi, Nat.cast_zero, zero_div] using
        (le_max_left (0 : ℝ) (4 * α - H α))
  have hwidth : 0 < h := by dsimp [h]; positivity
  have hpart := Conjectures.EmberEdisonNumberTheory.LandauRecursiveGridIntegralTransfer n a h H w hwidth hint hw
  have hfilter : (Finset.range n).filter (· ∈ active) = active := by
    ext i
    exact ⟨fun hi => (Finset.mem_filter.mp hi).2,
      fun hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hactive i hi), hi⟩⟩
  have hsum : (∑ i ∈ Finset.range n, (w i : ℝ)) = ∑ i ∈ active, (saving i : ℝ) := by
    calc
      _ = ∑ i ∈ Finset.range n, (if i ∈ active then (saving i : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ active <;> simp only [w, hi, if_true, if_false, Nat.cast_zero]
      _ = ∑ i ∈ active, (saving i : ℝ) := by rw [← Finset.sum_filter, hfilter]
  rwa [hsum] at hpart
