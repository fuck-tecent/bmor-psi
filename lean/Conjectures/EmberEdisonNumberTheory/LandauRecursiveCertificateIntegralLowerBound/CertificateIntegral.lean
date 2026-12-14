import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveGridIntegralTransfer

/-
SPDX-License-Identifier: Apache-2.0
Integral lower bound for the archived recursive certificate.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

private def savingStep (n b steps : ℕ) (data : RecursiveCertificateData) (i : ℕ) :
    RecursiveCertificateData :=
  let cell := recursiveCellData n b steps i
  ⟨data.savingSum + cell.saving, data.tailSum + cell.tail, data.a3Sum + cell.a3,
    data.positive + if 0 < cell.saving then 1 else 0⟩

private theorem fold_saving_eq_sum (n b steps length : ℕ) :
    ((List.range length).foldl (savingStep n b steps) ⟨0, 0, 0, 0⟩).savingSum =
      ∑ i ∈ Finset.range length, (recursiveCellData n b steps i).saving := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    change ((List.range length).foldl (savingStep n b steps) ⟨0, 0, 0, 0⟩).savingSum +
      (recursiveCellData n b steps length).saving = _
    rw [ih]

theorem recursiveCertificateData_savingSum_eq_sum (n b steps : ℕ) :
    (recursiveCertificateData n b steps).savingSum =
      ∑ i ∈ Finset.range n, (recursiveCellData n b steps i).saving :=
  fold_saving_eq_sum n b steps n

theorem recursiveCertificateSaving_le_integral : ∀ (n b steps : ℕ) (H : ℝ → ℝ), 0 < n →
    let a : ℝ := 7 / 6
    let h : ℝ := 1 / (12 * (n : ℝ))
    IntervalIntegrable (fun α : ℝ => max 0 (4 * α - H α))
      MeasureTheory.volume a (a + (n : ℝ) * h) →
    (∀ i : ℕ, i < n → 25 * i < 16 * n →
      ∀ α ∈ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
        ((Landau.recursiveCellData n b steps i).saving : ℝ) / 10^12 ≤
          max 0 (4 * α - H α)) →
    (Landau.recursiveCertificateSaving n b steps : ℝ) / 10^12 ≤
      ∫ α in a..(a + (n : ℝ) * h), max 0 (4 * α - H α) := by
  intro n b steps H hn
  dsimp only
  intro hIntegrable hCell
  let scaleWidth : ℝ := 1 / (12 * (n : ℝ))
  let saving (i : ℕ) : ℕ := (recursiveCellData n b steps i).saving
  have hpos : 0 < scaleWidth := by positivity
  have hLower : ∀ i : ℕ, i < n →
      ∀ α ∈ Set.Icc (7 / 6 + (i : ℝ) * scaleWidth)
        (7 / 6 + ((i : ℝ) + 1) * scaleWidth),
      (saving i : ℝ) / 10^12 ≤ max 0 (4 * α - H α) := by
    intro i hi α hα
    by_cases hActive : 25 * i < 16 * n
    · exact hCell i hi hActive α hα
    · simp only [saving, recursiveCellData_eq_zero_of_cutoff n b steps i (Nat.le_of_not_gt hActive),
        Nat.cast_zero, zero_div]
      exact le_max_left _ _
  have hIntegral :=
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveGridIntegralTransfer n (7 / 6) scaleWidth H saving hpos hIntegrable hLower
  let total := (recursiveCertificateData n b steps).savingSum
  have hFloor : (recursiveCertificateSaving n b steps : ℝ) * (12 * (n : ℝ)) ≤
      (total : ℝ) := by
    have h := Nat.div_mul_le_self total (12 * n)
    exact_mod_cast h
  have hDen : 0 < 12 * (n : ℝ) := by positivity
  have hScaled : (recursiveCertificateSaving n b steps : ℝ) ≤
      (total : ℝ) / (12 * (n : ℝ)) := (le_div_iff₀ hDen).2 hFloor
  calc
    (recursiveCertificateSaving n b steps : ℝ) / 10^12 ≤
        ((total : ℝ) / (12 * (n : ℝ))) / 10^12 :=
      div_le_div_of_nonneg_right hScaled (by positivity)
    _ = scaleWidth * ((∑ i ∈ Finset.range n, (saving i : ℝ)) / 10^12) := by
      dsimp only [total, saving, scaleWidth]
      rw [recursiveCertificateData_savingSum_eq_sum, Nat.cast_sum]
      ring
    _ ≤ _ := hIntegral

end Landau
