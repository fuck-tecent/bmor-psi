import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/paper/landau_lpf_1_323.tex
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateZeroTail : (by
  exact
    ∀ (n start count : ℕ) (evaluate : ℕ → ℕ × ℕ × ℕ),
      16 * n ≤ 25 * start →
      let cell := fun i =>
        if 100 * (14 * n + i) < 122 * 12 * n ∧ i + 1 < n then evaluate i else (0, 0, 0)
      (List.range count).foldl (fun data j =>
        let value := cell (start + j)
        (data.1 + value.1, data.2.1 + value.2.1, data.2.2.1 + value.2.2,
          data.2.2.2 + if 0 < value.1 then 1 else 0))
        ((0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ) = (0, 0, 0, 0)) := by
  intro n start count evaluate hstart cell
  have zero_cell (j : ℕ) : cell (start + j) = (0, 0, 0) := by
    dsimp only [cell]
    have hcut : ¬ (100 * (14 * n + (start + j)) < 122 * 12 * n ∧
        start + j + 1 < n) := by omega
    rw [if_neg hcut]
  have fold_zero (indices : List ℕ) : indices.foldl (fun (data : ℕ × ℕ × ℕ × ℕ) j =>
      let value := cell (start + j)
      (data.1 + value.1, data.2.1 + value.2.1, data.2.2.1 + value.2.2,
        data.2.2.2 + if 0 < value.1 then 1 else 0)) (0, 0, 0, 0) = (0, 0, 0, 0) := by
    induction indices with
    | nil => rfl
    | cons j indices ih => simpa [List.foldl_cons, zero_cell j] using ih
  exact fold_zero _
