import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSourceLogTailPanels.WR2SourceLogPanels

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
-/

open scoped Interval

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSourceLogTailPanels :
  (∀ {a b c A B : ℝ}, 0 < a → a < b → 0 < c → 0 ≤ A → 0 ≤ B →
  A ≤ Real.log ((a + 1) / c) → B ≤ Real.log ((b + 1) / c) →
  (b - a) * (A + B) / (a + b) - (B - A) * (b - a)^2 / (3 * (a + b)^2) ≤
    ∫ t in a..b, Real.log ((t + 1) / c) / t) ∧
(∀ {n : ℕ} {x : ℕ → ℝ} {c : ℝ}, 0 < c → (∀ i ≤ n, 0 < x i) →
  (∀ i < n, x i < x (i + 1)) → (∀ i ≤ n, c ≤ x i + 1) →
  let L : ℝ → ℝ := fun y =>
    let z := (y - 1) / (y + 1)
    2 * (z + z^3 / 3 + z^5 / 5 + z^7 / 7)
  (∑ i ∈ Finset.range n,
    let a := x i
    let b := x (i + 1)
    let A := L ((a + 1) / c)
    let B := L ((b + 1) / c)
    (b - a) * (A + B) / (a + b) - (B - A) * (b - a)^2 / (3 * (a + b)^2)) ≤
    ∫ t in x 0..x n, Real.log ((t + 1) / c) / t) := by
  constructor
  · intro a b c A B ha hab hc hA0 hB0 hA hB
    exact WuPaper.SourceLogChord.cell_le_integral ha hab hc hA0 hB0 hA hB
  · intro n x c hc hx hstep hcpoints
    exact WuPaper.SourceLogChord.rational_panels_le_integral hc hx hstep hcpoints
