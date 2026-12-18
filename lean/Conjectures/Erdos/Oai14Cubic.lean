import Conjectures.Erdos.Oai14Neighbors

/-
SPDX-License-Identifier: Apache-2.0
Proof of Theorem 1.2(ii) (cubic simple-prime product bound with denominator
2345) from the Dec 14, 2026 EMW preprint, directly from the verified
Conjectures.Erdos.Oai14Neighbors module (Oai14Neighbors.cubic_bound).
-/

theorem Conjectures.Erdos.Oai14Cubic : (by
  classical
  exact
    let P := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
    ∀ n : ℕ, 2 ≤ n →
    (n : ℝ) ^ (5/3 - Real.sqrt (5/2)) / 2345 < ((P n * P (n^2-1) : ℕ) : ℝ)) := by
  classical
  exact Oai14Neighbors.cubic_bound
