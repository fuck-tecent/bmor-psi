import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalFinite
import Conjectures.EmberEdisonNumberTheory.OaiJacobsthalIteratedLogFinite.Jacobsthal.Conclusions.IteratedLogFinite

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiJacobsthalIteratedLogFinite :
    (by
  classical
  exact
    let bound := fun (k m : ℕ) => ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n
    let size := fun (k : ℕ) => (k : ℝ) ^ 2 / (Real.log (Real.log (3 * (k : ℝ)))) ^ 2
    (∃ C : ℝ, 0 < C ∧ Filter.Eventually (fun k : ℕ => ∃ m : ℕ,
      bound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2 /
        (Real.log (Real.log (3 * (k : ℝ)))) ^ 2) Filter.atTop) →
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, bound k m ∧ (m : ℝ) ≤ D * size k) := by
  intro bound size hlarge
  obtain ⟨D, hD, h⟩ := OAI.Erdos970.NumberTheoryLean.IteratedLogFinite.of_eventually hlarge
  refine ⟨D, hD, ?_⟩
  intro k hk
  obtain ⟨m, hm, hsize⟩ := h k hk
  exact ⟨m, hm, by simpa only [size, mul_div_assoc] using hsize⟩
