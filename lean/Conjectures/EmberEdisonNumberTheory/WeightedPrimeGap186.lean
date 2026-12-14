import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Detection
import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Kloosterman

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/tree/61340d0b74163003b32756bb16e91d9209a5e330
-/

theorem Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186 :
    (let H : Finset ℕ :=
      {0, 2, 6, 12, 20, 26, 30, 32, 36, 42, 48, 50, 56, 60, 68, 72, 78, 86, 90, 92,
    98, 102, 110, 116, 120, 126, 132, 138, 140, 146, 152, 156, 158, 162,
    168, 170, 176, 180, 182, 186};
    (∀ N : ℕ, ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ S, N ≤ n ∧ 0 ≤ w n) ∧
        0 < S.sum (fun n => (((H.filter (fun h => (n + h).Prime)).card : ℝ) - 1) * w n)) →
    ∀ N : ℕ, ∃ p q, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 186 ∧
      ∀ r, p < r → r < q → ¬ r.Prime) := by
  dsimp only
  intro h
  refine PrimeGap186.unbounded_consecutive_prime_pairs_of_admissibleTuple_translates ?_
  intro N
  obtain ⟨S, w, hweights, hpositive⟩ := h N
  obtain ⟨n, hn, hcount⟩ := PrimeGap186.weighted_prime_detection (𝓗 := PrimeGap186.admissibleTuple)
    S w (fun n hn => (hweights n hn).2) hpositive
  exact ⟨n, (hweights n hn).1, hcount⟩
