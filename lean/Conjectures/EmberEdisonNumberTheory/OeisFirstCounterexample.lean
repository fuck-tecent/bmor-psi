import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/docs/disproved.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisFirstCounterexample : (∀ (claim : ℕ → Bool) (lo len : ℕ),
  ((List.range' lo len).find? (fun n ↦ !claim n) = none ↔
    ∀ n : ℕ, lo ≤ n → n < lo + len → claim n = true) ∧
  ∀ n : ℕ, (List.range' lo len).find? (fun k ↦ !claim k) = some n ↔
    lo ≤ n ∧ n < lo + len ∧ claim n = false ∧
      ∀ k : ℕ, lo ≤ k → k < n → claim k = true) := by
  intro claim lo len
  constructor
  · rw [List.find?_eq_none]
    constructor
    · intro h n hlow hhigh
      simpa using h n (List.mem_range'_1.mpr ⟨hlow, hhigh⟩)
    · intro h n hn
      obtain ⟨hlow, hhigh⟩ := List.mem_range'_1.mp hn
      simp [h n hlow hhigh]
  · intro n
    rw [List.find?_eq_some_iff_getElem]
    simp only [List.length_range', List.getElem_range', one_mul, Bool.not_not,
      Bool.not_eq_true_eq_eq_false]
    constructor
    · rintro ⟨hbad, i, hi, rfl, hbefore⟩
      refine ⟨by omega, by omega, hbad, ?_⟩
      intro k hlow hhigh
      have hk : lo + (k - lo) = k := by omega
      simpa only [hk] using hbefore (k - lo) (by omega)
    · rintro ⟨hlow, hhigh, hbad, hbefore⟩
      refine ⟨hbad, n - lo, by omega, by omega, ?_⟩
      intro j hj
      exact hbefore (lo + j) (by omega) (by omega)
