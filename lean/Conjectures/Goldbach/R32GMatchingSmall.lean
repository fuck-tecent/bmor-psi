import Mathlib

namespace R32GMatchWitness

/-- Explicit matchings of the prime-sum graph on 1 through n, for 4 <= n <= 20. -/
def wit : ℕ → Finset (ℕ × ℕ)
  | 4 => {(1, 2), (3, 4)}
  | 5 => {(1, 2), (3, 4)}
  | 6 => {(1, 2), (3, 4), (5, 6)}
  | 7 => {(1, 2), (3, 4), (5, 6)}
  | 8 => {(1, 2), (3, 4), (5, 8), (6, 7)}
  | 9 => {(1, 2), (3, 4), (5, 8), (6, 7)}
  | 10 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9)}
  | 11 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9)}
  | 12 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12)}
  | 13 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12)}
  | 14 => {(1, 2), (3, 4), (5, 6), (7, 12), (8, 11), (9, 14), (10, 13)}
  | 15 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 15), (9, 14), (11, 12)}
  | 16 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12), (13, 16), (14, 15)}
  | 17 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12), (13, 16), (14, 15)}
  | 18 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12), (13, 18), (14, 17), (15, 16)}
  | 19 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12), (13, 18), (14, 17), (15, 16)}
  | 20 => {(1, 2), (3, 4), (5, 6), (7, 10), (8, 9), (11, 12), (13, 16), (14, 15), (17, 20), (18, 19)}
  | _ => ∅

end R32GMatchWitness

theorem Conjectures.Goldbach.R32GMatchingSmall : (by
    classical
    exact ∀ n : ℕ, 4 ≤ n → n ≤ 20 →
      ∃ E : Finset (ℕ × ℕ), E.card = n / 2 ∧
        (∀ e ∈ E, e.1 ∈ Finset.Icc 1 n ∧ e.2 ∈ Finset.Icc 1 n ∧ e.1 ≠ e.2 ∧ (e.1 + e.2).Prime) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)) := by
  intro n h4 h20
  interval_cases n
  · exact ⟨R32GMatchWitness.wit 4, by decide⟩
  · exact ⟨R32GMatchWitness.wit 5, by decide⟩
  · exact ⟨R32GMatchWitness.wit 6, by decide⟩
  · exact ⟨R32GMatchWitness.wit 7, by decide⟩
  · exact ⟨R32GMatchWitness.wit 8, by decide⟩
  · exact ⟨R32GMatchWitness.wit 9, by decide⟩
  · exact ⟨R32GMatchWitness.wit 10, by decide⟩
  · exact ⟨R32GMatchWitness.wit 11, by decide⟩
  · exact ⟨R32GMatchWitness.wit 12, by decide⟩
  · exact ⟨R32GMatchWitness.wit 13, by decide⟩
  · exact ⟨R32GMatchWitness.wit 14, by decide⟩
  · exact ⟨R32GMatchWitness.wit 15, by decide⟩
  · exact ⟨R32GMatchWitness.wit 16, by decide⟩
  · exact ⟨R32GMatchWitness.wit 17, by decide⟩
  · exact ⟨R32GMatchWitness.wit 18, by decide⟩
  · exact ⟨R32GMatchWitness.wit 19, by decide⟩
  · exact ⟨R32GMatchWitness.wit 20, by decide⟩
