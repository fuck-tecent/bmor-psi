import Mathlib

theorem Conjectures.Goldbach.AnfoSpecialIsolatedPrimeFloorAndSmallMisses : (by
  classical
  exact
    (∀ p : ℕ, p.Prime → 3 ≤ p → ¬ (p - 2).Prime → ¬ (p + 2).Prime → 23 ≤ p) ∧
    (∀ n : ℕ, n < 23 →
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
        ¬ (p - 2).Prime ∧ ¬ (p + 2).Prime ∧ ¬ (q - 2).Prime ∧ ¬ (q + 2).Prime ∧
        p + q = 2 * n)) := by
  have bound : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ (p - 2).Prime → ¬ (p + 2).Prime → 23 ≤ p := by
    intro p hp h hm ha
    by_contra! lt
    interval_cases p <;> first | norm_num at hp; done | norm_num at hm; done | norm_num at ha
  refine ⟨bound, ?_⟩
  rintro n hn ⟨p, q, hp, hq, a, b, c, d, e, f, eq⟩
  have := bound p hp a c d
  have hq' := bound q hq b e f
  omega
