import Mathlib

theorem Conjectures.Goldbach.AnfoCometOddPrimeExclusionAndTwelveSixtyeight : (by
  classical
  exact
    (∀ n p : ℕ, 3 ≤ n → p ∈ (Finset.Icc 2 n).filter (fun r => r.Prime ∧ (2 * n - r).Prime) → 3 ≤ p) ∧
    (((Finset.Icc 2 6).filter (fun p => p.Prime ∧ (12 - p).Prime)).card = 1) ∧
    (((Finset.Icc 2 34).filter (fun p => p.Prime ∧ (68 - p).Prime)).card = 2)) := by
  refine ⟨?_, by decide, by decide⟩
  intro n p hn hp
  obtain ⟨hi, _, hq⟩ := Finset.mem_filter.mp hp
  have hl := (Finset.mem_Icc.mp hi).1
  rcases hq.eq_two_or_odd with h | hk <;> omega
