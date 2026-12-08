import Mathlib

theorem Conjectures.Goldbach.R20RingAffineM47 : (by
    classical
    exact ∀ (g : ℕ → ℤ),
      (∀ p ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p), ∀ q ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p), ∀ p' ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p), ∀ q' ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p),
        p + q = p' + q' → g p + g q = g p' + g q') →
      ∀ p ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p), g p = g 3 + ((p - 3) / 2 : ℕ) * (g 5 - g 3)) := by
  classical
  intro g h p hp
  -- Certify the prime inputs to the equal-sum relations.
  have mem3 : 3 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem5 : 5 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem7 : 7 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem11 : 11 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem13 : 13 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem17 : 17 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem19 : 19 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem23 : 23 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem29 : 29 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem31 : 31 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem37 : 37 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem41 : 41 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem43 : 43 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  have mem47 : 47 ∈ (Finset.Icc 3 47).filter (fun p => p.Prime ∧ Odd p) := by
    norm_num [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
  -- Each relation determines the next value from smaller primes.
  have aff5 : g 5 = g 3 + 1 * (g 5 - g 3) := by ring
  have aff7 : g 7 = g 3 + 2 * (g 5 - g 3) := by
    have relation := h 7 mem7 3 mem3 5 mem5 5 mem5 (by decide)
    linarith only [relation, aff5]
  have aff11 : g 11 = g 3 + 4 * (g 5 - g 3) := by
    have relation := h 11 mem11 3 mem3 7 mem7 7 mem7 (by decide)
    linarith only [relation, aff7]
  have aff13 : g 13 = g 3 + 5 * (g 5 - g 3) := by
    have relation := h 13 mem13 3 mem3 5 mem5 11 mem11 (by decide)
    linarith only [relation, aff5, aff11]
  have aff17 : g 17 = g 3 + 7 * (g 5 - g 3) := by
    have relation := h 17 mem17 3 mem3 7 mem7 13 mem13 (by decide)
    linarith only [relation, aff7, aff13]
  have aff19 : g 19 = g 3 + 8 * (g 5 - g 3) := by
    have relation := h 19 mem19 3 mem3 5 mem5 17 mem17 (by decide)
    linarith only [relation, aff5, aff17]
  have aff23 : g 23 = g 3 + 10 * (g 5 - g 3) := by
    have relation := h 23 mem23 3 mem3 7 mem7 19 mem19 (by decide)
    linarith only [relation, aff7, aff19]
  have aff29 : g 29 = g 3 + 13 * (g 5 - g 3) := by
    have relation := h 29 mem29 3 mem3 13 mem13 19 mem19 (by decide)
    linarith only [relation, aff13, aff19]
  have aff31 : g 31 = g 3 + 14 * (g 5 - g 3) := by
    have relation := h 31 mem31 3 mem3 5 mem5 29 mem29 (by decide)
    linarith only [relation, aff5, aff29]
  have aff37 : g 37 = g 3 + 17 * (g 5 - g 3) := by
    have relation := h 37 mem37 3 mem3 11 mem11 29 mem29 (by decide)
    linarith only [relation, aff11, aff29]
  have aff41 : g 41 = g 3 + 19 * (g 5 - g 3) := by
    have relation := h 41 mem41 3 mem3 7 mem7 37 mem37 (by decide)
    linarith only [relation, aff7, aff37]
  have aff43 : g 43 = g 3 + 20 * (g 5 - g 3) := by
    have relation := h 43 mem43 3 mem3 5 mem5 41 mem41 (by decide)
    linarith only [relation, aff5, aff41]
  have aff47 : g 47 = g 3 + 22 * (g 5 - g 3) := by
    have relation := h 47 mem47 3 mem3 7 mem7 43 mem43 (by decide)
    linarith only [relation, aff7, aff43]
  -- Every prime in the interval is one of the explicit inputs.
  have ⟨hpInterval, hpPrime, _⟩ := Finset.mem_filter.mp hp
  have ⟨hpLower, hpUpper⟩ := Finset.mem_Icc.mp hpInterval
  have hpCases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
    interval_cases p <;> norm_num at hpPrime <;> norm_num
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> assumption
