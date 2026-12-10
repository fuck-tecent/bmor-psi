import Mathlib

theorem Conjectures.Goldbach.R32GBipartite : (by
    classical
    exact ∀ n : ℕ, 1 ≤ n →
      ∃ P Q : Finset ℕ,
        P = (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 1) ∧
        Q = (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 0) ∧
        P ∪ Q = Finset.Icc 1 n ∧ Disjoint P Q ∧
        (∀ i ∈ P, ∀ j ∈ P, i ≠ j → ¬ (i + j).Prime) ∧
        (∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ¬ (i + j).Prime)) := by
  intro n hn
  let P : Finset ℕ := (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 1)
  let Q : Finset ℕ := (Finset.Icc 1 n).filter (fun k : ℕ => k % 2 = 0)
  refine ⟨P, Q, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hx
      have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  · refine Finset.disjoint_left.mpr ?_
    intro x hxP hxQ
    simp only [P, Q, Finset.mem_filter] at hxP hxQ
    omega
  · intro i hiP j hjP hij hprime
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hiP hjP
    rcases hprime.eq_two_or_odd with h2 | hodd
    · omega
    · omega
  · intro i hiQ j hjQ hij hprime
    simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hiQ hjQ
    rcases hprime.eq_two_or_odd with h2 | hodd
    · omega
    · omega
