import Mathlib

theorem Conjectures.Goldbach.R32SidonDefEq : (by
    classical
    exact ∀ A : Finset ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
        Multiset.ofList [a, b] = Multiset.ofList [c, d]) ↔
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        ((a : ℤ) - (b : ℤ)) = ((c : ℤ) - (d : ℤ)) → a ≠ b → c ≠ d → a = c ∧ b = d)) := by
  intro A
  constructor
  · intro h1 a ha b hb c hc d hd hsub hab hcd
    have hadd : a + d = c + b := by omega
    have hms := h1 a ha d hd c hc b hb hadd
    have hmem : a ∈ (Multiset.ofList [c, b]) := by
      rw [← hms]
      simp
    have hor : a = c ∨ a = b := by
      simpa using hmem
    rcases hor with rfl | rfl
    · exact ⟨rfl, by omega⟩
    · exact False.elim (hab rfl)
  · intro h2 a ha b hb c hc d hd hadd
    by_cases hac : a = c
    · subst hac
      have hbd : b = d := by omega
      subst hbd
      rfl
    · have hdb : d ≠ b := by
        intro heq
        apply hac
        omega
      have hsub : ((a : ℤ) - (c : ℤ)) = ((d : ℤ) - (b : ℤ)) := by omega
      obtain ⟨rfl, hcb⟩ := h2 a ha c hc d hd b hb hsub hac hdb
      subst hcb
      exact Multiset.cons_swap a c 0
