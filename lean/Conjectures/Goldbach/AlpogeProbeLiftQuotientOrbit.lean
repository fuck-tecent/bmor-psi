import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftQuotientOrbit : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → 2 < p → 0 < N → N < p →
      2*((Finset.range p).filter fun x => x ≠ 0 ∧ x ≠ N ∧ x ≤ (N+p-x) % p).card = p-1) := by
  intro N p hp hp2 hN hNp
  have he : ((Finset.range p).filter fun x => x ≠ 0 ∧ x ≠ N ∧ x ≤ (N+p-x) % p) =
      Finset.Ioc 0 (N/2) ∪ Finset.Ioc N ((N+p)/2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    by_cases h : x ≤ N
    · rw [show N+p-x = N-x+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show N-x < p by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show N+p-x < p by omega)]
      omega
  have hd : Disjoint (Finset.Ioc 0 (N/2)) (Finset.Ioc N ((N+p)/2)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_Ioc] at hx hy
    omega
  rw [he, Finset.card_union_of_disjoint hd, Nat.card_Ioc, Nat.card_Ioc]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega
