import Mathlib

theorem Conjectures.Goldbach.PortSection4SquarefreeThreeFactorClassification : (∀ (m : ℕ), 2 ≤ m → Squarefree m → m.primeFactors.card ≤ 3 →
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r) ∨
      ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
        q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ m = q * r * s) := by
  intro m hm hsq hcard
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hmem : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < m.primeFactors.card :=
    Finset.card_pos.mpr ⟨m.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩⟩
  rcases (by omega : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨
      m.primeFactors.card = 3) with h | h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    rw [ha, Finset.prod_singleton] at hprod
    left; left
    have hpa := hmem a (by simp [ha])
    rwa [hprod] at hpa
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
    rw [he, Finset.prod_pair hab] at hprod
    left; right
    exact ⟨a, b, hmem a (by simp [he]), hmem b (by simp [he]), hab, hprod.symm⟩
  · obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp h
    have hp : ∏ p ∈ ({a, b, c} : Finset ℕ), p = a * (b * c) := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
    right
    refine ⟨a, b, c, hmem a (by simp [he]), hmem b (by simp [he]), hmem c (by simp [he]),
      hab, hac, hbc, ?_⟩
    rw [← hprod, he, hp, mul_assoc]
