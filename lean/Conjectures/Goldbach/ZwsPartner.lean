import Mathlib
theorem Conjectures.Goldbach.ZwsPartner : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    ∀ m : ℕ, (P m ↔ 2 ≤ m ∧ (m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2))) := by
  classical
  show ∀ m : ℕ, (Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r) ↔
    2 ≤ m ∧ (m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2)
  intro m
  constructor
  · rintro (hm | ⟨q, r, hq, hr, rfl⟩)
    · exact ⟨hm.two_le, Or.inl (by simp [Nat.primeFactorsList_prime hm])⟩
    · have hperm : List.Perm (q * r).primeFactorsList [q, r] := by
        have h := Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero
        rwa [Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr] at h
      have h4 : 4 ≤ q * r := Nat.mul_le_mul hq.two_le hr.two_le
      refine ⟨by omega, Or.inr ?_⟩
      rw [hperm.length_eq]
      rfl
  · rintro ⟨h2, h1 | h2'⟩
    · obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h1
      have hmem : p ∈ m.primeFactorsList := by rw [hp]; exact List.mem_singleton_self p
      have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
      have hm0 : m ≠ 0 := by omega
      have hprod := Nat.prod_primeFactorsList hm0
      rw [hp, List.prod_singleton] at hprod
      exact Or.inl (hprod ▸ hpp)
    · obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h2'
      have hpmem : p ∈ m.primeFactorsList := by rw [hpq]; exact List.mem_cons_self
      have hqmem : q ∈ m.primeFactorsList := by
        rw [hpq]; exact List.mem_cons_of_mem _ (List.mem_singleton_self q)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hpmem
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
      have hm0 : m ≠ 0 := by omega
      have hprod := Nat.prod_primeFactorsList hm0
      rw [hpq, List.prod_cons, List.prod_singleton] at hprod
      exact Or.inr ⟨p, q, hpp, hqp, hprod.symm⟩
