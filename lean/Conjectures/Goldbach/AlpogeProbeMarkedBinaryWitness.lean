import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedBinaryWitness : (by
  classical
  exact
    ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Squarefree (a*b) → 1 < a → 1 < b → (a*b).primeFactors.card = 2 →
      a.Prime ∧ b.Prime) := by
  intro a b ha hb hcop hsq ha1 hb1 hcard
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hmul : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Nat.mem_primeFactors] at hp hp'
    have hpdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hp.2.1 hp'.2.1
    rw [hcop] at hpdvd
    exact hp.1.not_dvd_one hpdvd
  have hcard' : a.primeFactors.card + b.primeFactors.card = 2 := by
    rw [hmul, Finset.card_union_of_disjoint hdisj] at hcard
    exact hcard
  have hapos : 0 < a.primeFactors.card := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, ha0⟩⟩
  have hbpos : 0 < b.primeFactors.card := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hb0⟩⟩
  have hacard : a.primeFactors.card = 1 := by omega
  have hbcard : b.primeFactors.card = 1 := by omega
  have hsq_a : Squarefree a := by
    intro x hx
    apply hsq
    exact Dvd.dvd.mul_right hx b
  have hsq_b : Squarefree b := by
    intro x hx
    apply hsq
    exact Dvd.dvd.mul_left hx a
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hacard
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hbcard
  have hpa : a = p := by
    have h := Nat.prod_primeFactors_of_squarefree hsq_a
    rw [hp] at h
    simpa using h.symm
  have hqb : b = q := by
    have h := Nat.prod_primeFactors_of_squarefree hsq_b
    rw [hq] at h
    simpa using h.symm
  have hpprime : p.Prime := by
    have : p ∈ a.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    exact (Nat.mem_primeFactors.mp this).1
  have hqprime : q.Prime := by
    have : q ∈ b.primeFactors := by rw [hq]; exact Finset.mem_singleton_self q
    exact (Nat.mem_primeFactors.mp this).1
  exact ⟨hpa ▸ hpprime, hqb ▸ hqprime⟩
