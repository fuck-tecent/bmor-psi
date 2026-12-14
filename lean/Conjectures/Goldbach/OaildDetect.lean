import Mathlib

theorem Conjectures.Goldbach.OaildDetect : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    ∀ m : ℕ, rough m → Iff m.Prime (Odd (Ω m) ∧ Ω m ≠ 3)) := by
  intro rough Ω m hm
  change 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4 at hm
  change m.Prime ↔ Odd m.primeFactorsList.length ∧ m.primeFactorsList.length ≠ 3
  constructor
  · intro hp
    rw [Nat.primeFactorsList_prime hp, List.length_singleton]
    exact ⟨⟨0, rfl⟩, by decide⟩
  · rintro ⟨⟨k, hk⟩, hne⟩
    have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
    have bound (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) :
        m.minFac ^ l.length ≤ l.prod := by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
    have hlen : m.primeFactorsList.length < 4 := by
      by_contra! h
      apply (hm.2 m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)).not_ge
      calc
        m.minFac ^ 4 ≤ m.minFac ^ m.primeFactorsList.length :=
          Nat.pow_le_pow_right (Nat.minFac_pos m) h
        _ ≤ m.primeFactorsList.prod := bound _ fun p hp =>
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
            (Nat.dvd_of_mem_primeFactorsList hp)
        _ = m := hprod
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp
      (show m.primeFactorsList.length = 1 by omega)
    have pp := Nat.prime_of_mem_primeFactorsList (n := m) (p := p) (by simp [hp])
    rw [hp, List.prod_singleton] at hprod
    exact hprod ▸ pp
